// SPDX-License-Identifier: Apache-2.0
package org.oxura.bench

import android.Manifest.permission.*
import android.annotation.SuppressLint
import android.app.Notification
import android.app.NotificationChannel
import android.app.NotificationManager
import android.content.ActivityNotFoundException
import android.content.Context
import android.content.Intent
import android.graphics.Bitmap
import android.graphics.BitmapFactory
import android.location.LocationManager
import android.net.Uri
import android.os.Build
import androidx.activity.compose.rememberLauncherForActivityResult
import androidx.activity.result.contract.ActivityResultContracts.*
import androidx.compose.foundation.layout.*
import androidx.compose.material.*
import androidx.compose.runtime.*
import androidx.compose.ui.Modifier
import androidx.compose.ui.platform.LocalContext
import androidx.core.content.ContextCompat
import androidx.core.content.FileProvider
import androidx.core.location.LocationManagerCompat
import androidx.core.os.CancellationSignal
import kotlinx.coroutines.*
import java.io.File
import java.io.IOException

private fun importPhoto(context: Context, uri: Uri, place: Int): Boolean {
    val src = File.createTempFile("photo", null, context.cacheDir)
    try {
        context.contentResolver.openInputStream(uri)?.use { input ->
            src.outputStream().use { output ->
                val bytes = ByteArray(16384)
                var size = 0
                while (true) {
                    val n = input.read(bytes)
                    if (n < 0) break
                    size += n
                    if (size > 8 * 1024 * 1024) return false
                    output.write(bytes, 0, n)
                }
            }
        } ?: return false
        val options = BitmapFactory.Options().apply { inJustDecodeBounds = true }
        BitmapFactory.decodeFile(src.path, options)
        if (options.outHeight <= 0 || options.outWidth <= 0) return false
        options.inJustDecodeBounds = false
        while (maxOf(options.outHeight, options.outWidth) / options.inSampleSize.coerceAtLeast(1) > 1024)
            options.inSampleSize = options.inSampleSize.coerceAtLeast(1) * 2
        val bitmap = BitmapFactory.decodeFile(src.path, options) ?: return false
        if (!src.outputStream().use { bitmap.compress(Bitmap.CompressFormat.JPEG, 90, it) }) return false
        return src.renameTo(File(context.filesDir, "$place.jpg"))
    } finally { src.delete() }
}

@SuppressLint("MissingPermission")
@Composable
internal fun Tools(i: Int, stamp: Long, changed: () -> Unit) {
    val context = LocalContext.current
    val scope = rememberCoroutineScope()
    var status by remember { mutableStateOf("Photos stay on this device") }
    val file = remember { File(File(context.cacheDir, "capture").apply { mkdirs() }, "photo.jpg") }
    val capture = remember { FileProvider.getUriForFile(context, context.packageName + ".camera", file) }
    fun result(uri: Uri?) {
        if (uri == null) { status = "Cancelled"; return }
        scope.launch {
            val ok = withContext(Dispatchers.IO) {
                try { importPhoto(context, uri, i) } catch (e: IOException) { false }
                catch (e: SecurityException) { false } finally { if (uri == capture) file.delete() }
            }
            status = if (ok) "Cover photo updated" else "Cannot load photo"
            if (ok) changed()
        }
    }
    val camera = rememberLauncherForActivityResult(TakePicture()) { result(if (it) capture else null) }
    val gallery = rememberLauncherForActivityResult(OpenDocument()) { result(it) }
    val request = remember { CancellationSignal() }
    DisposableEffect(request) { onDispose { request.cancel() } }
    val gps = rememberLauncherForActivityResult(RequestPermission()) { granted ->
        if (!granted) status = "Permission denied" else {
            val manager = context.getSystemService(LocationManager::class.java)
            val provider = manager.getProviders(true).firstOrNull { it == "network" || it == "gps" }
            if (provider == null) status = "Service unavailable" else {
                status = "Waiting for Android…"
                LocationManagerCompat.getCurrentLocation(manager, provider, request, ContextCompat.getMainExecutor(context)) {
                    status = if (it == null) "Service unavailable" else "%.5f, %.5f ±%.0f m".format(it.latitude, it.longitude, it.accuracy)
                }
            }
        }
    }
    fun post() {
        val manager = context.getSystemService(NotificationManager::class.java)
        manager.createNotificationChannel(NotificationChannel("atlas", "Atlas", NotificationManager.IMPORTANCE_DEFAULT))
        manager.notify(1, Notification.Builder(context, "atlas").setContentTitle("Atlas · Destination")
            .setContentText(places[i].name).setSmallIcon(android.R.drawable.ic_dialog_info).build())
        status = if (manager.areNotificationsEnabled()) "Notification posted" else "Permission denied"
    }
    val notice = rememberLauncherForActivityResult(RequestPermission()) { if (it) post() else status = "Permission denied" }
    Text("Trip tools", style = MaterialTheme.typography.h4)
    Cover(i, stamp, Modifier.fillMaxWidth().aspectRatio(3f))
    Text(status)
    Action("Take photo", true) {
        try { file.delete(); camera.launch(capture) } catch (e: ActivityNotFoundException) { status = "No camera" }
    }
    Action("Choose photo") {
        try { gallery.launch(arrayOf("image/*")) } catch (e: ActivityNotFoundException) { status = "No gallery" }
    }
    Action("Open destination map") {
        val point = "${places[i].lat},${places[i].lon}"
        try { context.startActivity(Intent(Intent.ACTION_VIEW, Uri.parse("geo:$point?q=$point"))) }
        catch (e: ActivityNotFoundException) { status = "No map app" }
    }
    Action("My location") { gps.launch(ACCESS_COARSE_LOCATION) }
    Action("Post destination alert") { if (Build.VERSION.SDK_INT >= 33) notice.launch(POST_NOTIFICATIONS) else post() }
}

// SPDX-License-Identifier: Apache-2.0
package org.oxura.bench

import android.content.Context
import android.graphics.BitmapFactory
import android.os.Bundle
import androidx.activity.ComponentActivity
import androidx.activity.compose.BackHandler
import androidx.activity.compose.setContent
import androidx.compose.foundation.*
import androidx.compose.foundation.layout.*
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material.*
import androidx.compose.runtime.*
import androidx.compose.runtime.saveable.rememberSaveable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.ImageBitmap
import androidx.compose.ui.graphics.asImageBitmap
import androidx.compose.ui.layout.ContentScale
import androidx.compose.ui.platform.LocalContext
import androidx.compose.ui.unit.dp
import kotlinx.coroutines.*
import org.json.JSONObject
import java.io.File
import java.io.IOException
import java.net.URL
import javax.net.ssl.HttpsURLConnection
import kotlin.math.roundToInt

class Atlas : ComponentActivity() {
    override fun onCreate(state: Bundle?) {
        super.onCreate(state)
        setContent {
            val dark = isSystemInDarkTheme()
            val palette = if (dark) darkColors(primary = Color(0xff8dd5ff)) else lightColors(
                primary = Color(0xff095e8d), background = Color(0xfff3f7fa), onBackground = Color(0xff152e40))
            MaterialTheme(colors = palette) {
                Surface(Modifier.fillMaxSize(), color = palette.background) { Planner() }
            }
        }
    }
}

@Composable
internal fun Action(label: String, primary: Boolean = false, run: () -> Unit) {
    val size = Modifier.fillMaxWidth().padding(vertical = 4.dp).heightIn(min = 50.dp)
    val shape = RoundedCornerShape(16.dp)
    if (primary) Button(run, size, shape = shape) { Text(label) }
    else OutlinedButton(run, size, shape = shape) { Text(label) }
}

@Composable
internal fun Cover(i: Int, stamp: Long, modifier: Modifier) {
    val context = LocalContext.current
    val bitmap by produceState<ImageBitmap?>(null, i, stamp) {
        value = withContext(Dispatchers.IO) {
            val photo = File(context.filesDir, "$i.jpg")
            val image = if (photo.isFile) BitmapFactory.decodeFile(photo.path) else null
            (image ?: context.assets.open(places[i].image).use { BitmapFactory.decodeStream(it) })?.asImageBitmap()
        }
    }
    val style = modifier.clip(RoundedCornerShape(14.dp))
    bitmap?.let { Image(it, places[i].name, style, contentScale = ContentScale.Crop) } ?: Spacer(style)
}

private suspend fun forecast(place: Destination): String? = withContext(Dispatchers.IO) {
    val url = URL("https://api.open-meteo.com/v1/forecast?latitude=${place.lat}&longitude=${place.lon}&current=temperature_2m&timezone=GMT")
    val connection = url.openConnection() as HttpsURLConnection
    try {
        connection.connectTimeout = 8000; connection.readTimeout = 8000
        connection.instanceFollowRedirects = false
        if (connection.responseCode != 200) return@withContext null
        val raw = connection.inputStream.bufferedReader().use { reader ->
            val buffer = CharArray(32768)
            var length = 0
            while (length < buffer.size) {
                val n = reader.read(buffer, length, buffer.size - length)
                if (n < 0) break
                length += n
            }
            if (length == buffer.size) return@withContext null
            String(buffer, 0, length)
        }
        val json = JSONObject(raw)
        if (json.getJSONObject("current_units").getString("temperature_2m") != "°C") return@withContext null
        val now = json.getJSONObject("current")
        "${now.getDouble("temperature_2m")} °C · ${now.getString("time").replace('T', ' ')} UTC"
    } catch (e: IOException) { null } catch (e: org.json.JSONException) { null }
    finally { connection.disconnect() }
}

@Composable
private fun Weather(place: Int) {
    val prefs = LocalContext.current.getSharedPreferences("weather", Context.MODE_PRIVATE)
    val scope = rememberCoroutineScope()
    var job by remember { mutableStateOf<Job?>(null) }
    var failed by remember { mutableStateOf(false) }
    var report by remember(place) { mutableStateOf(prefs.getString("$place", null)) }
    Action(if (job != null) "Cancel request" else if (place < 0) "Sync all forecasts" else "Refresh weather") {
        if (job != null) job?.cancel() else job = scope.launch {
            try {
                failed = false
                val targets = if (place < 0) places.indices.toList() else listOf(place)
                val results = targets.chunked(3).flatMap { group -> group.map { async { it to forecast(places[it]) } }.awaitAll() }
                val edit = prefs.edit()
                results.forEach { (i, value) ->
                    if (value == null) failed = true else edit.putString("$i", value)
                }
                edit.apply()
                report = prefs.getString("$place", null)
            } finally { job = null }
        }
    }
    Text(if (failed) "Update failed" else "Open-Meteo", style = MaterialTheme.typography.caption)
    report?.let { Text(it) }
}

@Composable
private fun Planner() {
    val context = LocalContext.current
    val db = remember { Journal(context.applicationContext) }
    DisposableEffect(db) { onDispose { db.close() } }
    val scope = rememberCoroutineScope()
    var place by rememberSaveable { mutableIntStateOf(-1) }
    var trips by rememberSaveable { mutableStateOf(false) }
    var search by rememberSaveable { mutableStateOf("") }
    var editing by remember { mutableStateOf<Trip?>(null) }
    var tools by rememberSaveable { mutableStateOf(false) }
    var photo by remember { mutableLongStateOf(0) }
    var anchors by remember { mutableStateOf(listOf(Long.MAX_VALUE)) }
    var page by remember { mutableStateOf(Trips()) }
    var revision by remember { mutableIntStateOf(0) }
    var saving by remember { mutableStateOf(false) }
    val browse = !trips && place < 0
    val query = if (browse) search.trim() else ""
    LaunchedEffect(place, query, anchors, revision) {
        page = withContext(Dispatchers.IO) { db.read(place, anchors.last(), query) }
    }
    fun navigate(destination: Int = -1, history: Boolean = false) {
        place = destination; trips = history; anchors = listOf(Long.MAX_VALUE)
    }
    fun back() {
        if (editing != null) editing = null else if (tools) tools = false else navigate()
    }
    BackHandler(!browse) { back() }
    val ink = MaterialTheme.colors.onBackground
    Column(Modifier.fillMaxSize().systemBarsPadding().padding(horizontal = 24.dp), verticalArrangement = Arrangement.spacedBy(8.dp)) {
        key(place, trips, editing?.id, tools, anchors.size) {
            Column(Modifier.weight(1f).verticalScroll(rememberScrollState()), verticalArrangement = Arrangement.spacedBy(6.dp)) {
                val draft = editing
                if (draft != null) {
                    Edit(draft, { back() }) { value ->
                        if (!saving) scope.launch {
                            saving = true
                            try {
                                withContext(Dispatchers.IO) { if (value == null) db.delete(draft.id) else db.save(value) }
                                if (draft.id == 0L) anchors = listOf(Long.MAX_VALUE)
                                else if (value == null && anchors.size > 1 && page.rows.size == 1) anchors = anchors.dropLast(1)
                                revision++; editing = null
                            } finally { saving = false }
                        }
                    }
                } else if (tools) {
                    TextButton({ back() }) { Text(places[place].name) }
                    Tools(place, photo) { photo++ }
                } else if (browse) {
                    Row(Modifier.fillMaxWidth().height(56.dp), verticalAlignment = Alignment.CenterVertically) {
                        Text("Atlas", Modifier.weight(1f), color = ink, style = MaterialTheme.typography.h4)
                        Text("Trip planner", style = MaterialTheme.typography.caption)
                    }
                    OutlinedTextField(search, { if (it.toByteArray().size <= 64) search = it }, Modifier.fillMaxWidth(),
                        label = { Text("Search places or notes") }, singleLine = true)
                    if (query.isNotEmpty()) Action("Clear search") { search = "" }
                    val matches = places.indices.filter { i -> places[i].name.contains(query, true) || places[i].region.contains(query, true) || i in page.hits }
                    if (matches.isEmpty()) Text("No matching places")
                    matches.forEachIndexed { index, i ->
                        key(i) {
                            if (index == 0) Card(Modifier.padding(vertical = 10.dp).clickable { navigate(i) }, shape = RoundedCornerShape(18.dp)) {
                                Column(Modifier.padding(8.dp)) {
                                    Cover(i, photo, Modifier.fillMaxWidth().aspectRatio(2f))
                                    Row(Modifier.padding(8.dp), verticalAlignment = Alignment.CenterVertically) {
                                        DestinationName(i, Modifier.weight(1f))
                                        Text(if (page.counts[i] == 0) "Explore" else "${page.counts[i]} trips", color = MaterialTheme.colors.primary)
                                    }
                                }
                            } else Row(Modifier.fillMaxWidth().height(85.dp).clickable { navigate(i) }, verticalAlignment = Alignment.CenterVertically) {
                                Cover(i, photo, Modifier.size(84.dp, 73.dp))
                                DestinationName(i, Modifier.padding(start = 14.dp))
                            }
                        }
                    }
                    if (query.isEmpty()) Weather(-1)
                } else {
                    val count = if (place < 0) page.counts.sum() else page.counts[place]
                    if (place >= 0) {
                        TextButton({ back() }) { Text("Places") }
                        Cover(place, photo, Modifier.fillMaxWidth().aspectRatio(2f))
                        Text(places[place].name, style = MaterialTheme.typography.h4)
                        Text(places[place].region)
                        Action("Plan a trip", true) { editing = Trip(place) }
                        Weather(place)
                    } else {
                        Text("My trips", style = MaterialTheme.typography.h4)
                        if (count == 0) {
                            Text("No trips planned yet"); Action("Explore places", true) { navigate() }
                        } else {
                            Text("Trips completed: ${page.visited}")
                            LinearProgressIndicator(page.visited.toFloat() / count, Modifier.fillMaxWidth())
                        }
                    }
                    page.rows.filter { place < 0 || it.place == place }.forEach { trip ->
                        Card(Modifier.fillMaxWidth().clickable { editing = trip }, shape = RoundedCornerShape(14.dp)) {
                            Row(Modifier.padding(16.dp)) {
                                Column(Modifier.weight(1f)) { Text(trip.title); Text(places[trip.place].name) }
                                Column { Text("${trip.days} days"); Text(if (trip.visited) "Visited" else "Planned") }
                            }
                        }
                    }
                    if (anchors.size > 1) Action("Newer trips") { anchors = anchors.dropLast(1) }
                    if (anchors.size * PAGE < count && page.rows.isNotEmpty()) Action("Older trips") { anchors = anchors + page.rows.last().id }
                    if (place >= 0) Action("Trip tools") { tools = true }
                }
            }
        }
        if (place < 0 && editing == null) Row(Modifier.fillMaxWidth().height(56.dp)) {
            TextButton({ navigate() }, Modifier.weight(1f)) { Text("Places") }
            TextButton({ navigate(history = true) }, Modifier.weight(1f)) { Text("My trips") }
        }
    }
}

@Composable
private fun DestinationName(i: Int, style: Modifier) {
    Column(style) {
        Text(places[i].name, style = MaterialTheme.typography.h6)
        Text(places[i].region, style = MaterialTheme.typography.body2)
    }
}

@Composable
private fun Edit(trip: Trip, cancel: () -> Unit, save: (Trip?) -> Unit) {
    var title by rememberSaveable { mutableStateOf(trip.title) }
    var note by rememberSaveable { mutableStateOf(trip.note) }
    var days by rememberSaveable { mutableIntStateOf(trip.days) }
    var visited by rememberSaveable { mutableStateOf(trip.visited) }
    var remove by rememberSaveable { mutableStateOf(false) }
    var invalid by rememberSaveable { mutableStateOf(false) }
    TextButton(cancel) { Text("Cancel") }
    Text(places[trip.place].name, style = MaterialTheme.typography.h4)
    OutlinedTextField(title, { if (it.toByteArray().size <= 64) title = it }, Modifier.fillMaxWidth(),
        label = { Text("Trip name") }, singleLine = true, isError = invalid && title.isBlank())
    OutlinedTextField(note, { if (it.toByteArray().size <= 144) note = it }, Modifier.fillMaxWidth(), label = { Text("Travel note") })
    Text("Duration: $days days")
    Slider(days.toFloat(), { days = it.roundToInt() }, valueRange = 1f..30f)
    Row(verticalAlignment = Alignment.CenterVertically) { Text("Visited", Modifier.weight(1f)); Switch(visited, { visited = it }) }
    Action("Save trip", true) {
        invalid = title.isBlank()
        if (!invalid) save(trip.copy(title = title.trim(), note = note.trim(), days = days, visited = visited))
    }
    if (trip.id != 0L) Action("Delete trip") { remove = true }
    if (remove) AlertDialog({ remove = false }, title = { Text("Delete this trip?") }, text = { Text(title) },
        confirmButton = { TextButton({ save(null) }) { Text("Delete") } },
        dismissButton = { TextButton({ remove = false }) { Text("Keep trip") } })
}

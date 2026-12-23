// SPDX-License-Identifier: Apache-2.0
package org.oxura.bench

import android.content.Context
import android.os.Bundle
import androidx.activity.ComponentActivity
import androidx.activity.compose.BackHandler
import androidx.activity.compose.setContent
import androidx.compose.animation.*
import androidx.compose.animation.core.tween
import androidx.compose.foundation.*
import androidx.compose.foundation.gestures.detectHorizontalDragGestures
import androidx.compose.foundation.layout.*
import androidx.compose.foundation.lazy.LazyColumn
import androidx.compose.foundation.lazy.rememberLazyListState
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.foundation.text.KeyboardOptions
import androidx.compose.material.*
import androidx.compose.runtime.*
import androidx.compose.runtime.saveable.rememberSaveable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Brush
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.input.pointer.pointerInput
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.text.input.KeyboardType
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import kotlinx.coroutines.*
import java.nio.ByteBuffer
import java.nio.ByteOrder

private const val count = 30000
private val ceilings = intArrayOf(6500, 9200, 7000, 8300, 10500, 15900, 12300)
private val merchants = listOf("Market", "Metro", "Studio", "Cinema", "Bakery", "Taxi", "Garden", "Concert")
private val categories = listOf("All", "Food", "Transit", "Home", "Leisure")
private val days = listOf("Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun")
private fun money(n: Long) = "${'$'}${n / 100}.${(n % 100).toString().padStart(2, '0')}"

// Same page and transaction boundaries as the Rattle snapshot. Read once,
// then access expenses by index without issuing SQL in a list item.
private class Ledger(context: Context) {
    private val db = context.openOrCreateDatabase("forma.db", Context.MODE_PRIVATE, null)
    val data = ShortArray(count)
    var checking by mutableLongStateOf(245000L)
    var savings by mutableLongStateOf(870000L)
    var revision by mutableLongStateOf(0L)
    init {
        db.execSQL("CREATE TABLE IF NOT EXISTS state (id INTEGER PRIMARY KEY, checking INTEGER, savings INTEGER, revision INTEGER)")
        db.execSQL("CREATE TABLE IF NOT EXISTS pages (id INTEGER PRIMARY KEY, data BLOB)")
        db.rawQuery("SELECT checking,savings,revision FROM state WHERE id=1", null).use { state ->
            if (state.moveToFirst()) {
                checking = state.getLong(0); savings = state.getLong(1); revision = state.getLong(2)
                db.rawQuery("SELECT data FROM pages ORDER BY id", null).use { rows ->
                    check(rows.count == count / 250)
                    while (rows.moveToNext()) ByteBuffer.wrap(rows.getBlob(0)).order(ByteOrder.LITTLE_ENDIAN)
                        .asShortBuffer().get(data, rows.position * 250, 250)
                }
            } else {
                for (i in data.indices) data[i] = (100 + (i + 1) * 7919 % ceilings[i % 7]).toShort()
                save(-1)
            }
        }
    }
    fun cents(i: Int) = data[i].toLong() and 65535L
    private fun save(page: Int?) {
        db.beginTransaction()
        try {
            if (page != null) {
                val bytes = ByteBuffer.allocate(500).order(ByteOrder.LITTLE_ENDIAN)
                val pages = if (page < 0) 0 until count / 250 else page..page
                for (p in pages) {
                    bytes.asShortBuffer().put(data, p * 250, 250)
                    db.execSQL("INSERT OR REPLACE INTO pages VALUES(?,?)", arrayOf(p, bytes.array()))
                }
            }
            db.execSQL("INSERT OR REPLACE INTO state VALUES(1,?,?,?)", arrayOf(checking, savings, revision))
            db.setTransactionSuccessful()
        } finally { db.endTransaction() }
    }
    fun commit(index: Int, reverse: Boolean, expected: Long, n: Long): Boolean {
        if (n !in 1..4294967295L || expected != revision || revision == 4294967295L) return false
        if (index >= 0) {
            if (n > 65535 || checking + cents(index) - n !in 0..4294967295L) return false
            checking += cents(index) - n
            data[index] = n.toShort()
        } else {
            val delta = if (reverse) -n else n
            if (checking - delta !in 0..4294967295L || savings + delta !in 0..4294967295L) return false
            checking -= delta; savings += delta
        }
        revision++
        save(if (index < 0) null else index / 250)
        return true
    }
    fun close() = db.close()
}

private fun summarize(values: ShortArray, offset: Int): LongArray {
    val bins = LongArray(7)
    for (i in values.indices) bins[(offset + i) % 7] += values[i].toLong() and 65535L
    return bins
}

class Forma : ComponentActivity() {
    override fun onCreate(state: Bundle?) {
        super.onCreate(state)
        val ledger = Ledger(this)
        setContent {
            val scheme = if (isSystemInDarkTheme()) darkColors(primary = Color(0xff7ae8c2),
                background = Color(0xff0e1924), surface = Color(0xff1a2b3b), onPrimary = Color(0xff092e29))
            else lightColors(primary = Color(0xff006a58), background = Color(0xfff1f4f6),
                onSurface = Color(0xff102638), onBackground = Color(0xff102638))
            MaterialTheme(colors = scheme) { Finance(ledger) }
            DisposableEffect(ledger) { onDispose { ledger.close() } }
        }
    }
}

@Composable private fun Account(title: String, n: Long, first: Boolean, click: () -> Unit) {
    val ink = if (first) Color.White else Color(0xff103c38)
    val bg = if (first) listOf(Color(0xff142c41), Color(0xff204964)) else List(2) { Color(0xffc0f5dd) }
    Column(Modifier.fillMaxWidth().height(110.dp).padding(vertical = 4.dp).background(Brush.linearGradient(bg),
        RoundedCornerShape(22.dp)).clickable(onClick = click).padding(horizontal = 20.dp), verticalArrangement = Arrangement.Center) {
        Text(title, color = ink, fontSize = 16.sp)
        Text(money(n), color = ink, fontSize = 28.sp, fontWeight = FontWeight.Bold)
    }
}

@Composable private fun Finance(ledger: Ledger) {
    val colors = MaterialTheme.colors
    var page by rememberSaveable { mutableIntStateOf(0) }
    var draft by rememberSaveable { mutableStateOf("") }
    var category by rememberSaveable { mutableIntStateOf(0) }
    var query by rememberSaveable { mutableStateOf("") }
    var selected by rememberSaveable { mutableIntStateOf(5) }
    var reverse by rememberSaveable { mutableStateOf(false) }
    var quote by rememberSaveable { mutableLongStateOf(0L) }
    var edit by rememberSaveable { mutableIntStateOf(-1) }
    var invalid by remember { mutableStateOf(false) }
    var totals by remember { mutableStateOf(LongArray(7)) }
    var refresh by remember { mutableIntStateOf(0) }
    val position = rememberLazyListState()
    fun open(i: Int, back: Boolean = false) {
        quote = ledger.revision; edit = i; reverse = back; invalid = false
        draft = if (i < 0) "" else ledger.cents(i).toString()
        page = 2
    }
    fun back() { page = if (page == 2 && edit >= 0) 1 else 0 }
    BackHandler(enabled = page != 0) { back() }
    LaunchedEffect(ledger.revision, refresh) {
        val chunks = List(2) { ledger.data.copyOfRange(it * (count/2), (it + 1) * (count/2)) }
        val halves = chunks.mapIndexed { i, data -> async(Dispatchers.Default) { summarize(data, i * (count/2)) } }.awaitAll()
        totals = LongArray(7) { halves[0][it] + halves[1][it] }
    }
    Surface(Modifier.fillMaxSize(), color = colors.background) {
        AnimatedContent(page, transitionSpec = {
            val sign = if (targetState > initialState) 1 else -1
            slideInHorizontally(tween(230)) { it * sign } togetherWith slideOutHorizontally(tween(230)) { -it * sign }
        }, label = "route") { route ->
            val root = Modifier.fillMaxSize().padding(horizontal = 24.dp)
            when (route) {
                0 -> Column(root.verticalScroll(rememberScrollState())) {
                    Row(Modifier.fillMaxWidth().height(64.dp), verticalAlignment = Alignment.CenterVertically,
                        horizontalArrangement = Arrangement.SpaceBetween) {
                        Text("Forma", fontSize = 30.sp, fontWeight = FontWeight.Bold)
                        Text("Overview")
                    }
                    Account("Checking", ledger.checking, true) { open(-1) }
                    Account("Savings", ledger.savings, false) { open(-1, true) }
                    Row(Modifier.height(58.dp), horizontalArrangement = Arrangement.spacedBy(8.dp)) {
                        Button({ page = 1 }, Modifier.weight(1f).fillMaxHeight().padding(vertical = 4.dp), shape = RoundedCornerShape(16.dp)) { Text("Activity") }
                        OutlinedButton({ open(-1) }, Modifier.weight(1f).fillMaxHeight().padding(vertical = 4.dp), shape = RoundedCornerShape(16.dp)) { Text("Transfer") }
                    }
                    Column(Modifier.fillMaxWidth().height(177.dp).padding(vertical = 4.dp)
                        .background(colors.surface, RoundedCornerShape(20.dp)).clickable { selected = (selected + 1) % 7 }
                        .pointerInput(Unit) {
                            var dx = 0f
                            detectHorizontalDragGestures(onDragStart = { dx = 0f }, onDragEnd = {
                                if (kotlin.math.abs(dx) > 24.dp.toPx()) selected = (selected + if (dx < 0) 1 else 6) % 7
                            }) { _, delta -> dx += delta }
                        }.padding(12.dp)) {
                        Row(Modifier.fillMaxWidth(), horizontalArrangement = Arrangement.SpaceBetween) {
                            Text(days[selected], fontWeight = FontWeight.Bold)
                            Text(money(totals[selected]), color = colors.primary, fontWeight = FontWeight.Bold)
                        }
                        val top = totals.max().coerceAtLeast(1)
                        Row(Modifier.fillMaxSize(), verticalAlignment = Alignment.Bottom) {
                            for (i in 0..6) Column(Modifier.weight(1f), horizontalAlignment = Alignment.CenterHorizontally) {
                                val tint = if (selected == i) colors.primary else if (colors.isLight) Color(0xffd3e2e8) else Color(0xff324859)
                                Box(Modifier.width(24.dp).height((84 * totals[i] / top).toInt().coerceAtLeast(3).dp).background(tint, RoundedCornerShape(7.dp)))
                                Text(days[i], fontSize = 13.sp)
                            }
                        }
                    }
                    Text("All expenses by weekday", Modifier.height(32.dp), fontSize = 14.sp)
                    OutlinedButton({ refresh++ }, Modifier.fillMaxWidth().height(50.dp)) { Text("Recalculate") }
                }
                1 -> {
                    val slots = remember(category, query) { merchants.indices.filter {
                        (category == 0 || it % 4 + 1 == category) && merchants[it].contains(query.trim(), true)
                    } }
                    val size = count / 8 * slots.size
                    fun index(i: Int) = i / slots.size * 8 + slots[i % slots.size]
                    LazyColumn(root, state = position) {
                        item {
                            TextButton(::back, Modifier.height(52.dp)) { Text("Overview") }
                            Row(Modifier.fillMaxWidth().height(48.dp), horizontalArrangement = Arrangement.SpaceBetween,
                                verticalAlignment = Alignment.CenterVertically) {
                                Text("Activity", fontSize = 24.sp, fontWeight = FontWeight.Bold)
                                Text("$size purchases", fontSize = 14.sp)
                            }
                            OutlinedTextField(query, { query = it }, Modifier.height(58.dp).fillMaxWidth(),
                                placeholder = { Text("Search merchants") }, singleLine = true)
                            Row(Modifier.height(54.dp).fillMaxWidth()) {
                                categories.forEachIndexed { i, title ->
                                    Box(Modifier.weight(1f).fillMaxHeight().clickable { category = i }, contentAlignment = Alignment.Center) {
                                        Text(title, fontSize = 14.sp, color = if (i == category) colors.primary else colors.onSurface)
                                    }
                                }
                            }
                            if (size == 0) Text("No purchases")
                        }
                        items(size, key = { index(it) }) { slot ->
                            val i = index(slot)
                            Row(Modifier.height(72.dp).fillMaxWidth().padding(vertical = 3.dp)
                                .background(colors.surface, RoundedCornerShape(15.dp)).clickable { open(i) }
                                .padding(horizontal = 15.dp), verticalAlignment = Alignment.CenterVertically) {
                                Column(Modifier.weight(1f)) {
                                    Text(merchants[i % 8], fontWeight = FontWeight.Bold)
                                    Text("#${i+1}  /  ${categories[i%4+1]}", fontSize = 14.sp)
                                }
                                Text(money(ledger.cents(i)), fontWeight = FontWeight.Bold)
                            }
                        }
                    }
                }
                else -> Column(root.verticalScroll(rememberScrollState())) {
                    TextButton(::back) { Text(if (edit >= 0) "Activity" else "Overview") }
                    if (edit < 0) {
                        Text(if (reverse) "Savings to Checking" else "Checking to Savings")
                        Text(money(if (reverse) ledger.savings else ledger.checking))
                        TextButton({ reverse = !reverse }) { Text("Swap accounts") }
                    } else Text("${merchants[edit%8]} · Purchase #${edit+1}")
                    OutlinedTextField(draft, { draft = it; invalid = false }, label = { Text("Amount in cents") },
                        singleLine = true, keyboardOptions = KeyboardOptions(keyboardType = KeyboardType.Number))
                    if (invalid) Text("Check the amount and balance", color = colors.error)
                    Button({
                        invalid = !ledger.commit(edit, reverse, quote, draft.toLongOrNull() ?: 0)
                        if (!invalid) back()
                    }) { Text(if (edit >= 0) "Save purchase" else "Confirm transfer") }
                }
            }
        }
    }
}

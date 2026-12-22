// SPDX-License-Identifier: Apache-2.0
package org.oxura.bench

import android.os.Bundle
import androidx.activity.ComponentActivity
import androidx.activity.compose.BackHandler
import androidx.activity.compose.setContent
import androidx.compose.foundation.background
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.verticalScroll
import androidx.compose.foundation.layout.*
import androidx.compose.foundation.lazy.LazyColumn
import androidx.compose.foundation.lazy.items
import androidx.compose.foundation.lazy.rememberLazyListState
import androidx.compose.material.Button
import androidx.compose.material.Text
import androidx.compose.runtime.*
import androidx.compose.runtime.saveable.rememberSaveable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp

class Level : ComponentActivity() {
    override fun onCreate(state: Bundle?) {
        super.onCreate(state)
        val parcels = Array(50000) { "Parcel ${it + 1}" }
        setContent {
            var filtered by rememberSaveable { mutableStateOf(false) }
            var detail by rememberSaveable { mutableIntStateOf(0) }
            val (count, rows, micros) = remember(filtered) {
                val start = System.nanoTime()
                val matches = if (filtered) parcels.filter { it.contains("42") } else parcels.asList()
                Triple(matches.size, matches, (System.nanoTime() - start) / 1000)
            }
            val ink = Color(0xff122925)
            val page = Modifier.fillMaxSize().background(Color(0xfff2f5f4)).padding(24.dp, 12.dp)
            val action = Modifier.fillMaxWidth().heightIn(min = 56.dp)
            val list = key(filtered) { rememberLazyListState() }
            BackHandler(enabled = detail != 0) { detail = 0 }
            if (detail != 0) {
                val position = detail
                val parcel = rows[position - 1]
                val number = parcel.substring(7).toInt()
                Column(page.verticalScroll(rememberScrollState())) {
                    Box(Modifier.heightIn(min = 56.dp), Alignment.CenterStart) {
                        Text(parcel, fontSize = 30.sp, color = ink)
                    }
                    Box(Modifier.heightIn(min = 32.dp), Alignment.CenterStart) {
                        Text("$position of $count", fontSize = 14.sp, color = ink)
                    }
                    Box(Modifier.heightIn(min = 56.dp), Alignment.CenterStart) {
                        Text("Sorting lane ${number % 97 + 1}", fontSize = 18.sp, color = ink)
                    }
                    if (position < count) Button({ detail = position + 1 }, action) { Text("Next parcel") }
                    if (position > 1) Button({ detail = position - 1 }, action) { Text("Previous parcel") }
                    Button({ detail = 0 }, action) { Text("Back") }
                }
            } else Column(page) {
                Box(Modifier.heightIn(min = 56.dp), Alignment.CenterStart) {
                    Text("$count parcels", fontSize = 30.sp, color = ink)
                }
                Box(Modifier.heightIn(min = 32.dp), Alignment.CenterStart) {
                    Text("Scan: $micros us", fontSize = 14.sp, color = ink)
                }
                Button({ filtered = !filtered }, action) { Text(if (filtered) "Show all" else "Find 42") }
                if (filtered) Button({ detail = 1 }, action) { Text("Open ${rows.first()}") }
                LazyColumn(state = list) {
                    items(rows, key = { it }) { label ->
                        Box(Modifier.fillMaxWidth().heightIn(min = 56.dp), Alignment.CenterStart) {
                            Text(label, fontSize = 18.sp, color = ink)
                        }
                    }
                }
            }
        }
    }
}

// SPDX-License-Identifier: Apache-2.0
package org.oxura.bench

import android.os.Bundle
import androidx.activity.ComponentActivity
import androidx.activity.compose.setContent
import androidx.compose.foundation.background
import androidx.compose.foundation.layout.*
import androidx.compose.foundation.lazy.LazyColumn
import androidx.compose.foundation.lazy.items
import androidx.compose.material.Button
import androidx.compose.material.Text
import androidx.compose.runtime.*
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
            var filtered by remember { mutableStateOf(false) }
            val (count, rows, micros) = remember(filtered) {
                val start = System.nanoTime()
                val matches = ArrayList<String>(512)
                var hits = 0
                for (label in parcels) {
                    if (filtered && !label.contains("42")) continue
                    if (hits++ < 512) matches.add(label)
                }
                Triple(hits, matches, (System.nanoTime() - start) / 1000)
            }
            val ink = Color(0xff122925)
            Column(Modifier.fillMaxSize().background(Color(0xfff2f5f4)).padding(24.dp, 12.dp)) {
                Box(Modifier.heightIn(min = 56.dp), Alignment.CenterStart) {
                    Text("$count parcels", fontSize = 30.sp, color = ink)
                }
                Box(Modifier.heightIn(min = 32.dp), Alignment.CenterStart) {
                    Text("Scan: $micros us", fontSize = 14.sp, color = ink)
                }
                Button(onClick = { filtered = !filtered }, modifier = Modifier.fillMaxWidth().height(56.dp)) {
                    Text(if (filtered) "Show all" else "Find 42")
                }
                key(filtered) {
                    LazyColumn {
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
}

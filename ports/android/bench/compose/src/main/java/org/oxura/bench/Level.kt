// SPDX-License-Identifier: Apache-2.0
package org.oxura.bench

import android.os.Bundle
import androidx.activity.ComponentActivity
import androidx.activity.compose.setContent
import androidx.compose.foundation.background
import androidx.compose.foundation.layout.*
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material.*
import androidx.compose.runtime.*
import androidx.compose.runtime.saveable.rememberSaveable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import kotlin.math.roundToInt

class Level : ComponentActivity() {
    override fun onCreate(state: Bundle?) {
        super.onCreate(state)
        setContent {
            // Rounding every delta feeds quantization errors back into a
            // continuous drag. Round the visible percentage, not the input.
            var level by rememberSaveable { mutableFloatStateOf(25f) }
            val ink = Color(0xff122925)
            val green = Color(0xff006953)
            Column(Modifier.fillMaxSize().background(Color(0xfff2f5f4)).padding(24.dp, 12.dp)) {
                Box(Modifier.fillMaxWidth().height(56.dp), Alignment.Center) {
                    Text("Level", color = ink, fontSize = 30.sp)
                }
                Box(Modifier.fillMaxWidth().height(64.dp), Alignment.Center) {
                    Text("${level.roundToInt()}%", color = ink, fontSize = 40.sp)
                }
                Slider(level, { level = it },
                    Modifier.fillMaxWidth().height(52.dp).semantics { contentDescription = "Level control" },
                    valueRange = 0f..100f, colors = SliderDefaults.colors(thumbColor = green, activeTrackColor = green))
                Button(onClick = { level = 25f }, modifier = Modifier.fillMaxWidth().padding(vertical = 4.dp).height(50.dp),
                    colors = ButtonDefaults.buttonColors(backgroundColor = green), shape = RoundedCornerShape(18.dp)) {
                    Text("Reset", color = Color.White)
                }
            }
        }
    }
}

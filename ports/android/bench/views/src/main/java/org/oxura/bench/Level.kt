// SPDX-License-Identifier: Apache-2.0
package org.oxura.bench

import android.app.Activity
import android.content.res.ColorStateList
import android.os.Bundle
import android.view.Gravity
import android.widget.*
import kotlin.math.roundToInt

class Level : Activity() {
    private var level = 25

    override fun onSaveInstanceState(state: Bundle) {
        state.putInt("level", level)
        super.onSaveInstanceState(state)
    }

    override fun onCreate(state: Bundle?) {
        super.onCreate(state)
        level = state?.getInt("level", 25) ?: 25
        val color = ColorStateList.valueOf(0xff006953.toInt())
        fun dp(n: Int) = (n * resources.displayMetrics.density).roundToInt()
        val page = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setPadding(dp(24), dp(12), dp(24), 0)
            setBackgroundColor(0xfff2f5f4.toInt())
        }
        fun label(size: Float, height: Int) = TextView(this).apply {
            gravity = Gravity.CENTER
            textSize = size
            setTextColor(0xff122925.toInt())
            page.addView(this, -1, dp(height))
        }
        label(30f, 56).text = "Level"
        val amount = label(40f, 64)
        amount.text = "$level%"
        val slider = SeekBar(this).apply {
            contentDescription = "Level control"
            progressTintList = color
            thumbTintList = color
            max = 100
            progress = level
            setOnSeekBarChangeListener(object : SeekBar.OnSeekBarChangeListener {
                override fun onProgressChanged(bar: SeekBar, value: Int, fromUser: Boolean) {
                    level = value
                    amount.text = "$value%"
                }
                override fun onStartTrackingTouch(bar: SeekBar) {}
                override fun onStopTrackingTouch(bar: SeekBar) {}
            })
        }
        page.addView(slider, -1, dp(52))
        page.addView(Button(this).apply {
            isAllCaps = false
            text = "Reset"
            setTextColor(-1)
            backgroundTintList = color
            setOnClickListener { slider.progress = 25 }
        }, -1, dp(58))
        setContentView(page)
    }
}

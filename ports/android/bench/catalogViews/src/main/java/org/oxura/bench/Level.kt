// SPDX-License-Identifier: Apache-2.0
package org.oxura.bench

import android.app.Activity
import android.os.Bundle
import android.view.Gravity
import android.view.View
import android.view.ViewGroup
import android.widget.*
import kotlin.math.roundToInt

class Level : Activity() {
    private var filtered = false
    private var detail = 0
    private lateinit var page: LinearLayout
    private lateinit var rows: List<String>

    private fun dp(n: Int) = (n * resources.displayMetrics.density).roundToInt()

    private fun column() = LinearLayout(this).apply {
        orientation = LinearLayout.VERTICAL
        setPadding(dp(24), dp(12), dp(24), 0)
        setBackgroundColor(0xfff2f5f4.toInt())
    }

    private fun label(size: Float, height: Int = 56) = TextView(this).apply {
        gravity = Gravity.CENTER_VERTICAL
        textSize = size
        setTextColor(0xff122925.toInt())
        minHeight = dp(height)
    }

    private fun LinearLayout.button(title: String, action: (() -> Unit)? = null) = Button(context).also {
        it.isAllCaps = false
        it.text = title
        it.minHeight = dp(56)
        if (action != null) it.setOnClickListener { action() }
        addView(it, -1, -2)
    }

    private fun show(position: Int) {
        detail = position
        if (position == 0) {
            setContentView(page)
            return
        }
        val parcel = rows[position - 1]
        val number = parcel.substring(7).toInt()
        val info = column().apply {
            addView(label(30f).apply { text = parcel }, -1, -2)
            addView(label(14f, 32).apply { text = "$position of ${rows.size}" }, -1, -2)
            addView(label(18f).apply { text = "Sorting lane ${number % 97 + 1}" }, -1, -2)
            if (position < rows.size) button("Next parcel") { show(position + 1) }
            if (position > 1) button("Previous parcel") { show(position - 1) }
            button("Back") { show(0) }
        }
        setContentView(ScrollView(this).apply {
            isFillViewport = true
            addView(info)
        })
    }

    override fun onBackPressed() {
        if (detail == 0) super.onBackPressed() else show(0)
    }

    override fun onSaveInstanceState(state: Bundle) {
        state.putBoolean("filtered", filtered)
        state.putInt("detail", detail)
        super.onSaveInstanceState(state)
    }

    override fun onCreate(saved: Bundle?) {
        super.onCreate(saved)
        val parcels = Array(50000) { "Parcel ${it + 1}" }
        filtered = saved?.getBoolean("filtered") ?: false
        rows = parcels.asList()
        page = column()
        val title = label(30f)
        val timing = label(14f, 32)
        page.addView(title, -1, -2)
        page.addView(timing, -1, -2)
        val adapter = object : BaseAdapter() {
            override fun getCount() = rows.size
            override fun getItem(i: Int) = rows[i]
            override fun getItemId(i: Int) = i.toLong()
            override fun isEnabled(i: Int) = false
            override fun getView(i: Int, old: View?, parent: ViewGroup): View =
                (old as TextView? ?: label(18f)).apply { text = getItem(i) }
        }
        val list = ListView(this)
        list.divider = null
        list.adapter = adapter
        val filter = page.button("Find 42")
        val open = page.button("") { show(1) }
        fun refresh() {
            val start = System.nanoTime()
            rows = if (filtered) parcels.filter { it.contains("42") } else parcels.asList()
            val count = rows.size
            val micros = (System.nanoTime() - start) / 1000
            title.text = "$count parcels"
            timing.text = "Scan: $micros us"
            filter.text = if (filtered) "Show all" else "Find 42"
            open.visibility = if (filtered) View.VISIBLE else View.GONE
            if (filtered) open.text = "Open ${rows.first()}"
            adapter.notifyDataSetChanged()
            list.setSelection(0)
        }
        filter.setOnClickListener { filtered = !filtered; refresh() }
        page.addView(list, -1, -1)
        refresh()
        show(saved?.getInt("detail") ?: 0)
    }
}

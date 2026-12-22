// SPDX-License-Identifier: Apache-2.0
package org.oxura.bench

import android.content.ContentValues
import android.content.Context
import android.database.sqlite.SQLiteDatabase
import android.database.sqlite.SQLiteOpenHelper

internal data class Destination(val name: String, val region: String, val image: String, val lat: String, val lon: String)
internal val places = listOf(
    Destination("Lake Bled", "Slovenia", "bled.png", "46.36", "14.09"),
    Destination("Dolomites", "Italy", "dolomites.jpg", "46.41", "11.84"),
    Destination("Mount Fuji", "Japan", "fuji.webp", "35.36", "138.73"),
    Destination("Sahara", "Morocco", "sahara.webp", "31.10", "-4.01"),
    Destination("Lofoten", "Norway", "lofoten.png", "68.15", "13.61"),
    Destination("Yosemite", "California", "yosemite.jpg", "37.75", "-119.59")
)
internal const val PAGE = 8
internal data class Trip(val place: Int, val id: Long = 0, val title: String = "", val note: String = "",
                         val days: Int = 3, val visited: Boolean = false)
internal data class Trips(val counts: IntArray = IntArray(places.size), val hits: Set<Int> = emptySet(),
                          val visited: Int = 0, val rows: List<Trip> = emptyList())

internal class Journal(context: Context) : SQLiteOpenHelper(context, "trips.db", null, 1) {
    override fun onCreate(db: SQLiteDatabase) {
        db.execSQL("CREATE TABLE trips(id INTEGER PRIMARY KEY, place INTEGER, title TEXT, note TEXT, days INTEGER, visited INTEGER)")
        db.execSQL("CREATE INDEX by_place ON trips(place, id DESC)")
    }
    override fun onUpgrade(db: SQLiteDatabase, from: Int, to: Int) = error("Unsupported database version")

    fun save(trip: Trip) {
        val values = ContentValues().apply {
            put("place", trip.place); put("title", trip.title); put("note", trip.note)
            put("days", trip.days); put("visited", trip.visited)
        }
        if (trip.id == 0L) writableDatabase.insertOrThrow("trips", null, values)
        else check(writableDatabase.update("trips", values, "id=?", arrayOf(trip.id.toString())) == 1)
    }
    fun delete(id: Long) = check(writableDatabase.delete("trips", "id=?", arrayOf(id.toString())) == 1)

    fun read(place: Int, before: Long, search: String): Trips {
        val db = readableDatabase
        val counts = IntArray(places.size)
        var visited = 0
        db.rawQuery("SELECT place,count(*),sum(visited) FROM trips GROUP BY place", null).use { c ->
            while (c.moveToNext()) { counts[c.getInt(0)] = c.getInt(1); visited += c.getInt(2) }
        }
        val hits = mutableSetOf<Int>()
        if (search.isNotEmpty()) {
            db.rawQuery("SELECT DISTINCT place FROM trips WHERE instr(lower(title),lower(?)) OR instr(lower(note),lower(?))",
                arrayOf(search, search)).use { c -> while (c.moveToNext()) hits.add(c.getInt(0)) }
        }
        val rows = mutableListOf<Trip>()
        val filter = if (place < 0) "" else "AND place=?"
        val args = if (place < 0) arrayOf("$before") else arrayOf("$before", "$place")
        db.rawQuery("SELECT place,id,title,note,days,visited FROM trips WHERE id < ? $filter ORDER BY id DESC LIMIT $PAGE", args).use { c ->
            while (c.moveToNext()) rows.add(Trip(c.getInt(0), c.getLong(1), c.getString(2), c.getString(3), c.getInt(4), c.getInt(5) != 0))
        }
        return Trips(counts, hits, visited, rows)
    }
}

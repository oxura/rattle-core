# Atlas · an offline trip planner

Atlas is a complete example of a multi-file Android app. Its screens, event handlers, local journal and request handling are written in Rattle. The SDK provides rendering, SQLite access, networking and a small Android activity bridge for system callbacks. No API key or backend is required to plan trips.

![Atlas: destination list, trip editor and saved trip on Android](screens.png)

## Run it

Install the [Rattle Core Android SDK](https://github.com/oxura/rattle-core/blob/main/docs/installation.md#install-the-android-sdk) on Linux x86-64 or Windows x64. Use the installed `rattle` on your PATH. Either extract the [standalone example ZIP](https://github.com/oxura/rattle-core/releases/download/android-v0.2.0-rc.7/atlas-example-0.2.0-rc.7.zip) or use a checkout. From the extracted root or repository root:

```sh
cd examples/atlas
rattle check
rattle doctor --install-android
rattle build apk --images ../fieldbook-images
```

`check` needs only the kit. Unlike the starter templates, this app uses system integrations. The doctor command requests missing Android packages, including NDK 28.2.13676358, through `sdkmanager`. Review the license prompts. Keep the six [image files](../fieldbook-images/) together, outside the app directory. The result is `build/atlas-arm64-v8a-debug.apk`.

Connect an authorized ARM64 phone running Android 8.0 or later. Run one of these from the same directory:

```sh
rattle run android --images ../fieldbook-images
# Or run a separate hot-reload session:
rattle run android --images ../fieldbook-images --hot
```

The regular and hot builds have **separate app data** (`org.oxura.atlas.debug` and `org.oxura.atlas.debug.hot`). Don't switch between them when checking persistence. GLES is the default; `--vulkan` opts into the other renderer. An x86-64 emulator needs an ARM translation bridge or a [separate Linux LLVM build](https://github.com/oxura/rattle-core/blob/main/docs/platforms.md#optional-android-llvm-experiment).

## Try the whole flow offline

1. Open **Lake Bled → Plan a trip**. Try saving without a name; the form should stay open and ask for one.
2. Enter **Sunrise loop** and **Meet by the pier**, choose three days and save. The trip appears under Lake Bled.
3. Force-stop the app, reopen it and select **My trips**. Open the saved trip, mark it visited and save again.
4. Return to **Places** and search for `pier`. The note should match. Clear the query. Edit or delete the trip; cancel deletion once before confirming.

Saved trips live in private SQLite storage. Drafts and navigation are transient. Search folds ASCII case. Names and notes are bounded by 64 and 144 UTF-8 bytes respectively, not character counts.

## Follow a change through the code

| File | What to look for |
| --- | --- |
| [rattle.toml](rattle.toml) | App identity, version and enabled Android capabilities |
| [main.rt](main.rt) | `App`, typed `Action` events, navigation, persistence and asynchronous completions |
| [views.rt](views.rt) | The destination cards, trip form, validation message and partial redraw regions |
| [journal.rt](journal.rt) | Six destinations, `Trip`, eight-row pages, database requests and conflict handling |
| [weather.rt](weather.rt) | Forecast requests, parsing and bounded concurrent refreshes |
| [travel.rt](travel.rt) | Photo references, system requests and cleanup |

**First exercise:** in a hot session change the empty-title message in `views.rt`, save the file and try the invalid submission again. Confirm the message changed and the existing trip survived. No schema migration is needed. For a data-format change, inspect `save`, `restore`, the SQLite representation and older records together before editing.

## Optional network and device actions

**Refresh weather** sends the selected destination's fixed coordinates to [Open-Meteo](https://open-meteo.com/); **Sync all forecasts** updates all six places. Failed requests retain the previous reading. Neither operation uploads the journal or uses the device location. Review [the provider's terms](https://open-meteo.com/en/terms) before distribution.

**Trip tools** offers photos, maps, location and notifications. Some actions require permissions or an installed handler. Maps passes destination coordinates to another app. Device location is displayed locally. Core journaling works without these permissions.

[Agent guide](https://github.com/oxura/rattle-core/blob/main/AGENTS.md) · [Compose reference and benchmark method](https://github.com/oxura/rattle-core/tree/main/ports/android/bench) · [License](../../LICENSE)

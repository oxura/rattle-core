#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Optional text stack. Only this setup step needs the network, never apk.py.
set -euo pipefail
cd "$(dirname "$0")/../.."
ndk=${ANDROID_HOME:-$HOME/Android/Sdk}/ndk/28.2.13676358
bin=$ndk/toolchains/llvm/prebuilt/linux-x86_64/bin
out=$PWD/build/android
abi=${1-arm64-v8a}
case "$abi" in
    arm64-v8a) arch=aarch64; name=text ;;
    x86_64) arch=x86_64; name=text-x86_64 ;;
    *) echo 'usage: setup-text.sh [arm64-v8a|x86_64]' >&2; exit 2 ;;
esac
if (( $# > 1 )); then echo 'expected at most one ABI' >&2; exit 2; fi
mkdir -p "$out"
work=$(mktemp -d "$out/.text.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"
fetch() {
    local name=${1#*/}
    curl -fsSL "https://codeload.github.com/$1/tar.gz/refs/tags/$2" -o "$name.tgz"
    echo "$3  $name.tgz" | sha256sum -c -
    mkdir "$name"
    tar xf "$name.tgz" --strip-components=1 -C "$name"
}
fetch freetype/freetype VER-2-14-2 bfb1eabd7833ee0b559f450a9a9de33337e89b7f2d6a03a556c08a5fb9f0607e
fetch harfbuzz/harfbuzz 12.3.2 3ca6621821e19266710ec1a0cb6146fdc832a75828f7c55fea5502c2a810c3c8
fetch Tehreer/SheenBidi v2.9.0 e90ae142c6fc8b94366f3526f84b349a2c10137f87093db402fe51f6eace6d13

# Android's system fonts use SFNT (TrueType, OpenType/CFF and collections).
# We render unhinted grayscale coverage. Don't retain legacy font drivers,
# bitmap, SDF or SVG renderers through FreeType's default module table.
sed -i -E '/^FT_USE_MODULE/ { / (tt_driver_class|cff_driver_class|sfnt_module_class|psaux_module_class|psnames_module_class|ft_smooth_renderer_class) /!d; }' \
    freetype/include/freetype/config/ftmodule.h
flags=(-Oz -DNDEBUG -fPIC -ffunction-sections -fdata-sections -fvisibility=hidden)
cmake -S freetype -B ft -G Ninja -DCMAKE_TOOLCHAIN_FILE="$ndk/build/cmake/android.toolchain.cmake" \
    -DANDROID_ABI="$abi" -DANDROID_PLATFORM=android-29 -DCMAKE_BUILD_TYPE=Release \
    -DCMAKE_C_FLAGS_RELEASE="${flags[*]}" -DBUILD_SHARED_LIBS=OFF -DFT_REQUIRE_ZLIB=ON \
    -DFT_DISABLE_BZIP2=ON -DFT_DISABLE_PNG=ON -DFT_DISABLE_HARFBUZZ=ON -DFT_DISABLE_BROTLI=ON
cmake --build ft -j4 --target freetype
mkdir -p text/include
cp ft/libfreetype.a text/
cp -r freetype/include/freetype freetype/include/ft2build.h SheenBidi/Headers/SheenBidi text/include/
cp ft/include/freetype/config/ftoption.h text/include/freetype/config/
cp harfbuzz/src/hb*.h text/include/
"$bin/$arch-linux-android29-clang" "${flags[@]}" -Itext/include -ISheenBidi/Source \
    -DSB_CONFIG_UNITY -c SheenBidi/Source/SheenBidi.c -o text/bidi.o
"$bin/$arch-linux-android29-clang++" "${flags[@]}" -std=c++17 -fno-exceptions -fno-rtti \
    -Itext/include -DHAVE_FREETYPE -DHAVE_PTHREAD -DHB_OPTIMIZE_SIZE -DHB_NO_PAINT -DHB_NO_DRAW -DHB_NO_MATH \
    -DHB_NO_AAT -DHB_NO_COLOR -c harfbuzz/src/harfbuzz.cc -o text/harfbuzz.o
{
    echo 'Portions of this software are copyright © 2025 The FreeType Project (www.freetype.org). All rights reserved.'
    cat freetype/docs/FTL.TXT
    for readme in freetype/src/{bdf,pcf}/README; do sed -n '/^License$/,$p' "$readme"; done
    cat harfbuzz/COPYING
    echo 'SheenBidi, Copyright (C) 2014-2025 Muhammad Tayyab Akram'
    cat SheenBidi/LICENSE
} >text/NOTICE.text
# A simultaneous APK build must see a complete, matching set of headers and objects.
exec 9>"$out/.lock"
flock 9
if [[ -d $out/$name ]]; then mv "$out/$name" previous; fi
mv text "$out/$name"
echo "Ready for apk.py --native --native-text ($abi, API 29+)"

set -eu
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 TMPDIR="$PWD" TZ=Asia/Shanghai
export ROOT="$PWD/toolroot" LIBS="$PWD/toolroot/usr/lib/x86_64-linux-gnu"
export LD_LIBRARY_PATH="$LIBS${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
export PATH="$ROOT/usr/bin:$PATH"
ulimit -v 3900000
guard() {
    date -Iseconds >&2
    grep MemAvailable /proc/meminfo >&2
    test "$(awk '/MemAvailable/{print $2}' /proc/meminfo)" -ge 12582912 || return 77
    test "$(date +%s)" -lt "$(date -d '2026-12-27 07:30:00' +%s)" || return 78
}
buildcpp() { guard && x86_64-linux-gnu-g++-15 -B"$LIBS/" -idirafter "$ROOT/usr/include/x86_64-linux-gnu" -idirafter "$ROOT/usr/include" -O3 -march=native -std=gnu++20 -Wall -Wextra "$@" -L"$LIBS" -lquadmath; }
buildc() { guard && x86_64-linux-gnu-gcc-15 -B"$LIBS/" -idirafter "$ROOT/usr/include/x86_64-linux-gnu" -idirafter "$ROOT/usr/include" -O3 -march=native -std=gnu17 -Wall -Wextra "$@" -L"$LIBS" -lquadmath -lm; }
bounded() { guard && timeout -k 5s "$(( $(date -d '2026-12-27 07:41:00' +%s) - $(date +%s) ))" /usr/bin/time -f 'wall=%e user=%U sys=%S peak_KiB=%M exit=%x' "$@"; }

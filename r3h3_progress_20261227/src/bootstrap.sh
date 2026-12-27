#!/bin/bash
set -eu
export TZ=Asia/Shanghai
date -Iseconds
grep MemAvailable /proc/meminfo
test "$(awk '/MemAvailable/{print $2}' /proc/meminfo)" -ge 12582912
mkdir -p toolroot packages
apt-get -o "Dir::Cache=$PWD/packages" --print-uris download g++-15-x86-64-linux-gnu gcc-15-x86-64-linux-gnu cpp-15-x86-64-linux-gnu libstdc++-15-dev libgcc-15-dev libc6-dev=2.43-2ubuntu2 linux-libc-dev=7.0.0-14.14 libquadmath0 libgmp-dev libmpc3 libisl23 > logs/ubuntu-packages.txt
while read -r uri file bytes sha; do
    path=${uri#*/ubuntu/}
    path=${path%\'}
    dst="packages/$file"
    ok=0
    for mirror in https://mirrors.tuna.tsinghua.edu.cn/ubuntu https://archive.ubuntu.com/ubuntu https://mirrors.aliyun.com/ubuntu; do
        if test -e "$dst" && echo "${sha#SHA512:}  $dst" | sha512sum -c --status; then ok=1; break; fi
        if curl -fLsS --connect-timeout 8 --max-time 100 "$mirror/$path" -o "$dst" && echo "${sha#SHA512:}  $dst" | sha512sum -c -; then ok=1; break; fi
    done
    test $ok = 1 || { echo "FAILED $file"; exit 1; }
    DPKG_DEB_THREADS_MAX=1 dpkg-deb -x "$dst" toolroot
done < logs/ubuntu-packages.txt
date -Iseconds
libdir="$PWD/toolroot/usr/lib/x86_64-linux-gnu"
sed -i "s|/usr/lib/x86_64-linux-gnu/libc_nonshared.a|$libdir/libc_nonshared.a|g" "$libdir/libc.so"

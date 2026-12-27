#!/bin/bash
set -eo pipefail
source src/env.sh
mkdir -p graydata
while (( $# ));do
    test "$#" -ge 2
    gridq=$1
    gridt=$2
    shift 2
    guard
    todo=$(python3 src/gray_verify.py plan "$gridq" "$gridt")
    if test -n "$todo";then
        while read -r h a b c d path; do
            test ! -e "$path"
            bounded ./gray "$h" "$a" "$b" "$c" "$d" -1 "$path.tmp"
            mv "$path.tmp" "$path"
        done <<<"$todo"
    fi
    bounded python3 src/gray_verify.py verify "$gridq" "$gridt"
done

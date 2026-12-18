#!/bin/bash
# usage: run.sh NAME "ENV=.. cargo test ..."   (runs in the crate dir; logs to ../logs/NAME.log)
L=<jobdir>/logs
cd <jobdir>/work/src/prototype/smallwood || exit 1
export PATH=<cargo-home>/bin:$PATH
echo "$1: $2" >> $L/commands.txt
bash -c "$2" > $L/$1.log 2>&1
rc=$?
echo "$1 $rc" >> $L/exit-codes.txt
exit $rc

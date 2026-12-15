#!/bin/sh
# Run a list of long Magma jobs on a server, in detached screen sessions.
#
#   sh Runs/server.sh start [jobsfile]   # default Runs/jobs-stage1.txt
#   sh Runs/server.sh status             # what is running, what finished
#   sh Runs/server.sh collect            # logs + summary -> Runs/results-<date>.tgz
#   sh Runs/server.sh stop               # kill all belyi-lane screens
#
# CORES (default 8) and THREADS (solver threads per job, default 2) give
# CORES/THREADS lanes.  Each lane is one screen session, belyi-laneN, that
# runs its jobs one after another; jobs go to lanes longest first, by the
# estimate in the jobs file.  Attach with `screen -r belyi-lane1`, detach
# with C-a d.  MAGMA overrides the magma binary.
#
# Jobs file: one job per line, `name  minutes  magma arguments...`, run as
# `magma -bn <arguments>` from the repository root; # starts a comment.
# -n skips the startup file (~/.magmarc): the jobs attach Code/spec
# themselves, and parallel startups that each attach other packages race to
# rebuild those packages' .sig files.  Code/spec is compiled once, before
# any lane starts, for the same reason.
# Arguments starting with ! are a shell command instead (no single quotes).
# A job PASSes when its log says ALL TESTS PASSED (or, for the suite, has
# PASS lines and no FAIL line).
# Output: Runs/logs/<name>.log, and one line per job in Runs/logs/summary.txt.

cd "$(dirname "$0")/.." || exit 1
ROOT=$(pwd)
CORES=${CORES:-8}
THREADS=${THREADS:-2}
MAGMA=${MAGMA:-magma}
LOGS=$ROOT/Runs/logs
LANES=$(( CORES / THREADS ))
[ "$LANES" -ge 1 ] || LANES=1

start() {
    jobs=${1:-Runs/jobs-stage1.txt}
    [ -f "$jobs" ] || { echo "no jobs file $jobs"; exit 1; }
    command -v screen >/dev/null 2>&1 || { echo "screen not found"; exit 1; }
    command -v "$MAGMA" >/dev/null 2>&1 || { echo "magma not found (set MAGMA=...)"; exit 1; }
    if screen -ls 2>/dev/null | grep -q "belyi-lane"; then
        echo "belyi-lane screens are already running; 'status' or 'stop' first"; exit 1
    fi

    # the MagmaPolred submodule and the C binaries, as Tests/run_tests.sh does
    git submodule update --init >/dev/null 2>&1
    (cd Cext && { make >/dev/null 2>&1 || make mac >/dev/null 2>&1; })
    [ -x Cext/powser_arnoldi ] || { echo "Cext/powser_arnoldi did not build"; exit 1; }
    POWSER_ARNOLDI_BIN=$ROOT/Cext/powser_arnoldi
    MAKEK_RELFINDER_BIN=""
    [ -x Cext/makek_relfinder ] && MAKEK_RELFINDER_BIN=$ROOT/Cext/makek_relfinder

    mkdir -p "$LOGS/lanes" Runs/checkpoints
    # compile the package once, so the lanes do not race to write .sig files
    printf 'AttachSpec("Code/spec");\nquit;\n' > "$LOGS/lanes/warmup.m"
    if ! "$MAGMA" -bn "$LOGS/lanes/warmup.m" < /dev/null > "$LOGS/lanes/warmup.log" 2>&1 \
       || grep -q "rror" "$LOGS/lanes/warmup.log"; then
        echo "attaching Code/spec failed; see $LOGS/lanes/warmup.log"; exit 1
    fi
    rm -f "$LOGS"/lanes/lane*.sh
    echo "# started $(date) on $(hostname): $jobs, $LANES lanes x $THREADS threads" >> "$LOGS/summary.txt"

    # longest first, each to the least-loaded lane
    grep -v '^[[:space:]]*#' "$jobs" | grep -v '^[[:space:]]*$' | sort -k2,2nr | \
    awk -v lanes="$LANES" '{
        best = 1
        for (i = 2; i <= lanes; i++) if (load[i] < load[best]) best = i
        load[best] += $2
        line = $0; gsub(/\t/, " ", line)
        print best "\t" line
    }' > "$LOGS/lanes/assignment.txt"

    i=1
    while [ "$i" -le "$LANES" ]; do
        f=$LOGS/lanes/lane$i.sh
        {
            echo "#!/bin/sh"
            echo "cd '$ROOT'"
            echo "export POWSER_ARNOLDI_BIN='$POWSER_ARNOLDI_BIN' MAKEK_RELFINDER_BIN='$MAKEK_RELFINDER_BIN' POWSER_ARNOLDI_THREADS=$THREADS"
        } > "$f"
        awk -F'\t' -v lane="$i" '$1 == lane { print $2 }' "$LOGS/lanes/assignment.txt" | \
        while read -r name est args; do
            case "$args" in
                '!'*) run="sh -c '${args#!}'" ;;
                *) run="'$MAGMA' -bn $args" ;;
            esac
            cat >> "$f" <<EOF
t0=\$(date +%s)
echo "== $name: $args" > '$LOGS/$name.log'
$run < /dev/null >> '$LOGS/$name.log' 2>&1
rc=\$?
dt=\$(( \$(date +%s) - t0 ))
if grep -q "^FAIL" '$LOGS/$name.log'; then v=FAIL
elif grep -q "ALL TESTS PASSED\|^PASS" '$LOGS/$name.log'; then v=PASS
elif grep -Eq "VERDICT.*ERROR|[Uu]ser error|Runtime error|Assertion failed" '$LOGS/$name.log'; then v=ERROR
else v=done; fi
echo "\$(date '+%F %T')  $name  \$v  rc=\$rc  \${dt}s  (est ${est}m)" >> '$LOGS/summary.txt'
EOF
        done
        echo "echo \"\$(date '+%F %T')  lane $i finished\" >> '$LOGS/summary.txt'" >> "$f"
        if [ "$(grep -c '^t0=' "$f")" -gt 0 ]; then
            screen -dmS "belyi-lane$i" sh "$f"
            echo "lane $i: $(awk -F'\t' -v lane="$i" '$1 == lane { split($2, a, " "); printf "%s ", a[1] }' "$LOGS/lanes/assignment.txt")"
        fi
        i=$(( i + 1 ))
    done
    echo "logs in Runs/logs; 'sh Runs/server.sh status' to check"
}

status() {
    screen -ls 2>/dev/null | grep "belyi-lane" || echo "no belyi-lane screens running"
    echo "--- summary"
    [ -f "$LOGS/summary.txt" ] && cat "$LOGS/summary.txt"
    echo "--- running now (jobs of the latest start with no summary line yet)"
    # only the latest batch: its lane scripts, and summary lines after its header
    latest=$(awk '/^# started/ { n = NR } END { print n + 0 }' "$LOGS/summary.txt" 2>/dev/null)
    for n in $(grep -ho "== [^:]*:" "$LOGS"/lanes/lane*.sh 2>/dev/null | sed 's/== //; s/://'); do
        tail -n +"${latest:-1}" "$LOGS/summary.txt" 2>/dev/null | grep -q "  $n  " && continue
        [ -f "$LOGS/$n.log" ] || { echo "$n: (queued)"; continue; }
        echo "$n: $(tail -1 "$LOGS/$n.log" | cut -c1-150)"
    done
}

collect() {
    out=Runs/results-$(date +%Y%m%d-%H%M).tgz
    tar czf "$out" Runs/logs Runs/checkpoints/*.sigma 2>/dev/null
    echo "wrote $out ($(du -h "$out" | cut -f1)); checkpoints themselves stay on the server"
}

stop() {
    for sname in $(screen -ls 2>/dev/null | grep -o "[0-9]*\.belyi-lane[0-9]*"); do
        screen -S "$sname" -X quit && echo "stopped $sname"
    done
}

case "${1:-}" in
    start) start "$2" ;;
    status) status ;;
    collect) collect ;;
    stop) stop ;;
    *) sed -n '2,17p' "$0"; exit 1 ;;
esac

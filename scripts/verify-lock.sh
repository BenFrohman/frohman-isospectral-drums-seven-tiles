#!/usr/bin/env bash
# Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Benjamin Stanley Frohman
#
# Truth Gate: checks that the Lean development inhabits the locked paper_claim (Frohman/Semantics.lean) and that
# truth-gate.lock.json matches the sources. Never edit Semantics.lean or the lock to make this pass.
# Pattern ported from p2q-jumps-lean scripts/verify-lock.sh. Exit 0 = pass, 1 = reject.
set -uo pipefail
cd "$(dirname "$0")/.."
reject() { echo "TRUTH GATE: REJECT $1"; exit 1; }
stage() { echo "== $1"; }
LOCK=truth-gate.lock.json; SEM=Frohman/Semantics.lean
[ -f "$LOCK" ] || reject missing-lock
[ -f "$SEM" ] || reject missing-semantics

stage "static checks (independence, no rfl correspondence, provenance, hashes)"
python3 - "$LOCK" "$SEM" <<'PY' || exit 1
import hashlib, json, re, sys
lock = json.load(open(sys.argv[1])); sem = open(sys.argv[2], encoding="utf-8").read()
def die(m): print("TRUTH GATE: REJECT " + m); sys.exit(1)
sha = lambda s: hashlib.sha256(s.encode()).hexdigest()
def block(kind, name):
    m = re.search(r"^(%s %s\b.*?)(?=^\S|\Z)" % (kind, re.escape(name)), sem, re.S | re.M)
    if not m: die("missing-%s" % name)
    return m.group(1).rstrip() + "\n"
rm = re.search(r"-- BEGIN PAPER TRANSCRIPTION\n(.*?)-- END PAPER TRANSCRIPTION", sem, re.S)
if not rm: die("missing-paper-transcription-region")
region = rm.group(1)
code = re.sub(r"/-.*?-/", "", region, flags=re.S)
for bad in [r"formal_claim", r"\bsector\b", r"openSector", r"FanRealization", r"SevenTileCertifiedFans", r"recipSum",
            r"certifiedTriples", r"corner_lemma", r"corollary_one", r"frohman_theorem", r"\bFrohman\."]:
    if re.search(bad, code): die("alias: paper transcription mentions %s" % bad)
pc, fc = block("def", "paper_claim"), block("def", "formal_claim")
ic, tl = block("theorem", "intended_correspondence"), block("theorem", "paper_claim_holds")
if not re.search(r"theorem intended_correspondence\s*:\s*formal_claim\s*↔\s*paper_claim", ic): die("correspondence-type")
if re.search(r"\bIff\.rfl\b|^\s*rfl\s*$|by\s+rfl\b|by\s+exact\s+rfl\b|\bIff\.of_eq\b", ic.split(":=", 1)[1], re.M): die("rfl-correspondence")
if "intended_correspondence.mp" not in tl: die("public-theorem-not-via-mp")
prov = lock["paperClaim"]["provenance"]
if hashlib.sha256(open(prov["paper"], "rb").read()).hexdigest() != prov["sha256"]: die("paper-sha256-mismatch")
if prov["sha256"] not in sem: die("paper-sha256-not-in-Semantics")
tex = open(prov["paper"], encoding="utf-8").read()
for q in prov["quote"]:
    if q not in sem: die("quote-not-in-Semantics: " + q)
    if q not in tex: die("quote-not-in-paper: " + q)
for key, src in [("formalClaim", fc), ("correspondence", ic), ("publicTheorem", tl)]:
    if sha(src) != lock[key]["sourceSha256"]: die("hash-%s" % key)
if sha(pc) != lock["paperClaim"]["sourceSha256"]: die("hash-paperClaim")
if sha(region) != lock["paperClaim"]["transcriptionRegionSha256"]: die("hash-transcription-region")
print("static checks: PASS")
PY

stage "scan: sorry / admit / native_decide / axiom declarations"
mapfile -t _tg_files < <(find Frohman.lean Frohman scripts/Axioms.lean -name '*.lean' 2>/dev/null | sort)
if grep -nE '(^|[^`A-Za-z_])(sorry|admit|native_decide)([^`A-Za-z_]|$)|^axiom ' "${_tg_files[@]}" | grep -vE ':\s*(--|[A-Za-z(*]).*`(sorry|admit|native_decide)`'; then reject forbidden-token; fi

stage "lake build (Mathlib from cache; never rebuilt)"
lake exe cache get || reject mathlib-cache-get-failed
export LEAN_NUM_THREADS=1
mods=(
  Frohman Frohman.Paper Frohman.Drums
  Frohman.Classify.Tables Frohman.Classify.Defs
)
for g in $(seq 0 8); do mods+=("Frohman.Classify.Data.G$g"); done
mods+=(Frohman.Classify.Reps Frohman.Classify.ACerts Frohman.Classify.BCerts Frohman.Classify.Invol)
for i in $(seq 0 53); do mods+=("Frohman.Classify.Check.S$i"); done
for i in $(seq 0 28); do mods+=("Frohman.Classify.UniqChunks.U$i"); done
mods+=(Frohman.Classify.ShardsOK Frohman.Classify.Uniq Frohman.Classify.Main)
mods+=(Frohman.Unfold Frohman.Sector Frohman.FanWalk Frohman.FanCert Frohman.Theorem1 Frohman.Semantics)
for m in "${mods[@]}"; do
  echo "== lake build $m"
  lake build "$m" || reject lake-build-failed
done
lake build || reject lake-build-failed
stage "axiom audit"
lake env lean scripts/Axioms.lean > /tmp/frohman_axioms.txt 2>&1 || { cat /tmp/frohman_axioms.txt; reject axiom-audit-failed; }
cat /tmp/frohman_axioms.txt
python3 - /tmp/frohman_axioms.txt <<'PY' || reject nonstandard-axioms
import re, sys
ok = re.compile(r"depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$|does not depend on any axioms$")
lines = []
for l in open(sys.argv[1], encoding="utf-8").read().splitlines():
    if lines and l[:1].isspace(): lines[-1] += " " + l.strip()
    else: lines.append(l)
bad = [l for l in lines if l.strip() and not ok.search(l)]
print(f"axiom audit: {len(lines)} lines, {len(bad)} not a standard-axiom report")
sys.exit(1 if bad or len(lines) < 13 else 0)
PY
echo "TRUTH GATE PASS (Part A transcription approved by Benjamin Stanley Frohman, 2026-12-07; Theorem 1 transcription $(python3 -c 'import json; print(json.load(open("truth-gate.lock.json"))["approver"]["theorem1"]["status"])')) at $(git rev-parse HEAD 2>/dev/null || echo unknown) toolchain $(cat lean-toolchain)"

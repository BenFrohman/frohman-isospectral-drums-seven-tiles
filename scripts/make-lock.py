#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Benjamin Stanley Frohman
"""Regenerate truth-gate.lock.json from the sources. Changing a locked statement needs the author's approval."""
import hashlib, json, re, subprocess, sys
sha = lambda b: hashlib.sha256(b).hexdigest()
sem = open("Frohman/Semantics.lean", encoding="utf-8").read()
def block(kind, name):
    m = re.search(r"^(%s %s\b.*?)(?=^\S|\Z)" % (kind, re.escape(name)), sem, re.S | re.M)
    assert m, name
    return m.group(1).rstrip() + "\n"
region = re.search(r"-- BEGIN PAPER TRANSCRIPTION\n(.*?)-- END PAPER TRANSCRIPTION", sem, re.S).group(1)
paper = "frohman_isospectral_drums.tex"
mathlib = re.search(r'name = "mathlib"\ngit = "[^"]*"\nrev = "([^"]*)"', open("lakefile.toml").read()).group(1)
lock = {
 "schema": 1, "repo": "BenFrohman/frohman-isospectral-drums-seven-tiles",
 "toolchain": open("lean-toolchain").read().strip(), "mathlib": mathlib,
 "approver": {"name": "Frohman, Benjamin Stanley",
   "status": "APPROVED",
   "orcid": "0009-0006-7068-3718",
   "partA": {"status": "APPROVED",
     "approvedBy": "Frohman, Benjamin Stanley",
     "approvedAt": "2026-12-07",
     "scope": "Definitions 1-2, Lemma 1, Corollary 1, Proposition 1 (first three conjuncts of paper_claim)",
     "quote": "go ahead! ... merge it green ... all of it",
     "note": "Author approved the Part A paper_claim transcription on 2026-12-07 (t473u 'go ahead!', t474u '!', t475u 'merge it green', t476u 'all of it')."},
   "theorem1": {"status": "APPROVED",
     "approvedBy": "Benjamin Stanley Frohman",
     "approvedAt": "2026-12-09 23:29 CT",
     "quote": "I approve (2026-12-09 23:29 CT; threaded reply to the request to approve the Theorem 1 wording)",
     "scope": "Theorem 1: fourth conjunct of paper_claim and PaperReflMatrix, PaperTransplantable, PaperConnected, PaperRelabelling, PaperSideEnds, PaperMirror, PaperDomain, PaperPlaced, PaperNonconvexCorner",
     "note": "Approved by Benjamin Stanley Frohman in his own typed words, \"I approve\", on 2026-12-09 at 23:29 CT, a threaded reply to the request to approve the Theorem 1 wording. The approval covers the transcription only: the kernel certifies that the Lean development inhabits the locked, independently transcribed statement; it cannot check that a transcription says what the author meant."}},
 "standard_axioms": ["propext", "Classical.choice", "Quot.sound"],
 "paperClaim": {"sourceSha256": sha(block("def", "paper_claim").encode()),
   "transcriptionRegionSha256": sha(region.encode()),
   "provenance": {"paper": paper, "sha256": sha(open(paper, "rb").read()),
     "section": "Part A: Definitions 1-2, Lemma 1, Corollary 1, Proposition 1, Theorem 1",
     "quote": json.load(open("scripts/quotes.json", encoding="utf-8"))}},
 "formalClaim": {"sourceSha256": sha(block("def", "formal_claim").encode())},
 "correspondence": {"sourceSha256": sha(block("theorem", "intended_correspondence").encode())},
 "publicTheorem": {"sourceSha256": sha(block("theorem", "paper_claim_holds").encode())},
 "not_locked": "The analytic step transplantable => isospectral (classical, cited) and the Part B counts and table are not formalised and not part of this lock.",
}
json.dump(lock, open("truth-gate.lock.json", "w"), indent=2, ensure_ascii=False); open("truth-gate.lock.json", "a").write("\n")
print("wrote truth-gate.lock.json")

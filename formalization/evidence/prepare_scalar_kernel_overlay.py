#!/usr/bin/env python3
"""Proof-only candidate overlay for the pinned upstream *local build checkout*.
Default: check and print the exact patch; --apply is for an authorized later
CI build, never a remote repository write. Not wired into any workflow.
"""
import argparse, difflib, hashlib, json, pathlib, subprocess

PIN = "aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65"
SPEC = json.loads("[\n  {\n    \"path\": \"ShannonBounds/BaseC7Data.lean\",\n    \"sha\": \"bfa1882faaafd1c9f3b9d33cdefe3c302a8c860a\",\n    \"changes\": [\n      [\n        \"theorem sconf_symm : ∀ a < 7, ∀ b < 7, sconf a b = sconf b a := by native_decide\",\n        \"theorem sconf_symm : ∀ a < 7, ∀ b < 7, sconf a b = sconf b a := by\\n  intro a ha b hb\\n  have h : ∀ x y : Fin 7, sconf x.val y.val = sconf y.val x.val := by\\n    decide +kernel\\n  exact h ⟨a,ha⟩ ⟨b,hb⟩\"\n      ],\n      [\n        \"theorem sconf_refl : ∀ a < 7, sconf a a = true := by native_decide\",\n        \"theorem sconf_refl : ∀ a < 7, sconf a a = true := by\\n  intro a ha\\n  have h : ∀ x : Fin 7, sconf x.val x.val = true := by\\n    decide +kernel\\n  exact h ⟨a,ha⟩\"\n      ]\n    ]\n  },\n  {\n    \"path\": \"ShannonBounds/CycleC7.lean\",\n    \"sha\": \"2ecdecb37653c08eb3edc1f9557fb58eb46d97f0\",\n    \"changes\": [\n      [\n        \"lemma sconf_iff_conflict (a b : Fin 7) : sconf a.val b.val = true ↔ conflict Cyc7 a b := by\\n  native_decide +revert\",\n        \"lemma sconf_iff_conflict (a b : Fin 7) : sconf a.val b.val = true ↔ conflict Cyc7 a b := by\\n  have h : ∀ x y : Fin 7, sconf x.val y.val = true ↔ conflict Cyc7 x y := by\\n    decide +kernel\\n  exact h a b\"\n      ]\n    ]\n  }\n]")

def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], text=True).strip()

def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("dependency_root", type=pathlib.Path)
    p.add_argument("--apply", action="store_true")
    args = p.parse_args()
    root = args.dependency_root.resolve()
    if git(root, "rev-parse", "HEAD") != PIN or git(root, "rev-parse", "--show-toplevel") != str(root):
        raise SystemExit("unexpected dependency checkout")
    plans = []
    for row in SPEC:
        path = root / row["path"]
        original = subprocess.check_output(["git", "-C", str(root), "show", f"{PIN}:{row['path']}"])
        if blob(original) != row["sha"]:
            raise SystemExit(f"pinned source blob mismatch: {path}")
        old = original.decode("utf-8")
        new = old
        for before, after in row["changes"]:
            if new.count(before) != 1:
                raise SystemExit(f"proof anchor not unique: {path}")
            new = new.replace(before, after)
        new_bytes = new.encode("utf-8")
        current = path.read_bytes()
        if current not in (original, new_bytes):
            raise SystemExit(f"unreviewed dependency change: {path}")
        plans.append((path, original, new_bytes))
        print(f"{row['path']}: {row['sha']} -> {blob(new_bytes)}")
        print("".join(difflib.unified_diff(old.splitlines(True), new.splitlines(True), fromfile=row["path"], tofile=row["path"]+" (candidate)")))
    if args.apply:
        # Preflight all temporary paths before writing any file. Only local checkout files.
        pending = []
        for path, original, new in plans:
            if path.read_bytes() != new:
                tmp = path.with_name(path.name + ".scalar-kernel-candidate.tmp")
                if tmp.exists():
                    raise SystemExit(f"unexpected temp file: {tmp}")
                pending.append((path, tmp, new))
        # Stage both replacements before the first rename. A failure before rename
        # leaves the original checkout unchanged; a process interruption during
        # rename is recoverable by rechecking the accepted original/patched inputs.
        for path, tmp, new in pending:
            with tmp.open("xb") as out:
                out.write(new)
        for path, tmp, new in pending:
            tmp.replace(path)
        for path, _, new in plans:
            assert path.read_bytes() == new
    print("Proof-only overlay " + ("applied locally" if args.apply else "checked, no changes"))

if __name__ == "__main__":
    main()

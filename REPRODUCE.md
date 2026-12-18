# Reproducing the verification

Tested on Linux x86_64 (Ubuntu 20.04) with git >= 2.30 and curl; about 6 GB of disk.

```
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o elan-init.sh
bash elan-init.sh -y --default-toolchain none
source ~/.elan/env
git clone <this repository> idt && cd idt
lake exe cache get                     # prebuilt Mathlib for the pinned revision
lake build                             # builds all of IDT
lake env lean IDT/CheckFinal.lean      # signatures and #print axioms
lake env lean IDT/Check.lean           # axioms of the intermediate results
sha256sum -c evidence/build_source_sha256.txt
```

Expected:
- `Build completed successfully`, no errors (linter/style warnings only);
- every `#print axioms` line reads `[propext, Classical.choice, Quot.sound]`;
- `grep -nE '\bsorry\b|\badmit\b|native_decide|^axiom ' IDT/*.lean` finds nothing;
- all hashes match.

Reference run (files in `evidence/`): 2026-12-18, Lean 4.38.0-rc1, `lake build` after the
Mathlib cache download took 13.9 s wall time on 32 vCPU.

The GitHub Actions workflow in `.github/workflows/build.yml` performs the same build and checks.

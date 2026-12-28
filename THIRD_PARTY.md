# Third-party notices

`camp-cite-lean` has zero external Lake package dependencies. If Stage 4 selects Way 1 (compiled native Lean helper binaries), the shipped runtime links components from the Lean 4 toolchain listed below.

| Component | License | Notes |
| :--- | :--- | :--- |
| Lean 4 standard library & runtime | Apache-2.0 | Pinned via `lean-toolchain` (currently `leanprover/lean4:v4.37.1`). |
| `libuv` (Lean runtime dependency) | MIT | Bundled by Lean 4 runtime when native binaries are linked. |
| `mimalloc` (Lean runtime dependency) | MIT | Bundled by Lean 4 runtime when native binaries are linked. |
| `libgmp` (GNU Multiple Precision Arithmetic Library) | LGPL-3.0-or-later / GPL-2.0-or-later | Tracked explicitly for Stage 4 Way 1 binary distribution compliance (dynamic linking or relinkable distribution check before shipping any binary). |

Note: Pure Lean sources in this repository are licensed under Apache-2.0 ([LICENSE](LICENSE)). Any Stage 4 binary release will include full upstream license texts and exact versions in the release bundle and `release-manifest.json`.

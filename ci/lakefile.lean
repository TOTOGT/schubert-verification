import Lake
open Lake DSL

-- Audit project: same toolchain (lean-toolchain) and same pinned packages (lake-manifest.json) as the repository.
-- The repository's own lakefile.lean declares many other libraries; this one only supplies Mathlib.
package geometry

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.32.0"

/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Lake

open Lake DSL

package «frohman-isospectral-drums-seven-tiles» where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.14.0"

@[default_target]
lean_lib Frohman where
  roots := #[`Frohman]
  globs := #[.one `Frohman, .submodules `Frohman]

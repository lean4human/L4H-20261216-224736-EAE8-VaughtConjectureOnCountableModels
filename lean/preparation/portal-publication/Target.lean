import Mathlib

/-
Adapted from Formal Conjectures, VaughtConjecture.numberOfCountableModels.
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

universe u v w

def wishpool_target_prop : Prop :=
  ∀ (L : FirstOrder.Language.{u, v}), Countable L.Symbols →
    ∀ (T : L.Theory), T.IsComplete →
      let CountableModels := {M : FirstOrder.Language.Theory.ModelType.{u, v, w} T //
        Countable M.Carrier}
      let modelIso : Setoid CountableModels :=
        Setoid.comap
          (fun M : CountableModels => CategoryTheory.Bundled.mk M.val.Carrier M.val.struc)
          FirstOrder.Language.equivSetoid
      let modelCount := Cardinal.mk (Quotient modelIso)
      modelCount ≤ Cardinal.aleph0 ∨ modelCount = Cardinal.continuum

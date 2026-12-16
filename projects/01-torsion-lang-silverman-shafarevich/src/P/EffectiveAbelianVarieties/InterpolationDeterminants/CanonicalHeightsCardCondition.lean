import P.EffectiveAbelianVarieties.InterpolationDeterminants.AckAddSubgroup
import P.EffectiveAbelianVarieties.InterpolationDeterminants.SpanOfFiniteFinrankLeFinrankOfInjective
set_option autoImplicit false

theorem CanonicalHeights.P.canonicalHeightsCardCondition : CanonicalHeights.CardCondition_24 := by
  intro ι Z _ y S k₀ m N J hy hS
  have : Infinite CanonicalHeights.Q := Infinite.of_injective (Nat.cast : ℕ → CanonicalHeights.Q) Nat.cast_injective
  have : Nonempty S := hS.to_subtype
  have hy' : ∀ z : S, (fun z : S => y z) z ≠ 0 := fun z => hy z
  have hr : ∀ e, CanonicalHeights.finrankLeMinpoly e y S = Module.finrank CanonicalHeights.Q (CanonicalHeights.P.FiniteOfIsNoetherianFinrankPosIffTheory.submoduleInProof_459 e fun z : S => y z) := fun e => rfl
  have colIdentityMemValuationSubring := fun e => CanonicalHeights.P.FiniteOfIsNoetherianFinrankPosIffTheory.subringLeCard (fun z : S => y z) hy' e
  refine ⟨fun e => ?_, fun hN hJImpl => ?_⟩
  · simp only [hr]
    exact colIdentityMemValuationSubring e
  · obtain ⟨i, hi, h⟩ := CanonicalHeights.P.FiniteOfIsNoetherianFinrankPosIffTheory.lieSubalgebraLeCard (fun i => CanonicalHeights.finrankLeMinpoly (k₀ + i * m) y S) N J hN
      (by simp only [hr]; exact (colIdentityMemValuationSubring _).1)
      (lt_of_le_of_lt (by simp only [hr]; exact (colIdentityMemValuationSubring _).2.2) hJImpl)
    refine ⟨i, hi, ?_⟩
    have h' : N * CanonicalHeights.finrankLeMinpoly (k₀ + (i + 1) * m) y S ≤ (N + 1) * CanonicalHeights.finrankLeMinpoly (k₀ + i * m) y S := h
    have e1 : k₀ + (i + 1) * m = k₀ + i * m + m := by ring
    rw [e1] at h'
    exact h'

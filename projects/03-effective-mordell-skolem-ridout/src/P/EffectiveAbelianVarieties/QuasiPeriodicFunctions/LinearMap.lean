import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.AddSubgroupNatCastPos
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.FinrankBound
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ComputablePredComputable

namespace subgroupInProof_3

open AlgebraicNumberSetting ChartsAndUniformization ThetaCharacteristics.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : snocLast} [NumberField M] {E : ℚ → AlgebraicNumbers} {θ : ZmultiplesCarrier n → AlgebraicNumbers}
  {Φ : DualCondition M →* AddMonoid.End (ZmultiplesCarrier n ⧸ submoduleInProof_19 n)} {e : AlgebraicNumbers →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (ZmultiplesCarrier n)} {R : Finset (ZmultiplesCarrier n)} {F : V n → ℂ}

theorem mulIff_33 (t : ℚ) : ex (2 * t : ℚ) = 1 ↔ ∃ z : ℤ, t = z := by
  rw [ex, Complex.exp_eq_one_iff]
  refine exists_congr fun z => ?_
  have : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [← Rat.cast_inj (α := ℂ)]
  push_cast
  exact ⟨fun h => mul_right_cancel₀ this (by linear_combination h),
    fun h => by linear_combination (2 * Real.pi * Complex.I : ℂ) * h⟩

noncomputable def linearMapInProof_2 (n : Type) [Fintype n] : ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier n →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ subIsSymm (fun _ _ _ => by simp [subIsSymm]; ring) (fun _ _ _ => by simp [subIsSymm]; ring)
    (fun _ _ _ => by simp [subIsSymm]; ring) (fun _ _ _ => by simp [subIsSymm]; ring)

omit [DecidableEq n] in
theorem linearMapIdentity (a b : ZmultiplesCarrier n) : subIsSymm a b = linearMapInProof_2 n a b := rfl

theorem aMemSubmodule_3 {a : ZmultiplesCarrier n} (h : ∀ b ∈ submoduleInProof_19 n, ∃ z : ℤ, subIsSymm a b = z) : a ∈ submoduleInProof_19 n := by
  have o : ∀ i j : n, ∃ z : ℤ, (Pi.single i 1 : n → ℚ) j = z := fun i j =>
    ⟨if j = i then 1 else 0, by simp [Pi.single_apply]⟩
  refine NatCastPosMemZmultiplesIffTheory.zModIff.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [subIsSymm] using h (0, Pi.single i 1) (NatCastPosMemZmultiplesIffTheory.zModIff.2 ⟨fun _ => ⟨0, by simp⟩, o i⟩)
  · obtain ⟨z, hz⟩ := h (Pi.single i 1, 0) (NatCastPosMemZmultiplesIffTheory.zModIff.2 ⟨o i, fun _ => ⟨0, by simp⟩⟩)
    exact ⟨-z, by simpa [subIsSymm, neg_eq_iff_eq_neg] using hz⟩

end subgroupInProof_3

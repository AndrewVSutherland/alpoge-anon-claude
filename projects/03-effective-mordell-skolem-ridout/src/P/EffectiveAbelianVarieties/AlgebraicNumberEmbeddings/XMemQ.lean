import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.LinearMap
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.IsOpenEmbeddingAway

namespace subgroupInProof_3

open AlgebraicNumberSetting ChartsAndUniformization ThetaCharacteristics.K Matrix
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {M : snocLast} [NumberField M]
  {E : ℚ → AlgebraicNumbers} {θ : ZmultiplesCarrier n → AlgebraicNumbers} {Φ : DualCondition M →* AddMonoid.End (ZmultiplesCarrier n ⧸ ChartsAndUniformization.submoduleInProof_19 n)} {θ' : ZmultiplesCarrier n' → AlgebraicNumbers}
  {Φ' : DualCondition M →* AddMonoid.End (ZmultiplesCarrier n' ⧸ ChartsAndUniformization.submoduleInProof_19 n')} {e : AlgebraicNumbers →+* ℂ} {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}

omit [DecidableEq n] in
theorem dotProductCommEq_9 (a b : ZmultiplesCarrier n) : subIsSymm a b = -subIsSymm b a := by simp [subIsSymm, dotProduct_comm]

theorem xMemQ_2 {l : ℕ} (analyticAtInProof : l ≠ 0) {Q : AddSubgroup (ZmultiplesCarrier n)} (h : ChartsAndUniformization.submoduleInProof_19 n ≤ Q) {x : ZmultiplesCarrier n}
    (hx : l • x ∈ ChartsAndUniformization.submoduleInProof_19 n) (k : ∀ b ∈ ChartsAndUniformization.submoduleInProof_19 n, (∀ y ∈ Q, l • y ∈ ChartsAndUniformization.submoduleInProof_19 n → ∃ z : ℤ, subIsSymm b y = z) →
      ∃ z : ℤ, subIsSymm x b = z) : x ∈ Q := by
  by_contra c
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (mt (QuotientAddGroup.eq_zero_iff x).1 c)
  let f : ZmultiplesCarrier n →+ AddCircle (1 : ℚ) := AddMonoidHom.comp χ (QuotientAddGroup.mk' Q)
  choose s hs using fun i => QuotientAddGroup.mk_surjective (f (Pi.single i (l : ℚ)⁻¹, 0))
  choose t ht using fun i => QuotientAddGroup.mk_surjective (f (0, Pi.single i (l : ℚ)⁻¹))
  have l1 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 analyticAtInProof
  have key : ∀ y : ZmultiplesCarrier n, l • y ∈ ChartsAndUniformization.submoduleInProof_19 n → (f y = 0 ↔ ∃ z : ℤ, subIsSymm y (-(l • t), l • s) = z) := fun y hy => by
    obtain ⟨h1, h2⟩ := NatCastPosMemZmultiplesIffTheory.zModIff.1 hy
    choose u hu using h1
    choose v hvImpl using h2
    replace hu : ∀ i, l * y.1 i = u i := fun i => (nsmul_eq_mul _ _).symm.trans (hu i)
    replace hvImpl : ∀ i, l * y.2 i = v i := fun i => (nsmul_eq_mul _ _).symm.trans (hvImpl i)
    have e : y = ∑ i, u i • ((Pi.single i (l : ℚ)⁻¹, 0) : ZmultiplesCarrier n) +
        ∑ i, v i • ((0, Pi.single i (l : ℚ)⁻¹) : ZmultiplesCarrier n) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, ← hu, ← hvImpl] <;>
        field_simp
    have e' : subIsSymm y (-(l • t), l • s) = ∑ i, u i • s i + ∑ i, v i • t i := by
      simp [subIsSymm, dotProduct, ← hu, ← hvImpl, mul_assoc, mul_left_comm]
    have : f y = (subIsSymm y (-(l • t), l • s) : ℚ) := by
      rw [e']
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, ← hs, ← ht]
      simp only [← QuotientAddGroup.mk'_apply, map_add, map_sum, map_zsmul]
    rw [this, AddCircle.coe_eq_zero_iff]
    simp [eq_comm]
  have q : ∀ y ∈ Q, l • y ∈ ChartsAndUniformization.submoduleInProof_19 n → ∃ z : ℤ, subIsSymm (-(l • t), l • s) y = z := fun y a b =>
    ((key y b).1 ((congrArg χ ((QuotientAddGroup.eq_zero_iff y).2 a)).trans (map_zero χ))).elim
      fun z e => ⟨-z, by rw [dotProductCommEq_9, e, Int.cast_neg]⟩
  exact hχ ((key x hx).2 (k _ (aMemSubmodule_3 fun y a => q y (h a) (nsmul_mem a l)) q))

end subgroupInProof_3

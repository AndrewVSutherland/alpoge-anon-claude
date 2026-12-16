module
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition9

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory

private theorem tNeIsRelPrime {R : Type*} [CommRing R] [IsDomain R] (p : Ideal R)
    [p.IsPrime] [UniqueFactorizationMonoid (Localization.AtPrime p)] (s' t' : R) (ht' : t' ≠ 0) :
    ∃ s t : R, t ≠ 0 ∧ s * t' = t * s' ∧
      IsRelPrime (algebraMap R (Localization.AtPrime p) s)
        (algebraMap R (Localization.AtPrime p) t) := by
  have hinj : Function.Injective (algebraMap R (Localization.AtPrime p)) :=
    IsLocalization.injective (S := Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors
  have hy : algebraMap R (Localization.AtPrime p) t' ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap R (Localization.AtPrime p))]
    exact hinj.ne ht'
  obtain ⟨t₀, s₀, d, hrel, hdt, hds⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors _ hy
      (algebraMap R (Localization.AtPrime p) s')
  obtain ⟨⟨a, u⟩, hu⟩ := IsLocalization.surj p.primeCompl s₀
  obtain ⟨⟨c, v⟩, hvImpl⟩ := IsLocalization.surj p.primeCompl t₀
  dsimp only at hu hvImpl
  have hw : IsUnit (algebraMap R (Localization.AtPrime p) u *
      algebraMap R (Localization.AtPrime p) v) :=
    (IsLocalization.map_units (Localization.AtPrime p) u).mul
      (IsLocalization.map_units (Localization.AtPrime p) v)
  have hs : algebraMap R (Localization.AtPrime p) (a * v) =
      s₀ * (algebraMap R (Localization.AtPrime p) u * algebraMap R (Localization.AtPrime p) v) := by
    rw [map_mul, ← hu]
    ring
  have ht : algebraMap R (Localization.AtPrime p) (c * u) =
      t₀ * (algebraMap R (Localization.AtPrime p) u * algebraMap R (Localization.AtPrime p) v) := by
    rw [map_mul, ← hvImpl]
    ring
  refine ⟨a * v, c * u, ?_, ?_, ?_⟩
  · intro h0
    apply hy
    rw [← hdt]
    have h1 : t₀ * (algebraMap R (Localization.AtPrime p) u *
        algebraMap R (Localization.AtPrime p) v) = 0 := by
      rw [← ht, h0, map_zero]
    rw [hw.mul_left_eq_zero] at h1
    rw [h1, mul_zero]
  · apply hinj
    simp only [map_mul]
    rw [← hu, ← hvImpl, ← hdt, ← hds]
    ring
  · rw [hs, ht]
    exact (isRelPrime_mul_unit_right hw).mpr hrel.symm

variable {g M : ℕ} {L F : Type} [Field L] [Field F] [Algebra L F]

private theorem valueNeZero_571 {hM : 0 < M}
    {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F} {b : CharZeroDerivationRankGermData g M}
    (hb : expInProof_10 hM ρ b ≠ 0) : ρ (X (arithmeticAbelianHeights_5 hM)) ≠ 0 := by
  intro h0
  apply hb
  apply Subtype.ext
  show ρ (X b) / ρ (X (arithmeticAbelianHeights_5 hM)) = 0
  rw [h0, div_zero]

private theorem oneIdentity_431 {hM : 0 < M}
    {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F} {b : CharZeroDerivationRankGermData g M}
    (hb : expInProof_10 hM ρ b ≠ 0) : expInProof_10 hM ρ (arithmeticAbelianHeights_5 hM) = 1 := by
  apply Subtype.ext
  show ρ (X (arithmeticAbelianHeights_5 hM)) / ρ (X (arithmeticAbelianHeights_5 hM)) = 1
  exact div_self (valueNeZero_571 hb)

private theorem intermediateFieldIdentity_37 (hM : 0 < M)
    (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) :
    intermediateFieldInProof_4 hM ρ = IntermediateField.adjoin L
      (Set.range fun c => ρ (X c) / ρ (X (arithmeticAbelianHeights_5 hM))) :=
  rfl

private theorem tNeMul {hM : 0 < M}
    {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F} {b : CharZeroDerivationRankGermData g M}
    (hb : expInProof_10 hM ρ b ≠ 0) (r : intermediateFieldInProof_4 hM ρ) :
    ∃ s t : coordBlowupChartRing hM ρ b, t ≠ 0 ∧ r * t = s := by
  have hValuePos_26 := oneIdentity_431 hb
  obtain ⟨x, hx⟩ := r
  have hK := intermediateFieldIdentity_37 hM ρ
  have hx' : x ∈ IntermediateField.adjoin L
      (Set.range fun c => ρ (X c) / ρ (X (arithmeticAbelianHeights_5 hM))) := hK ▸ hx
  suffices h : ∀ (y : F) (hy : y ∈ IntermediateField.adjoin L
      (Set.range fun c => ρ (X c) / ρ (X (arithmeticAbelianHeights_5 hM)))), ∃ s t : coordBlowupChartRing hM ρ b,
      t ≠ 0 ∧ (⟨y, hK.ge hy⟩ : intermediateFieldInProof_4 hM ρ) * t = s from h x hx'
  intro y hy
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    refine ⟨⟨expInProof_10 hM ρ c / expInProof_10 hM ρ b,
        Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩,
      ⟨expInProof_10 hM ρ (arithmeticAbelianHeights_5 hM) / expInProof_10 hM ρ b,
        Algebra.subset_adjoin (Set.mem_union_right _ ⟨arithmeticAbelianHeights_5 hM, rfl⟩)⟩, ?_, ?_⟩
    · intro h
      have h' : expInProof_10 hM ρ (arithmeticAbelianHeights_5 hM) / expInProof_10 hM ρ b = 0 :=
        congrArg Subtype.val h
      rw [hValuePos_26, one_div, inv_eq_zero] at h'
      exact hb h'
    · show expInProof_10 hM ρ c *
          (expInProof_10 hM ρ (arithmeticAbelianHeights_5 hM) / expInProof_10 hM ρ b) =
        expInProof_10 hM ρ c / expInProof_10 hM ρ b
      rw [hValuePos_26, mul_one_div]
  | algebraMap a =>
    refine ⟨algebraMap L _ a, 1, one_ne_zero, ?_⟩
    rw [OneMemClass.coe_one, mul_one]
    rfl
  | add x y hx hy ihx ihy =>
    obtain ⟨s₁, t₁, ht₁, e₁⟩ := ihx
    obtain ⟨s₂, t₂, ht₂, e₂⟩ := ihy
    refine ⟨s₁ * t₂ + s₂ * t₁, t₁ * t₂, mul_ne_zero ht₁ ht₂, ?_⟩
    have hsum : (⟨x + y, hK.ge (add_mem hx hy)⟩ : intermediateFieldInProof_4 hM ρ) =
        ⟨x, hK.ge hx⟩ + ⟨y, hK.ge hy⟩ := rfl
    simp only [MulMemClass.coe_mul, AddMemClass.coe_add]
    rw [hsum, ← e₁, ← e₂]
    ring
  | inv x hx ih =>
    obtain ⟨s, t, ht, e⟩ := ih
    have hinv : (⟨x⁻¹, hK.ge (inv_mem hx)⟩ : intermediateFieldInProof_4 hM ρ) = (⟨x, hK.ge hx⟩)⁻¹ :=
      rfl
    by_cases hX : (⟨x, hK.ge hx⟩ : intermediateFieldInProof_4 hM ρ) = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩
      rw [hinv, hX, inv_zero, zero_mul, ZeroMemClass.coe_zero]
    · refine ⟨t, s, ?_, ?_⟩
      · intro hs
        rw [hs, ZeroMemClass.coe_zero] at e
        rcases mul_eq_zero.mp e with h | h
        · exact hX h
        · exact ht (ZeroMemClass.coe_eq_zero.mp h)
      · rw [hinv, ← e, ← mul_assoc, inv_mul_cancel₀ hX, one_mul]
  | mul x y hx hy ihx ihy =>
    obtain ⟨s₁, t₁, ht₁, e₁⟩ := ihx
    obtain ⟨s₂, t₂, ht₂, e₂⟩ := ihy
    refine ⟨s₁ * s₂, t₁ * t₂, mul_ne_zero ht₁ ht₂, ?_⟩
    have hprodImpl : (⟨x * y, hK.ge (mul_mem hx hy)⟩ : intermediateFieldInProof_4 hM ρ) =
        ⟨x, hK.ge hx⟩ * ⟨y, hK.ge hy⟩ := rfl
    simp only [MulMemClass.coe_mul]
    rw [hprodImpl, ← e₁, ← e₂]
    ring

theorem divSelf : ArithmeticAbelianHeightsCondition_273 := by
  intro h g
  obtain ⟨M₀, hOneBound_23, hAtPrime_7⟩ := h g
  refine ⟨M₀, hOneBound_23, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ b φ z₀ hφ hRealEqTrue hBStrictBound hpts r hr
  obtain ⟨hfac, hcop⟩ := hAtPrime_7 M hM hdvd
  have hb : expInProof_10 hM ρ b ≠ 0 := by
    intro h0
    have h1 := hpts b
    rw [div_self hBStrictBound] at h1
    have h2 : (⟨expInProof_10 hM ρ b / expInProof_10 hM ρ b,
        Algebra.subset_adjoin (Set.mem_union_right _ ⟨b, rfl⟩)⟩ : coordBlowupChartRing hM ρ b) = 0 :=
      Subtype.ext (show expInProof_10 hM ρ b / expInProof_10 hM ρ b = 0 by
        rw [h0, div_zero])
    rw [h2, map_zero] at h1
    exact zero_ne_one h1
  obtain ⟨s', t', ht', e'⟩ := tNeMul hb r
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have := hfac τ hτ L i y hy F ρ hρ b φ hφ
  obtain ⟨s, t, ht, evalMemMul, hrel⟩ := tNeIsRelPrime (RingHom.ker φ) s' t' ht'
  have htKImpl : (t : intermediateFieldInProof_4 hM ρ) ≠ 0 := fun h0 => ht (ZeroMemClass.coe_eq_zero.mp h0)
  have hIntermediateFieldDistinct : (t' : intermediateFieldInProof_4 hM ρ) ≠ 0 :=
    fun h0 => ht' (ZeroMemClass.coe_eq_zero.mp h0)
  have hrtImpl : r * t = s := by
    apply mul_right_cancel₀ hIntermediateFieldDistinct
    have h3 := congrArg (fun a : coordBlowupChartRing hM ρ b => (a : intermediateFieldInProof_4 hM ρ)) evalMemMul
    simp only [MulMemClass.coe_mul] at h3
    rw [h3, ← e']
    ring
  refine ⟨s, t, hcop τ hτ L i y hy F ρ hρ b φ hφ z₀ hRealEqTrue hBStrictBound hpts s t ht hrel ?_, hrtImpl⟩
  obtain ⟨H, U, hU, hz, hH, hae⟩ := hr
  refine ⟨H, U, hU, hz, hH, ?_⟩
  have hst : (s : intermediateFieldInProof_4 hM ρ) / (t : intermediateFieldInProof_4 hM ρ) = r := by
    rw [div_eq_iff htKImpl, hrtImpl]
  rw [hst]
  exact hae

end Arithmetic.AbelianHeights

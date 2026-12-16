module
public import P.FaltingsHeightBounds.HeightConjectureDefs.NumberFieldHeightCondition

public section

noncomputable section

namespace Arithmetic.AbelianHeights.MeasurePreservingSubRightFloorNegTheory

open Complex Matrix MeasureTheory

variable {g M : ℕ}

private def cexpInProof (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) : ℂ :=
  exp (Real.pi * I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
      τ *ᵥ fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) +
    2 * Real.pi * I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
      fun j => z j + ((c.2 j : ℕ) : ℂ) / M))

private lemma cexpIdentity_2 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : CharZeroDerivationRankGermData g M) : expInProof_2 M τ z c = ∑' n, cexpInProof M τ z c n :=
  rfl

private lemma expIdentity_263 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (u m z B P : Fin g → ℂ) (k : ℤ) (hk : u ⬝ᵥ P - m ⬝ᵥ B = k) :
    exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ (z + (P + τ *ᵥ m) + B))) =
      exp (-(Real.pi * I * (m ⬝ᵥ τ *ᵥ m)) - 2 * Real.pi * I * (m ⬝ᵥ z)) *
        exp (Real.pi * I * ((u + m) ⬝ᵥ τ *ᵥ (u + m)) +
          2 * Real.pi * I * ((u + m) ⬝ᵥ (z + B))) := by
  have hsym : m ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ m := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]
  rw [← exp_add]
  have he : Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ (z + (P + τ *ᵥ m) + B)) =
      (-(Real.pi * I * (m ⬝ᵥ τ *ᵥ m)) - 2 * Real.pi * I * (m ⬝ᵥ z) +
        (Real.pi * I * ((u + m) ⬝ᵥ τ *ᵥ (u + m)) +
          2 * Real.pi * I * ((u + m) ⬝ᵥ (z + B)))) + k * (2 * Real.pi * I) := by
    simp only [dotProduct_add, add_dotProduct, mulVec_add]
    linear_combination (2 * Real.pi * I) * hk - (Real.pi * I) * hsym
  rw [he, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private lemma addEqSum_22 (hM : 0 < M) (c : CharZeroDerivationRankGermData g M) (n p q : Fin g → ℤ) :
    (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ (fun j => (M : ℂ) * p j) -
        (fun j => (M : ℂ) * q j) ⬝ᵥ (fun j => ((c.2 j : ℕ) : ℂ) / M) =
      ((∑ j, (M * n j * p j + (c.1 j : ℕ) * p j - q j * (c.2 j : ℕ)) : ℤ) : ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simp only [dotProduct, ← Finset.sum_sub_distrib]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

private lemma cexpEqExp_23 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hM : 0 < M) (p q : Fin g → ℤ) (z : Fin g → ℂ) (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) :
    cexpInProof M τ (z + matrixMulVec_2 τ M p q) c n =
      exp (-(Real.pi * I * ((fun j => (M : ℂ) * q j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * q j)) -
          2 * Real.pi * I * ((fun j => (M : ℂ) * q j) ⬝ᵥ z)) *
        cexpInProof M τ z c (n + fun j => (M : ℤ) * q j) := by
  have h := expIdentity_263 hτ (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M)
    (fun j => (M : ℂ) * q j) z (fun j => ((c.2 j : ℕ) : ℂ) / M) (fun j => (M : ℂ) * p j) _
    (addEqSum_22 hM c n p q)
  have hu : ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) + fun j => (M : ℂ) * q j) =
      fun j => (((n + fun j => (M : ℤ) * q j) j : ℤ) : ℂ) + ((c.1 j : ℕ) : ℂ) / M := by
    funext j
    simp only [Pi.add_apply]
    push_cast
    ring
  rw [hu] at h
  unfold cexpInProof matrixMulVec_2
  convert h using 3

theorem eNeAdd_2 {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (hM : 0 < M) (p q : Fin g → ℤ) (z : Fin g → ℂ) :
    ∃ E : ℂ, E ≠ 0 ∧ ∀ c : CharZeroDerivationRankGermData g M,
      expInProof_2 M τ (z + matrixMulVec_2 τ M p q) c = E * expInProof_2 M τ z c := by
  refine ⟨exp (-(Real.pi * I * ((fun j => (M : ℂ) * q j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * q j)) -
    2 * Real.pi * I * ((fun j => (M : ℂ) * q j) ⬝ᵥ z)), exp_ne_zero _, fun c => ?_⟩
  rw [cexpIdentity_2, cexpIdentity_2]
  simp_rw [cexpEqExp_23 hτ hM p q z c]
  rw [tsum_mul_left]
  congr 1
  exact (Equiv.addRight (fun j => (M : ℤ) * q j)).tsum_eq (cexpInProof M τ z c)

private def toFunIdealQuotient (τ : Matrix (Fin g) (Fin g) ℂ) :
    ((Fin g → ℝ) × (Fin g → ℝ)) →ₗ[ℝ] (Fin g → ℂ) where
  toFun idealQuotient := (fun j => (idealQuotient.1 j : ℂ)) + τ *ᵥ fun j => (idealQuotient.2 j : ℂ)
  map_add' a b := by
    ext j
    simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' r a := by
    ext j
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.real_smul]
    exact Finset.sum_congr rfl fun k _ => by ring

private lemma idealQuotientIdentity_2 (τ : Matrix (Fin g) (Fin g) ℂ)
    (idealQuotient : (Fin g → ℝ) × (Fin g → ℝ)) :
    toFunIdealQuotient τ idealQuotient = (fun j => (idealQuotient.1 j : ℂ)) + τ *ᵥ fun j => (idealQuotient.2 j : ℂ) :=
  rfl

private lemma matrixMulVecGt_2 (τ : Matrix (Fin g) (Fin g) ℂ) (y : Fin g → ℝ) (j : Fin g) :
    ((τ *ᵥ fun k => (y k : ℂ)) j).im = ((τ.map Complex.im) *ᵥ y) j := by
  simp [Matrix.mulVec, dotProduct, Complex.im_sum]

private lemma injectiveInProof_118 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) :
    Function.Injective (toFunIdealQuotient τ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨x, y⟩ h
  have hy : y = 0 := by
    by_contra hy
    have hpos := hτ.2.dotProduct_mulVec_pos hy
    have himImpl : (τ.map Complex.im) *ᵥ y = 0 := by
      ext j
      have := congrArg (fun v => (v j).im) h
      simpa [idealQuotientIdentity_2, matrixMulVecGt_2] using this
    simp [himImpl] at hpos
  subst hy
  have hx : x = 0 := by
    ext j
    have := congrArg (fun v => (v j).re) h
    simpa [idealQuotientIdentity_2, Matrix.mulVec, dotProduct] using this
  simp [hx]

private lemma surjectiveInProof_22 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) :
    Function.Surjective (toFunIdealQuotient τ) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]; ring)).mp
    (injectiveInProof_118 hτ)

private lemma subMembership_33 (τ : Matrix (Fin g) (Fin g) ℂ) {M : ℕ}
    (hM : 0 < M) (x y : Fin g → ℝ) :
    toFunIdealQuotient τ (x, y) - matrixMulVec_2 τ M (fun j => ⌊x j / M⌋) (fun j => ⌊y j / M⌋)
      ∈ icoMatrix τ M := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine ⟨fun j => x j - M * ⌊x j / M⌋, fun j => y j - M * ⌊y j / M⌋,
    fun j => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · have := Int.floor_le (x j / M)
    rw [le_div_iff₀ hM'] at this
    linarith
  · have := Int.lt_floor_add_one (x j / M)
    rw [div_lt_iff₀ hM'] at this
    linarith
  · have := Int.floor_le (y j / M)
    rw [le_div_iff₀ hM'] at this
    linarith
  · have := Int.lt_floor_add_one (y j / M)
    rw [div_lt_iff₀ hM'] at this
    linarith
  · ext j
    simp only [matrixMulVec_2, idealQuotientIdentity_2, Matrix.mulVec, dotProduct,
      Pi.add_apply, Pi.sub_apply]
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring

private lemma iccMembership_13 {M : ℕ} (hM : 0 < M) {t R : ℝ} (ht : |t| ≤ R) :
    ⌊t / M⌋ ∈ Set.Icc (-⌈R / M⌉) ⌈R / M⌉ := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h1 : -R / M ≤ t / M := div_le_div_of_nonneg_right (by linarith [neg_abs_le t]) hM'.le
  have h2 : t / M ≤ R / M := div_le_div_of_nonneg_right (le_trans (le_abs_self t) ht) hM'.le
  constructor
  · calc -⌈R / M⌉ = ⌊-(R / M)⌋ := Int.floor_neg.symm
      _ ≤ ⌊t / M⌋ := Int.floor_mono (by rw [neg_div] at h1; exact h1)
  · exact (Int.floor_le_ceil _).trans (Int.ceil_mono h2)

theorem integralLtTop {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    {M : ℕ} (hM : 0 < M) {f : (Fin g → ℂ) → ENNReal}
    (hper : ∀ p q, ∀ᵐ z, f (z + matrixMulVec_2 τ M p q) = f z)
    (hD : ∫⁻ z in icoMatrix τ M, f z < ⊤) {K : Set (Fin g → ℂ)} (hK : IsCompact K) :
    ∫⁻ z in K, f z < ⊤ := by
  let e := (LinearEquiv.ofBijective (toFunIdealQuotient τ)
    ⟨injectiveInProof_118 hτ, surjectiveInProof_22 hτ⟩).toContinuousLinearEquiv
  have hK' : IsCompact (e ⁻¹' K) := e.toHomeomorph.isCompact_preimage.2 hK
  obtain ⟨R, hR⟩ := hK'.isBounded.exists_norm_le
  let N : ℤ := ⌈R / M⌉
  let S : Finset ((Fin g → ℤ) × (Fin g → ℤ)) :=
    Finset.Icc (fun _ => -N) (fun _ => N) ×ˢ Finset.Icc (fun _ => -N) (fun _ => N)
  let T : S → Set (Fin g → ℂ) := fun natDegreeEqEval =>
    (fun z => z - matrixMulVec_2 τ M natDegreeEqEval.1.1 natDegreeEqEval.1.2) ⁻¹' icoMatrix τ M
  have hcover : K ⊆ ⋃ natDegreeEqEval, T natDegreeEqEval := by
    intro z hz
    obtain ⟨⟨x, y⟩, rfl⟩ := surjectiveInProof_22 hτ z
    have hxy : ‖(x, y)‖ ≤ R := hR _ (by exact hz)
    have hx : ∀ j, |x j| ≤ R := fun j =>
      ((norm_le_pi_norm x j).trans (norm_fst_le (x, y))).trans hxy
    have hy : ∀ j, |y j| ≤ R := fun j =>
      ((norm_le_pi_norm y j).trans (norm_snd_le (x, y))).trans hxy
    refine Set.mem_iUnion.2 ⟨⟨(fun j => ⌊x j / M⌋, fun j => ⌊y j / M⌋), ?_⟩,
      subMembership_33 τ hM x y⟩
    simp only [S, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨fun j => (iccMembership_13 hM (hx j)).1, fun j => (iccMembership_13 hM (hx j)).2⟩,
      ⟨fun j => (iccMembership_13 hM (hy j)).1, fun j => (iccMembership_13 hM (hy j)).2⟩⟩
  have hT : ∀ natDegreeEqEval, ∫⁻ z in T natDegreeEqEval, f z = ∫⁻ z in icoMatrix τ M, f z := by
    intro natDegreeEqEval
    set v := matrixMulVec_2 τ M natDegreeEqEval.1.1 natDegreeEqEval.1.2
    have hembImpl := (MeasurableEquiv.subRight v).measurableEmbedding
    have hmp : MeasurePreserving (fun z => z - v) volume volume := measurePreserving_sub_right _ v
    calc ∫⁻ z in T natDegreeEqEval, f z = ∫⁻ z in T natDegreeEqEval, (fun w => f (w + v)) (z - v) := by
          simp only [sub_add_cancel]
      _ = ∫⁻ w in icoMatrix τ M, f (w + v) :=
          hmp.setLIntegral_comp_preimage_emb hembImpl (fun w => f (w + v)) (icoMatrix τ M)
      _ = ∫⁻ w in icoMatrix τ M, f w := lintegral_congr_ae (ae_restrict_of_ae (hper _ _))
  calc ∫⁻ z in K, f z ≤ ∫⁻ z in ⋃ natDegreeEqEval, T natDegreeEqEval, f z := lintegral_mono_set hcover
    _ ≤ ∑' natDegreeEqEval, ∫⁻ z in T natDegreeEqEval, f z := lintegral_iUnion_le _ _
    _ < ⊤ := by
      rw [tsum_fintype]
      exact ENNReal.sum_lt_top.2 fun natDegreeEqEval _ => by rw [hT natDegreeEqEval]; exact hD

end Arithmetic.AbelianHeights.MeasurePreservingSubRightFloorNegTheory

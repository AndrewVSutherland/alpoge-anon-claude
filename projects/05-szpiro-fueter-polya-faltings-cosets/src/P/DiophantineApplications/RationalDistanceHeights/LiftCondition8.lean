module

public import P.DiophantineApplications.RationalDistanceHeights.LiftCondition
public import P.DiophantineApplications.RationalDistanceHeights.UnivImageMemUnionLeft
public import P.DiophantineApplications.EffectiveNumberFieldBounds.HeightLogHeight
public import P.DiophantineApplications.EffectiveNumberFieldBounds.UnfoldSum
public import P.DiophantineApplications.OrbitPrimitiveDivisors.UnfoldGcongr
public import P.DiophantineApplications.RationalDistanceHeights.IsFractionRingDivSurjective

public section

namespace Corollaries.EffectiveNumberFieldBounds

open NumberField IsDedekindDomain Module Polynomial AbcStatement Arithmetic.V.EffectiveForm HeightOneSpectrumIsDedekindDomainTheory

variable {F : Type} [Field F] [NumberField F]

private theorem heightOneSpectrumLtValuation (y : F) :
    {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F y}.Finite :=
  HeightOneSpectrum.Support.finite (𝓞 F) y

private theorem heightOneSpectrumStrictBound {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}.Finite :=
  (heightOneSpectrumLtValuation y⁻¹).subset fun v hvImpl => by
    simp only [Set.mem_ofPred_eq, map_inv₀] at hvImpl ⊢
    exact one_lt_inv₀ ((Valuation.pos_iff _).2 hy) |>.2 hvImpl

private theorem sumIdentity_507 {α : Type*} {P : α → Prop}
    [DecidablePred P] {T : Finset α} (hT : ∀ v, P v → v ∈ T) (g : α → ℝ) :
    ∑ᶠ (v) (_ : P v), g v = ∑ v ∈ T, if P v then g v else 0 := by
  rw [← Finset.sum_filter]
  exact finsum_cond_eq_sum_of_cond_iff _ fun {v} _ => by simpa using hT v

private theorem valuationEqFinrank_3 {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, 1 < v.valuation F y → v ∈ T) :
    ∑ v ∈ T, (if 1 < v.valuation F y then 1 else 0 : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * heightOneSpectrumValuation_17 y := by
  rw [heightOneSpectrumValuation_17, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne'),
    sumIdentity_507 hT]
  simp only [ite_mul, one_mul, zero_mul]

private theorem valuationEqFinrank_2 {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, v.valuation F y < 1 → v ∈ T) :
    ∑ v ∈ T, (if v.valuation F y < 1 then 1 else 0 : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * sumInProof_2 y := by
  rw [sumInProof_2, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne'),
    sumIdentity_507 hT]
  simp only [ite_mul, one_mul, zero_mul]

private theorem valuationLtOne_96 {v : HeightOneSpectrum (𝓞 F)} {y : F}
    (h : withZeroLog v y ≠ 0) : v.valuation F y < 1 := by
  have hy : v.valuation F y ≠ 0 := fun hy => h (by simp [withZeroLog, hy])
  rw [← WithZero.exp_log hy, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  unfold withZeroLog at h
  omega

private theorem logEqFinrank_4 {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, v.valuation F y < 1 → v ∈ T) :
    ∑ v ∈ T, (withZeroLog v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * neZeroUnit y := by
  rw [neZeroUnit, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne')]
  refine (finsum_eq_sum_of_support_subset _ fun v hvImpl => hT v ?_).symm
  exact valuationLtOne_96 (Nat.cast_ne_zero.1 (left_ne_zero_of_mul hvImpl))

open scoped Classical in
private noncomputable def valuationEval (τ : F ≃ₐ[ℚ] F) {M : ℕ} (p : Fin M → F)
    (A B : F[X]) (v : HeightOneSpectrum (𝓞 F)) (z : F) : ℝ :=
  (if 1 < v.valuation F z then 1 else 0) + (if 1 < v.valuation F (τ z) then 1 else 0) +
    ((∑ i, (withZeroLog v (z - p i) : ℝ)) + withZeroLog v (evalInProof_4 A B z (τ z))) / 2 +
      ∑ ρ ∈ univImage_4 τ p \ Finset.univ.image p, (if v.valuation F (z - ρ) < 1 then 1 else 0)

private theorem valuationEvalNonneg (τ : F ≃ₐ[ℚ] F) {M : ℕ} (p : Fin M → F) (A B : F[X])
    (v : HeightOneSpectrum (𝓞 F)) (z : F) : 0 ≤ valuationEval τ p A B v z := by
  unfold valuationEval
  positivity

private theorem powBoundInProof_614 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    2 * (4 * g ^ 2 + 4 * g + 2) * (2 * g + 1) ≤ G' g := by
  have h₁ : g + 1000 ≤ G^[2 + 1] g := hG.1.add_memInProof (hG.1.bLePow 2 g) (hG.1.powBoundInProof_7 g)
  have h₂ : 4 ≤ G^[2 + 1] g := hG.1.up ((by norm_num : 4 ≤ 1000).trans (hG.1.powBoundInProof_7 g))
    (by norm_num)
  refine hG.le (le_trans ?_ (hG.1.derivIdealSheafIterate_pow_le h₁ h₂)) (by norm_num)
  ring_nf
  nlinarith [Nat.zero_le g, Nat.zero_le (g ^ 2), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 4)]

open scoped Classical in
theorem liftCondition_134 : LiftCondition_157 := by
  intro G G' hG hBad g F _ _ τ M p A B hM hp hA hB hpL z hsq hz hLz
  have hByIdentity_312 : ∀ ρ ∈ univImage_4 τ p, ht ρ ≤ g := by
    intro ρ hρ
    rcases Finset.mem_union.1 hρ with h | h <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    · exact hp i
    · exact (isFractionRingDivSurjective F τ (p i)).le.trans (hp i)
  have hCardEqBy_50 : (univImage_4 τ p).card ≤ 2 * g := by
    refine (Finset.card_union_le _ _).trans ?_
    have h₁ := Finset.card_image_le (s := Finset.univ) (f := p)
    have h₂ := Finset.card_image_le (s := Finset.univ) (f := fun i => τ (p i))
    simp only [Finset.card_univ, Fintype.card_fin] at h₁ h₂
    omega
  set Y : Finset F := univImage_4 τ p ∪
    (univImage_4 τ p ×ˢ univImage_4 τ p).image (fun x => x.1 - x.2) ∪
      (Finset.range (g + 1)).image A.coeff ∪ (Finset.range (g + 1)).image B.coeff with hY
  have hCardEqBy_33 : Y.card ≤ 4 * g ^ 2 + 4 * g + 2 := by
    have hD : ((univImage_4 τ p ×ˢ univImage_4 τ p).image fun x : F × F => x.1 - x.2).card ≤
        2 * g * (2 * g) :=
      Finset.card_image_le.trans (Finset.card_product _ _ ▸ Nat.mul_le_mul hCardEqBy_50 hCardEqBy_50)
    have hC (P : F[X]) : ((Finset.range (g + 1)).image P.coeff).card ≤ g + 1 :=
      Finset.card_image_le.trans (Finset.card_range _).le
    calc Y.card ≤ 2 * g + 2 * g * (2 * g) + (g + 1) + (g + 1) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
            (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hCardEqBy_50 hD))
              (hC A))) (hC B))
      _ = 4 * g ^ 2 + 4 * g + 2 := by ring
  have hByIdentity_65 : ∀ y ∈ Y, ht y ≤ 2 * g + 1 := by
    have differentiableOnEqExp : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    intro y hy
    rcases Finset.mem_union.1 hy with hy | hy
    · rcases Finset.mem_union.1 hy with hy | hy
      · rcases Finset.mem_union.1 hy with hy | hy
        · linarith [hByIdentity_312 y hy]
        · obtain ⟨⟨ρ, ρ'⟩, hLe_82, rfl⟩ := Finset.mem_image.1 hy
          obtain ⟨hρ, hLamBound_4⟩ := Finset.mem_product.1 hLe_82
          linarith [subLeLog ρ ρ', hByIdentity_312 ρ hρ, hByIdentity_312 ρ' hLamBound_4]
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
        linarith [hA.2 k]
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
      linarith [hB.2 k]
  obtain ⟨S, hSEqRange, hInfInProof_3⟩ := hBad F Y (2 * g + 1) hByIdentity_65
  have hgood (v : HeightOneSpectrum (𝓞 F)) (hvImpl : v ∉ S) :
      (∀ ρ ∈ univImage_4 τ p, v.valuation F ρ ≤ 1) ∧
      (∀ ρ ∈ univImage_4 τ p, ∀ ρ' ∈ univImage_4 τ p, ρ ≠ ρ' → v.valuation F (ρ - ρ') = 1) ∧
      (∀ k, v.valuation F (A.coeff k) ≤ 1) ∧ ∀ k, v.valuation F (B.coeff k) ≤ 1 := by
    have hunit (y : F) (hy : y ∈ Y) : v.valuation F y ≤ 1 := by
      by_cases h0 : y = 0
      · simp [h0]
      · exact (hInfInProof_3 v hvImpl y hy h0).le
    have hcoeff (P : F[X]) (hP : OpensCondition g P)
        (hmem : ∀ k ≤ g, P.coeff k ∈ Y) (k : ℕ) : v.valuation F (P.coeff k) ≤ 1 := by
      by_cases hk : k ≤ g
      · exact hunit _ (hmem k hk)
      · rw [coeff_eq_zero_of_natDegree_lt (by have := hP.1; omega)]
        simp
    refine ⟨fun ρ hρ => hunit ρ (by rw [hY]; simp [hρ]), fun ρ hρ ρ' hLamBound_4 hNeInProof => ?_,
      hcoeff A hA fun k hk => ?_, hcoeff B hB fun k hk => ?_⟩
    · refine hInfInProof_3 v hvImpl _ ?_ (sub_ne_zero.2 hNeInProof)
      rw [hY]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun x : F × F => x.1 - x.2) (Finset.mk_mem_product hρ hLamBound_4))))
    · rw [hY]
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))))
    · rw [hY]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
  have hzρ (ρ : F) (hρ : ρ ∈ univImage_4 τ p) : z - ρ ≠ 0 :=
    fun h => hz (sub_eq_zero.1 h ▸ hρ)
  have hPowEqPolynomial_2 (i : Fin M) : z - p i ≠ 0 :=
    hzρ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ i)))
  have hL (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ Real.log (Ideal.absNorm v.asIdeal) :=
    Real.log_natCast_nonneg _
  have hDPos : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have hT : {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F z ∨ 1 < v.valuation F (τ z) ∨
      (∃ ρ ∈ univImage_4 τ p, v.valuation F (z - ρ) < 1) ∨
        v.valuation F (evalInProof_4 A B z (τ z)) < 1}.Finite := by
    simp only [Set.ofPred_or]
    exact (heightOneSpectrumLtValuation z).union ((heightOneSpectrumLtValuation _).union
      ((((univImage_4 τ p).finite_toSet.biUnion fun ρ hρ =>
        heightOneSpectrumStrictBound (hzρ ρ hρ)).subset fun v hvImpl => by
          obtain ⟨ρ, hρ, h⟩ := hvImpl
          exact Set.mem_biUnion hρ h).union (heightOneSpectrumStrictBound hLz)))
  set T := hT.toFinset
  have hOneLeMul_2 : {v : HeightOneSpectrum (𝓞 F) |
      1 < v.valuation F z ∨ ∃ ρ ∈ univImage_4 τ p, v.valuation F (z - ρ) < 1} ⊆
      {v | 1 < v.valuation F z ∨ 1 < v.valuation F (τ z) ∨
        (∃ ρ ∈ univImage_4 τ p, v.valuation F (z - ρ) < 1) ∨
          v.valuation F (evalInProof_4 A B z (τ z)) < 1} := by
    rintro v (h | h)
    exacts [Or.inl h, Or.inr (Or.inr (Or.inl h))]
  have hK := hT.subset hOneLeMul_2
  have hlocal : ∀ v ∈ hK.toFinset, v ∉ S → Real.log (Ideal.absNorm v.asIdeal) ≤
      valuationEval τ p A B v z * Real.log (Ideal.absNorm v.asIdeal) := by
    intro v hValueEqZero_23 hvSImpl
    obtain ⟨h1, h2, h3, h4⟩ := hgood v hvSImpl
    exact le_mul_of_one_le_left (hL v) (univImageMemUnionLeft F τ M p A B v z h1 h2 h3 h4
      hpL hsq hz hLz (hK.mem_toFinset.1 hValueEqZero_23))
  have hcountImpl : ∑ v ∈ hK.toFinset, Real.log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        ∑ v ∈ T, valuationEval τ p A B v z * Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← Finset.sum_filter_add_sum_filter_not hK.toFinset (· ∈ S)]
    refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
      (fun v hvImpl => (Finset.mem_filter.1 hvImpl).2) fun v _ _ => hL v) ?_
    refine (Finset.sum_le_sum fun v hvImpl => hlocal v (Finset.mem_filter.1 hvImpl).1
      (Finset.mem_filter.1 hvImpl).2).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
        fun v _ _ => mul_nonneg (valuationEvalNonneg ..) (hL v))
    intro v hvImpl
    exact hT.mem_toFinset.2 (hOneLeMul_2 (hK.mem_toFinset.1 (Finset.mem_filter.1 hvImpl).1))
  have hsplit : ∑ v ∈ T, valuationEval τ p A B v z * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * (heightOneSpectrumValuation_17 z + heightOneSpectrumValuation_17 (τ z) +
        (∑ i, neZeroUnit (z - p i) + neZeroUnit (evalInProof_4 A B z (τ z))) / 2 +
          ∑ ρ ∈ univImage_4 τ p \ Finset.univ.image p, sumInProof_2 (z - ρ)) := by
    simp only [valuationEval, add_mul, div_mul_eq_mul_div, Finset.sum_mul,
      Finset.sum_add_distrib, ← Finset.sum_div]
    rw [Finset.sum_comm (s := T), Finset.sum_comm (s := T),
      valuationEqFinrank_3 fun v h => hT.mem_toFinset.2 (Or.inl h),
      valuationEqFinrank_3 fun v h => hT.mem_toFinset.2 (Or.inr (Or.inl h)),
      logEqFinrank_4 fun v h => hT.mem_toFinset.2 (Or.inr (Or.inr (Or.inr h))),
      Finset.sum_congr rfl fun i _ => logEqFinrank_4 fun v h =>
        hT.mem_toFinset.2 (Or.inr (Or.inr (Or.inl ⟨p i, ?_, h⟩))),
      Finset.sum_congr rfl fun ρ hρ => valuationEqFinrank_2 fun v h =>
        hT.mem_toFinset.2 (Or.inr (Or.inr (Or.inl ⟨ρ, (Finset.mem_sdiff.1 hρ).1, h⟩)))]
    · rw [← Finset.mul_sum, ← Finset.mul_sum]
      ring
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ i))
  have carrierInProof_15 : heightOneSpectrumValuation_17 z + heightOneSpectrumValuation_17 (τ z) +
      (∑ i, neZeroUnit (z - p i) + neZeroUnit (evalInProof_4 A B z (τ z))) / 2 +
        ∑ ρ ∈ univImage_4 τ p \ Finset.univ.image p, sumInProof_2 (z - ρ) ≤
      ht z + ht (τ z) + ((∑ i, ht (z - p i)) + ht (evalInProof_4 A B z (τ z))) / 2 +
        ∑ ρ ∈ univImage_4 τ p \ Finset.univ.image p, ht (z - ρ) := by
    gcongr with i _ ρ hρ
    exacts [unfoldGcongr F z, unfoldGcongr F (τ z),
      (heightLogHeight_7 F _).2 (hPowEqPolynomial_2 i), (heightLogHeight_7 F _).2 hLz,
      unfoldSum_2 F _ (hzρ ρ (Finset.mem_sdiff.1 hρ).1)]
  have hSLeSubmoduleCompletion : logIdeal_2 S ≤ G' g := by
    have hN : ((2 * (4 * g ^ 2 + 4 * g + 2) * (2 * g + 1) : ℕ) : ℝ) ≤ G' g :=
      by exact_mod_cast powBoundInProof_614 hG g
    have hLocGt : (Y.card : ℝ) ≤ 4 * g ^ 2 + 4 * g + 2 := by exact_mod_cast hCardEqBy_33
    push_cast at hN
    nlinarith [hSEqRange, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  calc heightOneSpectrumValuation_12 (univImage_4 τ p) z
      = (∑ v ∈ hK.toFinset, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
        rw [← finsum_mem_eq_finite_toFinset_sum]
        rfl
    _ ≤ (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
          finrank ℚ F * (ht z + ht (τ z) + ((∑ i, ht (z - p i)) +
            ht (evalInProof_4 A B z (τ z))) / 2 +
              ∑ ρ ∈ univImage_4 τ p \ Finset.univ.image p, ht (z - ρ))) / finrank ℚ F := by
        gcongr
        exact hcountImpl.trans (by rw [hsplit]; gcongr)
    _ = logIdeal_2 S + (ht z + ht (τ z) + ((∑ i, ht (z - p i)) +
            ht (evalInProof_4 A B z (τ z))) / 2 +
              ∑ ρ ∈ univImage_4 τ p \ Finset.univ.image p, ht (z - ρ)) := by
        rw [add_div, mul_div_cancel_left₀ _ hDPos.ne', logIdeal_2]
    _ ≤ _ := by linarith

end Corollaries.EffectiveNumberFieldBounds

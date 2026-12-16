module

public import P.DiophantineApplications.EffectiveNumberFieldBounds.CorollariesCondition2
public import P.DiophantineApplications.EffectiveNumberFieldBounds.HeightLogHeight
public import P.DiophantineApplications.EffectiveNumberFieldBounds.LogValuation

@[expose] public section

noncomputable section

namespace Corollaries.EffectiveNumberFieldBounds

open NumberField IsDedekindDomain Module AbcStatement Arithmetic.V.EffectiveForm HeightOneSpectrumIsDedekindDomainTheory

variable {F : Type} [Field F] [NumberField F]

private theorem heightOneSpectrumLtValuation (y : F) :
    {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F y}.Finite :=
  HeightOneSpectrum.Support.finite (𝓞 F) y

private theorem heightOneSpectrumStrictBound {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}.Finite :=
  (heightOneSpectrumLtValuation y⁻¹).subset fun v hvImpl => by
    simp only [Set.mem_ofPred_eq, map_inv₀] at hvImpl ⊢
    exact one_lt_inv₀ ((Valuation.pos_iff _).2 hy) |>.2 hvImpl

private theorem valuationLtOne_96 {v : HeightOneSpectrum (𝓞 F)} {y : F}
    (h : withZeroLog v y ≠ 0) : v.valuation F y < 1 := by
  have hy : v.valuation F y ≠ 0 := fun hy => h (by simp [withZeroLog, hy])
  rw [← WithZero.exp_log hy, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  unfold withZeroLog at h
  omega

private theorem oneLtValuation_5 {v : HeightOneSpectrum (𝓞 F)} {y : F}
    (h : isIntegralAdjoin_3 v y ≠ 0) : 1 < v.valuation F y := by
  have hy : v.valuation F y ≠ 0 := fun hy => h (by simp [isIntegralAdjoin_3, hy])
  rw [← WithZero.exp_log hy, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  unfold isIntegralAdjoin_3 at h
  omega

private theorem logEqFinrank_4 {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, v.valuation F y < 1 → v ∈ T) :
    ∑ v ∈ T, (withZeroLog v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * neZeroUnit y := by
  rw [neZeroUnit, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne')]
  refine (finsum_eq_sum_of_support_subset _ fun v hvImpl => hT v ?_).symm
  exact valuationLtOne_96 (Nat.cast_ne_zero.1 (left_ne_zero_of_mul hvImpl))

private theorem logEqFinrank_6 {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, 1 < v.valuation F y → v ∈ T) :
    ∑ v ∈ T, (isIntegralAdjoin_3 v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * valuationLog y := by
  rw [valuationLog, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne')]
  refine (finsum_eq_sum_of_support_subset _ fun v hvImpl => hT v ?_).symm
  exact oneLtValuation_5 (Nat.cast_ne_zero.1 (left_ne_zero_of_mul hvImpl))

private noncomputable def corollariesInProof_422 {M : ℕ} (v : HeightOneSpectrum (𝓞 F)) (p q : Fin M → F)
    (z w : F) : ℕ :=
  ∑ i, withZeroLog v (z - p i) + isIntegralAdjoin_3 v z + ∑ i, withZeroLog v (w - q i) + isIntegralAdjoin_3 v w

open scoped Classical in
private theorem univLeLogIdeal {M : ℕ} {p q : Fin M → F} (hM : 1 ≤ M)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hgood : ∀ v ∉ S, ValuationCondition_33 v p q) {z w : F}
    (hPowEqPolynomial_2 : ∀ i, z ≠ p i) (hwq : ∀ i, w ≠ q i) (hsq : ∀ i, ∃ r : F, (z - p i) * (w - q i) = r ^ 2) :
    heightOneSpectrumValuation_8 (Finset.univ.image p) (Finset.univ.image q) z w ≤
      ((∑ i, ht (z - p i)) + ht z + (∑ i, ht (w - q i)) + ht w) / 2 + logIdeal_2 S := by
  have hz (i : Fin M) : z - p i ≠ 0 := sub_ne_zero.2 (hPowEqPolynomial_2 i)
  have hw (i : Fin M) : w - q i ≠ 0 := sub_ne_zero.2 (hwq i)
  have hL (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ Real.log (Ideal.absNorm v.asIdeal) :=
    Real.log_natCast_nonneg _
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have hZImpl : {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
      (∃ i, v.valuation F (z - p i) < 1) ∨ ∃ i, v.valuation F (w - q i) < 1}.Finite := by
    simp only [Set.ofPred_or, Set.ofPred_exists]
    exact (heightOneSpectrumLtValuation z).union ((heightOneSpectrumLtValuation w).union
      ((Set.finite_iUnion fun i => heightOneSpectrumStrictBound (hz i)).union
        (Set.finite_iUnion fun i => heightOneSpectrumStrictBound (hw i))))
  set T := hZImpl.toFinset
  have hSubgroupBound : {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
      (∃ a ∈ Finset.univ.image p, v.valuation F (z - a) < 1) ∨
        ∃ b ∈ Finset.univ.image q, v.valuation F (w - b) < 1} ⊆
      {v | 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
        (∃ i, v.valuation F (z - p i) < 1) ∨ ∃ i, v.valuation F (w - q i) < 1} := by
    intro v hvImpl
    simpa only [Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and,
      exists_exists_eq_and] using hvImpl
  have hK := hZImpl.subset hSubgroupBound
  have hlocal : ∀ v ∈ hK.toFinset, v ∉ S →
      Real.log (Ideal.absNorm v.asIdeal) ≤
        (corollariesInProof_422 v p q z w : ℝ) * Real.log (Ideal.absNorm v.asIdeal) / 2 := by
    intro v hValueEqZero_23 hvSImpl
    have h2 : (2 : ℝ) ≤ corollariesInProof_422 v p q z w := by
      exact_mod_cast logValuation F M p q v z w hM (hgood v hvSImpl) hPowEqPolynomial_2 hwq hsq
        (hSubgroupBound (hK.mem_toFinset.1 hValueEqZero_23))
    nlinarith [hL v]
  have hcountImpl : ∑ v ∈ hK.toFinset, Real.log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        (∑ v ∈ T, (corollariesInProof_422 v p q z w : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) / 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not hK.toFinset (· ∈ S), Finset.sum_div]
    refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
      (fun v hvImpl => (Finset.mem_filter.1 hvImpl).2) fun v _ _ => hL v) ?_
    refine (Finset.sum_le_sum fun v hvImpl => hlocal v (Finset.mem_filter.1 hvImpl).1
      (Finset.mem_filter.1 hvImpl).2).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
        fun v _ _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hL v)) zero_le_two)
    intro v hvImpl
    exact hZImpl.mem_toFinset.2 (hSubgroupBound (hK.mem_toFinset.1 (Finset.mem_filter.1 hvImpl).1))
  have hsplit : ∑ v ∈ T, (corollariesInProof_422 v p q z w : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * (∑ i, neZeroUnit (z - p i) + valuationLog z + ∑ i, neZeroUnit (w - q i) +
        valuationLog w) := by
    simp only [corollariesInProof_422, Nat.cast_add, Nat.cast_sum, add_mul, Finset.sum_mul,
      Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := T), Finset.sum_comm (s := T), mul_add, mul_add, mul_add,
      Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ => logEqFinrank_4 fun v h => ?_)
      (logEqFinrank_6 fun v h => ?_))
      (Finset.sum_congr rfl fun i _ => logEqFinrank_4 fun v h => ?_))
      (logEqFinrank_6 fun v h => ?_)
    exacts [hZImpl.mem_toFinset.2 (Or.inr (Or.inr (Or.inl ⟨i, h⟩))), hZImpl.mem_toFinset.2 (Or.inl h),
      hZImpl.mem_toFinset.2 (Or.inr (Or.inr (Or.inr ⟨i, h⟩))), hZImpl.mem_toFinset.2 (Or.inr (Or.inl h))]
  have hzeroImpl : ∑ i, neZeroUnit (z - p i) + valuationLog z + ∑ i, neZeroUnit (w - q i) +
      valuationLog w ≤ ∑ i, ht (z - p i) + ht z + ∑ i, ht (w - q i) + ht w := by
    gcongr with i _ i _
    exacts [(heightLogHeight_7 F _).2 (hz i), (heightLogHeight_7 F z).1,
      (heightLogHeight_7 F _).2 (hw i), (heightLogHeight_7 F w).1]
  have hmul := mul_le_mul_of_nonneg_left hzeroImpl hd.le
  calc heightOneSpectrumValuation_8 (Finset.univ.image p) (Finset.univ.image q) z w
      = (∑ v ∈ hK.toFinset, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
        rw [← finsum_mem_eq_finite_toFinset_sum]
        rfl
    _ ≤ (finrank ℚ F * ((∑ i, ht (z - p i) + ht z + ∑ i, ht (w - q i) + ht w) / 2) +
          ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
        gcongr
        linarith
    _ = _ := by
        rw [add_div, mul_div_cancel_left₀ _ hd.ne', logIdeal_2]

private theorem powLeMul_70 (g : ℕ) :
    2 * (2 * g + 2 * g ^ 2) * (2 * g + 1) ≤ 1000 * g * g * g := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp
  · nlinarith [Nat.mul_le_mul hg hg]

open scoped Classical in
theorem liftCondition_170 : LiftCondition_177 := by
  intro G G' hG hBad g F _ _ M p q hM hMg hp hq hpg hEvalIdeal z w hPowEqPolynomial_2 hwq hsq
  set Y : Finset F := Finset.univ.image p ∪ Finset.univ.image q ∪
    Finset.univ.image (fun ijImpl : Fin M × Fin M => p ijImpl.1 - p ijImpl.2) ∪
    Finset.univ.image (fun ijImpl : Fin M × Fin M => q ijImpl.1 - q ijImpl.2) with hY
  have differentiableOnEqExp : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
  have hFinrankIdentity : ∀ y ∈ Y, ht y ≤ 2 * g + 1 := by
    intro y hy
    simp only [hY, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.exists] at hy
    rcases hy with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩
    · linarith [hpg i, valueNonneg_2 (p i)]
    · linarith [hEvalIdeal i, valueNonneg_2 (q i)]
    · linarith [subLeLog (p i) (p j), hpg i, hpg j]
    · linarith [subLeLog (q i) (q j), hEvalIdeal i, hEvalIdeal j]
  obtain ⟨S, hS, hunit⟩ := hBad F Y (2 * g + 1) hFinrankIdentity
  have hvalImpl {y : F} (hy : y ∈ Y) {v : HeightOneSpectrum (𝓞 F)} (hvImpl : v ∉ S) :
      v.valuation F y ≤ 1 := by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    · exact (hunit v hvImpl y hy hy0).le
  have hsep : ∀ v ∉ S, ValuationCondition_33 v p q := fun v hvImpl =>
    ⟨fun i => hvalImpl (by simp [hY]) hvImpl, fun i => hvalImpl (by simp [hY]) hvImpl,
      fun i j hij => hunit v hvImpl _ (by simp only [hY, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, Prod.exists]; exact Or.inl (Or.inr ⟨i, j, rfl⟩))
        (sub_ne_zero.2 (hp.ne hij)),
      fun i j hij => hunit v hvImpl _ (by simp only [hY, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, Prod.exists]; exact Or.inr ⟨i, j, rfl⟩)
        (sub_ne_zero.2 (hq.ne hij))⟩
  have hcard : Y.card ≤ 2 * g + 2 * g ^ 2 := by
    have h1 := Finset.card_union_le (Finset.univ.image p ∪ Finset.univ.image q ∪
      Finset.univ.image (fun ijImpl : Fin M × Fin M => p ijImpl.1 - p ijImpl.2))
      (Finset.univ.image (fun ijImpl : Fin M × Fin M => q ijImpl.1 - q ijImpl.2))
    have h2 := Finset.card_union_le (Finset.univ.image p ∪ Finset.univ.image q)
      (Finset.univ.image (fun ijImpl : Fin M × Fin M => p ijImpl.1 - p ijImpl.2))
    have h3 := Finset.card_union_le (Finset.univ.image p) (Finset.univ.image q)
    have hp' := (Finset.card_image_le (s := Finset.univ) (f := p)).trans_eq (Finset.card_fin M)
    have hq' := (Finset.card_image_le (s := Finset.univ) (f := q)).trans_eq (Finset.card_fin M)
    have hpp : (Finset.univ.image fun ijImpl : Fin M × Fin M => p ijImpl.1 - p ijImpl.2).card ≤ M * M :=
      Finset.card_image_le.trans (by simp)
    have hqqImpl : (Finset.univ.image fun ijImpl : Fin M × Fin M => q ijImpl.1 - q ijImpl.2).card ≤ M * M :=
      Finset.card_image_le.trans (by simp)
    have hMulEqOne_2 : M * M ≤ g ^ 2 := by nlinarith
    rw [hY]
    omega
  have hG' : 2 * (2 * g + 2 * g ^ 2) * (2 * g + 1) ≤ G' g := by
    have h2 := hG.1.powBoundInProof_7 g
    have hg2 : g ≤ G^[2] g := hG.1.bLePow 2 g
    have h3 := hG.1.mulLeMax h2 hg2
    have h4 := hG.1.mulLeMax h3 (hG.1.bLePow 3 g)
    have h5 := hG.1.mulLeMax h4 (hG.1.bLePow 4 g)
    exact (powLeMul_70 g).trans (hG.le h5 (by norm_num))
  have hSLeSubmoduleCompletion : logIdeal_2 S ≤ G' g := by
    refine hS.trans (le_trans ?_ (Nat.cast_le.2 hG'))
    push_cast
    gcongr
    exact_mod_cast hcard
  exact (univLeLogIdeal hM S hsep hPowEqPolynomial_2 hwq hsq).trans (by linarith)

end Corollaries.EffectiveNumberFieldBounds

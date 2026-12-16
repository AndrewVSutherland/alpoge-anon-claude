module

public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.IccLog
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.IntegrableOnGtLog
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.ExpLeIoi
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.IoiLeRange

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace ArtinLSeries.IoiMeasurableSetIoiTheory

open LocalResolutionData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem indexDistinct_2 (E : LocalResolutionData L) {a₀ : ℝ} (ha : 0 < a₀) {g : (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    {c : LocalResolutionData.MvPolynomialSubringCondition L} {s : (L ≃ₐ[ℚ] L) → Finset ℝ}
    (hg0 : ∀ σ u, 0 ≤ g σ u) (hgn : ∀ σ u, g σ u ≤ n)
    (hsupp : ∀ σ u, g σ u ≠ 0 →
      E.g.β < a₀ * Real.exp (-u) ∧ a₀ * Real.exp (-u) ≤ E.expInProof_12 (E.intermediateFieldAlgebraicClosure - E.m₁))
    (hs : ∀ σ, (s σ).card ≤ J)
    (hMinStrictBound : ∀ σ u u', (∀ v ∈ s σ, v < min u u' ∨ max u u' < v) → g σ u = g σ u')
    (hgood : ∀ σ j, j < E.intermediateFieldAlgebraicClosure →
      (∀ v ∈ s σ, v < Real.log (a₀ / (E.expInProof_12 j * Real.exp E.localResolutionData_2)) ∨ Real.log (a₀ / E.expInProof_12 j) < v) →
      ∀ μ ∈ E.framePre_2 j, g σ (Real.log (a₀ / μ)) = c σ j)
    (Z U : ℝ) :
    a₀ * iccLog_3 E.P E.frameInProof Z U g -
        8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * E.expInProof_12 (E.intermediateFieldAlgebraicClosure - E.m₁) / E.P *
          ((J + 1) * E.localResolutionData_2 + 1 / ((E.N₁ : ℝ) - 1)) ≤
      E.CardZModCondition c := by
  classical
  have hgB : ∀ σ u, |g σ u| ≤ n := fun σ u => by rw [abs_of_nonneg (hg0 σ u)]; exact hgn σ u
  set R := (Finset.Icc 1 ⌊Z⌋₊).filter (fun k => (E.P : ℝ) ^ k ≤ Z) with hR
  set C : ℝ := (J + 1) * E.localResolutionData_2 + 1 / ((E.N₁ : ℝ) - 1) with hC
  set hMulIdentity_67 : ℝ := E.expInProof_12 (E.intermediateFieldAlgebraicClosure - E.m₁) with hμt
  set T : ℕ → (L ≃ₐ[ℚ] L) → ℕ → ℝ := fun k τ j =>
    if j + k * E.m₁ < E.intermediateFieldAlgebraicClosure then E.localResolutionData_2 * E.expInProof_12 j * (c (E.frameInProof ^ k * τ) j : ℝ) * c τ (j + k * E.m₁) else 0
    with hT
  have hN1 : (1 : ℝ) ≤ (E.N₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.hLe_11
    linarith
  have hMulNonnegIdentity_5 : 0 ≤ E.localResolutionData_2 := mul_nonneg (by linarith) E.g.hValuePos_2.le
  have hC0Impl : 0 ≤ C := add_nonneg (mul_nonneg (by positivity) hMulNonnegIdentity_5) (by positivity)
  have hMulPosIdentity_13 : 0 ≤ hMulIdentity_67 := (mul_pos E.g.hValuePos (Real.exp_pos _)).le
  have hT0Impl : ∀ k τ j, 0 ≤ T k τ j := by
    intro k τ j
    simp only [hT]
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg hMulNonnegIdentity_5 (mul_pos E.g.hValuePos (Real.exp_pos _)).le)
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    · exact le_rfl
  have ncardInProof_6 : (5 : ℝ) ≤ E.P := by exact_mod_cast E.mBound
  have step1Impl : a₀ * iccLog_3 E.P E.frameInProof Z U g ≤ ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L,
      ∫ μ in Set.Ioi 0, g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g (E.frameInProof ^ k * τ) (Real.log (a₀ / μ)) := by
    unfold iccLog_3
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    exact expLeIoi (U := U) ha
      (h := fun u => g τ (u - k * Real.log E.P) * g (E.frameInProof ^ k * τ) u)
      (fun u => mul_nonneg (hg0 _ _) (hg0 _ _))
      (integrableOnGtLog_5 (b := k * Real.log E.P) ha E.g.hValuePos (hMinStrictBound τ)
        (hMinStrictBound (E.frameInProof ^ k * τ)) (hgB τ) (hgB _) (hsupp _))
  have step2Impl : ∀ k ∈ R, ∀ τ : L ≃ₐ[ℚ] L,
      ∫ μ in Set.Ioi 0, g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g (E.frameInProof ^ k * τ) (Real.log (a₀ / μ)) ≤
        ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, T k τ j + 4 * (n : ℝ) ^ 2 * hMulIdentity_67 * C * ((E.P : ℝ)⁻¹) ^ k := by
    intro k hk τ
    have hk1Impl : 1 ≤ k := (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).1
    have := ioiLeRange_3 E ha (c := c) hg0 hgn hsupp hs hMinStrictBound hgood hk1Impl τ
    refine this.trans (le_of_eq ?_)
    rw [← Finset.sum_filter, div_eq_mul_inv, ← inv_pow]
    ring
  have step3 : ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, T k τ j ≤ E.CardZModCondition c := by
    have hIdx : E.CardZModCondition c = ∑ k ∈ Finset.Icc 1 E.intermediateFieldAlgebraicClosure, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, T k τ j := by
      unfold CardZModCondition
      simp only [Finset.sum_filter]
      calc _ = ∑ τ : L ≃ₐ[ℚ] L, ∑ k ∈ Finset.Icc 1 E.intermediateFieldAlgebraicClosure, ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, T k τ j :=
            Finset.sum_congr rfl fun τ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hIdx]
    calc ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, T k τ j
        ≤ ∑ k ∈ R ∪ Finset.Icc 1 E.intermediateFieldAlgebraicClosure, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, T k τ j :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun k _ _ =>
            Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun j _ => hT0Impl k τ j
      _ = ∑ k ∈ Finset.Icc 1 E.intermediateFieldAlgebraicClosure, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, T k τ j := by
          refine (Finset.sum_subset Finset.subset_union_right fun k hk hk' => ?_).symm
          have hk1Impl : 1 ≤ k := by
            rcases Finset.mem_union.1 hk with hk | hk
            · exact (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).1
            · exact (Finset.mem_Icc.1 hk).1
          have hKBound : E.intermediateFieldAlgebraicClosure < k := by
            by_contra hle
            exact hk' (Finset.mem_Icc.2 ⟨hk1Impl, not_lt.1 hle⟩)
          refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun j _ => ?_
          simp only [hT]
          have : k ≤ k * E.m₁ := Nat.le_mul_of_pos_right k E.hOneBound_2
          rw [if_neg (by omega)]
  have step4 : ∑ k ∈ R, ∑ sumLeSum : L ≃ₐ[ℚ] L, 4 * (n : ℝ) ^ 2 * hMulIdentity_67 * C * ((E.P : ℝ)⁻¹) ^ k ≤
      8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * hMulIdentity_67 / E.P * C := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    set r : ℝ := (E.P : ℝ)⁻¹ with hr
    have hr0 : 0 ≤ r := inv_nonneg.2 (by linarith)
    have hRLePow : r ≤ 1 / 5 := by rw [hr, one_div]; exact inv_anti₀ (by norm_num) ncardInProof_6
    have hExpIdentity_4 : ∑ k ∈ R, r ^ k ≤ 2 * r := by
      calc ∑ k ∈ R, r ^ k ≤ ∑ k ∈ Finset.Ico 1 (⌊Z⌋₊ + 1), r ^ k := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => pow_nonneg hr0 k
            intro k hk
            have := Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1
            exact Finset.mem_Ico.2 ⟨this.1, Nat.lt_succ_of_le this.2⟩
        _ ≤ r ^ 1 / (1 - r) := geom_sum_Ico_le_of_lt_one hr0 (by linarith)
        _ ≤ 2 * r := by
            rw [pow_one, div_le_iff₀ (by linarith)]
            nlinarith
    have hK0 : 0 ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (4 * (n : ℝ) ^ 2 * hMulIdentity_67 * C) := by positivity
    rw [← mul_assoc]
    calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (4 * (n : ℝ) ^ 2 * hMulIdentity_67 * C) * ∑ k ∈ R, r ^ k
        ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (4 * (n : ℝ) ^ 2 * hMulIdentity_67 * C) * (2 * r) :=
          mul_le_mul_of_nonneg_left hExpIdentity_4 hK0
      _ = 8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * hMulIdentity_67 / E.P * C := by
          rw [hr, div_eq_mul_inv]
          ring
  have total : a₀ * iccLog_3 E.P E.frameInProof Z U g ≤ E.CardZModCondition c +
      8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * hMulIdentity_67 / E.P * C := by
    refine step1Impl.trans ?_
    calc ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L, ∫ μ in Set.Ioi 0,
          g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g (E.frameInProof ^ k * τ) (Real.log (a₀ / μ))
        ≤ ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L,
            (∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, T k τ j + 4 * (n : ℝ) ^ 2 * hMulIdentity_67 * C * ((E.P : ℝ)⁻¹) ^ k) :=
          Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun τ _ => step2Impl k hk τ
      _ = ∑ k ∈ R, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, T k τ j +
            ∑ k ∈ R, ∑ sumLeSum : L ≃ₐ[ℚ] L, 4 * (n : ℝ) ^ 2 * hMulIdentity_67 * C * ((E.P : ℝ)⁻¹) ^ k := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_add_distrib
      _ ≤ _ := add_le_add step3 step4
  linarith [total]

end ArtinLSeries.IoiMeasurableSetIoiTheory

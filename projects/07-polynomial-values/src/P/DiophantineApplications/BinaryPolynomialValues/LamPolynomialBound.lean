module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues
open MvPolynomial
open scoped Polynomial

namespace ContinuousAevalIsMinOnIffTheory

theorem cardGtNeZero {f : BinaryPolynomial} {lam μ : ℚ} (h : PosTopCardEventuallyCurryIffData f lam μ) : cardGt_3 f lam μ ≠ 0 := by
  obtain ⟨m, hm, hw⟩ := h.2
  intro h0
  have hc : (cardGt_3 f lam μ).coeff (m 0) = f.coeff m := by
    unfold cardGt_3
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
    · simp
    · intro m' hm' hNeInProof
      rw [Polynomial.coeff_monomial, ite_eq_right_iff]
      intro h0Impl
      refine absurd ?_ hNeInProof
      have h1 : m' 1 = m 1 := by
        have hw' := (Finset.mem_filter.1 hm').2.trans hw.symm
        unfold wt at hw'
        rw [h0Impl] at hw'
        exact_mod_cast add_left_cancel hw'
      ext i
      fin_cases i
      · exact h0Impl
      · exact h1
    · intro hnot
      exact absurd (Finset.mem_filter.2 ⟨hm, hw⟩) hnot
  rw [h0, Polynomial.coeff_zero] at hc
  exact (MvPolynomial.mem_support_iff.1 hm) hc.symm

theorem supportIdentity_17 (f : BinaryPolynomial) (z : ℚ × ℚ) :
    ((ev f z : ℚ) : ℝ) = aeval ![(z.1 : ℝ), (z.2 : ℝ)] f := by
  have hx : (![(z.1 : ℝ), (z.2 : ℝ)] : Fin 2 → ℝ) = algebraMap ℚ ℝ ∘ ![z.1, z.2] := by
    ext i
    fin_cases i <;> simp
  rw [hx, MvPolynomial.aeval_algebraMap_apply, eq_ratCast, ev, MvPolynomial.aeval_eq_eval₂Hom,
    Algebra.algebraMap_self]
  rfl

theorem polynomialBound_54 (E : ℚ[X]) (hE : E ≠ 0) (κ A : ℝ) (hκ : 0 < κ) :
    ∃ e : ℝ, 0 < e ∧ ∀ w : ℝ, κ ≤ w → w ≤ A →
      (∀ a : ℝ, 0 < a → 0 < (E.map (algebraMap ℚ ℝ)).rootMultiplicity a → κ ≤ |w - a|) →
        e ≤ |Polynomial.aeval w E| := by
  set T : Set ℝ := ⋂ a : ℝ, ⋂ (_ : 0 < a),
    ⋂ (_ : 0 < (E.map (algebraMap ℚ ℝ)).rootMultiplicity a), {w | κ ≤ |w - a|} with hT
  have isPreconnectedInProof_12 : IsClosed T :=
    isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.sub continuous_const).abs
  have hK : IsCompact (Set.Icc κ A ∩ T) := isCompact_Icc.inter_right isPreconnectedInProof_12
  have hmem : ∀ w : ℝ, κ ≤ w → w ≤ A →
      (∀ a : ℝ, 0 < a → 0 < (E.map (algebraMap ℚ ℝ)).rootMultiplicity a → κ ≤ |w - a|) →
        w ∈ Set.Icc κ A ∩ T := fun w h1 h2 h3 =>
    ⟨⟨h1, h2⟩, Set.mem_iInter.2 fun a => Set.mem_iInter.2 fun ha => Set.mem_iInter.2 fun hm =>
      h3 a ha hm⟩
  have hNeInProof : ∀ w ∈ Set.Icc κ A ∩ T, Polynomial.aeval w E ≠ 0 := by
    intro w hw h0
    have oneLeExpExp : (E.map (algebraMap ℚ ℝ)).IsRoot w := by
      rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
      exact h0
    have hpos : 0 < (E.map (algebraMap ℚ ℝ)).rootMultiplicity w :=
      (Polynomial.rootMultiplicity_pos (Polynomial.map_ne_zero hE)).2 oneLeExpExp
    have hd := Set.mem_iInter.1 (Set.mem_iInter.1 (Set.mem_iInter.1 hw.2 w)
      (hκ.trans_le hw.1.1)) hpos
    simp only [sub_self, abs_zero, Set.mem_ofPred_eq] at hd
    linarith
  rcases (Set.Icc κ A ∩ T).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun w h1 h2 h3 => ?_⟩
    have := hmem w h1 h2 h3
    rw [h] at this
    exact absurd this (Set.notMem_empty w)
  · have hcont : Continuous fun w : ℝ => |Polynomial.aeval w E| :=
      (Polynomial.continuous_aeval E).abs
    obtain ⟨w₀, hw₀, hminImpl⟩ := hK.exists_isMinOn h hcont.continuousOn
    refine ⟨|Polynomial.aeval w₀ E|, abs_pos.2 (hNeInProof w₀ hw₀), fun w h1 h2 h3 => ?_⟩
    exact isMinOn_iff.1 hminImpl w (hmem w h1 h2 h3)

theorem sizeLePow_6 {lam μ A u v : ℝ} {i j : ℕ} (hw : i * lam + j ≤ μ) (hvImpl : 1 ≤ v) (hu0 : 0 ≤ u)
    (hu : u ≤ A * v ^ lam) : u ^ i * v ^ j ≤ max 1 A ^ i * v ^ μ := by
  have hv0Impl : 0 < v := one_pos.trans_le hvImpl
  have hvl : 0 ≤ v ^ lam := Real.rpow_nonneg hv0Impl.le _
  have hu' : u ≤ max 1 A * v ^ lam := hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hvl)
  have hM : 0 ≤ max 1 A ^ i := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  calc u ^ i * v ^ j ≤ (max 1 A * v ^ lam) ^ i * v ^ j :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu0 hu' i) (pow_nonneg hv0Impl.le _)
    _ = max 1 A ^ i * v ^ (lam * i + j) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hv0Impl.le, Real.rpow_add hv0Impl, Real.rpow_natCast]
        ring
    _ ≤ max 1 A ^ i * v ^ μ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hvImpl (by linarith)) hM

end ContinuousAevalIsMinOnIffTheory

open ContinuousAevalIsMinOnIffTheory in
theorem lamPolynomialBound : ArithmeticDeductionCondition_4 := by
  intro orderTopInProof_2 f lam μ κ A htop hlam hκ
  obtain ⟨e, he, hE⟩ := polynomialBound_54 (cardGt_3 f lam μ) (cardGtNeZero htop) κ A hκ
  obtain ⟨c, hc1, hc⟩ := orderTopInProof_2 f lam μ A (e / 2) htop.1 (by positivity)
  set M : ℝ := max 1 A ^ f.degreeOf 0 with hM
  have hM1 : 1 ≤ M := one_le_pow₀ (le_max_left _ _)
  obtain ⟨q, hq0Impl, hq⟩ := exists_rat_btwn (show (0 : ℝ) < e / (2 * M) by positivity)
  refine ⟨c, by linarith, q, by exact_mod_cast hq0Impl, ?_⟩
  intro z hz m hm
  suffices h : (q : ℝ) * (|(z.1 : ℝ)| ^ m 0 * |(z.2 : ℝ)| ^ m 1) ≤ |((ev f z : ℚ) : ℝ)| by
    exact_mod_cast h
  obtain ⟨⟨hu0, hMem_23, hcvImpl⟩, hnot⟩ := hz
  set U : ℝ := (z.1 : ℝ) with hU
  set V : ℝ := (z.2 : ℝ) with hV
  have hU0Impl : 0 < U := by rw [hU]; exact_mod_cast hu0
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  have hVl : 0 < V ^ (lam : ℝ) := Real.rpow_pos_of_pos hV0 _
  have hPowEqRpowPosOfPos_6 : 0 < V ^ (μ : ℝ) := Real.rpow_pos_of_pos hV0 _
  have hULeLam : κ * V ^ (lam : ℝ) < U := by
    by_contra h
    exact hnot (Or.inl ⟨hu0, not_lt.1 h, hcvImpl⟩)
  have hLamEqBy : ∀ a : ℝ, 0 < a → 0 < finInf f lam μ a →
      κ * V ^ (lam : ℝ) < |U - a * V ^ (lam : ℝ)| := by
    intro a ha charZeroSubEqZero
    by_contra h
    exact hnot (Or.inr ⟨a, ha, charZeroSubEqZero, not_lt.1 h, hcvImpl⟩)
  set w : ℝ := U / V ^ (lam : ℝ) with hw
  have hw1 : κ ≤ w := (le_div_iff₀ hVl).2 hULeLam.le
  have hw2Impl : w ≤ A := (div_le_iff₀ hVl).2 hMem_23
  have hPowIdentity_11 : ∀ a : ℝ, 0 < a →
      0 < ((cardGt_3 f lam μ).map (algebraMap ℚ ℝ)).rootMultiplicity a → κ ≤ |w - a| := by
    intro a ha charZeroSubEqZero
    have heq : w - a = (U - a * V ^ (lam : ℝ)) / V ^ (lam : ℝ) := by
      rw [hw]
      field_simp
    rw [heq, abs_div, abs_of_pos hVl, le_div_iff₀ hVl]
    exact (hLamEqBy a ha charZeroSubEqZero).le
  have padicValNatInProof_3 := hE w hw1 hw2Impl hPowIdentity_11
  have happ := hc U V (by rw [abs_of_pos hU0Impl]; exact hMem_23) hcvImpl
  have hlowImpl : e / 2 * V ^ (μ : ℝ) ≤ |aeval ![U, V] f| := by
    have h1 : V ^ (μ : ℝ) * e ≤ |V ^ (μ : ℝ) * Polynomial.aeval w (cardGt_3 f lam μ)| := by
      rw [abs_mul, abs_of_pos hPowEqRpowPosOfPos_6]
      exact mul_le_mul_of_nonneg_left padicValNatInProof_3 hPowEqRpowPosOfPos_6.le
    have h2 := abs_sub_abs_le_abs_sub (V ^ (μ : ℝ) * Polynomial.aeval w (cardGt_3 f lam μ))
      (aeval ![U, V] f)
    rw [abs_sub_comm] at h2
    linarith
  have hwt : (m 0 : ℝ) * lam + m 1 ≤ μ := by
    have h := (Rat.cast_le (K := ℝ)).2 (htop.1 m hm)
    push_cast [wt] at h
    exact h
  have hmonImpl : U ^ m 0 * V ^ m 1 ≤ M * V ^ (μ : ℝ) :=
    (sizeLePow_6 hwt hV1 hU0Impl.le hMem_23).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (le_max_left _ _) (monomial_le_degreeOf 0 hm)) hPowEqRpowPosOfPos_6.le)
  have hq' : (q : ℝ) * M ≤ e / 2 := by
    have := mul_le_mul_of_nonneg_right hq.le (zero_le_one.trans hM1)
    rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ (by positivity : M ≠ 0)] at this
  rw [supportIdentity_17, abs_of_pos hU0Impl, abs_of_pos hV0]
  calc (q : ℝ) * (U ^ m 0 * V ^ m 1) ≤ q * (M * V ^ (μ : ℝ)) :=
        mul_le_mul_of_nonneg_left hmonImpl (by exact_mod_cast hq0Impl.le)
    _ = (q * M) * V ^ (μ : ℝ) := by ring
    _ ≤ e / 2 * V ^ (μ : ℝ) := mul_le_mul_of_nonneg_right hq' hPowEqRpowPosOfPos_6.le
    _ ≤ |aeval ![U, V] f| := hlowImpl

end Arithmetic.Deduction.BinaryValues

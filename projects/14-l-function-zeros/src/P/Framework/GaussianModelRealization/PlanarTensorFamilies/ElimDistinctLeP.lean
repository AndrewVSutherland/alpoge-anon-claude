module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.EvalIffLeZMod
public import P.Framework.GaussianModelRealization.FlatEvaluations.MatrixGeneralLinearGroup
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.FlatEvaluationAsymptotics

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open FlatHyperfilterLeAtTopTheory

variable {F : Flat} {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {b ε δ : ℝ}

private theorem evalIffEqZero_2 (hF : F.IsPositivelyHomogeneous) (hδ : 0 ≤ δ) (Ξ j : ℕ) :
    ((cMFieldProperties F I x b ε Ξ j).evalIff δ).mvPolynomialInProof_4 F = 0 := by
  rw [evalIffEqMvPolynomial F hF hδ, recInlIdentity, mvPolynomialIdentity_114]; ring

private theorem evalIffNeZero (F : Flat) (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) (b ε δ : ℝ)
    (Ξ j : ℕ) [Nonempty (UniformDyadicSample I j)] {u : mvPolynomialMatrix (UniformDyadicSample I j)} (hu : ∃ ω, u.T ω ≠ 0)
    (s : ℝ) :
    (evalEqZero s ((cMFieldProperties F I x b ε Ξ j).evalIff δ) u).T ≠ 0 :=
  recInlNeZero ((cMFieldProperties_2 I j x).evalIff (Ξ * (1 + ε))) _ (δ := 1) (h := ε) (valueNeZero_76 x) hu s

private theorem evalIffBound_4 (hF : F.IsPositivelyHomogeneous) (hδ : 0 ≤ δ) (b ε : ℝ) (Ξ : ℕ) {j : ℕ}
    [Nonempty (UniformDyadicSample I j)] (s a : ℝ) :
    (evalEqZero s ((cMFieldProperties F I x b ε Ξ j).evalIff δ) ((cMFieldProperties_2 I j x).evalIff a)).zMod_7 F ≤
      (evalEqZero s (mvPolynomialMatrix.subInProof_9 _) ((cMFieldProperties_2 I j x).evalIff a)).zMod_7 F := by
  have hu : ∃ ω, ((cMFieldProperties_2 I j x).evalIff a).T ω ≠ 0 := valueNeZero_76 x
  have h := zModBound_11 F s (evalIffNeZero F I x b ε δ Ξ j hu s) hu
    (evalIffNeZero F I x b ε δ Ξ j valueNeZero_43 0)
  rwa [evalIffEqZero_2 hF hδ, add_zero] at h

theorem evalIffEqZero (hF : F.IsPositivelyHomogeneous) (hδ : 0 ≤ δ) (Ξ : ℕ) {j : ℕ} (hj : #I ≤ j) :
    ((cMFieldProperties F I x b ε Ξ j).evalIff δ).mvPolynomialInProof_4 F = 0 := evalIffEqZero_2 hF hδ Ξ j

theorem idealMembershipLeAdd (hε : 0 ≤ ε) (Ξ : ℕ) :
    ∀ᶠ j in atTop, (cMFieldProperties F I x b ε Ξ j).idealMembership ≤ 2 + ε := by
  filter_upwards [(tendstoGtEvalIff I x (a := Ξ * (1 + ε)) (by positivity)).eventually_lt_const
    one_pos, eventually_ge_atTop #I] with j hj hI
  have := UniformDyadicSample.nonempty_of_isPushforward hI
  exact (idealMembershipBound_2 _ _ zero_le_one hε).trans (by linarith)

private theorem zModLeEvalIff (hF : F.IsPositivelyHomogeneous) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {Ξ j : ℕ}
    [Nonempty (UniformDyadicSample I j)] :
    (evalEqZero 1 (cMFieldProperties F I x b ε Ξ j) (mvPolynomialMatrix.subInProof_9 _)).zMod_7 F ≤
      (evalEqZero 1 ((cMFieldProperties F I x b ε Ξ j).evalIff δ) (mvPolynomialMatrix.subInProof_9 _)).zMod_7 F := by
  have hc := evalIffBound_3 F (evalIffNeZero F I x b ε δ Ξ j valueNeZero_43 0) 0 1 1 1
    ⟨hδ.1.le, hδ.2⟩
  have hs := evalIffEqZMod F hF 1 hδ.1.le (cMFieldProperties F I x b ε Ξ j) (mvPolynomialMatrix.subInProof_9 _)
  have h0 := evalIffEqZero_2 (F := F) (I := I) (x := x) (b := b) (ε := ε) hF hδ.1.le Ξ j
  simp only [mvPolynomialMatrix.mvPolynomialInProof_4, evalIffIdentity_6, mul_one, mul_zero, zero_add, sub_mul, one_mul,
    sub_add_cancel] at hc hs h0
  nlinarith [hδ.1]

theorem elimDistinctLeEvalIff (hF : F.IsPositivelyHomogeneous) (hx : TagCondition I x) (hσ : 0 < valuationBound_22 I x) (hvImpl : FlatTendstoElimDistinctUltrafilter F I x)
    (hε : 0 < ε) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {p : ℝ}
    (hp : p < (1 - gaussianRealReal_2 (valuationBound_22 I x) b) ^ (1 + ε)) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (elimDistinct : Filter ℕ),
      p ≤ (evalEqZero 1 ((cMFieldProperties F I x b ε Ξ j).evalIff δ) (mvPolynomialMatrix.subInProof_9 _)).ex F 1 := by
  rcases le_or_gt p 0 with hp0 | hp0
  · exact .of_forall fun Ξ => .of_forall fun j => hp0.trans (kroneckerMapTraceEnd.valueNonneg_16 _ _ _)
  have hq : 0 < 1 - gaussianRealReal_2 (valuationBound_22 I x) b := sub_pos.2 (oneStrictBound_10 hσ b)
  have hl : Real.log p / (1 + ε) < Real.log (1 - gaussianRealReal_2 (valuationBound_22 I x) b) := by
    rw [div_lt_iff₀ (by linarith), mul_comm, ← Real.log_rpow hq]
    exact Real.log_lt_log hp0 hp
  obtain ⟨t, ht1Impl, ht2Impl⟩ := exists_between hl
  rw [div_lt_iff₀ (by linarith)] at ht1Impl
  filter_upwards [elimDistinctLeZMod hF hx.1.1 hσ hvImpl hε (Real.exp_pos t)
    ((Real.lt_log_iff_exp_lt hq).1 ht2Impl) (m := Real.log p) (by rw [Real.log_exp]; linarith)]
    with Ξ powerSeriesCoeff_13
  filter_upwards [powerSeriesCoeff_13, valuationBoundFilter I] with j hj hNeInProof
  rw [expIdentity_7 F (evalIffNeZero F I x b ε δ Ξ j valueNeZero_43 1), div_one, ← Real.exp_log hp0]
  exact Real.exp_le_exp.2 (hj.trans (zModLeEvalIff hF hδ))

private theorem elimDistinctLeM (hF : F.IsPositivelyHomogeneous) (hx : x.IsFinitelySupportedFiltration) (hσ : 0 < valuationBound_22 I x) (hvImpl : FlatTendstoElimDistinctUltrafilter F I x)
    (hε : 0 < ε) (hδ : 0 < δ) {y m : ℝ} (hy0 : 0 ≤ y) (hm : y * b < m) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (elimDistinct : Filter ℕ),
      (evalEqZero δ ((cMFieldProperties F I x b ε Ξ j).evalIff δ) ((cMFieldProperties_2 I j x).evalIff y)).zMod_7 F ≤ m := by
  obtain ⟨C, hC⟩ := atTopLeLog (b := b) hF hx hσ hvImpl hε
  set η := (m - y * b) / 2 with hη
  have hValueNonneg_21 : 0 < η := by linarith
  have hg :
      Tendsto (fun Ξ : ℕ => y * (Real.log Ξ / Ξ + C / ε * (Ξ : ℝ)⁻¹)) atTop (𝓝 0) :=
    by
    have h1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa using (h1.add (tendsto_inv_atTop_nhds_zero_nat.const_mul (C / ε))).const_mul y
  have hlowImpl := (tendstoGtEvalIff_2 (I := I) hF hx hvImpl hδ le_rfl).eventually
    (gt_mem_nhds (show δ * ((0 : ℝ) ^ 2 * valuationBound_22 I x ^ 2 / 2) < η by simpa using hValueNonneg_21))
  filter_upwards [hC, hg.eventually_lt_const hValueNonneg_21, eventually_ge_atTop ⌈y / (δ * ε)⌉₊,
    eventually_gt_atTop 0] with Ξ powerSeriesCoeff_13 eventuallyGtAtTop_2 eventuallyGtAtTop hAnalyticOrderAtEqAnalyticOrderAtEq
  filter_upwards [powerSeriesCoeff_13, hlowImpl, valuationBoundFilter I] with j hj hl hNeInProof
  have hD : 0 < δ * (ε * Ξ) := by positivity
  set θ := y / (δ * (ε * Ξ))
  have hOneLeExp : θ ≤ 1 := by
    rw [div_le_one hD, ← mul_assoc]
    exact (div_le_iff₀' (by positivity)).1 (Nat.ceil_le.1 eventuallyGtAtTop)
  have hValuePos_26 : 0 ≤ θ := by positivity
  have hc := evalIffBound_3 F (evalIffNeZero F I x b ε δ Ξ j (valueNeZero_76 x) 0) δ δ 0
    (δ * (ε * Ξ)) ⟨hValuePos_26, hOneLeExp⟩
  rw [show (1 - θ) * δ + θ * δ = δ by ring, show (1 - θ) * 0 + θ * (δ * (ε * Ξ)) = y by
    rw [mul_zero, zero_add]; exact div_mul_cancel₀ y hD.ne'] at hc
  have hs := evalIffEqZMod F hF 1 hδ.le (cMFieldProperties F I x b ε Ξ j) ((cMFieldProperties_2 I j x).evalIff (ε * Ξ))
  rw [mul_one, evalIffIdentity] at hs
  have h0 : _ ≤ η := (evalIffBound_4 hF hδ.le b ε Ξ δ 0).trans (by simpa using hl.le)
  have hk : θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)) =
      y * b + y * (Real.log Ξ / Ξ + C / ε * (Ξ : ℝ)⁻¹) := by
    simp only [θ]; field_simp; ring
  rw [hs] at hc
  have h2 := mul_nonneg hValuePos_26 hValueNonneg_21.le
  calc _ ≤ _ := hc
    _ ≤ (1 - θ) * η + θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)) :=
      add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hOneLeExp))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj hδ.le) hValuePos_26)
    _ ≤ m := by rw [hk]; linarith

theorem elimDistinctLeP (hF : F.IsPositivelyHomogeneous) (hx : TagCondition I x) (hσ : 0 < valuationBound_22 I x) (hvImpl : FlatTendstoElimDistinctUltrafilter F I x)
    (hε : 0 < ε) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {y : ℝ} (hy0 : 0 ≤ y) {p : ℝ}
    (hp : Real.exp (y * b) < p) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (elimDistinct : Filter ℕ),
      (evalEqZero 1 ((cMFieldProperties F I x b ε Ξ j).evalIff δ) (cMFieldProperties_2 I j (aevalIffEvalIff x y))).ex F 1 ≤ p := by
  have hp0 : 0 < p := (Real.exp_pos _).trans hp
  obtain ⟨m, hm1, hm2Impl⟩ := exists_between ((Real.lt_log_iff_exp_lt hp0).2 hp)
  set K := y ^ 2 * valuationBound_22 I x ^ 2 / (2 * δ) + 1
  have h0 : (1 - (0 : ℝ)) * m + 0 * K < Real.log p := by simpa using hm2Impl
  have hf : Continuous fun θ : ℝ => (1 - θ) * m + θ * K := by fun_prop
  obtain ⟨θ, hMulIdentity_20, hθ⟩ := (hf.tendsto 0 |>.eventually (gt_mem_nhds h0) |>.filter_mono
    nhdsWithin_le_nhds |>.and (Ioc_mem_nhdsGT one_pos)).exists
  set S := δ + (1 - δ) / θ
  have hS : δ ≤ S := le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 hδ.2) hθ.1.le)
  have hS0 : 0 < S := hδ.1.trans_le hS
  have hSK : S * ((y / S) ^ 2 * valuationBound_22 I x ^ 2 / 2) < K := by
    rw [show S * ((y / S) ^ 2 * valuationBound_22 I x ^ 2 / 2) = y ^ 2 * valuationBound_22 I x ^ 2 / (2 * S) by
      field_simp]
    exact (div_le_div_of_nonneg_left (by positivity) (by linarith [hδ.1]) (by linarith)).trans_lt
      (lt_add_one _)
  filter_upwards [elimDistinctLeM hF hx.1.1 hσ hvImpl hε hδ.1 hy0 hm1] with Ξ powerSeriesCoeff_13
  filter_upwards [powerSeriesCoeff_13, (tendstoGtEvalIff_2 hF hx.1.1 hvImpl hS0 (div_nonneg hy0 hS0.le)).eventually
    (gt_mem_nhds hSK), valuationBoundFilter I] with j hj hK hNeInProof
  rw [show S * (y / S) = y by field_simp] at hK
  have hc := evalIffBound_3 F (evalIffNeZero F I x b ε δ Ξ j (valueNeZero_76 x) 0) δ S y y
    ⟨hθ.1.le, hθ.2⟩
  have hAlgebraMapEqIntermediateField : θ * ((1 - δ) / θ) = 1 - δ := mul_div_cancel₀ _ hθ.1.ne'
  rw [show (1 - θ) * δ + θ * S = 1 by simp only [S]; linear_combination hAlgebraMapEqIntermediateField,
    show (1 - θ) * y + θ * y = y by ring] at hc
  have hr : _ ≤ K := (evalIffBound_4 hF hδ.1.le b ε Ξ S y).trans hK.le
  refine (kroneckerMapTraceEnd.ZXCondition.sumLeCard F (matrixInProof_132 (mvPolynomialMatrix.ZXCondition.reflImpl _) (eqvEvalIff hx.1.1 hy0).1) one_pos).trans ?_
  rw [expIdentity_7 F (evalIffNeZero F I x b ε δ Ξ j (u := (cMFieldProperties_2 I j x).evalIff y) (valueNeZero_76 x) 1), div_one,
    ← Real.exp_log hp0]
  exact Real.exp_le_exp.2 (hc.trans ((add_le_add
    (mul_le_mul_of_nonneg_left hj (sub_nonneg.2 hθ.2))
    (mul_le_mul_of_nonneg_left hr hθ.1.le)).trans hMulIdentity_20.le))

end ArithmeticProofFramework.FlatRealization

module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.EvalIffLeZMod
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.TendstoGtAdjoinIdentity
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.OneStrictBound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatHyperfilterLeAtTopTheory

section dataAt
variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {c : mvPolynomialMatrix A} (n : ℕ) {h : ℝ}

theorem zModLeRecInl (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (adjoinIdentityProductSubmodules (1 + h) c n).zMod_7 F - (1 + h + 7 * c.idealMembership) * Real.log (n + 1) -
      n * (evalEqZero (1 + h) (mvPolynomialMatrix.subInProof_9 A) c).zMod_7 F ≤
    (evalEqZero 1 ((recInl_3 c n 1 h).up (-(recInl_3 c n 1 h).mvPolynomialInProof_4 F)) (mvPolynomialMatrix.subInProof_9 A)).zMod_7 F := by
  have h1 := adjoinIdentityLeZMod F c n zero_le_one hh hc le_rfl
  have h2 := mvPolynomialLeLog F c n zero_le_one hh hc
  rw [zModIdentity_86, adjoinIdentityProductSubmodules]
  linarith

theorem recInlLeZMod (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (evalEqZero 1 ((recInl_3 c n 1 h).up (-(recInl_3 c n 1 h).mvPolynomialInProof_4 F)) (c.evalIff (h / (1 + h)))).zMod_7 F ≤
      (n + h / (1 + h)) * (evalEqZero (1 + h) (mvPolynomialMatrix.subInProof_9 A) c).zMod_7 F +
      (evalEqZero (1 + h) (mvPolynomialMatrix.subInProof_9 A) (c.evalIff 0)).zMod_7 F / (1 + h) - (adjoinIdentityProductSubmodules (1 + h) c n).zMod_7 F +
      (1 + 7 * (1 + h / (1 + h)) * c.idealMembership) * Real.log (n + 1) := by
  have hp : ∃ ω, (mvPolynomialMatrix.subInProof_9 A).T ω ≠ 0 :=
    ⟨Classical.arbitrary A, fun e => by
      have := congrFun e fun _ => Classical.arbitrary A
      simp [mvPolynomialMatrix.subInProof_9] at this
      exact one_ne_zero this⟩
  have h1 := adjoinIdentityLeZMod F c n zero_le_one hh hc le_rfl
  have h2 := zModBound_11 F 1 (recInlNeZero c n (δ := 1) (h := h) hc hp 1) hp
    (recInlNeZero c n hc hp 0)
  have h3 := evalIffLeZMod F c n one_pos hh hc le_rfl
  have e : 1 / (1 + h) = 1 - h / (1 + h) := by
    rw [eq_sub_iff_add_eq, ← add_div, div_self (by positivity)]
  have e2 := div_eq_mul_one_div ((evalEqZero (1 + h) (mvPolynomialMatrix.subInProof_9 A) (c.evalIff 0)).zMod_7 F) (1 + h)
  rw [e] at h3 e2
  rw [zModEqZero_6 F zero_le_one] at h2
  rw [zModIdentity_86, adjoinIdentityProductSubmodules]
  linarith
end dataAt

def eventuallyConstLt (σ b : ℝ) (Ξ : ℕ) : ℝ := Ξ ^ 2 * σ ^ 2 / 2 - Ξ * b

def ackBound (σ b : ℝ) (Ξ : ℕ) : ℕ := ⌊Real.exp (eventuallyConstLt σ b Ξ) / Ξ⌋₊

theorem tendstoAtTop_17 {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : Tendsto (eventuallyConstLt σ b) atTop atTop := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  refine (h.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ (-b)
    (h.atTop_mul_const (by positivity : 0 < σ ^ 2 / 2)))).congr fun Ξ => ?_
  simp only [eventuallyConstLt]; ring

theorem tendstoGtAckBound_2 {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    Tendsto (fun Ξ => ((ackBound σ b Ξ : ℝ) + 1) / Real.exp (eventuallyConstLt σ b Ξ)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun Ξ : ℕ => 1 / (Ξ : ℝ) + 1 / Real.exp (eventuallyConstLt σ b Ξ)) atTop (𝓝 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.add
      (tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp (tendstoAtTop_17 hσ b)))
  refine squeeze_zero (fun _ => by positivity) (fun Ξ => ?_) h0
  have hq := Real.exp_pos (eventuallyConstLt σ b Ξ)
  rw [add_div]
  refine add_le_add ((div_le_div_of_nonneg_right
    (Nat.floor_le (by positivity : 0 ≤ Real.exp (eventuallyConstLt σ b Ξ) / Ξ)) hq.le).trans_eq ?_) le_rfl
  rw [div_right_comm, div_self hq.ne']

theorem logBound_452 (σ b : ℝ) {Ξ : ℕ} (powerSeriesCoeff_13 : 0 < Ξ) :
    eventuallyConstLt σ b Ξ - Real.log Ξ ≤ Real.log (ackBound σ b Ξ + 1) := by
  have submoduleMatrix_218 : (0 : ℝ) < Ξ := Nat.cast_pos.2 powerSeriesCoeff_13
  rw [← Real.log_exp (eventuallyConstLt σ b Ξ), ← Real.log_div (Real.exp_pos _).ne' submoduleMatrix_218.ne']
  exact Real.log_le_log (div_pos (Real.exp_pos _) submoduleMatrix_218) (Nat.lt_floor_add_one _).le

variable {F : Flat} {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {b ε : ℝ}

abbrev cMFieldProperties_10 (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) (ε : ℝ) (Ξ j : ℕ) : mvPolynomialMatrix (UniformDyadicSample I j) :=
  (cMFieldProperties_2 I j x).evalIff ((1 + ε) * Ξ)

theorem recInlIdentity (Ξ j : ℕ) :
    cMFieldProperties F I x b ε Ξ j = (recInl_3 (cMFieldProperties_10 I x ε Ξ j) (ackBound (valuationBound_22 I x) b Ξ) 1 ε).up
      (-(recInl_3 (cMFieldProperties_10 I x ε Ξ j) (ackBound (valuationBound_22 I x) b Ξ) 1 ε).mvPolynomialInProof_4 F) := by
  rw [cMFieldProperties, cMFieldProperties_10, mul_comm (1 + ε)]; rfl

theorem tendstoGtIdealMembership (hε : 0 ≤ ε) (Ξ : ℕ) :
    Tendsto (fun j => (cMFieldProperties_10 I x ε Ξ j).idealMembership) elimDistinct (𝓝 0) :=
  (tendstoGtEvalIff I x (mul_nonneg (by linarith) (Nat.cast_nonneg Ξ))).mono_left
    Nat.hyperfilter_le_atTop

variable (hF : F.IsPositivelyHomogeneous) (hx : x.IsFinitelySupportedFiltration) (hσ : 0 < valuationBound_22 I x) (hvImpl : FlatTendstoElimDistinctUltrafilter F I x) (hε : 0 < ε)
include hF hx hσ hvImpl hε

theorem elimDistinctLeAckBound {ϑ : ℝ} (h0 : 0 < ϑ) (hValuePos_4 : ϑ < 1 - gaussianRealReal_2 (valuationBound_22 I x) b) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (elimDistinct : Filter ℕ),
      (1 + ε) * (Real.log (ackBound (valuationBound_22 I x) b Ξ + 1) +
        ackBound (valuationBound_22 I x) b Ξ * (Ξ ^ 2 * valuationBound_22 I x ^ 2 / 2) + Real.log ϑ) ≤
        (adjoinIdentityProductSubmodules (1 + ε) (cMFieldProperties_10 I x ε Ξ j) (ackBound (valuationBound_22 I x) b Ξ)).zMod_7 F := by
  have hl : 0 < 1 + ε := by linarith
  have hd := tendstoGtAckBound_2 hσ b
  filter_upwards [((tendstoGtExpMax _ b).sub hd).eventually_const_lt (by rwa [sub_zero]),
    hd.eventually_le_const one_pos] with Ξ h1 h2
  simp only [eventuallyConstLt] at h1 h2
  set ν := ackBound (valuationBound_22 I x) b Ξ
  set P := Real.exp (Ξ ^ 2 * valuationBound_22 I x ^ 2 / 2)
  have hQ : Real.exp (-(Ξ * b)) * P = Real.exp (Ξ ^ 2 * valuationBound_22 I x ^ 2 / 2 - Ξ * b) := by
    rw [← Real.exp_add]; ring_nf
  have hAevalGtElim := Real.exp_pos (Ξ ^ 2 * valuationBound_22 I x ^ 2 / 2 - Ξ * b)
  have realInProof_32 : (0 : ℝ) ≤ (ν + 1) / Real.exp (Ξ ^ 2 * valuationBound_22 I x ^ 2 / 2 - Ξ * b) := by positivity
  obtain ⟨N, hN, hex⟩ := tendstoLeExp F elimDistinct (valuationBoundFilter I) hl (tendstoGtIdealMembership hε.le Ξ)
    (tendstoGtEvalIff_3 hF hx hvImpl hl (Nat.cast_nonneg Ξ))
    (tendstoGtAdjoinIdentity hF hx hvImpl hl (Nat.cast_nonneg Ξ) (-(Ξ * b))) ν
  have hle := powLeN (by linarith) (Real.exp_pos _) (Real.exp_pos _)
    (by rw [hQ]; rwa [div_le_one hAevalGtElim] at h2) hex
  rw [hQ] at hle
  have hpos : 0 < ((ν : ℝ) + 1) * P ^ ν := by positivity
  filter_upwards [hN.eventually_const_lt ((mul_lt_mul_of_pos_left h1 hpos).trans_le hle)] with j hj
  have hGalEqBy := (mul_pos hpos h0).trans hj
  have hT : (adjoinIdentityProductSubmodules (1 + ε) (cMFieldProperties_10 I x ε Ξ j) ν).T ≠ 0 := by
    intro e
    simp [kroneckerMapTraceEnd.ex, e] at hGalEqBy
  rw [expIdentity_7 F hT] at hj
  have := (Real.log_lt_iff_lt_exp (mul_pos hpos h0)).2 hj
  rw [Real.log_mul hpos.ne' h0.ne', Real.log_mul (Nat.cast_add_one_ne_zero ν)
    (pow_ne_zero _ (Real.exp_pos _).ne'), Real.log_pow, Real.log_exp] at this
  exact ((lt_div_iff₀' hl).1 this).le

theorem elimDistinctLeZMod {ϑ m : ℝ} (h0 : 0 < ϑ) (hValuePos_4 : ϑ < 1 - gaussianRealReal_2 (valuationBound_22 I x) b)
    (hm : m < (1 + ε) * Real.log ϑ) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (elimDistinct : Filter ℕ),
      m ≤ (evalEqZero 1 (cMFieldProperties F I x b ε Ξ j) (mvPolynomialMatrix.subInProof_9 _)).zMod_7 F := by
  filter_upwards [elimDistinctLeAckBound hF hx hσ hvImpl hε h0 hValuePos_4] with Ξ powerSeriesCoeff_13
  set ν := ackBound (valuationBound_22 I x) b Ξ
  have hr := tendstoGtEvalIff_2 hF hx hvImpl (by linarith : 0 < 1 + ε) (Nat.cast_nonneg Ξ)
  have hg := ((tendsto_const_nhds (x := (1 + ε) * Real.log ϑ)).sub
    (((tendstoGtIdealMembership (I := I) (x := x) hε.le Ξ).const_mul 7).mul_const (Real.log (ν + 1)))).add
    (((tendsto_const_nhds (x := (1 + ε) * (Ξ ^ 2 * valuationBound_22 I x ^ 2 / 2))).sub hr).const_mul (ν : ℝ))
  simp only [mul_zero, zero_mul, sub_zero, sub_self, add_zero] at hg
  filter_upwards [hg.eventually_const_lt hm, powerSeriesCoeff_13, valuationBoundFilter I] with j h1 h2 h3
  have := zModLeRecInl F ν (c := cMFieldProperties_10 I x ε Ξ j) hε.le (valueNeZero_76 x)
  rw [← recInlIdentity Ξ j] at this
  linarith

theorem atTopLeLog : ∃ C : ℝ, ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (elimDistinct : Filter ℕ),
    (evalEqZero 1 (cMFieldProperties F I x b ε Ξ j) ((cMFieldProperties_2 I j x).evalIff (ε * Ξ))).zMod_7 F ≤
      ε * Ξ * b + ε * Real.log Ξ + C := by
  have ht := oneStrictBound_10 hσ b
  obtain ⟨ϑ, h0, hValuePos_4⟩ : ∃ ϑ, 0 < ϑ ∧ ϑ < 1 - gaussianRealReal_2 (valuationBound_22 I x) b :=
    ⟨(1 - gaussianRealReal_2 (valuationBound_22 I x) b) / 2, by linarith, by linarith⟩
  refine ⟨1 - (1 + ε) * Real.log ϑ, ?_⟩
  filter_upwards [elimDistinctLeAckBound hF hx hσ hvImpl hε h0 hValuePos_4, eventually_gt_atTop 0] with Ξ powerSeriesCoeff_13 hAnalyticOrderAtEqAnalyticOrderAtEq
  have differentiableOnEqExp := logBound_452 (valuationBound_22 I x) b hAnalyticOrderAtEqAnalyticOrderAtEq
  rw [eventuallyConstLt] at differentiableOnEqExp
  have hε' := mul_le_mul_of_nonneg_left differentiableOnEqExp hε.le
  set ν := ackBound (valuationBound_22 I x) b Ξ
  have hl : 0 < 1 + ε := by linarith
  have h := (((tendstoGtEvalIff_2 hF hx hvImpl hl (Nat.cast_nonneg Ξ)).const_mul (ν + ε / (1 + ε))).add
    ((tendstoGtEvalIff_2 hF hx hvImpl hl le_rfl).div_const (1 + ε))).add
    (((tendstoGtIdealMembership (I := I) (x := x) hε.le Ξ).const_mul (7 * (1 + ε / (1 + ε)))).mul_const
      (Real.log (ν + 1)))
  simp at h
  have hK : ε / (1 + ε) * (1 + ε) * (Ξ ^ 2 * valuationBound_22 I x ^ 2 / 2) =
      ε * (Ξ ^ 2 * valuationBound_22 I x ^ 2 / 2) := by
    rw [div_mul_cancel₀ ε hl.ne']
  filter_upwards [h.eventually_lt_const (u := ε * Ξ * b + ε * Real.log Ξ +
    (1 - (1 + ε) * Real.log ϑ) + (1 + ε) * (Real.log (ν + 1) + ν * (Ξ ^ 2 * valuationBound_22 I x ^ 2 / 2) +
    Real.log ϑ) - Real.log (ν + 1)) (by linarith), powerSeriesCoeff_13, valuationBoundFilter I] with j h1 h2 h3
  have hk := recInlLeZMod F ν (c := cMFieldProperties_10 I x ε Ξ j) hε.le (valueNeZero_76 x)
  have e : (cMFieldProperties_10 I x ε Ξ j).evalIff (ε / (1 + ε)) = (cMFieldProperties_2 I j x).evalIff (ε * Ξ) := by
    rw [evalIffIdentity]; congr 1; field_simp
  rw [← recInlIdentity Ξ j, e, evalIffIdentity, zero_mul] at hk
  linarith

end ArithmeticProofFramework.FlatRealization.FlatHyperfilterLeAtTopTheory

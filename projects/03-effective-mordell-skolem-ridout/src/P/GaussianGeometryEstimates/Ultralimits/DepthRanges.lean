module

public import P.GaussianGeometryEstimates.Ultralimits.ProjectiveVarietiesRealConditionData
public import P.GaussianGeometryEstimates.Ultralimits.TrivMain
import P.GaussianGeometryEstimates.Ultralimits.LamBound

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R}

def rangeBound (k : ℕ) : Fin (k + 1) → ℤ := fun v => -((v : ℕ) : ℤ)
theorem injectiveGtZMod_2 (k : ℕ) : Function.Injective (rangeBound k) := fun v w h => by
  simp only [rangeBound] at h
  exact Fin.ext (by omega)

def den : valuationSubringInProof → uniformOnInProof
  | .fin _ => 1
  | .inf u => coeffEqSupport u
theorem evalIdentity_11 (𝔭 : valuationSubringInProof) (X Y : submoduleProjectiveVarieties) : 𝔭.natDegreeIdentity X Y = den 𝔭 • X + 𝔭.finInf • Y := by
  cases 𝔭 <;> simp [valuationSubringInProof.natDegreeIdentity, den, valuationSubringInProof.finInf]
theorem finInfDen {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) : R.FilterExpCondition_2 𝔭.finInf ∧ R.FilterExpCondition_2 (den 𝔭) := by
  cases 𝔭
  exacts [⟨h.2.1, UltrafilterFilterAtTopUniformOnData.cGt 1⟩, ⟨UltrafilterFilterAtTopUniformOnData.cGt 1, h.2.1⟩]
theorem denNeIsCoprime {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) (k : ℕ) : ∀ᶠ i in (R.U : Filter ℕ),
    den 𝔭 i ≠ 0 ∧ IsCoprime (𝔭.finInf i) (den 𝔭 i) ∧ ∀ v, 𝔭.finInf i ≠ rangeBound k v * den 𝔭 i := by
  filter_upwards [h.1] with i hi
  cases 𝔭 with
  | fin u =>
    refine ⟨one_ne_zero, isCoprime_one_right, fun v => ?_⟩
    change 2 ≤ u i at hi
    change (u i : ℤ) ≠ -((v : ℕ) : ℤ) * 1
    omega
  | inf u =>
    change 2 ≤ u i at hi
    refine ⟨by change (u i : ℤ) ≠ 0; omega, isCoprime_one_left, fun v => ?_⟩
    change (1 : ℤ) ≠ -((v : ℕ) : ℤ) * (u i : ℤ)
    nlinarith [mul_nonneg (Int.natCast_nonneg v) (Int.natCast_nonneg (u i))]

theorem tendstoGtLog {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) ∧ 0 ≤ 𝔭.depth R :=
  h.2.1.filterGtLog

theorem powLeG_3 {x c : S.X} {y z : ℕ → S.A.M.F} (hy : S.InlCondition y x.1) (hz : S.InlCondition z c.1) {L G e : ℕ → ℝ} {l g : ℝ}
    (hL : Tendsto (fun i => L i / R.J i) (R.U : Filter ℕ) (𝓝 l))
    (hG : Tendsto (fun i => G i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 g))
    (he : Tendsto (fun i => e i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0)) (k : ℝ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), L i * RadialMetricAction.radius (y i).shiftByNegFirstMoment ^ 2 -
      k * (L i * RadialMetricAction.radius (z i).shiftByNegFirstMoment * RadialMetricAction.radius (y i).shiftByNegFirstMoment) + S.d.D (y i) - (k + 1) * S.d.D (z i) - (k + 1) * e i ≤
        G i) :
    l * idealEqLog x ^ 2 - k * (l * idealEqLog c * idealEqLog x) + S.ht y - (k + 1) * S.ht z ≤ g := by
  have ny := (IndepCondition.InlCondition.tendstoGtLam hy).2.1
  have nz := (IndepCondition.InlCondition.tendstoGtLam hz).2.1
  have lim := ((((hL.mul (ny.pow 2)).sub (((hL.mul nz).mul ny).const_mul k)).add
    (IndepCondition.IntegralIdentityLogCondition.tendstoBound_3 hy.1).1).sub ((IndepCondition.IntegralIdentityLogCondition.tendstoBound_3 hz.1).1.const_mul (k + 1))).sub (he.const_mul (k + 1))
  rw [mul_zero, sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim hG ?_
  filter_upwards [h, UltrafilterFilterAtTopUniformOnData.tendstoFilter.eventually_gt_atTop 0] with i hi hJImpl
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right hi (by positivity))
  ring

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleProjectiveVarieties} {α γ : σ} {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {a : ℝ≥0}
  (F : S.ProjectiveVarietiesRealConditionData Z α γ w (k + 1) (rangeBound k) a)

abbrev mulMemLinearMap (S : IndepCondition R) (a : ℝ≥0) (i : ℕ) : ℕ := ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊

theorem mvPolynomialInProof_448 (i : ℕ) : RangeHeightNormTrivData S.d (F.E i) (mulMemLinearMap S a i) (S.d.D (F.mvPolynomialInProof_7 i)) (RadialMetricAction.radius (F.mvPolynomialInProof_7 i).shiftByNegFirstMoment) where
  existsIsUnitFactorial v := by rw [F.existsIsUnitFactorial, rangeBound, neg_neg]
  range := F.range i
  height v := by rw [F.z]; exact S.d.actNatAbsEq _ (F.rep.1.fin i)
  norm v := by
    have isMaximalIffAlgebraMap : (F.g v i • F.mvPolynomialInProof_7 i).shiftByNegFirstMoment = F.g v i • (F.mvPolynomialInProof_7 i).shiftByNegFirstMoment := by
      rw [GaussianGeometry.arithmeticActionLeftMulMatrix, L2Filtration.shiftByNegFirstMoment, GaussianGeometry.subgroupEquivMatrixEq]; rfl
    rw [F.z, isMaximalIffAlgebraMap, RadialMetricAction.radius, RadialMetricAction.radius, ← dist_smul (F.g v i) (F.mvPolynomialInProof_7 i).shiftByNegFirstMoment 0, GaussianGeometry.arithmeticActionLeftMulMatrix _ _ 0,
      GaussianGeometry.existsFilter]

theorem mvPolynomialIdentity_187 (i : ℕ) : (F.E i).z 0 = F.mvPolynomialInProof_7 i := by
  rw [F.z, F.oneBound_33 0 rfl, Pi.one_apply, one_smul]

theorem tendstoGtLam_7 : Tendsto (fun i => logInProof_7 S.c₀ (k + 1) (mulMemLinearMap S a i) (F.E i).H / ((S.lam i : ℝ) ^ 2 * R.J i))
    (R.U : Filter ℕ) (𝓝 0) := by
  simp only [F.diteEqLeftConstEq]
  exact tendstoGtLam_16 _ _ _ (lamBound_12 S (2 * a))

variable {x : S.X} {y : ℕ → S.A.M.F}

theorem valuationSubringBound_6 {u : ℕ → ℕ} (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hy : S.InlCondition y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).ringHomBound (atTopElim (u i, 1))) :
    (valuationSubringInProof.fin u).depth R * idealEqLog x ^ 2 - k * ((valuationSubringInProof.fin u).depth R * idealEqLog (S.inlConditionLeDist a (S.K Z w)) * idealEqLog x) + S.ht y -
      (k + 1) * S.ht F.mvPolynomialInProof_7 ≤ (valuationSubringInProof.fin u).depth R * (S.surjectiveIffValuation _).limUnderAtTop x ((S.surjectiveIffValuation (.fin u)).ν (S.inlConditionLeDist a (S.K Z w))) := by
  have zero : (valuationSubringInProof.fin 1).depth R = 0 := by
    simpa [valuationSubringInProof.depth, valuationSubringInProof.u, UltrafilterFilterAtTopUniformOnData.logHeightLeFinrank_2] using UltrafilterFilterAtTopUniformOnData.limsupENNRealIdentity (R := R) (tendsto_const_nhds (x := (0 : ℝ)))
  have mvPolynomialInProof_4 := S.valuationSubringIdentity_4 u 1 u 1 x (S.inlConditionLeDist a (S.K Z w)) (by simp) hu zero (UltrafilterFilterAtTopUniformOnData.cGt 1) (by simp)
  rw [Nat.cast_one, one_smul] at mvPolynomialInProof_4
  rw [← mvPolynomialInProof_4]
  refine powLeG_3 hy F.rep (tendstoGtLog hu).1 (S.tendstoGtMvPolynomial_2 hu.2.1 hy F.rep) (tendstoGtLam_7 F) k ?_
  filter_upwards [e, hu.1] with i e hi
  rw [e]
  simpa only [mvPolynomialIdentity_187, valuationSubringInProof.u] using (mvPolynomialInProof_448 F i).fin S.hA.clsInProof_3 hi

theorem valuationSubringBound_4 {u : ℕ → ℕ} (hu : (valuationSubringInProof.inf u).SubringLamCondition R) (hy : S.InlCondition y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).ringHomBound (atTopElim (1, u i)) ∧ BinaryForms.IsIntegerStepWithin (y i) (F.E i).sumR) :
    (valuationSubringInProof.inf u).depth R * idealEqLog x ^ 2 - k * ((valuationSubringInProof.inf u).depth R * idealEqLog (S.inlConditionLeDist a (S.K Z w)) * idealEqLog x) + S.ht y -
      (k + 1) * S.ht F.mvPolynomialInProof_7 ≤ (valuationSubringInProof.inf u).depth R * (S.surjectiveIffValuation _).limUnderAtTop x ((S.surjectiveIffValuation (.inf u)).ν (S.inlConditionLeDist a (S.K Z w))) := by
  have log : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (u i) :=
    hu.1.mono fun i hi => Real.log_pos (by exact_mod_cast hi)
  have ranges : ∀ᶠ i in (R.U : Filter ℕ), BinaryForms.IsIntegerStepWithin (y i) ((k + 1) * mulMemLinearMap S a i) ∧ BinaryForms.IsIntegerStepWithin (F.mvPolynomialInProof_7 i) (mulMemLinearMap S a i) ∧
      (((k + 1) * mulMemLinearMap S a i : ℕ) : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i ∧
      (mulMemLinearMap S a i : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i ∧ 1 ≤ |(u i : ℚ)| := by
    filter_upwards [e, hu.1, lamBound_12 S (2 * a)] with i e hi hr
    have factorialBound : (((k + 1) * mulMemLinearMap S a i : ℕ) : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i := by
      rw [Nat.cast_mul, Nat.cast_succ, mul_assoc]
      gcongr
    refine ⟨?_, ?_, factorialBound, le_trans (by exact_mod_cast Nat.le_mul_of_pos_left _ k.succ_pos) factorialBound, ?_⟩
    · simpa [BinaryForms.Data.sumR, F.range, mulMemLinearMap] using e.2
    · simpa only [mvPolynomialIdentity_187, F.range] using (F.E i).int 0
    · rw [Nat.abs_cast]
      exact_mod_cast Nat.le_of_succ_le hi
  have one : Tendsto (fun i => Real.log |((u i : ℚ) : ℝ)| / Real.log (u i)) (R.U : Filter ℕ) (𝓝 ((1 : ℝ≥0) : ℝ)) :=
    tendsto_const_nhds.congr' (log.mono fun i hi => by simp [hi.ne'])
  have lim := (tendstoGtLog hu).1.mul
    ((S.infInProof_3 hu).logBound_16 x (S.inlConditionLeDist a (S.K Z w)) y F.mvPolynomialInProof_7 _ _ _ (fun i => u i) 1 hy F.rep ranges one)
  rw [one_smul] at lim
  refine powLeG_3 hy F.rep (tendstoGtLog hu).1
    (G := fun i => S.d.logBound_16 (y i) (F.mvPolynomialInProof_7 i) ((k + 1) * mulMemLinearMap S a i) (mulMemLinearMap S a i) (u i)) (lim.congr' ?_)
    (tendstoGtLam_7 F) k ?_
  · filter_upwards [log] with i hi
    simp only [valuationSubringInProof.u]
    field_simp
  · filter_upwards [e, hu.1] with i e hi
    rw [e.1]
    simpa only [mvPolynomialIdentity_187, valuationSubringInProof.u] using (mvPolynomialInProof_448 F i).degreeOfLeN S.hA.clsInProof_3 hi

theorem depthBound_3 {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) (hy : S.InlCondition y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).ringHomBound (atTopElim (𝔭.finInf i, den 𝔭 i)) ∧ BinaryForms.IsIntegerStepWithin (y i) (F.E i).sumR) :
    𝔭.depth R * idealEqLog x ^ 2 - k * (𝔭.depth R * idealEqLog (S.K Z w) * idealEqLog x) + S.D x - (k + 1) * S.D (S.K Z w) ≤
      𝔭.depth R * (S.surjectiveIffValuation 𝔭).limUnderAtTop x ((S.surjectiveIffValuation 𝔭).ν (S.inlConditionLeDist a (S.K Z w))) := by
  have main : 𝔭.depth R * idealEqLog x ^ 2 - k * (𝔭.depth R * idealEqLog (S.inlConditionLeDist a (S.K Z w)) * idealEqLog x) + S.ht y -
      (k + 1) * S.ht F.mvPolynomialInProof_7 ≤ 𝔭.depth R * (S.surjectiveIffValuation 𝔭).limUnderAtTop x ((S.surjectiveIffValuation 𝔭).ν (S.inlConditionLeDist a (S.K Z w))) := by
    cases 𝔭
    exacts [valuationSubringBound_6 F h hy (e.mono fun _ => And.left), valuationSubringBound_4 F h hy e]
  have depth := (tendstoGtLog h).2
  refine le_trans ?_ main
  gcongr
  exacts [S.shortLipschitzWithLe a _, S.csInfLeInlConditionLe hy, F.ht]

end ArithmeticProofFramework.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory

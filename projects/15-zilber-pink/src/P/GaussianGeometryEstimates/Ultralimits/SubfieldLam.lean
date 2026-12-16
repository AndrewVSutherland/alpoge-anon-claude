module

public import P.GaussianGeometryEstimates.Ultralimits.RepFactorization
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
import P.GaussianGeometryEstimates.Ultralimits.LamIdentity

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.OfDistEqIsIsometricSMulTheory
open TransIsBigOCeilLtAddOneTheory

structure MetricSpaceCountablePolynomialDep (A : ArithmeticGaussianGeometry) : Type 1 where
  P : Type
  [endInProof_4 : MetricSpace P]
  [countablePolynomial : IsCompleteCAT0 P]
  [depInProof_5 : MulAction subgroupEquiv P]
  [hEvalDistinctEqPull : IsIsometricSMul subgroupEquiv P]
  o : P
  hOIdentity : ∀ g : subgroupEquiv, g • o = o
  ν : A.M.F → P
  b : A.M.F → P → ℝ
attribute [instance] MetricSpaceCountablePolynomialDep.endInProof_4 MetricSpaceCountablePolynomialDep.countablePolynomial MetricSpaceCountablePolynomialDep.depInProof_5 MetricSpaceCountablePolynomialDep.hEvalDistinctEqPull

structure MetricSpaceCountablePolynomialDep.ModelCondition {A : ArithmeticGaussianGeometry} (T : MetricSpaceCountablePolynomialDep A) : Prop where
  subgroupEquiv_5 : ∀ (g : subgroupEquiv) y, T.ν (g • y) = g • T.ν y
  hDistBound : ∀ y y', dist (T.ν y) (T.ν y') ≤ dist y y'
  hDistIdentity_3 : ∀ y, dist (T.ν y) T.o = RadialMetricAction.radius y.shiftByNegFirstMoment
  distSubZero : ∀ y, IsCompleteCAT0.IsGeodesicallyConcave (T.b y)
  valueEqZero_54 : ∀ y, T.b y T.o = 0
  natAbsEqMul : ∀ (t : ℝ≥0) y p, T.b (t • y) p = t * T.b y p
  subgroupEquiv_6 : ∀ (g : subgroupEquiv) y p, T.b (g • y) (g • p) = T.b y p
  subLeDist_3 : ∀ y y' p q, (T.b y p - T.b y' p) - (T.b y q - T.b y' q) ≤ dist y y' * dist p q
  matrixBound_9 : ∀ y z, RadialMetricAction.conePairing y.shiftByNegFirstMoment z.shiftByNegFirstMoment ≤ T.b y (T.ν z)
  hDistBound_4 : ∀ y p, dist p (T.ν y) ^ 2 ≤ dist p T.o ^ 2 + RadialMetricAction.radius y ^ 2 - 2 * T.b y p

namespace MetricSpaceCountablePolynomialDep.ModelCondition
variable {A : ArithmeticGaussianGeometry} {T : MetricSpaceCountablePolynomialDep A} (h : T.ModelCondition)
include h

theorem distEqZeroEq : T.ν 0 = T.o := by
  have e := h.hDistBound_4 0 T.o
  simp only [dist_self, h.valueEqZero_54, RadialMetricAction.valueEqZero_8] at e
  exact (dist_eq_zero.1 (by nlinarith [dist_nonneg (x := T.o) (y := T.ν 0)])).symm

theorem boundedDegreeMvPolynomial_7 (p : T.P) : T.b 0 p = 0 := by
  simpa [RadialMetricAction.valueEqZero_3] using h.natAbsEqMul 0 0 p

theorem distDistComm (y y' : A.M.F) (p q : T.P) :
    |T.b y p - T.b y' q| ≤ dist y y' * dist p T.o + dist y' 0 * dist p q := by
  have e₁ := h.subLeDist_3 y y' p T.o
  have e₂ := h.subLeDist_3 y' y p T.o
  have e₃ := h.subLeDist_3 y' 0 p q
  have e₄ := h.subLeDist_3 y' 0 q p
  simp only [h.valueEqZero_54, h.boundedDegreeMvPolynomial_7, sub_zero, dist_comm y' y, dist_comm q p] at e₁ e₂ e₃ e₄
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem distBound_13 (y : A.M.F) (p : T.P) : |T.b y p| ≤ dist y 0 * dist p T.o := by
  simpa [h.boundedDegreeMvPolynomial_7] using h.distDistComm y 0 p p

end MetricSpaceCountablePolynomialDep.ModelCondition

variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R) (T : ℕ → MetricSpaceCountablePolynomialDep S.A)

abbrev lamSubmodule_3 := UltrafilterMetricSpaceBddData R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)
abbrev submoduleInProof_22 := UltrafilterMetricSpaceBddData R.U (fun i => (T i).P) (fun i => (T i).o) fun i => 1 / (S.lam i : ℝ)
abbrev subfieldInProof_3 := separationQuotientUltrafilter R.U (fun i => (T i).P) (fun i => (T i).o) fun i => 1 / (S.lam i : ℝ)

variable {S T}

theorem submoduleInProof_22.filterLeC_4 (g : ProjectiveVarietiesImpl) (p : submoduleInProof_22 S T) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
      |1 / (S.lam i : ℝ)| * dist (g i • p.val i) (T i).o ≤ C := by
  obtain ⟨C, hC⟩ := p.bdd
  refine ⟨C, hC.mono fun i hi => ?_⟩
  rwa [← (T i).hOIdentity (g i), dist_smul]

def submoduleInProof_22.valuationStrictBound (g : ProjectiveVarietiesImpl) (p : submoduleInProof_22 S T) : submoduleInProof_22 S T := ⟨fun i => g i • p.val i, p.filterLeC_4 g⟩
def submoduleInProof_22.algebraMapIdentity : submoduleInProof_22 S T := ⟨fun i => (T i).o, 0, .of_forall fun _ => by rw [dist_self, mul_zero]⟩

theorem subfieldIdentity_25 (g : ProjectiveVarietiesImpl) :
    ∃ F : subfieldInProof_3 S T → subfieldInProof_3 S T, ∀ p : submoduleInProof_22 S T, F (separationQuotientUltrafilter.mk p) = separationQuotientUltrafilter.mk (p.valuationStrictBound g) := by
  refine (separationQuotientUltrafilter.injectiveEqIsPushout (fun i (x : (T i).P) => g i • x) 1
    (fun i => (isometry_smul _ (g i)).lipschitzWith) ⟨0, .of_forall fun i => ?_⟩).imp
    fun F hF p => hF.2 p (p.valuationStrictBound g) fun _ => rfl
  simp [(T i).hOIdentity]

def subfieldInProof_8 (g : ProjectiveVarietiesImpl) : subfieldInProof_3 S T → subfieldInProof_3 S T := (subfieldIdentity_25 g).choose

theorem subfieldIdentity_18 (g : ProjectiveVarietiesImpl) (p : submoduleInProof_22 S T) : subfieldInProof_8 g (separationQuotientUltrafilter.mk p) = separationQuotientUltrafilter.mk (p.valuationStrictBound g) :=
  (subfieldIdentity_25 g).choose_spec p

theorem subfieldEqP (p : subfieldInProof_3 S T) : subfieldInProof_8 1 p = p := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 p
  rw [subfieldIdentity_18]
  exact separationQuotientUltrafilter.mk_congrImpl (.of_forall fun i => one_smul _ (p.val i))

theorem subfieldIdentity_28 (g h : ProjectiveVarietiesImpl) (p : subfieldInProof_3 S T) : subfieldInProof_8 (g * h) p = subfieldInProof_8 g (subfieldInProof_8 h p) := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 p
  rw [subfieldIdentity_18, subfieldIdentity_18, subfieldIdentity_18]
  exact separationQuotientUltrafilter.mk_congrImpl (.of_forall fun i => mul_smul (g i) (h i) (p.val i))

theorem isometrySubfield (g : ProjectiveVarietiesImpl) : Isometry (subfieldInProof_8 g : subfieldInProof_3 S T → subfieldInProof_3 S T) := by
  refine Isometry.of_dist_eq fun p q => ?_
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 p
  obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 q
  rw [subfieldIdentity_18, subfieldIdentity_18, separationQuotientUltrafilter.distIdentity_35, separationQuotientUltrafilter.distIdentity_35]
  congr 1
  funext i
  exact congrArg _ (dist_smul (g i) (p.val i) (q.val i))

instance : MulAction ProjectiveVarietiesImpl (subfieldInProof_3 S T) where
  smul := subfieldInProof_8
  one_smul := subfieldEqP
  mul_smul := subfieldIdentity_28
instance : IsIsometricSMul ProjectiveVarietiesImpl (subfieldInProof_3 S T) := ⟨isometrySubfield⟩

theorem subfieldIdentityEq (g : ProjectiveVarietiesImpl) (p : submoduleInProof_22 S T) : g • separationQuotientUltrafilter.mk p = separationQuotientUltrafilter.mk (p.valuationStrictBound g) := subfieldIdentity_18 g p

def lamInProof_26 (x : S.filterInProof_6) (p : subfieldInProof_3 S T) : ℝ := ultralimit R.U fun i =>
  (T i).b ((separationQuotientUltrafilter.surjectiveInProof_2 x).choose.val i) ((separationQuotientUltrafilter.surjectiveInProof_2 p).choose.val i) /
    (S.lam i : ℝ) ^ 2

private theorem lamMulMulMulComm (i : ℕ) (a c : ℝ) :
    |1 / (S.lam i : ℝ)| * a * (|1 / (S.lam i : ℝ)| * c) = a * c / (S.lam i : ℝ) ^ 2 := by
  rw [mul_mul_mul_comm, ← sq, sq_abs]
  ring

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).ModelCondition)
include H

theorem subfieldIdentity_4 : ∃ F : S.filterInProof_6 → subfieldInProof_3 S T, LipschitzWith 1 F ∧
    (∀ y : lamSubmodule_3 S, ∃ p : submoduleInProof_22 S T, ∀ i, p.val i = (T i).ν (y.val i)) ∧
    ∀ (y : lamSubmodule_3 S) (p : submoduleInProof_22 S T),
      (∀ᶠ i in (R.U : Filter ℕ), p.val i = (T i).ν (y.val i)) →
      F (separationQuotientUltrafilter.mk y) = separationQuotientUltrafilter.mk p := by
  refine separationQuotientUltrafilter.lipschitzWithIdentity (fun i => (T i).ν) 1 (H.mono fun i hi a b => ?_)
    ⟨0, H.mono fun i hi => ?_⟩
  · rw [NNReal.coe_one, one_mul]
    exact mul_le_mul_of_nonneg_left (hi.hDistBound a b) (abs_nonneg _)
  · simp [hi.distEqZeroEq]

def subfieldInProof_6 : S.filterInProof_6 → subfieldInProof_3 S T := (subfieldIdentity_4 H).choose

theorem filterLeC_6 (y : lamSubmodule_3 S) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
      |1 / (S.lam i : ℝ)| * dist ((T i).ν (y.val i)) (T i).o ≤ C := by
  obtain ⟨C, hC⟩ := y.bdd
  refine ⟨C, (H.and hC).mono fun i hi => le_trans ?_ hi.2⟩
  gcongr
  simpa [hi.1.distEqZeroEq] using hi.1.hDistBound (y.val i) 0

def submoduleInProof_208 (y : lamSubmodule_3 S) : submoduleInProof_22 S T := ⟨fun i => (T i).ν (y.val i), filterLeC_6 H y⟩

theorem subfieldEqSubmodule (y : lamSubmodule_3 S) : subfieldInProof_6 H (separationQuotientUltrafilter.mk y) = separationQuotientUltrafilter.mk (submoduleInProof_208 H y) :=
  (subfieldIdentity_4 H).choose_spec.2.2 y (submoduleInProof_208 H y) (.of_forall fun _ => rfl)

theorem subfieldEqSubmodule_2 : subfieldInProof_6 H 0 = separationQuotientUltrafilter.mk submoduleInProof_22.algebraMapIdentity := by
  rw [show (0 : S.filterInProof_6) = separationQuotientUltrafilter.mk (⟨fun _ => 0, 0, by simp⟩ : lamSubmodule_3 S) from rfl, subfieldEqSubmodule]
  exact separationQuotientUltrafilter.mk_congrImpl (H.mono fun i hi => hi.distEqZeroEq)

theorem tendstoGtLam_12 (y : lamSubmodule_3 S) (q : submoduleInProof_22 S T) :
    Tendsto (fun i => (T i).b (y.val i) (q.val i) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 (lamInProof_26 (separationQuotientUltrafilter.mk y) (separationQuotientUltrafilter.mk q))) := by
  obtain ⟨hy, hq⟩ := And.intro (separationQuotientUltrafilter.surjectiveInProof_2 (separationQuotientUltrafilter.mk y : S.filterInProof_6)).choose_spec
    (separationQuotientUltrafilter.surjectiveInProof_2 (separationQuotientUltrafilter.mk q : subfieldInProof_3 S T)).choose_spec
  unfold lamInProof_26
  generalize (separationQuotientUltrafilter.surjectiveInProof_2 (separationQuotientUltrafilter.mk y : S.filterInProof_6)).choose = y' at hy ⊢
  generalize (separationQuotientUltrafilter.surjectiveInProof_2 (separationQuotientUltrafilter.mk q : subfieldInProof_3 S T)).choose = q' at hq ⊢
  let z : lamSubmodule_3 S := ⟨fun _ => 0, 0, by simp⟩
  have hP := ((separationQuotientUltrafilter.tendstoGtDist y' z).mul (separationQuotientUltrafilter.tendstoGtDist q' submoduleInProof_22.algebraMapIdentity)).eventually_le_const
    (lt_add_one _)
  have hlim := ((separationQuotientUltrafilter.mk_eq_mkImpl.1 hy).mul (separationQuotientUltrafilter.tendstoGtDist q' submoduleInProof_22.algebraMapIdentity)).add
    ((separationQuotientUltrafilter.tendstoGtDist y z).mul (separationQuotientUltrafilter.mk_eq_mkImpl.1 hq))
  rw [zero_mul, mul_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_dist
    (tendstoTendstoGt R.U ((H.and hP).mono fun i hi => le_trans ?_ hi.2))
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) (H.mono fun i hi => ?_) hlim)
  · rw [abs_div, abs_of_nonneg (sq_nonneg (S.lam i : ℝ)), lamMulMulMulComm]
    exact div_le_div_of_nonneg_right (hi.1.distBound_13 _ _) (sq_nonneg _)
  · rw [Real.dist_eq, ← sub_div, abs_div, abs_of_nonneg (sq_nonneg (S.lam i : ℝ)), lamMulMulMulComm,
      lamMulMulMulComm, ← add_div]
    exact div_le_div_of_nonneg_right (hi.distDistComm _ _ _ _) (sq_nonneg _)

def subfieldLam : S.MetricSpaceBotGtMulActionRepData := { B := subfieldInProof_3 S T, ν := fun x => subfieldInProof_6 H x.1, limUnderAtTop := fun x => lamInProof_26 x.1 }

end ArithmeticProofFramework.Ultralimits.OfDistEqIsIsometricSMulTheory

module

public import P.Framework.PointHyperplaneModels.SpectralRepresentations.ZeroNeOne
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ZeroNeOneOnePointTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
  {X Y Z : PointHyperplaneModel a}

theorem setoidGe (h : Compatible Z X) (s) :
    IdealIndRenameBindData ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') (Z.pointFiltration s) :=
  (X.zeroNeOneSub.iffStepAddComm.1 (h.setoidInProof_5 s).1).stepCondition _

theorem zModOnePointGe (h : Compatible Z X) :
    IdealIndRenameBindData ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V) ∧
    IdealIndRenameBindData ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V') := by
  have k := fun s => (h.setoidInProof_5 s).2
  have kV := X.zeroNeOneSub.stepInProof (k ((0 : ZMod p) : OnePoint (ZMod p))).1 (k OnePoint.infty).1
  have hStepIdentity_12 := X.zeroNeOneSub.stepInProof (k OnePoint.infty).2 (k ((0 : ZMod p) : OnePoint (ZMod p))).2
  simp only [zModIdentity_16, zModIdentity_59] at kV hStepIdentity_12
  exact ⟨((X.zeroNeOneSub.iffStepAddComm.1 kV).smul _).stepCondition _,
    ((X.zeroNeOneSub.iffStepAddComm.1 hStepIdentity_12).smul _).stepCondition _⟩

def hdInProof_3 (Z X : PointHyperplaneModel a) : M.F := (1 / 2 : ℝ≥0) • Z.V ⊞₂ (1 / 2 : ℝ≥0) • X.V'

theorem setoidIdentity_26 (h : Compatible Z X) (s t) :
    Z.F (pointVector s) ⊞₂ X.H (pointCovector t) = (Z.pointFiltration s ⊞₂ X.pointFiltration t) ⊞₂ hdInProof_3 Z X := by
  rw [← (Z.setoidIdentity_2 s).1, ← (X.setoidIdentity_2 t).2, IdealIndRenameBindData.elimBoxEq_2 (Z.zeroNeOneSub.smul _)
    (X.zeroNeOneSub.symm.smul _) (setoidGe Z.topConstSmul s) (setoidGe h.symm t) (setoidGe h s).symm
    (setoidGe X.topConstSmul t).symm (zModOnePointGe h).1.symm, hdInProof_3]

theorem topParEq_2 (h : Compatible Z X) {s t} (hst : s ≠ t) :
    (Z.F (pointVector s) ⊞₂ X.H (pointCovector t)) ⊞₂ (Z.F (pointVector t) ⊞₂ X.H (pointCovector s)) =
      hdInProof_3 Z X ⊞₂ hdInProof_3 Z X := by
  have o : hdInProof_3 Z X ⊞₂ ((1 / 2 : ℝ≥0) • Z.V' ⊞₂ (1 / 2 : ℝ≥0) • X.V) = 0 :=
    (matrixIdentityHnEq (X.zeroNeOneSub.symm.smul _) (Z.zeroNeOneSub.smul _) (zModOnePointGe h).1.symm (zModOnePointGe h).2.symm).1
  have k : ∀ s t, IdealIndRenameBindData (hdInProof_3 Z X) ((1 / 2 : ℝ≥0) • Z.V' ⊞₂ (1 / 2 : ℝ≥0) • X.V)
      (Z.pointFiltration s ⊞₂ X.pointFiltration t) := fun s t =>
    (matrixIdentityHnEq (X.zeroNeOneSub.symm.smul _) (Z.zeroNeOneSub.smul _) (zModOnePointGe h).1.symm (zModOnePointGe h).2.symm).2 _
      (IdealIndRenameBindData.box (X.zeroNeOneSub.smul _) (setoidGe h s) (setoidGe X.topConstSmul t)).symm
      (IdealIndRenameBindData.box (Z.zeroNeOneSub.smul _) (setoidGe Z.topConstSmul s) (setoidGe h.symm t))
  rw [setoidIdentity_26 h, setoidIdentity_26 h, IdealIndRenameBindData.elimBoxEq_2 o o (k s t) (k t s) (k s t) (k t s) (matrixIdentitySmul o),
    (matrixIdentityHnEq (X.setoidInProof_4 hst.symm) (Z.setoidInProof_4 hst) (setoidInProof_10 h hst.symm) (setoidInProof_6 h hst.symm)).1,
    xIdentity]

theorem SetoidCondition_3.finsuppEqAdd (hf : SetoidCondition_3 Z X) (h : Compatible Z X) {s t u} (hst : s ≠ t) (hsuImpl : s ≠ u) :
    Z.F (pointVector s) ⊞₂ X.H (pointCovector t) = Z.F (pointVector s) ⊞₂ X.H (pointCovector u) := by
  rw [setoidIdentity_26 h, setoidIdentity_26 h, hf s t u hst hsuImpl]

theorem subIdentity_127 {d : FpSpace p} {φ φ' : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (hφ' : IsNonzeroFinitelySupported p φ')
    (hd : φ d = 1) (hd' : φ' d = 1) (ne : φ ≠ φ') :
    ∃ g : eventuallyFixingGL p, g.1 (e p 0) = d ∧ toLinearMapOnePoint g (coordFunctional p 0) = φ ∧
      toLinearMapOnePoint g (coordFunctional p 0 - coordFunctional p 1) = φ' := by
  obtain ⟨v, hvImpl⟩ := DFunLike.ne_iff.1 (sub_ne_zero.2 ne)
  obtain ⟨w, hw⟩ : ∃ w, φ w - φ' w = 1 := ⟨((φ - φ') v)⁻¹ • v, by
    rw [← LinearMap.sub_apply, map_smul, smul_eq_mul, inv_mul_cancel₀ hvImpl]⟩
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity ![d, w - φ w • d] ![φ, φ - φ'] (fun i => by
      fin_cases i
      exacts [hφ, ⟨sub_ne_zero.2 ne, (hφ.2.and hφ'.2).mono fun n hn => by simp [hn.1, hn.2]⟩])
    fun i j => by
      fin_cases i <;> fin_cases j <;> simp [hd, hd']
      linear_combination hw
  refine ⟨g, (hg 0).1, (hg 0).2, ?_⟩
  simpa [LinearMap.sub_comp] using congrArg₂ (· - ·) (hg 0).2 (hg 1).2

theorem SetoidCondition_3.natDegreeIdentity (hf : SetoidCondition_3 Z X) (h : Compatible Z X) {d : FpSpace p} {φ φ' : FpDual p}
    (hφ : IsNonzeroFinitelySupported p φ) (hφ' : IsNonzeroFinitelySupported p φ') (hd : φ d ≠ 0) (hd' : φ' d ≠ 0) :
    Z.F d ⊞₂ X.H φ = Z.F d ⊞₂ X.H φ' := by
  rw [← X.H_smul _ φ (inv_ne_zero hd), ← X.H_smul _ φ' (inv_ne_zero hd')]
  by_cases hc : (φ d)⁻¹ • φ = (φ' d)⁻¹ • φ'
  · rw [hc]
  obtain ⟨g, h₀, h₁, h₂⟩ := subIdentity_127 (d := d) (hφ.smul (inv_ne_zero hd))
    (hφ'.smul (inv_ne_zero hd')) (by simp [hd]) (by simp [hd']) hc
  have key := hf.finsuppEqAdd h zModNeOnePoint (zero_ne_one' (p := p))
  have e₁ : X.H ((φ d)⁻¹ • φ) = a.smul g (X.H (pointCovector OnePoint.infty)) :=
    (congrArg X.H h₁.symm).trans (X.smul_H g (pointCovector OnePoint.infty) (linearMapZeroApply _)).symm
  have e₂ : X.H ((φ' d)⁻¹ • φ') = a.smul g (X.H (pointCovector ((1 : ZMod p) : OnePoint (ZMod p)))) := by
    rw [X.smul_H g _ (linearMapZeroApply _), zModEqSub]; exact congrArg X.H h₂.symm
  rw [zModIdentity_16] at key; rw [e₁, e₂, ← h₀, ← Z.smul_F g _ (valueNeZero_3 0), ← continuousContinuousEq, ← continuousContinuousEq, key]

def epsilonEpsilonSpec_3 (d : FpSpace p) : FpDual p := Classical.epsilon fun φ => IsNonzeroFinitelySupported p φ ∧ φ d ≠ 0
theorem valueNeZero_220 {d : FpSpace p} (hd : d ≠ 0) : IsNonzeroFinitelySupported p (epsilonEpsilonSpec_3 d) ∧ epsilonEpsilonSpec_3 d d ≠ 0 := by
  obtain ⟨n, hn⟩ := Finsupp.ne_iff.1 hd
  exact Classical.epsilon_spec (p := fun φ : FpDual p => IsNonzeroFinitelySupported p φ ∧ φ d ≠ 0)
    ⟨coordFunctional p n, eventuallyGtAtTopMono n, hn⟩

def hdInProof_4 (Z X : PointHyperplaneModel a) (d : FpSpace p) : M.F := Z.F d ⊞₂ X.H (epsilonEpsilonSpec_3 d)

section ThetaNullHeight
variable (hf : SetoidCondition_3 Z X) (h : Compatible Z X)
include hf h
theorem SetoidCondition_3.hdMapZeroEq {d : FpSpace p} {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (hd : φ d ≠ 0) :
    hdInProof_4 Z X d = Z.F d ⊞₂ X.H φ :=
  have hd₀ : d ≠ 0 := by rintro rfl; exact hd (map_zero φ)
  hf.natDegreeIdentity h (valueNeZero_220 hd₀).1 hφ (valueNeZero_220 hd₀).2 hd

theorem SetoidCondition_3.setoidConditionSubgroupZModEq (i : ℕ) : hdInProof_4 Z X (e p i) = Z.f i ⊞₂ X.h i :=
  hf.hdMapZeroEq h (eventuallyGtAtTopMono i) (by simp)

theorem SetoidCondition_3.zModEqOrNeEq (g : eventuallyFixingGL p) (d) (hd : d ≠ 0) :
    a.smul g (hdInProof_4 Z X d) = hdInProof_4 Z X (g.1 d) := by
  obtain ⟨hφ, hHasDerivAtEqDifferentiableAt⟩ := valueNeZero_220 hd
  rw [hdInProof_4, continuousContinuousEq, Z.smul_F g d hd, X.smul_H g _ hφ]
  exact (hf.hdMapZeroEq h (hφ.toLinearMapOnePoint g) (by simpa using hHasDerivAtEqDifferentiableAt)).symm

theorem SetoidCondition_3.eqOrNeRootEq (c : ZMod p) (d) (hc : c ≠ 0) : hdInProof_4 Z X (c • d) = hdInProof_4 Z X d := by
  by_cases hd : d = 0
  · rw [hd, _root_.smul_zero]
  obtain ⟨hφ, hHasDerivAtEqDifferentiableAt⟩ := valueNeZero_220 hd
  rw [hf.hdMapZeroEq h hφ (by simp [hHasDerivAtEqDifferentiableAt, hc]), Z.F_smul c d hc, hdInProof_4]

theorem SetoidCondition_3.addIdentity_584 : hdInProof_4 Z X (e p 0 + e p 1) ⊞₂ hdInProof_4 Z X (e p 1) =
    hdInProof_4 Z X (e p 0) ⊞₂ hdInProof_4 Z X (e p 1) := by
  have k : ∀ s t, s ≠ t → hdInProof_4 Z X (pointVector s) ⊞₂ hdInProof_4 Z X (pointVector t) = hdInProof_3 Z X ⊞₂ hdInProof_3 Z X :=
    fun s t hst => by
      rw [hf.hdMapZeroEq h (linearMapZeroApply t) (mt iffSubgroupZModAtTop.1 hst.symm),
        hf.hdMapZeroEq h (linearMapZeroApply s) (mt iffSubgroupZModAtTop.1 hst), topParEq_2 h hst]
  rw [← zModEqAdd_3, ← zModIdentity_16]
  exact (k _ _ onePointNeZMod.symm).trans (k _ _ zModNeOnePoint).symm

end ThetaNullHeight

theorem eqOrNeElim (X : PointHyperplaneModel a) (i : ℕ) : L2Filtration.IsOpposite (X.f i) (X.h i) :=
  X.valueEqZero_32 (eventuallyGtAtTopMono i) (by simp)

theorem onePoint_20 (h : Compatible Z X) (i j : ℕ) : IdealIndRenameBindData (X.f i) (X.h i) (Z.f j) := by
  refine (eqOrNeElim X i).iffStepAddComm.1 (h.impTopSmulEq (eventuallyGtAtTopMono i) (by simp) (valueNeZero_3 j) ?_)
  rcases eq_or_ne i j with rfl | hij
  exacts [.inr ⟨1, (_root_.one_smul _ _).symm⟩, .inl (by simp [hij])]

theorem eqOrNeElim_4 (h : Compatible Z X) (i j : ℕ) : IdealIndRenameBindData (X.f i) (X.h i) (Z.h j) := by
  refine (eqOrNeElim X i).iffStepAddComm.1 (h.impTopLeftNeZeroOfSmul (eventuallyGtAtTopMono i) (by simp) (eventuallyGtAtTopMono j) ?_)
  rcases eq_or_ne i j with rfl | hij
  exacts [.inr ⟨1, (_root_.one_smul _ _).symm⟩, .inl (by simp [Ne.symm hij])]

theorem matrixEqZero_53 (h : Compatible Z X) {i j : ℕ} (ne : j ≠ i) : conePairing (Z.f i) (X.h j) = 0 := by
  rw [h.matrixEqIntegral_2 (eventuallyGtAtTopMono j) (valueNeZero_3 i)]; simp [ne]

theorem matrixEqZero_116 (h : Compatible Z X) : conePairing (Z.f 0) (X.f 1) = 0 :=
  h.matrixEqZero_26 (LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa using congrArg (coordFunctional p 0) hst, by simpa using congrArg (coordFunctional p 1) hst⟩)

theorem matrixEqZero_112 (h : Compatible Z X) : conePairing (Z.h 0) (X.h 1) = 0 :=
  h.matrixEqZero_29 (eventuallyGtAtTopMono 0) (eventuallyGtAtTopMono 1) (LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa using LinearMap.congr_fun hst (e p 0),
      by simpa using LinearMap.congr_fun hst (e p 1)⟩)

def SetoidCondition_3.mulMemOfReal (hf : SetoidCondition_3 Z X) (h : Compatible Z X) : SubDegLowFlagData a where
  F := hdInProof_4 Z X
  subgroupZMod_4 := hf.zModEqOrNeEq h
  smulEq := hf.eqOrNeRootEq h
  mean := by rw [hf.setoidConditionSubgroupZModEq h, L2Filtration.addIdentity, Z.mean, X.valueEqZero_89 (eventuallyGtAtTopMono 0), add_zero]
  hMatrixEqZero := by
    rw [hf.setoidConditionSubgroupZModEq h, hf.setoidConditionSubgroupZModEq h, IdealIndRenameBindData.matrixBound_24 (eqOrNeElim X 0).symm (eqOrNeElim X 1).symm
      (onePoint_20 h 0 0).symm (onePoint_20 h 0 1).symm (eqOrNeElim_4 X.topConstSmul 0 1).symm (onePoint_20 h 1 0).symm
      (onePoint_20 h 1 1).symm (eqOrNeElim_4 X.topConstSmul 1 0).symm, Z.conePairing_F_F_eq_zero, X.conePairing_H_H_eq_zero, matrixIdentity,
      matrixEqZero_53 h zero_ne_one, matrixEqZero_53 h one_ne_zero]; ring
  addIdentity_9 := hf.addIdentity_584 h

theorem SetoidCondition_3.le (hf : SetoidCondition_3 Z X) (h : Compatible Z X) : Le X Z := by
  have hQ : ∀ i, (hf.mulMemOfReal h).F (e p i) = Z.f i ⊞₂ X.h i := hf.setoidConditionSubgroupZModEq h
  have hQ' : ∀ i, (hf.evalIdentity_3.mulMemOfReal h.evalIdentity_3).F (e p i) = Z.h i ⊞₂ X.f i := fun i =>
    (hf.evalIdentity_3.setoidConditionSubgroupZModEq h.evalIdentity_3 i).trans (by rw [evalIdentityIdentity, evalIdentityIdentity_3])
  have o : L2Filtration.IsOpposite (Z.f 0 ⊞₂ X.h 0) (Z.h 0 ⊞₂ X.f 0) :=
    (matrixIdentityHnEq (eqOrNeElim X 0).symm Z.antipodal (onePoint_20 h 0 0).symm (eqOrNeElim_4 h 0 0).symm).1
  obtain ⟨D, hF, hH⟩ := existsIteEqLeft (hf.mulMemOfReal h) (hf.evalIdentity_3.mulMemOfReal h.evalIdentity_3)
    (by rw [hQ, hQ']; exact o)
    (by
      rw [hQ, hQ', IdealIndRenameBindData.matrixBound_24 (eqOrNeElim X 0).symm (eqOrNeElim X 1) (onePoint_20 h 0 0).symm
        (eqOrNeElim_4 h 0 1).symm (onePoint_20 X.topConstSmul 0 1).symm (onePoint_20 h 1 0) (eqOrNeElim_4 h 1 1)
        (eqOrNeElim_4 X.topConstSmul 1 0), Z.conePairing_F_H_eq_zero, matrixEqZero_112 h.symm, matrixEqZero_116 h, matrixIdentity (X.h 0),
        matrixEqZero_53 X.topConstSmul zero_ne_one]; simp)
  have hD : ∀ i, D.f i = Z.f i ⊞₂ X.h i := fun i => (hF _).trans (hQ i)
  have hD' : ∀ i, D.h i = Z.h i ⊞₂ X.f i := fun i => by
    show D.H (coordFunctional p i) = _; rw [hH _ (eventuallyGtAtTopMono i), injectiveMonoIdentity, hQ']
  have k : ∀ z, IdealIndRenameBindData (Z.f 0) (Z.h 0) z → IdealIndRenameBindData (X.h 0) (X.f 0) z → D.IsBalancedAt 0 z := fun z hz hx => by
    show L2Filtration.PairingsCancelOnSteps (D.f 0) (D.h 0) z; rw [hD, hD']
    exact o.iffStepAddComm.2
      ((matrixIdentityHnEq (eqOrNeElim X 0).symm Z.antipodal (onePoint_20 h 0 0).symm (eqOrNeElim_4 h 0 0).symm).2 _ hx hz)
  refine ⟨D, ⟨k _ (onePoint_20 h.symm 0 0) (onePoint_20 X.topConstSmul 0 0).symm,
    k _ (eqOrNeElim_4 h.symm 0 0) (eqOrNeElim_4 X.topConstSmul 0 0).symm, k _ (onePoint_20 h.symm 0 1)
    (onePoint_20 X.topConstSmul 0 1).symm, k _ (eqOrNeElim_4 h.symm 0 1) (eqOrNeElim_4 X.topConstSmul 0 1).symm⟩, ?_, ?_⟩
  · rw [hD, boxMidIdentityEq (X.f 0), IdealIndRenameBindData.equivEqZero (eqOrNeElim X 0).symm (onePoint_20 h 0 0).symm]
  · rw [hD', boxMidIdentityEq (X.h 0), IdealIndRenameBindData.equivEqZero (eqOrNeElim X 0) (eqOrNeElim_4 h 0 0)]

end ArithmeticProofFramework.ResidueGeometry.ZeroNeOneOnePointTheory

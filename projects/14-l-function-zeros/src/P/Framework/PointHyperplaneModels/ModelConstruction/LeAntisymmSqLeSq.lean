module

public import P.Framework.PointHyperplaneModels.ModelConstruction.SigTail
public import P.Framework.PointHyperplaneModels.ModelConstruction.Approx
import P.Framework.PointHyperplaneModels.ModelConstruction.ValuationSubring
import P.Framework.PointHyperplaneModels.ModelConstruction.OutPrimeEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {a₂ : Action (eventuallyFixingGL p) N}
open PointHyperplaneModel PerfectRingInfiniteTheory
namespace ZModTailDistSigData
variable {X G : PointHyperplaneModel a} (Φ : ZModTailDistSigData X 0)
theorem powEqAevalIdentity : radius Φ.H₀ ^ 2 = X.aevalIdentity_4 := by
  have h := Φ.norm
  rw [abs_nonpos_iff, sub_eq_zero] at h
  rw [h, aevalIdentity_4]

private theorem AtTopCondition_3.genInProof_6 (h : Φ.AtTopCondition_3 G 0) {i : ℕ} (hi : i ≤ 2) : G.IsBalancedAt i Φ.H₀ :=
  negNonposMatrix (h i hi)

private theorem genInProof_6 {i : ℕ} (hi : i ≤ 2) : X.IsBalancedAt i Φ.H₀ :=
  negNonposMatrix (Φ.comapBoundZeroLeOneLe i hi)

theorem AtTopCondition_3.zModEqMatrix (h : Φ.AtTopCondition_3 G 0) :
    G.IsBalancedAt 0 Φ.b ∧ ∀ v ψ, IsNonzeroFinitelySupported p ψ → ψ v ≠ 0 →
      L2Filtration.PairingsCancelOnSteps (G.F (zMod_14 succSuccInjective v)) (G.H (finsuppLcomapDomain succSuccInjective ψ)) Φ.b ∧
      conePairing Φ.b (G.F (zMod_14 succSuccInjective v)) = 0 ∧ conePairing Φ.b (G.H (finsuppLcomapDomain succSuccInjective ψ)) = 0 :=
  ⟨eventuallyOfForall Φ (AtTopCondition_3.genInProof_6 Φ h (by norm_num)), fun _ _ hψ hvImpl =>
    ⟨zMod_99 Φ (AtTopCondition_3.genInProof_6 Φ h le_rfl) hψ hvImpl, matrixIdentity_302 Φ (AtTopCondition_3.genInProof_6 Φ h le_rfl) hψ hvImpl⟩⟩

theorem zModEqZero_7 (h : polynomialMvPolynomial_2 (G.f 2) (G.h 2) Φ.H₀ ≤ 0) {v ψ} (hψ : IsNonzeroFinitelySupported p ψ) (h0 : ψ (e p 0) = 0)
    (hvImpl : ψ v ≠ 0) :
    L2Filtration.PairingsCancelOnSteps (G.F (zMod_14 succSuccInjective v)) (G.H (finsuppLcomapDomain succSuccInjective ψ)) Φ.H₀ ∧ conePairing Φ.H₀ (G.H (finsuppLcomapDomain succSuccInjective ψ)) = 0 :=
  zModEqZero_5 Φ (negNonposMatrix h) (valueNeZero_3 0) hψ h0 hvImpl

theorem stepSmulStep {ε : ℝ} (Φ : ZModTailDistSigData X ε) (hc : Compatible X G) (h : polynomialMvPolynomial_2 (G.f 2) (G.h 2) Φ.H₀ ≤ 0)
    (i : ℕ) :
    G.IsBalancedAt (i + 1) Φ.b ∧ G.IsBalancedAt (i + 1) Φ.fromBlocksIdentity := by
  have hb : G.IsBalancedAt (i + 1) Φ.b := zModMatrix_5 Φ (negNonposMatrix (G := G) (i := 2) h) i
  have hl : G.IsBalancedAt (i + 1) (X.h 0) := hc.inlInProof_21 G (i := i + 1) (j := 0) (by omega)
  refine ⟨hb, ?_⟩
  rw [ZModTailDistSigData.fromBlocksIdentity]
  exact (eqOrNeElim G (i + 1)).stepInProof hb ((eqOrNeElim G (i + 1)).smulStep hl _)

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem sumMatrixStep {z : M.F} (h₀ : X.IsBalancedAt 0 z) (h₁ : X.IsBalancedAt 1 z) :
    L2Filtration.PairingsCancelOnSteps X.V X.V' z ∧ conePairing z X.V = conePairing z (X.f 0) + conePairing z (X.f 1) := by
  have o₁ : L2Filtration.IsOpposite (X.f 1) (X.h 1) := eqOrNeElim X 1
  have k₀ : X.IsBalancedAt 1 (X.f 0) := inlRoot X (i := 1) (j := 0) (by norm_num)
  have k₀' : X.IsBalancedAt 1 (X.h 0) := X.topConstSmul.inlInProof_21 X (i := 1) (j := 0) (by norm_num)
  have e := o₁.matrixIdentity_151 k₀ h₁ 1
  rw [one_smul, NNReal.coe_one, one_mul] at e
  rw [PointHyperplaneModel.V, PointHyperplaneModel.V']
  exact ⟨o₁.boxHz (eqOrNeElim X 0) k₀ k₀' h₁ h₀, e⟩

private theorem matrixEqPow_22 : conePairing Φ.H₀ (X.f 0) + conePairing Φ.H₀ (X.f 1) = (p + 1) * radius (X.f 0) ^ 2 := by
  have h := Φ.hMatrixBound_5
  rw [abs_nonpos_iff, sub_eq_zero] at h
  exact h

theorem atTopTop : L2Filtration.PairingsCancelOnSteps X.V X.V' Φ.H₀ ∧ conePairing Φ.H₀ X.V = (p + 1) * radius (X.f 0) ^ 2 := by
  obtain ⟨k, e⟩ := sumMatrixStep (genInProof_6 Φ (by norm_num)) (genInProof_6 Φ (by norm_num))
  exact ⟨k, e.trans (matrixEqPow_22 Φ)⟩

theorem matrixIdentity_201 : conePairing Φ.H₀ (X.f 1) = (p + 1) * radius (X.f 0) ^ 2 / 2 - Φ.g := by
  have := matrixEqPow_22 Φ
  rw [g]
  linarith

theorem matrixEqPow_15 : conePairing Φ.b (X.f 0) = (p + 1) * radius (X.f 0) ^ 2 / 2 + Φ.g := by
  rw [matrixIdentity_197 Φ (genInProof_6 Φ (by norm_num)), g]
  ring

private theorem genZeroLeTwo : X.IsBalancedAt 0 Φ.b := eventuallyOfForall Φ (genInProof_6 Φ (by norm_num))

private theorem matrixEqPow_16 : conePairing Φ.b (X.h 0) = -((p + 1) * radius (X.f 0) ^ 2 / 2 + Φ.g) := by
  rw [(eqOrNeElim X 0).matrixIdentity_61 (genZeroLeTwo Φ), matrixEqPow_15]

theorem addIdentity_308 : Φ.fromBlocksIdentity ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.f 0 = Φ.b :=
  ((eqOrNeElim X 0).symm.smul _).xIdentity_4 ((eqOrNeElim X 0).symm.smulStepCondition (genZeroLeTwo Φ).symm _)

theorem powIdentity_130 :
    radius Φ.b ^ 2 = (p + 1) ^ 2 * radius (X.f 0) ^ 2 / 4 + (p + 1) * Φ.g + radius Φ.fromBlocksIdentity ^ 2 := by
  rw [fromBlocksIdentity, powEqMatrix, valuationIdentity_3, matrixIdentity_2, matrixEqPow_16, (eqOrNeElim X 0).addMonoidAlgebraEqSupport]
  push_cast
  ring

theorem matrixEqPow_9 : conePairing Φ.sig Φ.fromBlocksIdentity = radius Φ.fromBlocksIdentity ^ 2 := by
  set T : ℝ≥0 := ((p : ℝ≥0) + 1) / 2
  have o := eqOrNeElim X 0
  have mvPolynomialInProof : X.IsBalancedAt 0 Φ.H₀ := genInProof_6 Φ (by norm_num)
  have h01Impl : X.IsBalancedAt 1 (X.h 0) := X.topConstSmul.inlInProof_21 X (i := 1) (j := 0) (by norm_num)
  have cardFactorial := sumMatrixStep (genZeroLeTwo Φ) (zModMatrix_5 Φ (genInProof_6 Φ le_rfl) 0)
  have hMap := sumMatrixStep o.constSmulConst h01Impl
  have flipCondition : X.IsBalancedAt 0 Φ.sig := o.stepInProof mvPolynomialInProof (o.smulStep
    (o.stepInProof o.constSmulConst (X.topConstSmul.inlInProof_21 X (i := 0) (j := 1) (by norm_num))) T)
  have A : conePairing Φ.sig Φ.fromBlocksIdentity = _ := o.symm.matrixIdentity_151 (genZeroLeTwo Φ).symm flipCondition.symm T
  have B : conePairing Φ.b Φ.sig = _ := X.zeroNeOneSub.symm.matrixIdentity_151 (atTopTop Φ).1.symm cardFactorial.1.symm T
  have C : conePairing (X.h 0) Φ.sig = _ := X.zeroNeOneSub.symm.matrixIdentity_151 (atTopTop Φ).1.symm hMap.1.symm T
  have D := (eqOrNeElim X 1).matrixIdentity_61 h01Impl
  have E := o.matrixIdentity_61 o.constSmulConst
  rw [X.conePairing_H_H_eq_zero] at D
  rw [matrixEqPow, o.addMonoidAlgebraEqSupport] at E
  have hg : conePairing Φ.H₀ (X.f 0) = Φ.g + (p + 1) * radius (X.f 0) ^ 2 / 2 := by unfold ZModTailDistSigData.g; ring
  rw [A, matrixIdentity Φ.sig, B, matrixIdentity Φ.sig, C, matrixIdentity Φ.b, matrixEqPow_2 Φ (valueNeZero_3 0),
    X.zeroNeOneSub.matrixIdentity_61 cardFactorial.1, cardFactorial.2, X.zeroNeOneSub.matrixIdentity_61 hMap.1, hMap.2, matrixIdentity (X.h 0), o.matrixIdentity_61 mvPolynomialInProof,
    (matrixIdentity_355 Φ (genInProof_6 Φ le_rfl) 0).1,
    matrixEqPow_15 Φ, hg, powIdentity_130 Φ]
  simp only [T]
  push_cast
  linear_combination -((↑p + 1) ^ 2 / 4) * E - (↑p + 1) ^ 2 / 4 * D

variable [IsAlgClosed K] (hM : M.mass = 1)
include hM
theorem sigEqPow : radius Φ.sig ^ 2 = X.S ^ 2 := by
  have e := (atTopTop Φ).2
  rw [ZModTailDistSigData.sig, powEqMatrix, valuationIdentity_3, matrixIdentity_2, X.zeroNeOneSub.matrixIdentity_61 (atTopTop Φ).1, e, powEqAevalIdentity,
    PointHyperplaneModel.redIdentity_5 hM X, X.zeroNeOneSub.addMonoidAlgebraEqSupport]
  have hV : radius X.V ^ 2 = 2 * radius (X.f 0) ^ 2 := by
    rw [PointHyperplaneModel.V, powEqMatrix, X.conePairing_F_F_eq_zero, X.powIdentity_12 (valueNeZero_3 1)]
    ring
  push_cast
  nlinarith [hV]

section submoduleCompletion
variable {a' : Action (eventuallyFixingGL p) N} {c : ZModSubAppLeComapData (a.comp (valuationEqOne_7 p succSuccInjective)) a'} {b' : N.F}
  (hc : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe c.toLaxHom Φ.b b')
include hc
private theorem valuationSubringLeMatrix :
    (p ^ 2 + 1) * radius (valuationSubringInProof Φ c b' (e p 0)) ^ 2 + p * (X.S ^ 2 - 2 * radius Φ.fromBlocksIdentity ^ 2) ≤
    matrixInProof_54 (fun s => valuationSubringInProof Φ c b' (pointVector s)) ^ 2 := by
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  have pl := Φ.finsuppEqAdd
  have lab := matrixBound_34 Φ hc hM (genInProof_6 Φ (by norm_num)) t
  have key : ((p : ℝ) + 1) ^ 2 * ((t : ℝ) ^ 2 * radius (X.f 0) ^ 2 - 2 * t * conePairing Φ.b (X.f 0)) =
      p ^ 2 * radius (X.f 0) ^ 2 - 2 * p * (p + 1) * conePairing Φ.b (X.f 0) := by
    have : (p : ℝ) + 1 ≠ 0 := by positivity
    simp only [t]
    push_cast
    field_simp
  rw [valuationSubringEqPow_2 Φ hc (valueNeZero_3 0), powEqAevalIdentity, redIdentity_5 hM X, powIdentity_130 Φ]
  rw [redIdentity_5 hM X, add_zero] at pl
  rw [powIdentity_130 Φ] at lab
  rw [matrixEqPow_15 Φ] at key lab
  linear_combination pl + lab + key

private theorem powLeMatrix_25 (hb' : ∀ g, a'.smul g b' = b') :
    X.S ^ 2 / 2 ≤ radius Φ.fromBlocksIdentity ^ 2 + conePairing (valuationSubringInProof Φ c b' (e p 0)) (valuationSubringInProof Φ c b' (e p 1)) := by
  have st := valuationSubringLeMatrix Φ hM hc
  have up := matrixLePow_8 ((subAppEq_2 c.toLaxHom).trans hM) (fun s => valuationSubringInProof Φ c b' (pointVector s))
    (n := radius (valuationSubringInProof Φ c b' (e p 0)) ^ 2) (t := conePairing (valuationSubringInProof Φ c b' (e p 0)) (valuationSubringInProof Φ c b' (e p 1)))
    (fun s => by rw [valuationSubringEqPow_2 Φ hc (valueNeZero_5 s), valuationSubringEqPow_2 Φ hc (valueNeZero_3 0)])
    (fun s s' h => matrixIdentity_274 Φ hb' h)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  nlinarith

end submoduleCompletion
theorem powBoundInProof_176 : X.S ^ 2 / 2 ≤ radius Φ.fromBlocksIdentity ^ 2 := by
  obtain ⟨O', c, b', hc, hb'⟩ :=
    existsZModFix (⟨M, a.comp (valuationEqOne_7 p succSuccInjective), hM⟩ : FamIsClosedIInterData K (eventuallyFixingGL p)) Φ.b fun g => Φ.filterUpwardsIsAlgClosedEq g
  have h₁ := powLeMatrix_25 Φ hM hc hb'
  have h₂ := matrixNonpos_4 Φ hc hb'
  linarith

theorem appBound (hb : radius Φ.fromBlocksIdentity ^ 2 ≤ X.S ^ 2 / 2) {a' : Action (eventuallyFixingGL p) N}
    (c : ZModSubAppLeComapData (a.comp (valuationEqOne_7 p succSuccInjective)) a')
    {b' : N.F} (hc : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe c.toLaxHom Φ.b b') (hb' : ∀ g, a'.smul g b' = b') :
    ∃ Q : SubDegLowFlagData a', (∀ v, Q.F v = c.linearMapIff (Φ.H v) ⊞₂ b') ∧ Q.AtTopHQCondition ∧
      (p ^ 2 + 1) * radius (Q.F (e p 0)) ^ 2 ≤ matrixInProof_54 (fun s => Q.F (pointVector s)) ^ 2 ∧
      dist (Q.F (e p 0)) ((((p : ℝ≥0) + 1) / 2) • c.linearMapIff (X.f 1)) ^ 2 = X.S ^ 2 / 2 ∧
      ∀ G : PointHyperplaneModel a, Φ.AtTopCondition_3 G 0 →
        ∃ G' : PointHyperplaneModel a', c.NullCondition (G.finrankBound succSuccInjective) G' ∧ Q.AtTopCondition_3 G' := by
  have hbl : radius Φ.fromBlocksIdentity ^ 2 = X.S ^ 2 / 2 := le_antisymm hb (powBoundInProof_176 Φ hM)
  have h01Impl : conePairing (valuationSubringInProof Φ c b' (e p 0)) (valuationSubringInProof Φ c b' (e p 1)) = 0 :=
    le_antisymm (matrixNonpos_4 Φ hc hb') (by linarith [powLeMatrix_25 Φ hM hc hb'])
  have star := valuationSubringLeMatrix Φ hM hc
  rw [hbl, show X.S ^ 2 - 2 * (X.S ^ 2 / 2) = 0 by ring, mul_zero, add_zero] at star
  have hn : ∀ s, radius (valuationSubringInProof Φ c b' (pointVector s)) ^ 2 = radius (valuationSubringInProof Φ c b' (e p 0)) ^ 2 := fun s => by
    rw [valuationSubringEqPow_2 Φ hc (valueNeZero_5 s), valuationSubringEqPow_2 Φ hc (valueNeZero_3 0)]
  have flat := outPrimeEq_2 (fun s => valuationSubringInProof Φ c b' (pointVector s)) hn
    (fun s s' h => (matrixIdentity_274 Φ hb' h).trans h01Impl) star (a := OnePoint.infty)
    (b := ((1 : ZMod p) : OnePoint (ZMod p))) (s := ((0 : ZMod p) : OnePoint (ZMod p)))
    (OnePoint.infty_ne_coe _) (OnePoint.infty_ne_coe _) (by simp)
  simp only [pointVector, one_smul, zero_smul, add_zero] at flat
  let Q : SubDegLowFlagData a' :=
    { F := valuationSubringInProof Φ c b'
      subgroupZMod_4 := fun g d hd => valuationSubringIdentity_12 Φ hb' g hd
      smulEq := fun r d hr => by simp only [valuationSubringInProof, Φ.smulTopEq r d hr]
      mean := valuationSubringEqZero_3 Φ hc
      hMatrixEqZero := h01Impl
      addIdentity_9 := by rw [boxMidIdentityEq, flat, boxMidIdentityEq] }
  refine ⟨Q, fun v => rfl, fun ξ hξ => matrixNonpos_3 Φ hc hb' hξ, star, ?_, ?_⟩
  · have k1Impl : X.IsBalancedAt 1 Φ.b := zModMatrix_5 Φ (genInProof_6 Φ le_rfl) 0
    have e1 := (valuationSubringEqMatrix Φ hc (eqOrNeElim X 1) k1Impl (genInProof_6 Φ (i := 1) (by norm_num))).2
    have b1Impl : conePairing Φ.b (X.f 1) = 0 := (matrixIdentity_355 Φ (genInProof_6 Φ le_rfl) 0).1
    change dist (valuationSubringInProof Φ c b' (e p 0)) ((((p : ℝ≥0) + 1) / 2) • c.toLaxHom.mapFiltration (X.f 1)) ^ 2 = _
    rw [integrableOnEqIoi, valuationIdentity_3, matrixIdentity_2, matrixIdentityLipschitzWithEq, X.powIdentity_12 (valueNeZero_3 1), e1, b1Impl, matrixIdentity_201,
      valuationSubringEqPow_2 Φ hc (valueNeZero_3 0), powEqAevalIdentity, redIdentity_5 hM X, powIdentity_130 Φ, hbl]
    push_cast
    ring
  · intro G hG
    have ho : L2Filtration.IsOpposite ((G.finrankBound succSuccInjective).f 0) ((G.finrankBound succSuccInjective).h 0) := eqOrNeElim _ 0
    have hkbImpl : (G.finrankBound succSuccInjective).IsBalancedAt 0 Φ.b := by
      simpa [PointHyperplaneModel.IsBalancedAt] using
        ((AtTopCondition_3.zModEqMatrix Φ hG).2 (e p 0) (coordFunctional p 0) (eventuallyGtAtTopMono 0) (by simp)).1
    have hH : ∀ i ≤ 1, (G.finrankBound succSuccInjective).IsBalancedAt 0 (Φ.H (e p i)) := fun i hi => by
      interval_cases i
      · simpa [PointHyperplaneModel.IsBalancedAt] using AtTopCondition_3.genInProof_6 Φ hG (i := 1) (by norm_num)
      · simpa [PointHyperplaneModel.IsBalancedAt] using (zModEqZero_5 Φ (AtTopCondition_3.genInProof_6 Φ hG le_rfl) (valueNeZero_3 1)
          (eventuallyGtAtTopMono 0) (v := e p 0) (by simp) (by simp)).1
    obtain ⟨o, -, -⟩ := topDistIdentity hc ho hkbImpl
    exact ⟨_, nullCondition_6 c o, (valuationSubringEqMatrix Φ hc ho hkbImpl (hH 0 (by norm_num))).1,
      (valuationSubringEqMatrix Φ hc ho hkbImpl (hH 1 le_rfl)).1⟩
end ZModTailDistSigData
theorem leAntisymmSqLeSq [IsAlgClosed K] (hM : M.mass = 1) {X P : PointHyperplaneModel a} (hc : Compatible X P) {x : ℝ}
    (hx : x ≤ X.S ^ 2) (hs : (p ^ 2 + 1) * radius (P.f 0) ^ 2 ≤ P.aevalIdentity_4)
    (hd : dist (P.f 0) ((((p : ℝ≥0) + 1) / 2) • X.f 0) ^ 2 ≤ x / 2) : ExpSymCondition X P := by
  classical
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have setoidInProof : radius (P.pointFiltration OnePoint.infty) ^ 2 = radius (P.f 0) ^ 2 / 2 := by
    rw [← matrixEqPow, P.topConstSmul.matrixIdentity_87, ite_eq_left rfl, pairing, matrixEqPow]
  have placeInProof : P.IsStarExtremal := by
    apply leOfSqLeSqMulPow hM
    rw [setoidInProof]
    rw [redIdentity_5 hM P] at hs
    nlinarith
  refine ⟨hc, placeInProof, le_antisymm (completionIdentityBound hM X placeInProof) ?_⟩
  have g2 := completionIdentityEqPow hc
  have ddImpl := integrableOnEqIoi (P.f 0) ((((p : ℝ≥0) + 1) / 2) • X.f 0)
  rw [valuationIdentity_3, matrixIdentity_2, matrixIdentity] at ddImpl
  rw [pairing] at g2
  push_cast at ddImpl
  have g0Impl : 0 ≤ completionIdentity X P := dist_nonneg
  have s0 : 0 ≤ X.S := valueNonneg _
  nlinarith

end ArithmeticProofFramework.ResidueGeometry

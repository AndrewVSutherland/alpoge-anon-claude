module
public import P.Framework.PointHyperplaneModels.ModelConstruction.TgtSrc
import P.Framework.PointHyperplaneModels.ModelConstruction.TEqZero

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingSrcTheory
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open PointHyperplaneModel PerfectRingInfiniteTheory

theorem matrixEqMatrixIdentityEq {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N} (d : ZModSubAppLeComapData a b)
    {x x' z : M.F} (h : L2Filtration.IsOpposite (d.linearMapIff x) (d.linearMapIff x')) (hz : L2Filtration.PairingsCancelOnSteps x x' z) (t : ℝ≥0) :
    d.linearMapIff (z ⊞₂ t • x) = d.linearMapIff z ⊞₂ t • d.linearMapIff x := by
  have hk := matrixIdentity_36 d.toLaxHom h hz
  have hle : conePairing (d.linearMapIff z) (d.linearMapIff (t • x)) ≤ conePairing z (t • x) := by
    rw [ZModSubAppLeComapData.linearMapIff, ZModSubAppLeComapData.linearMapIff, matrixEq, matrixIdentity_2, matrixIdentity_2, hk.2.1]
  rw [ZModSubAppLeComapData.linearMapIff, antisymmMatrixBoundEq d.toLaxHom hle, matrixEq]
  rfl

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
structure SrcSubMembershipConstSrcData (σ : SubringGenEvalCanData K p) (l : ℝ≥0) (Φ : ZModTailDistSigData (l • σ.X) 0) (u : σ.S.src.M.F) : Prop where
  srcInProof_2 : LogbPrimePrimeCondition p σ.B.m l
  fromBlocksIdentity : σ.S.d.linearMapIff Φ.fromBlocksIdentity = σ.B.subMembership (BoundedWeight.const l).smulLogbPrime (BoundedWeight.const l).logbPrimeSmul 0
  mulSumProdUnivTwo : σ.S.d.linearMapIff u = σ.B.subMembership (BoundedWeight.const l).logbPrimeSmul (BoundedWeight.const l).smulLogbPrime 0
  fixed : ∀ g, σ.S.src.a.smul (valuationEqOne_7 p succSuccInjective g) u = u
  comapBoundZeroLeOneLe : σ.X.IsBalancedAt 0 u
def srcInProof {σ : SubringGenEvalCanData K p} (l : ℝ≥0) (u : σ.S.src.M.F) : σ.S.src.M.F :=
  u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0

namespace SrcSubMembershipConstSrcData
variable {σ : SubringGenEvalCanData K p} {l : ℝ≥0} {Φ : ZModTailDistSigData (l • σ.X) 0} {u : σ.S.src.M.F} (h : SrcSubMembershipConstSrcData σ l Φ u)
include h
theorem subMembershipSrc : L2Filtration.IsOpposite (σ.S.d.linearMapIff Φ.fromBlocksIdentity) (σ.S.d.linearMapIff u) := by
  rw [h.fromBlocksIdentity, h.mulSumProdUnivTwo]
  exact σ.B.subMembership_7 _ _ 0

theorem srcInProof_4 : (l • σ.X).IsBalancedAt 0 u :=
  (eqOrNeElim σ.X 0).smulStepCondition h.comapBoundZeroLeOneLe l

omit h in
theorem srcFixed (Φ : ZModTailDistSigData (l • σ.X) 0) : (l • σ.X).IsBalancedAt 0 Φ.fromBlocksIdentity := by
  have ho := eqOrNeElim (l • σ.X) 0
  exact ho.stepInProof (ZModTailDistSigData.AtTopCondition_3.zModEqMatrix Φ Φ.comapBoundZeroLeOneLe).1 (ho.smulStep ho.constSmulConst _)

omit h in
private theorem aevalIffSmul {z : σ.S.src.M.F} (hz : (l • σ.X).IsBalancedAt 0 z) :
    (l • σ.X').IsBalancedAt 0 (σ.S.d.linearMapIff z) := by
  have hc := σ.aevalIff_3.smul l
  show L2Filtration.PairingsCancelOnSteps ((l • σ.X').f 0) ((l • σ.X').h 0) (σ.S.d.linearMapIff z)
  rw [hc.1, hc.2]
  exact (matrixIdentity_36 σ.S.d.toLaxHom hc.comapBound hz).1

private theorem srcIdentity_2 :
    σ.S.d.linearMapIff Φ.b = σ.S.d.linearMapIff Φ.fromBlocksIdentity ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X').f 0 ∧
    σ.S.d.linearMapIff (srcInProof l u) = σ.S.d.linearMapIff u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X').h 0 := by
  have hc := σ.aevalIff_3.smul l
  have hb := (ZModTailDistSigData.AtTopCondition_3.zModEqMatrix Φ Φ.comapBoundZeroLeOneLe).1
  have ho := eqOrNeElim (l • σ.X') 0
  rw [ZModTailDistSigData.fromBlocksIdentity, srcInProof, matrixEqMatrixIdentityEq σ.S.d hc.comapBound.symm hb.symm, ← hc.2,
    matrixEqMatrixIdentityEq σ.S.d hc.comapBound.symm h.srcInProof_4.symm, ← hc.2,
    (ho.symm.smul _).xIdentity_4 (ho.smulStepCondition (aevalIffSmul hb) _).symm]
  exact ⟨rfl, rfl⟩

theorem srcIdentity (g : eventuallyFixingGL p) : σ.S.src.a.smul (valuationEqOne_7 p succSuccInjective g) (srcInProof l u) = srcInProof l u := by
  rw [srcInProof, PerfectRingInfiniteTheory.coneIdentityActIdentityEq, PerfectRingInfiniteTheory.actIdentity, h.fixed, PerfectRingInfiniteTheory.zModEq_2]

theorem srcInProof_3 : L2Filtration.IsOpposite (σ.S.d.linearMapIff Φ.b) (σ.S.d.linearMapIff (srcInProof l u)) := by
  have ho := eqOrNeElim (l • σ.X') 0
  rw [h.srcIdentity_2.1, h.srcIdentity_2.2]
  exact (ho.smul _).box h.subMembershipSrc (ho.smulStepCondition (aevalIffSmul (srcFixed Φ)) _)
    (ho.smulStepCondition (aevalIffSmul h.srcInProof_4) _)

theorem srcInProof_6 : L2Filtration.IsOpposite Φ.b (srcInProof l u) := matrixIdentityMatrixBound σ.S.d.toLaxHom h.srcInProof_3

theorem srcInProof_7 (δ : BoundedWeight) :
    L2Filtration.PairingsCancelOnSteps (σ.S.d.linearMapIff Φ.b) (σ.S.d.linearMapIff (srcInProof l u)) ((σ.B.ofWeight δ).f 1) := by
  have hP := eqOrNeElim (σ.B.ofWeight δ) 1
  have kf : ∀ γ, (σ.B.ofWeight δ).IsBalancedAt 1 ((σ.B.ofWeight γ).f 0) := fun γ =>
    (σ.B.topBoxCondition γ δ).impTopSmulEq (eventuallyGtAtTopMono 1) (by simp) (valueNeZero_3 0) (.inl (by simp))
  have hMap : ∀ γ, (σ.B.ofWeight δ).IsBalancedAt 1 ((σ.B.ofWeight γ).h 0) := fun γ =>
    (σ.B.topBoxCondition γ δ).inlInProof_21 _ (by norm_num)
  have el := σ.B.constEqv l
  have kl : (σ.B.ofWeight δ).IsBalancedAt 1 (σ.S.d.linearMapIff Φ.fromBlocksIdentity) :=
    ((σ.evalRingHomIdentity h.srcInProof_2 Φ).2.2.2.2 δ 1 le_rfl).1
  have k₁ : (σ.B.ofWeight δ).IsBalancedAt 1 (σ.S.d.linearMapIff Φ.b) := by
    rw [h.srcIdentity_2.1, ← el.1]
    exact hP.stepInProof kl (hP.smulStep (kf (BoundedWeight.const l)) _)
  have k₂ : (σ.B.ofWeight δ).IsBalancedAt 1 (σ.S.d.linearMapIff (srcInProof l u)) := by
    rw [h.srcIdentity_2.2, ← el.2, h.mulSumProdUnivTwo, SpectralRepresentation.subMembership]
    exact hP.stepInProof (hP.stepInProof (kf (BoundedWeight.const l).logbPrimeSmul) (hMap (BoundedWeight.const l).smulLogbPrime))
      (hP.smulStep (hMap (BoundedWeight.const l)) _)
  exact (matrixNonposMatrixIdentity h.srcInProof_3 hP k₁ k₂).1

theorem srcInProof_5 {G : PointHyperplaneModel σ.S.src.a} (hc : Compatible σ.X G) (hG : Φ.AtTopCondition_3 G 0)
    (hu : G.IsBalancedAt 1 u) :
    L2Filtration.PairingsCancelOnSteps Φ.b (srcInProof l u) (G.f 1) ∧ L2Filtration.PairingsCancelOnSteps Φ.b (srcInProof l u) (G.h 1) := by
  have ho := eqOrNeElim G 1
  have cardFactorial : G.IsBalancedAt 1 Φ.b := by
    simpa using ((ZModTailDistSigData.AtTopCondition_3.zModEqMatrix Φ hG).2 (e p 0) (coordFunctional p 0) (eventuallyGtAtTopMono 0) (by simp)).1
  have topEquivFin : G.IsBalancedAt 1 (srcInProof l u) :=
    ho.stepInProof hu (ho.smulStep (ho.smulStep (hc.inlInProof_21 G zero_ne_one) l) _)
  exact matrixNonposMatrixIdentity h.srcInProof_6 ho cardFactorial topEquivFin

theorem srcBound {z : σ.S.src.M.F} (hf : conePairing z ((l • σ.X).f 0) = 0)
    (hh : conePairing z ((l • σ.X).h 0) = 0)
    (h₁ : 0 ≤ conePairing z Φ.fromBlocksIdentity) (h₂ : 0 ≤ conePairing z u) : L2Filtration.PairingsCancelOnSteps Φ.b (srcInProof l u) z ∧ 0 ≤ conePairing z (srcInProof l u) := by
  have ho := eqOrNeElim (l • σ.X) 0
  have e := (ho.symm.smul (((p : ℝ≥0) + 1) / 2)).xIdentity_4
    (ho.smulStepCondition (ZModTailDistSigData.AtTopCondition_3.zModEqMatrix Φ Φ.comapBoundZeroLeOneLe).1 _).symm
  have i₁ := matrixBound z Φ.fromBlocksIdentity ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).f 0)
  have i₂ := matrixBound z u ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0)
  rw [ZModTailDistSigData.fromBlocksIdentity] at h₁ i₁
  rw [e, matrixIdentity_2, hf] at i₁
  rw [matrixIdentity_2, hh, ← srcInProof] at i₂
  exact ⟨h.srcInProof_6.comapBoundHA (by linarith), by linarith⟩

theorem srcEqConst {T : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)} (E : Ext (σ.S.finrankBound (valuationEqOne_7 p succSuccInjective)) T)
    {c : ZModSubAppLeComapData (σ.S.src.a.comp (valuationEqOne_7 p succSuccInjective)) T.src.a}
    (hc : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe c.toLaxHom Φ.b (E.i.linearMapIff (srcInProof l u)))
    (hd : ∀ x, conePairing (σ.S.d.linearMapIff x) (σ.S.d.linearMapIff Φ.b) ≤ conePairing x Φ.b →
      L2Filtration.PairingsCancelOnSteps (σ.S.d.linearMapIff Φ.b) (σ.S.d.linearMapIff (srcInProof l u)) (σ.S.d.linearMapIff x) →
        T.d.linearMapIff (c.linearMapIff x) = E.i'.linearMapIff (σ.S.d.linearMapIff x)) :
    T.d.linearMapIff (c.linearMapIff Φ.H₀ ⊞₂ E.i.linearMapIff (srcInProof l u)) = E.i'.linearMapIff ((σ.B.ofWeight (BoundedWeight.const l).primeLogbPrime).f 1) := by
  obtain ⟨-, hH, hip, -, -⟩ := σ.evalRingHomIdentity h.srcInProof_2 Φ
  have ho := h.srcInProof_3
  have mulIdentity_70 := h.srcInProof_7 (BoundedWeight.const l).primeLogbPrime
  have traceEqMul := ho.stepInProof ho.constSmul mulIdentity_70
  rw [← hH] at traceEqMul
  have e₁ := hd Φ.H₀ hip.le traceEqMul
  have e₂ : T.d.linearMapIff (E.i.linearMapIff (srcInProof l u)) = E.i'.linearMapIff (σ.S.d.linearMapIff (srcInProof l u)) := E.comm _
  have a₁ := hc.topInProof.matrixIdentity_61 (hc.comapBound Φ.H₀)
  rw [hc.lowIdentity] at a₁
  have hle : conePairing (T.d.linearMapIff (c.linearMapIff Φ.H₀)) (T.d.linearMapIff (E.i.linearMapIff (srcInProof l u))) ≤
      conePairing (c.linearMapIff Φ.H₀) (E.i.linearMapIff (srcInProof l u)) := by
    rw [e₁, e₂, SubAppZModLeComapData.linearMapIff, SubAppZModLeComapData.linearMapIff, matrixIdentity_20, ho.matrixIdentity_61 traceEqMul, hip]
    exact a₁.ge
  refine (antisymmMatrixBoundEq T.d.toLaxHom hle).trans ?_
  show T.d.linearMapIff _ ⊞₂ T.d.linearMapIff _ = _
  rw [e₁, e₂, SubAppZModLeComapData.linearMapIff, SubAppZModLeComapData.linearMapIff, SubAppZModLeComapData.linearMapIff, ← coneIdentity, hH, boxMidIdentityEq (σ.S.d.linearMapIff Φ.b),
    ho.xIdentity_4 mulIdentity_70]

theorem appBound :
    ∃ (T : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)) (E : Ext (σ.S.finrankBound (valuationEqOne_7 p succSuccInjective)) T) (Q : SubDegLowFlagData T.src.a),
    (∀ v ≠ 0, T.d.linearMapIff (Q.F v) = E.i'.linearMapIff ((σ.B.ofWeight (BoundedWeight.const l).primeLogbPrime).F (zMod_14 succSuccInjective v))) ∧
    (p ^ 2 + 1) * radius (Q.F (e p 0)) ^ 2 ≤ matrixInProof_54 (fun s => Q.F (pointVector s)) ^ 2 ∧
    (∀ G, Compatible σ.X G → Φ.AtTopCondition_3 G 0 → G.IsBalancedAt 1 u → Q.AtTopCondition_3 ((G.finrankBound succSuccInjective).topNullCondition E.i)) ∧
    ∀ z, conePairing z ((l • σ.X).f 0) = 0 → conePairing z ((l • σ.X).h 0) = 0 → 0 ≤ conePairing z Φ.H₀ → 0 ≤ conePairing z Φ.fromBlocksIdentity →
      0 ≤ conePairing z u → 0 ≤ conePairing (E.i.linearMapIff z) (Q.F (e p 0)) := by
  obtain ⟨T, E, c, hc, hci, hd⟩ :=
    existsExtSrc (σ.S.finrankBound (valuationEqOne_7 p succSuccInjective)) Φ.b (srcInProof l u) h.srcInProof_3 Φ.filterUpwardsIsAlgClosedEq h.srcIdentity
  obtain ⟨Q, hQ, -, hstar, -, hLeadDistinct⟩ := ZModTailDistSigData.appBound Φ σ.S.src.one (σ.evalRingHomIdentity h.srcInProof_2 Φ).1.le
    c hc fun g => (E.i.zModEq g _).symm.trans (congrArg E.i.linearMapIff (h.srcIdentity g))
  have h0 : T.d.linearMapIff (Q.F (e p 0)) = E.i'.linearMapIff ((σ.B.ofWeight (BoundedWeight.const l).primeLogbPrime).f 1) := by
    rw [hQ]
    exact h.srcEqConst E hc hd
  refine ⟨T, E, Q, fun v hvImpl => ?_, hstar, fun G rangeConst hG hu => ?_, fun z hf hh hH hbl hu => ?_⟩
  · obtain ⟨g, rfl⟩ := PerfectRingInfiniteTheory.zModIdentity_3 hvImpl
    rw [← Q.subgroupZMod_4 g _ (valueNeZero_3 0), ZModSubAppLeComapData.zModEq, h0, ← SubAppZModLeComapData.zModEq]
    congr 1
    exact PerfectRingInfiniteTheory.addEqZMod_2 _ g 0
  · obtain ⟨G', hcar, hMvPolynomialIdentity_14⟩ := hLeadDistinct G hG
    obtain ⟨k₁, k₂⟩ := h.srcInProof_5 rangeConst hG hu
    rw [SubDegLowFlagData.AtTopCondition_3, IsBalancedAt, IsBalancedAt, hcar.1, hcar.2,
      hci ((G.finrankBound succSuccInjective).f 0) (by rw [PointHyperplaneModel.coeffIdentity_10]; simpa using k₁),
      hci ((G.finrankBound succSuccInjective).h 0) (by rw [PointHyperplaneModel.finrankBoundIdentity_2]; simpa using k₂)] at hMvPolynomialIdentity_14
    exact hMvPolynomialIdentity_14
  · obtain ⟨mulLeCast, nz⟩ := h.srcBound hf hh hbl hu
    rw [hQ, ← hci z mulLeCast]
    have i₁ := matrixBound (c.linearMapIff z) (c.linearMapIff Φ.H₀) (E.i.linearMapIff (srcInProof l u))
    have i₂ : conePairing z Φ.H₀ ≤ conePairing (c.linearMapIff z) (c.linearMapIff Φ.H₀) := matrixBound_10 c.toLaxHom z Φ.H₀
    have i₃ : conePairing (c.linearMapIff z) (E.i.linearMapIff (srcInProof l u)) = conePairing z (srcInProof l u) := by
      rw [hci z mulLeCast]
      exact matrixIdentity_20 _ _ _ _
    linarith

end SrcSubMembershipConstSrcData

end ArithmeticProofFramework.ResidueGeometry.PerfectRingSrcTheory

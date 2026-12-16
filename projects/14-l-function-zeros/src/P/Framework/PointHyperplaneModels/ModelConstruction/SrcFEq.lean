module

public import P.Framework.PointHyperplaneModels.ModelConstruction.FinSrc
public import P.Framework.PointHyperplaneModels.ModelConstruction.DenseDenseBaseToNNRealCoeData
import P.Framework.PointHyperplaneModels.ModelConstruction.TEqZero
import P.Framework.PointHyperplaneModels.ModelConstruction.MatrixNonneg
import P.Framework.PointHyperplaneModels.ModelConstruction.SrcFixed
import P.Framework.PointHyperplaneModels.ModelConstruction.SubgroupZModEq
import P.Framework.PointHyperplaneModels.ModelConstruction.Over

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open PointHyperplaneModel
namespace SubringGenEvalCanData
variable (σ : SubringGenEvalCanData K p)
def ConstXIdentityCondition (G : PointHyperplaneModel σ.S.src.a) : Prop :=
  ∃ (γ : BoundedWeight (p := p)) (C : ℝ≥0), σ.SrcCompatAevalIffTgtData G γ ∧ Le G (C • σ.X)
theorem constXIdentity : σ.ConstXIdentityCondition σ.X := by
  have h := σ.constInProof_3 1
  rw [PointHyperplaneModel.xIdentity_5] at h
  exact ⟨_, 1, h, by rw [PointHyperplaneModel.xIdentity_5]; exact Le.reflImpl _⟩
theorem ConstXIdentityCondition.push {σ : SubringGenEvalCanData K p} {G} (h : σ.ConstXIdentityCondition G) {T} (E : Ext σ.S T) :
    (σ.push E).ConstXIdentityCondition (G.topNullCondition E.i) := by
  obtain ⟨γ, C, hG, hC⟩ := h
  exact ⟨γ, C, hG.push E, evalIdentityFinrankBoundEq_2 E.i C σ.X ▸ hC.topNullCondition E.i⟩
theorem ConstXIdentityCondition.evalIdentity_3 {σ : SubringGenEvalCanData K p} {G} (h : σ.ConstXIdentityCondition G) : σ.evalIdentity_3.ConstXIdentityCondition G.evalIdentity_3 := by
  obtain ⟨γ, C, hG, hC⟩ := h
  exact ⟨γ, C, hG.evalIdentity_3, evalIdentityIdentity_6 C σ.X ▸ hC.evalIdentity_3⟩
omit [IsAlgClosed K] in
private theorem ConstXIdentityCondition.topBoxCondition {σ : SubringGenEvalCanData K p} {G} (h : σ.ConstXIdentityCondition G) : Compatible σ.X G := by
  let ⟨_, _, hG, _⟩ := h
  exact hG.compat
private theorem existsSubgroupZModExt_3 {l : ℝ≥0} (hl : LogbPrimePrimeCondition p σ.B.m l) :
    ∃ (T : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)) (E : Ext σ.S T) (Φ : ZModTailDistSigData (l • σ.X.topNullCondition E.i) 0), Φ.ValuationCondition E.i ∧
      T.d.linearMapIff Φ.fromBlocksIdentity = (σ.push E).B.subMembership (BoundedWeight.const l).smulLogbPrime (BoundedWeight.const l).logbPrimeSmul 0 ∧
      ∀ G, σ.ConstXIdentityCondition G → Φ.AtTopCondition_3 (G.topNullCondition E.i) 0 := by
  obtain ⟨T, E, Φ, good, subMembership⟩ := σ.valuationConditionEqPush hl
  have comapBoundZeroLeOneLe : ∀ G, σ.ConstXIdentityCondition G → Φ.AtTopCondition_3 (G.topNullCondition E.i) 0 := fun G ⟨_, _, hG, hC⟩ =>
    σ.finSrc hl hG hC E.i Φ good
  refine ⟨T, E, ?_⟩
  revert Φ
  rw [evalIdentityFinrankBoundEq_2]
  exact fun Φ good subMembership comapBoundZeroLeOneLe => ⟨Φ, good, subMembership, comapBoundZeroLeOneLe⟩
private theorem matrixIdentity_111 {O O' : FamIsClosedIInterData K (eventuallyFixingGL p)} (i : SubAppZModLeComapData O.a O'.a) (x y : O.M.F) :
    conePairing (i.linearMapIff x) (i.linearMapIff y) = conePairing x y :=
  matrixIdentity_20 _ _ x y
private theorem matrixBoundSubgroupZMod {O O' : FamIsClosedIInterData K (eventuallyFixingGL p)} (G : PointHyperplaneModel O.a)
    (i : SubAppZModLeComapData (O.a.comp (rankLeMinpoly p)) O'.a) (j : ℕ) {z : O'.M.F} (h : (G.evalIdentity_3.topNullCondition i).IsBalancedAt j z) :
    (G.topNullCondition i.extFinrankBound).IsBalancedAt j z :=
  ((congrArg₂ (L2Filtration.PairingsCancelOnSteps · · z) (congrArg i.linearMapIff (evalIdentityIdentity G j))
    (congrArg i.linearMapIff (evalIdentityIdentity_3 G j))).mp h).symm
theorem matrixBound_221 {l : ℝ≥0} (hl : LogbPrimePrimeCondition p σ.B.m l) :
    ∃ (T : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)) (E : Ext σ.S T) (u : T.src.M.F),
      T.d.linearMapIff u = (σ.push E).B.subMembership (BoundedWeight.const l).logbPrimeSmul (BoundedWeight.const l).smulLogbPrime 0 ∧
      (∀ g, T.src.a.smul (valuationEqOne_7 p succSuccInjective g) u = u) ∧ (σ.X.topNullCondition E.i).IsBalancedAt 0 u ∧
      (∀ G, σ.ConstXIdentityCondition G → (G.topNullCondition E.i).IsBalancedAt 1 u) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, coordFunctional p 2 v = 0 → IsNonzeroFinitelySupported p ψ → ψ v ≠ 0 → L2Filtration.PairingsCancelAt (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ conePairing (L2Filtration.ofLatticeElement (E.i.hom.app Unit A)) u := by
  have hl' : LogbPrimePrimeCondition p σ.evalIdentity_3.B.m l := by simpa using hl
  obtain ⟨T, E, Φ, good, subMembership⟩ := σ.evalIdentity_3.valuationConditionEqPush hl'
  have key : ∀ G, σ.ConstXIdentityCondition G → (G.evalIdentity_3.topNullCondition E.i).IsBalancedAt 0 Φ.fromBlocksIdentity ∧ (G.evalIdentity_3.topNullCondition E.i).IsBalancedAt 1 Φ.fromBlocksIdentity :=
    fun G hG => by
      obtain ⟨γ, C, hG, hC⟩ := hG.evalIdentity_3
      have hc : Compatible ((l • σ.evalIdentity_3.X).topNullCondition E.i) (G.evalIdentity_3.topNullCondition E.i) :=
        (iffSetoidMatrix E.i).2 (by simpa only [PointHyperplaneModel.xIdentity_5] using hG.compat.smul l 1)
      have hk := σ.evalIdentity_3.finSrc hl' hG hC E.i Φ good
      exact ⟨(PerfectRingInfiniteTheory.eqOrNeElim _ 0).stepInProof (ZModTailDistSigData.AtTopCondition_3.zModEqMatrix Φ hk).1
        ((PerfectRingInfiniteTheory.eqOrNeElim _ 0).smulStep hc.2.1 _), (Φ.stepSmulStep hc (hk 2 le_rfl) 0).2⟩
  refine ⟨T.finrankBound (rankLeMinpoly p), E.extFinrankBound, Φ.fromBlocksIdentity, ?_, fun g => ?_,
    matrixBoundSubgroupZMod σ.X E.i 0 (key _ σ.constXIdentity).1,
    fun G hG => matrixBoundSubgroupZMod G E.i 1 (key G hG).2, fun A hA => ?_⟩
  · refine subMembership.trans ?_
    simp only [SpectralRepresentation.subMembership, SpectralRepresentation.evalIdentityFinrankBoundEq, SpectralRepresentation.evalIdentityIdentity_9]
    rw [boxMidIdentityEq]
    exact congrArg₂ (· ⊞₂ ·) (congrArg E.i'.linearMapIff (evalIdentityIdentity_3 _ 0)) (congrArg E.i'.linearMapIff (evalIdentityIdentity _ 0))
  · change T.src.a.smul (rankLeMinpoly p (valuationEqOne_7 p succSuccInjective g)) Φ.fromBlocksIdentity = Φ.fromBlocksIdentity
    rw [rangeEq]
    exact Φ.isAlgClosedUnusedSectionVarsEq _
  · have h := PerfectRingSrcTheory.matrixNonneg_16 Φ good (z := L2Filtration.ofLatticeElement A) (by
      show conePairing _ (E.i.linearMapIff (l • σ.X.evalIdentity_3.h 0)) = 0
      rw [matrixIdentity_111, matrixIdentity_2, evalIdentityIdentity_3]
      exact mul_eq_zero_of_right _ (PerfectRingSrcTheory.matrixIdentity_268 σ.X hA (valueNeZero_3 0) (by simp)).1)
      fun v hvImpl h₂ => by
        show conePairing _ (E.i.linearMapIff (l • σ.X.evalIdentity_3.F v)) = 0
        rw [matrixIdentity_111, matrixIdentity_2]
        exact mul_eq_zero_of_right _ (PerfectRingSrcTheory.matrixIdentity_268 σ.X hA hvImpl h₂).2
    rwa [SubAppZModLeComapData.linearMapIff, coneEqApp_2] at h
private theorem appBoundSubgroupZMod {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {Q : SubDegLowFlagData a} {G G' : PointHyperplaneModel a}
    (h : Q.AtTopCondition_3 G) (e : G'.Eqv G) : Q.AtTopCondition_3 G' := by
  obtain ⟨e₁, e₂⟩ := e
  show L2Filtration.PairingsCancelOnSteps (G'.f 0) (G'.h 0) _ ∧ L2Filtration.PairingsCancelOnSteps (G'.f 0) (G'.h 0) _
  rw [e₁, e₂]
  exact h
theorem appBound {l : ℝ≥0} (hl : LogbPrimePrimeCondition p σ.B.m l) :
    ∃ (T : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)) (E : Ext σ.S T) (Q : SubDegLowFlagData T.src.a),
      (∀ v ≠ 0, T.d.linearMapIff (Q.F v) = ((σ.push E).B.ofWeight (BoundedWeight.const l).primeLogbPrime).F v) ∧
      (p ^ 2 + 1) * radius (Q.F (e p 0)) ^ 2 ≤ matrixInProof_54 (fun s => Q.F (pointVector s)) ^ 2 ∧
      (∀ G, σ.ConstXIdentityCondition G → Q.AtTopCondition_3 (G.topNullCondition E.i)) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, coordFunctional p 1 v = 0 → IsNonzeroFinitelySupported p ψ → ψ v ≠ 0 → L2Filtration.PairingsCancelAt (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ conePairing (L2Filtration.ofLatticeElement (E.i.hom.app Unit A)) (Q.F (e p 0)) := by
  obtain ⟨T₀, ⟨submoduleInProof_7⟩⟩ := logBound_8 succSuccInjective σ.S
  obtain ⟨T₁, E₁, u, hbq, hfix, hku, hAddLeLog, hpu⟩ := (σ.push submoduleInProof_7.E).matrixBound_221 (by simpa using hl)
  obtain ⟨T₂, E₂, Φ, good, hbl, hGoodPush⟩ := ((σ.push submoduleInProof_7.E).push E₁).existsSubgroupZModExt_3 (by simpa using hl)
  have link : PerfectRingSrcTheory.SrcSubMembershipConstSrcData (((σ.push submoduleInProof_7.E).push E₁).push E₂) l Φ (E₂.i.linearMapIff u) :=
    { srcInProof_2 := by simpa using hl
      fromBlocksIdentity := hbl
      mulSumProdUnivTwo := by
        refine (E₂.comm u).trans ?_
        rw [hbq]
        simp only [SpectralRepresentation.subMembership, SpectralRepresentation.evalIdentityFinrankBoundEq]
        exact coneIdentity _ _ _ _
      fixed := fun g => by rw [← SubAppZModLeComapData.zModEq, hfix]
      comapBoundZeroLeOneLe := (coneInProof_4 _ _).2 hku }
  obtain ⟨T, E, Q, hF, hSMemR, hK, hpos⟩ := link.appBound
  refine ⟨T, submoduleInProof_7.E'.trans ((E₁.finrankBound (valuationEqOne_7 p succSuccInjective)).trans ((E₂.finrankBound (valuationEqOne_7 p succSuccInjective)).trans E)), Q,
    fun v hvImpl => ?_, hSMemR, fun G hG => ?_, fun A hA => ?_⟩
  · rw [hF v hvImpl]
    simp only [SpectralRepresentation.evalIdentityFinrankBoundEq]
    exact congrArg (fun x => E.i'.linearMapIff (E₂.i'.linearMapIff (E₁.i'.linearMapIff x))) ((submoduleInProof_7.eqvFinrankBound _).F hvImpl).symm
  · have hG₁ := (hG.push submoduleInProof_7.E).push E₁
    exact appBoundSubgroupZMod (hK _ ((iffSetoidMatrix E₂.i).2 hG₁.topBoxCondition) (hGoodPush _ hG₁)
      ((coneInProof_4 _ _).2 (hAddLeLog _ (hG.push submoduleInProof_7.E))))
      ⟨congrArg (fun x => E.i.linearMapIff (E₂.i.linearMapIff (E₁.i.linearMapIff x))) (submoduleInProof_7.comapAlgebraMap_2 G).1,
        congrArg (fun x => E.i.linearMapIff (E₂.i.linearMapIff (E₁.i.linearMapIff x))) (submoduleInProof_7.comapAlgebraMap_2 G).2⟩
  · have hA₀ := submoduleInProof_7.appInProof_2 σ.X 1 A hA
    have z₀ := (σ.X.topNullCondition submoduleInProof_7.E.i).matrixIdentity_184 (.inr (eventuallyGtAtTopMono 2)) hA₀ (v := e p 0)
      (ψ := coordFunctional p 0) (by simp) (eventuallyGtAtTopMono 0) (by simp)
    have h₀ : conePairing (E₂.i.linearMapIff (E₁.i.linearMapIff (L2Filtration.ofLatticeElement (submoduleInProof_7.E'.i.hom.app Unit A))))
        (l • E₂.i.linearMapIff (E₁.i.linearMapIff ((σ.X.topNullCondition submoduleInProof_7.E.i).H (coordFunctional p 0)))) = 0 := by
      rw [matrixIdentity_2, matrixIdentity_111, matrixIdentity_111, z₀.2, mul_zero]
    have hz : ∀ v ≠ 0, coordFunctional p 2 v = 0 → conePairing (E₂.i.linearMapIff (E₁.i.linearMapIff (L2Filtration.ofLatticeElement (submoduleInProof_7.E'.i.hom.app Unit A))))
        (l • E₂.i.linearMapIff (E₁.i.linearMapIff ((σ.X.topNullCondition submoduleInProof_7.E.i).F v))) = 0 := fun v hvImpl h₂ => by
      rw [matrixIdentity_2, matrixIdentity_111, matrixIdentity_111, (PerfectRingSrcTheory.matrixIdentity_268 _ hA₀ hvImpl h₂).1, mul_zero]
    have h := hpos _ (hz _ (valueNeZero_3 0) (by simp)) h₀ (PerfectRingSrcTheory.matrixNonneg_19 Φ good h₀ hz zero_ne_one)
      (PerfectRingSrcTheory.matrixNonneg_16 Φ good h₀ hz)
      (by rw [matrixIdentity_111]; simpa only [SubAppZModLeComapData.linearMapIff, coneEqApp_2] using hpu _ hA₀)
    simp only [SubAppZModLeComapData.linearMapIff, coneEqApp_2] at h
    exact h
theorem existsSubgroupZModExt_2 {l : ℝ≥0} (hl : LogbPrimePrimeCondition p σ.B.m l) :
    ∃ (T : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)) (E : Ext σ.S T) (P : PointHyperplaneModel T.src.a),
      (σ.push E).SrcCompatAevalIffTgtData P (BoundedWeight.const l).primeLogbPrime ∧
      ExpSymCondition (l • σ.X.topNullCondition E.i) P ∧ ∀ G, σ.ConstXIdentityCondition G → Compatible (G.topNullCondition E.i) P := by
  obtain ⟨T₁, E₁, Q', hF', -, hK', -⟩ := σ.evalIdentity_3.appBound (by simpa using hl)
  obtain ⟨T₂, E₂, Q, hF, hSMemR, hK, hpos⟩ := (σ.push E₁.extFinrankBound).appBound (by simpa using hl)
  obtain ⟨Q'', hAevalDistinct_6⟩ := PerfectRingSrcTheory.existsSmulEqMean Q' E₂.i.extFinrankBound
  have down : ∀ v ≠ 0, T₂.d.linearMapIff (Q''.F v) =
      E₂.i'.linearMapIff (E₁.i'.linearMapIff ((σ.B.ofWeight (BoundedWeight.const l).primeLogbPrime).evalIdentity_3.F v)) := fun v hvImpl => by
    rw [hAevalDistinct_6]
    refine (E₂.comm _).trans (congrArg E₂.i'.linearMapIff ((hF' v hvImpl).trans ?_))
    simp only [SpectralRepresentation.evalIdentityFinrankBoundEq, SpectralRepresentation.evalIdentityIdentity_9]
    rfl
  have up : T₂.d.linearMapIff (Q.F (e p 0)) =
      E₂.i'.linearMapIff (E₁.i'.linearMapIff ((σ.B.ofWeight (BoundedWeight.const l).primeLogbPrime).F (e p 0))) := by
    rw [hF _ (valueNeZero_3 0)]
    simp only [SpectralRepresentation.evalIdentityFinrankBoundEq]
    rfl
  have topInProof : L2Filtration.IsOpposite (Q.F (e p 0)) (Q''.F (e p 0)) := by
    refine matrixIdentityMatrixBound T₂.d.toLaxHom ?_
    show L2Filtration.IsOpposite (T₂.d.linearMapIff _) (T₂.d.linearMapIff _)
    rw [up, down _ (valueNeZero_3 0)]
    have o := PerfectRingInfiniteTheory.eqOrNeElim (σ.B.ofWeight (BoundedWeight.const l).primeLogbPrime) 0
    rw [← evalIdentityIdentity] at o
    exact (coneInProof_5 _ _).2 ((coneInProof_5 E₁.i'.hom (E₁.i'.logLeNatAbs Unit)).2 o)
  have supportIdentity : conePairing (Q.F (e p 0)) (Q''.F (e p 1)) = 0 := by
    refine le_antisymm ((matrixBound_10 T₂.d.toLaxHom _ _).trans (le_of_eq ?_)) ?_
    · show conePairing (T₂.d.linearMapIff _) (T₂.d.linearMapIff _) = 0
      rw [up, down _ (valueNeZero_3 1),
        show (σ.B.ofWeight (BoundedWeight.const l).primeLogbPrime).evalIdentity_3.F (e p 1) = _ from evalIdentityIdentity _ 1, matrixIdentity_111, matrixIdentity_111]
      exact (σ.B.ofWeight (BoundedWeight.const l).primeLogbPrime).conePairing_F_H_eq_zero
    · rw [matrixIdentity]
      refine PerfectRingSrcTheory.matrixNonneg_11 Q.mean fun t => ?_
      have hk := matrixBoundSubgroupZMod σ.X E₁.i 0 (hK' _ σ.evalIdentity_3.constXIdentity).2
      rw [hAevalDistinct_6, SubAppZModLeComapData.linearMapIff, FiniteMassSubmoduleSystem.coneEqApp]
      exact hpos _ fun v ψ hvImpl hψ h' =>
        PerfectRingSrcTheory.actionSmulEq _ (fun g hg => PerfectRingSrcTheory.subgroupZModEq_2 Q' g hg) hk hvImpl hψ h' t
  obtain ⟨P, overInProof_24, coeffInProof_61⟩ := existsIteEqLeft Q Q'' topInProof supportIdentity
  have houseInProof_7 : ∀ i, P.h i = Q''.F (e p i) := fun i => by
    rw [PointHyperplaneModel.h, coeffInProof_61 _ (eventuallyGtAtTopMono i), injectiveMonoIdentity]
  have compat : ∀ G, σ.ConstXIdentityCondition G → Compatible (G.topNullCondition (E₁.extFinrankBound.trans E₂).i) P := fun G hG =>
    ((PointHyperplaneModel.hQInProof (Q' := Q'') (fun i => overInProof_24 _) houseInProof_7 (hK _ (hG.push E₁.extFinrankBound))
      (appBoundSubgroupZMod (show Q''.AtTopCondition_3 ((G.evalIdentity_3.topNullCondition E₁.i).topNullCondition E₂.i.extFinrankBound) by
          obtain ⟨k₀, k₁⟩ := hK' _ hG.evalIdentity_3
          show _ ∧ _
          rw [hAevalDistinct_6, hAevalDistinct_6]
          exact ⟨(coneInProof_4 _ _).2 k₀, (coneInProof_4 _ _).2 k₁⟩)
        ⟨rfl, (evalIdentityIdentity_3 ((G.topNullCondition E₁.extFinrankBound.i).topNullCondition E₂.i) 0).trans
          (congrArg (fun x => E₂.i.linearMapIff (E₁.i.linearMapIff x)) (evalIdentityIdentity_3 G 0)).symm⟩)).symm.congr
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
  have X₀ := compat σ.X σ.constXIdentity
  have aevalIff_3 : T₂.d.NullCondition P ((σ.push (E₁.extFinrankBound.trans E₂)).B.ofWeight (BoundedWeight.const l).primeLogbPrime) := by
    show _ ∧ _
    rw [SpectralRepresentation.evalIdentityFinrankBoundEq]
    refine ⟨?_, ?_⟩
    · exact ((congrArg T₂.d.linearMapIff (overInProof_24 _)).trans up).symm
    · show _ = T₂.d.linearMapIff (P.H (coordFunctional p 0))
      rw [coeffInProof_61 _ (eventuallyGtAtTopMono 0), injectiveMonoIdentity, down _ (valueNeZero_3 0)]
      exact congrArg (fun x => E₂.i'.linearMapIff (E₁.i'.linearMapIff x)) (evalIdentityIdentity _ 0).symm
  exact ⟨T₂, _, P, ⟨X₀, aevalIff_3⟩, PerfectRingSrcTheory.sqEqSqValueNonneg ((σ.push _).constInProof_3 l) ⟨X₀, aevalIff_3⟩
    (by simpa only [PointHyperplaneModel.xIdentity_5] using X₀.smul l 1) (PointHyperplaneModel.redIdentityNullCondition T₂.src.one (by
      show (p ^ 2 + 1) * radius (P.F (e p 0)) ^ 2 ≤ matrixInProof_54 (fun s => P.F (pointVector s)) ^ 2
      simp only [overInProof_24]
      exact hSMemR))
    ((σ.push _).B.unusedSectionVarsSubMembership T₂.tgt.one _), compat⟩
omit [IsAlgClosed K] in
private theorem ConstXIdentityCondition.over {σ τ : SubringGenEvalCanData K p} {E : Ext σ.S τ.S} (o : PerfectRingSrcTheory.Over σ τ E) {G}
    (h : σ.ConstXIdentityCondition G) : τ.ConstXIdentityCondition (G.topNullCondition E.i) := by
  obtain ⟨γ, C, hG, hC⟩ := h
  refine ⟨γ, C, o.hasImpl hG, ?_⟩
  rw [o.X]
  exact evalIdentityFinrankBoundEq_2 E.i C σ.X ▸ hC.topNullCondition E.i
theorem existsSubgroupZModExt :
    ∃ (T : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)) (E : Ext σ.S T), Nonempty (DenseDenseBaseToNNRealCoeData (σ.X.topNullCondition E.i)) := by
  haveI := σ.B.fin
  obtain ⟨l, hd, hl⟩ := PerfectRingSrcTheory.denseRangeGe (p := p) σ.B.m
  choose T E P hP using fun (τ : SubringGenEvalCanData K p) n (h : LogbPrimePrimeCondition p τ.B.m (l n)) => τ.existsSubgroupZModExt_2 h
  let s : ℕ → {τ : SubringGenEvalCanData K p // τ.B.m = σ.B.m} := fun n =>
    Nat.rec (motive := fun _ => {τ : SubringGenEvalCanData K p // τ.B.m = σ.B.m}) ⟨σ, rfl⟩
      (fun k τ => ⟨τ.1.push (E τ.1 k (by rw [τ.2]; exact hl k)),
        (SpectralRepresentation.evalIdentityEq _ τ.1.S.tgt.one _).trans τ.2⟩) n
  have hs : ∀ n, LogbPrimePrimeCondition p (s n).1.B.m (l n) := fun n => by rw [(s n).2]; exact hl n
  obtain ⟨Ω, L, hL, hmapImpl⟩ := PerfectRingSrcTheory.extIdentity (fun n => (s n).1) (fun n => E _ n (hs n))
    fun n => PerfectRingSrcTheory.overPush _ _
  let Q : ℕ → PointHyperplaneModel Ω.S.src.a := fun n => (P _ n (hs n)).topNullCondition (L (n + 1)).i
  have key : ∀ m n, m + 1 ≤ n → ∃ Y : PointHyperplaneModel (s n).1.S.src.a, (s n).1.ConstXIdentityCondition Y ∧
      Y.topNullCondition (L n).i = Q m := fun m n h => by
    induction n, h using Nat.le_induction with
    | base =>
      obtain ⟨hH, hI, -⟩ := hP _ m (hs m)
      exact ⟨_, ⟨_, p * l m, hH,
        by simpa only [PointHyperplaneModel.mulIdentity_29] using (hI.le (T _ _ _).src.one).2⟩, rfl⟩
    | succ n _ ih =>
      obtain ⟨Y, hY, e⟩ := ih
      exact ⟨Y.topNullCondition (E _ n (hs n)).i, ConstXIdentityCondition.over (PerfectRingSrcTheory.overPush _ _) hY, (hmapImpl n Y).trans e⟩
  have all : ∀ m n, Compatible (Q m) (Q n) := by
    suffices lt : ∀ m n, m + 1 ≤ n → Compatible (Q m) (Q n) from fun m n => by
      rcases lt_trichotomy m n with h | rfl | h
      exacts [lt m n h, topConstSmul _, (lt n m h).symm]
    intro m n h
    obtain ⟨Y, hY, e⟩ := key m n h
    have c := (iffSetoidMatrix (L (n + 1)).i).2 ((hP _ n (hs n)).2.2 _ hY)
    rwa [hmapImpl, e] at c
  have pick : ∀ t ∈ Set.range l, Ω.SrcCompatAevalIffTgtData (Q (Function.invFun l t)) (BoundedWeight.const t).primeLogbPrime ∧
      ExpSymCondition (t • Ω.X) (Q (Function.invFun l t)) := fun t ht => by
    have e := Function.invFun_eq ht
    generalize Function.invFun l t = k at e ⊢
    subst e
    have h := (hP _ k (hs k)).2.1.nullCondition (T _ _ _).src.one (nullCondition_7 (L (k + 1)).i _)
      (nullCondition_7 (L (k + 1)).i _)
    erw [evalIdentityFinrankBoundEq_2, ← (hL (k + 1)).X] at h
    exact ⟨(hL _).hasImpl (hP _ k (hs k)).1, h⟩
  refine ⟨Ω.S, L 0, ?_⟩
  erw [← (hL 0).X]
  exact ⟨⟨Set.range l, hd, fun t => Q (Function.invFun l t), fun t ht => (pick t ht).2,
    fun t ht => (pick t ht).1.compat, fun _ _ _ _ => all _ _,
    fun t ht t' ht' h₀ h₁ h₂ => (PerfectRingSrcTheory.sqEqSqValueNonneg (pick t ht).1 (pick t' ht').1 (all _ _)
      (pick t' ht').2.placeInProof (Ω.B.constInProof_7 Ω.S.tgt.one h₀ h₁ h₂)).le Ω.S.src.one⟩⟩
end SubringGenEvalCanData

end ArithmeticProofFramework.ResidueGeometry

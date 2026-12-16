module

public import P.Framework.PointHyperplaneModels.ModelConstruction.LeAntisymmSqLeSq
public import P.Framework.PointHyperplaneModels.ModelConstruction.SuppBack
import P.Framework.PointHyperplaneModels.ModelConstruction.Hat
import P.Framework.PointHyperplaneModels.ModelConstruction.EvalRingHomIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]
open PointHyperplaneModel
structure SubringGenEvalCanData (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Infinite K] [CharP K p]
    [PerfectRing K p] [Algebra (ZMod p) K] : Type 1 where
  S : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)
  X : PointHyperplaneModel S.src.a
  X' : PointHyperplaneModel S.tgt.a
  aevalIff_3 : S.d.NullCondition X X'
  B : SpectralRepresentation X'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] in
theorem Ext.nullCondition {S T : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)} (E : Ext S T) {X : PointHyperplaneModel S.src.a}
    {X' : PointHyperplaneModel S.tgt.a} (h : S.d.NullCondition X X') : T.d.NullCondition (X.topNullCondition E.i) (X'.topNullCondition E.i') :=
  ⟨(congrArg E.i'.linearMapIff h.1).trans (E.comm _).symm, (congrArg E.i'.linearMapIff h.2).trans (E.comm _).symm⟩

namespace SubringGenEvalCanData
variable (σ : SubringGenEvalCanData K p)
@[reducible] def push {T : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)} (E : Ext σ.S T) : SubringGenEvalCanData K p :=
  ⟨T, σ.X.topNullCondition E.i, σ.X'.topNullCondition E.i', E.nullCondition σ.aevalIff_3, σ.B.map σ.S.tgt.one E.i'⟩
@[reducible] def evalIdentity_3 : SubringGenEvalCanData K p :=
  ⟨σ.S.finrankBound (rankLeMinpoly p), σ.X.evalIdentity_3, σ.X'.evalIdentity_3, σ.aevalIff_3.evalIdentity_3, σ.B.evalIdentity_3 σ.S.tgt.one⟩
structure SrcCompatAevalIffTgtData (Y : PointHyperplaneModel σ.S.src.a) (γ : BoundedWeight (p := p)) : Prop where
  compat : Compatible σ.X Y
  aevalIff_3 : σ.S.d.NullCondition Y (σ.B.ofWeight γ)
theorem constInProof_3 (l : ℝ≥0) : σ.SrcCompatAevalIffTgtData (l • σ.X) (.const l) where
  compat := by simpa only [PointHyperplaneModel.xIdentity_5] using σ.X.topConstSmul.smul 1 l
  aevalIff_3 := ⟨(σ.B.constEqv l).1.trans (by simp [σ.aevalIff_3.1]; exact (matrixEq _ l _).symm),
    (σ.B.constEqv l).2.trans (by simp [σ.aevalIff_3.2]; exact (matrixEq _ l _).symm)⟩

theorem SrcCompatAevalIffTgtData.push {σ : SubringGenEvalCanData K p} {Y γ} (h : σ.SrcCompatAevalIffTgtData Y γ) {T} (E : Ext σ.S T) :
    (σ.push E).SrcCompatAevalIffTgtData (Y.topNullCondition E.i) γ :=
  ⟨(iffSetoidMatrix E.i).2 h.compat, σ.B.evalIdentityFinrankBoundEq σ.S.tgt.one E.i' γ ▸ E.nullCondition h.aevalIff_3⟩

theorem SrcCompatAevalIffTgtData.evalIdentity_3 {σ : SubringGenEvalCanData K p} {Y γ} (h : σ.SrcCompatAevalIffTgtData Y γ) : σ.evalIdentity_3.SrcCompatAevalIffTgtData Y.evalIdentity_3 γ :=
  ⟨h.compat.evalIdentity_3, σ.B.evalIdentityIdentity_9 σ.S.tgt.one γ ▸ h.aevalIff_3.evalIdentity_3⟩

private theorem comapBoundZeroLeOneLe {l : ℝ≥0} (hl : 0 < l) (Φ : ZModTailDistSigData (l • σ.X) 0) : Φ.AtTopCondition_3 σ.X 0 := by
  intro i hi
  have k := Φ.comapBoundZeroLeOneLe i hi
  simp only [polynomialMvPolynomial_2, nullConditionEq, smulEqEq, matrixIdentity_2] at k ⊢
  nlinarith [(mod_cast hl : (0 : ℝ) < l)]

theorem tendstoAtTop_4 {Y γ} (h : σ.SrcCompatAevalIffTgtData Y γ) (Φ : ZModTailDistSigData Y 0)
    (hK : polynomialMvPolynomial_2 (σ.X.f 2) (σ.X.h 2) Φ.H₀ ≤ 0) : Y.S ^ 2 = γ.measureLogbPrime σ.B.m :=
  PerfectRingOnePointTheory.tendstoAtTop_4 Φ σ.S.src.one σ.S.tgt.one σ.aevalIff_3 σ.B hK h.aevalIff_3

theorem constEqPow {l : ℝ≥0} (hl : LogbPrimePrimeCondition p σ.B.m l) (Φ : ZModTailDistSigData (l • σ.X) 0) :
    let P := σ.B.ofWeight (BoundedWeight.const l).primeLogbPrime
    radius (P.f 1) ^ 2 ≤ conePairing (σ.S.d.linearMapIff Φ.H₀) (P.f 1) ∧
      radius (P.f 1) ^ 2 =
        (p + 1) ^ 2 * radius ((l • σ.X).f 0) ^ 2 / 4 + (l • σ.X).S ^ 2 / 2 - (p + 1) * Φ.g :=
  PerfectRingOnePointTheory.constEqPow Φ σ.S.src.one σ.S.tgt.one σ.aevalIff_3 σ.B (σ.comapBoundZeroLeOneLe hl.1 Φ 2 le_rfl) hl
    (σ.constInProof_3 l).aevalIff_3

theorem evalRingHomIdentity {l : ℝ≥0} (hl : LogbPrimePrimeCondition p σ.B.m l) (Φ : ZModTailDistSigData (l • σ.X) 0) :
    let γ : BoundedWeight (p := p) := .const l
    radius Φ.fromBlocksIdentity ^ 2 = (l • σ.X).S ^ 2 / 2 ∧
      σ.S.d.linearMapIff Φ.H₀ = σ.S.d.linearMapIff Φ.b ⊞₂ (σ.B.ofWeight γ.primeLogbPrime).f 1 ∧
      conePairing (σ.S.d.linearMapIff Φ.H₀) (σ.S.d.linearMapIff Φ.b) = conePairing Φ.H₀ Φ.b ∧
      σ.S.d.linearMapIff Φ.sig = σ.S.d.linearMapIff Φ.fromBlocksIdentity ⊞₂ σ.B.subMembership γ.logbPrimeSmul γ.smulLogbPrime 1 ∧
      ∀ δ i, 1 ≤ i → (σ.B.ofWeight δ).IsBalancedAt i (σ.S.d.linearMapIff Φ.fromBlocksIdentity) ∧
        conePairing (σ.S.d.linearMapIff Φ.fromBlocksIdentity) ((σ.B.ofWeight δ).f i) = 0 :=
  let ⟨h₁, h₂⟩ := σ.constEqPow hl Φ
  PerfectRingSigTheory.evalRingHomIdentity Φ σ.S.src.one σ.S.tgt.one σ.aevalIff_3 (σ.comapBoundZeroLeOneLe hl.1 Φ) (σ.constInProof_3 l).aevalIff_3 h₁ h₂

end SubringGenEvalCanData

end ArithmeticProofFramework.ResidueGeometry

module

public import P.Framework.PointHyperplaneModels.ModelConstruction.TsubTsubEqMinTsubAddMin
public import P.Framework.PointHyperplaneModels.ModelConstruction.LeAntisymmSqLeSq
public import P.Framework.PointHyperplaneModels.ModelConstruction.SuppBack
import P.Framework.PointHyperplaneModels.ModelConstruction.MatrixIdentity
import P.Framework.PointHyperplaneModels.ModelConstruction.Hat

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingSigTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel PerfectRingInfiniteTheory
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N} {d : ZModSubAppLeComapData a b}
  {X Y : PointHyperplaneModel a} {X' : PointHyperplaneModel b} (Φ : ZModTailDistSigData Y 0) {B : SpectralRepresentation X'} {γ : BoundedWeight (p := p)}
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem matrixIdentityLowIdentityEq {x x' z : M.F} (h : L2Filtration.IsOpposite (d.linearMapIff x) (d.linearMapIff x'))
    (hz : L2Filtration.PairingsCancelOnSteps x x' z) (t : ℝ≥0) : d.linearMapIff (z ⊞₂ t • x) = d.linearMapIff z ⊞₂ t • d.linearMapIff x := by
  have k := (matrixIdentity_36 d.toLaxHom h hz).2.1
  simp only [ZModSubAppLeComapData.linearMapIff] at k ⊢
  rw [antisymmMatrixBoundEq _ (le_of_eq (by rw [matrixEq, matrixIdentity_2, matrixIdentity_2, k])), matrixEq]
theorem addIdentity_419 {Y' : PointHyperplaneModel b} (hY : d.NullCondition Y Y') :
    d.linearMapIff Φ.fromBlocksIdentity = d.linearMapIff Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.h 0 := by
  rw [ZModTailDistSigData.fromBlocksIdentity, matrixIdentityLowIdentityEq hY.comapBound.symm
    (eventuallyOfForall Φ (negNonposMatrix (Φ.comapBoundZeroLeOneLe 0 (by norm_num)))).symm, hY.2]
theorem sigEqAdd {Y' : PointHyperplaneModel b} (hY : d.NullCondition Y Y') :
    d.linearMapIff Φ.sig = d.linearMapIff Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.V' := by
  have hV := tsubTsubEqMinEq hY
  rw [ZModTailDistSigData.sig, matrixIdentityLowIdentityEq (hV.1 ▸ hV.2 ▸ Y'.zeroNeOneSub.symm) Φ.atTopTop.1.symm, hV.2]
variable [IsAlgClosed K] (hM : M.mass = 1) (hN : N.mass = 1)
include hN in
theorem signIdentityFinrankBound (hX : d.NullCondition X X') (hK : Φ.AtTopCondition_3 X 0) (B : SpectralRepresentation X') (i : ℕ) :
    NegZeroBoxCondition B (i + 1) (d.linearMapIff Φ.b) := by
  intro δ
  have step := fun t => (B.finrankBound hN succSuccInjective).comapBound hN ((d.linearMapIff Φ.b).step t) (fun v φ hφ hvImpl => by
    have hv' : zMod_14 succSuccInjective v ≠ 0 := fun h => hvImpl (by rw [← zModIdentity_18 succSuccInjective, h, map_zero])
    have topInProof := X'.valueEqZero_32 (hφ.finsuppLcomapDomain succSuccInjective) (d := zMod_14 succSuccInjective v) (by rwa [zModIdentity_18])
    change L2Filtration.PairingsCancelAt (X'.F (zMod_14 succSuccInjective v)) (X'.H (finsuppLcomapDomain succSuccInjective φ)) _
    rw [hX.F hv', hX.H (hφ.finsuppLcomapDomain succSuccInjective)] at topInProof ⊢
    exact (matrixIdentity_36 d.toLaxHom topInProof ((hK.zModEqMatrix Φ).2 v φ hφ hvImpl).1).1 t) δ (e p i) (coordFunctional p i)
    (eventuallyGtAtTopMono i) (by simp)
  have hf := PerfectRingOnePointTheory.matrixEqZero_31 (fun t => (step t).1) (normIdentity _ (valueNeZero_3 i))
  have hh := PerfectRingOnePointTheory.matrixEqZero_31 (fun t => (step t).2) (valueEqZero_89 _ (eventuallyGtAtTopMono i))
  rw [B.finrankBoundIdentity_3, ← PointHyperplaneModel.f, coeffIdentity_10] at hf
  rw [B.finrankBoundIdentity_3, ← PointHyperplaneModel.h, finrankBoundIdentity_2] at hh
  exact ⟨(eqOrNeElim _ (succSuccInjective i)).comapBoundHA (by rw [hf, hh, add_zero]), hf⟩
include hM in
theorem powEqMatrix_10 {P : N.F} (h0 : conePairing (d.linearMapIff Φ.b) P = 0) (h₁ : radius P ^ 2 ≤ conePairing (d.linearMapIff Φ.H₀) P)
    (h₂ : radius P ^ 2 = (p + 1) ^ 2 * radius (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    radius Φ.fromBlocksIdentity ^ 2 = Y.S ^ 2 / 2 ∧ d.linearMapIff Φ.H₀ = d.linearMapIff Φ.b ⊞₂ P ∧
      conePairing (d.linearMapIff Φ.H₀) (d.linearMapIff Φ.b) = conePairing Φ.H₀ Φ.b := by
  have totalDegreeIffEval : ∀ z, radius (d.linearMapIff z) = radius z := matrixIdentityLipschitzWithEq _
  have hQ : radius (d.linearMapIff Φ.b ⊞₂ P) ^ 2 = radius Φ.b ^ 2 + radius P ^ 2 := by rw [powEqMatrix, h0, totalDegreeIffEval]; ring
  have hx : radius (d.linearMapIff Φ.H₀) ^ 2 = Y.aevalIdentity_4 := by rw [totalDegreeIffEval, Φ.powEqAevalIdentity]
  have lb : _ ≤ conePairing (d.linearMapIff Φ.H₀) (d.linearMapIff Φ.b) := matrixBound_10 _ _ _; have := matrixEqPow_2 Φ (valueNeZero_3 0)
  have := redIdentity_5 hM Y; have := Φ.powIdentity_130; have := Φ.powBoundInProof_176 hM
  have eq := wIdentity (w := d.linearMapIff Φ.H₀) ((pow_le_pow_iff_left₀ (valueNonneg _) (valueNonneg _)
    two_ne_zero).1 (by linarith)) (by linarith)
  have up := matrixBound (d.linearMapIff Φ.H₀) (d.linearMapIff Φ.b) P
  have n := congrArg (fun z => radius z ^ 2) eq
  rw [← eq, matrixEqPow] at up
  exact ⟨by linarith, eq, by linarith⟩
omit [IsAlgClosed K] in
theorem zMod_8 {u : N.F} (h₁ : NegZeroBoxCondition B 1 u) :
    u ⊞₂ (B.ofWeight γ.primeLogbPrime).f 1 ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.ofWeight γ).V' =
      u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.ofWeight γ).h 0 ⊞₂ B.subMembership γ.logbPrimeSmul γ.smulLogbPrime 1 := by
  rw [← icoSmul B γ 1, V', boxIdentity]
  generalize ((p : ℝ≥0) + 1) / 2 = t
  have o := eqOrNeElim (B.ofWeight γ) 1
  have o' := o.symm.smul t
  have k := fun {x} (hx : (B.ofWeight γ).IsBalancedAt 1 x) => o.symm.smulStepCondition hx.symm t
  have c := eqOrNeExacts (B.topBoxCondition γ.primeLogbPrime γ) 1 1
  have l := o.smulStep (eqOrNeExacts_2 (B.topBoxCondition γ γ) 1 0) t
  rw [← o'.elimShiftEq (k (o.stepInProof (h₁ γ).1 c)) (k l),
    ← o'.elimShiftEq (k (o.stepInProof (h₁ γ).1 l)) (k c)]
  congr 1
  rw [boxMidIdentityEq, ← (eqOrNeElim _ 1).elimShiftEq
    ((eqOrNeElim _ 1).smulStep (eqOrNeExacts_2 (B.topBoxCondition γ γ.primeLogbPrime) 1 0) t) (h₁ γ.primeLogbPrime).1, boxMidIdentityEq _ u]
include hM hN in
theorem evalRingHomIdentity (hX : d.NullCondition X X') (hK : Φ.AtTopCondition_3 X 0) (hγ : d.NullCondition Y (B.ofWeight γ))
    (h₁ : radius ((B.ofWeight γ.primeLogbPrime).f 1) ^ 2 ≤ conePairing (d.linearMapIff Φ.H₀) ((B.ofWeight γ.primeLogbPrime).f 1))
    (h₂ : radius ((B.ofWeight γ.primeLogbPrime).f 1) ^ 2 =
      (p + 1) ^ 2 * radius (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    radius Φ.fromBlocksIdentity ^ 2 = Y.S ^ 2 / 2 ∧ d.linearMapIff Φ.H₀ = d.linearMapIff Φ.b ⊞₂ (B.ofWeight γ.primeLogbPrime).f 1 ∧
      conePairing (d.linearMapIff Φ.H₀) (d.linearMapIff Φ.b) = conePairing Φ.H₀ Φ.b ∧
      d.linearMapIff Φ.sig = d.linearMapIff Φ.fromBlocksIdentity ⊞₂ B.subMembership γ.logbPrimeSmul γ.smulLogbPrime 1 ∧
      ∀ δ i, 1 ≤ i → (B.ofWeight δ).IsBalancedAt i (d.linearMapIff Φ.fromBlocksIdentity) ∧ conePairing (d.linearMapIff Φ.fromBlocksIdentity) ((B.ofWeight δ).f i) = 0 := by
  have hb := signIdentityFinrankBound Φ hN hX hK B
  obtain ⟨e₁, e₂, e₃⟩ := powEqMatrix_10 Φ hM ((hb 0 γ.primeLogbPrime).2) h₁ h₂
  refine ⟨e₁, e₂, e₃, by rw [sigEqAdd Φ hγ, e₂, zMod_8 (hb 0), ← addIdentity_419 Φ hγ], fun δ i hi => ?_⟩
  rcases i with _ | j; · omega
  rw [addIdentity_419 Φ hγ]
  exact ((hb j).box ((subMembershipBox B γ (Nat.succ_ne_zero j).symm).smul _)) δ
end ArithmeticProofFramework.ResidueGeometry.PerfectRingSigTheory

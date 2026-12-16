module

public import P.GaloisResidueFamilies.DepthFamilyDistances.ZModLePow
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.PowLeMatrix

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.SysCoreTheory_3
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrixEqZero_94 (w : PairMemDomUpperData L) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ i, MeasurableCondition n (A i)) {E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal fun o i => E i o) {Γ : Type}
    {Z : MixedSampleSpace → Γ} (hEZ : Indep (fun o i => E i o) Z) :
    conePairing (entropyFiltration (w.A.res P) Z) (w.derivationInProof.lNeCard P n A E) = 0 := by
  have mkRep : w.derivationInProof.lNeCard P n A E =
      (w.derivationInProof.core P).evalEqZero_2 (ZeroFreeHalfPlane.Cone.lNeCard (w.derivationInProof.sys P hP) n A fun o i => E i o) := by
    unfold ZeroFreeHalfPlane.PairMemDomUpperData.lNeCard ZeroFreeHalfPlane.Cone.lNeCard
    simp only [ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl, dif_pos hP]
    exact (ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.spanIdentity_16 _ _ _ _).symm
  rw [mkRep]
  show conePairing (entropyFiltration (w.derivationInProof.A.res P) Z) _ = 0
  rw [← (w.derivationInProof.core P).rangeStepEq hEZ.2.1, ((w.derivationInProof.core P).isometryDistEqEq_2 _ _).1, matrixIdentity]
  have hConeIdentity_3 := ZeroFreeHalfPlane.Cone.spanIdentityEqv (w.derivationInProof.sys P hP) hA
  exact matrixEqZero_3 hEZ (hConeIdentity_3.isCentered _ hE) (ZeroFreeHalfPlane.Cone.submoduleMatrix_15 (w.derivationInProof.sys P hP) hA hE) (submoduleMatrix_3 hEZ.2.1)

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.SysCoreTheory_3

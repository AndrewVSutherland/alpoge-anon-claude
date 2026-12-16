module

public import P.ResidueConePoints.GaloisConjugateShifts.ContainsSpecialLinear
public import P.ResidueConePoints.PrimewiseSpans.InlIdentity
public import P.ResidueConePoints.PrimewiseSpans.DistEqCone
public import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ArtinLSeries.GaloisConjugateShifts.MeasureTheoryBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArtinLSeries.GaloisConjugateShifts

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aevalIdentityEqZ_2 {R : Type} [CommRing R] {r : ℕ} (a : R) (v : Fin (r + 1) → R) :
    ProjectiveLineCones.aevalIdentity_6 (-a) (ProjectiveLineCones.aevalIdentity_6 a v) = v := by
  simp only [ProjectiveLineCones.aevalIdentity_6, Matrix.mulVec_mulVec, ProjectiveLineCones.matrixIdentity_46, neg_add_cancel, ProjectiveLineCones.matrixEqOne_7, Matrix.one_mulVec]

theorem aevalIdentityEqZ_3 {R : Type} [CommRing R] {r : ℕ} (a : R) (v : Fin (r + 1) → R) :
    ProjectiveLineCones.aevalIdentity_6 a (ProjectiveLineCones.aevalIdentity_6 (-a) v) = v := by
  simp only [ProjectiveLineCones.aevalIdentity_6, Matrix.mulVec_mulVec, ProjectiveLineCones.matrixIdentity_46, add_neg_cancel, ProjectiveLineCones.matrixEqOne_7, Matrix.one_mulVec]

def toFunAevalIdentity_2 {R : Type} [CommRing R] {ι G : Type} {r : ℕ} (s : G → R) :
    ((ι × Fin (r + 1)) × G → R) ≃ ((ι × Fin (r + 1)) × G → R) where
  toFun V ν := ProjectiveLineCones.aevalIdentity_6 (s ν.2) (fun i => V ((ν.1.1, i), ν.2)) ν.1.2
  invFun V ν := ProjectiveLineCones.aevalIdentity_6 (-s ν.2) (fun i => V ((ν.1.1, i), ν.2)) ν.1.2
  left_inv V := by
    funext ν
    exact congrFun (aevalIdentityEqZ_2 (s ν.2) fun i => V ((ν.1.1, i), ν.2)) ν.1.2
  right_inv V := by
    funext ν
    exact congrFun (aevalIdentityEqZ_3 (s ν.2) fun i => V ((ν.1.1, i), ν.2)) ν.1.2

open Classical in
theorem addGtAevalIdentity_2 {P : Nat.Primes} {n : ℕ} {κ : Type} [Fintype κ] {r : ℕ}
    (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n))
    (hE : IsUniformLocal (fun o i => E i o)) :
    IsUniformLocal (fun o (ν : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      ProjectiveLineCones.aevalIdentity_6 (s ν.2) (fun i => E ((ν.1.1, i), ν.2) o) ν.1.2) :=
  ExportDependsOnTheory.submoduleIndep hE (toFunAevalIdentity_2 s)

set_option maxHeartbeats 800000 in
open Classical in
theorem derivationUnfoldGt (w : PairMemDomUpperData L) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {κ : Type} [Fintype κ] {r : ℕ}
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ β i, MeasurableCondition n (A β i)) (t : ℝ≥0)
    (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n))
    (hE : IsUniformLocal (fun o i => E i o)) :
    resInProof_7 w P n (fun β i => t • A β i) s E = t • resInProof_7 w P n A s E := by
  have h := w.derivationInProof.coreIdentityConeEq P h7 (a := fun ν : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A ν.1.1 ν.1.2)
    (fun ν => hA ν.1.1 ν.1.2) t (addGtAevalIdentity_2 s E hE)
  unfold resInProof_7
  exact h

set_option maxHeartbeats 800000 in
open Classical in
theorem valueEqZero_805 (w : PairMemDomUpperData L) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {κ : Type} [Fintype κ] {r : ℕ}
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ β i, MeasurableCondition n (A β i))
    (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n))
    (hE : IsUniformLocal (fun o i => E i o)) :
    (resInProof_7 w P n A s E).firstMoment = 0 := by
  have h := w.derivationInProof.valueEqZero_71 P h7 (fun ν => hA ν.1.1 ν.1.2) (addGtAevalIdentity_2 s E hE)
  unfold resInProof_7
  exact h

theorem distIdentity_41 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (x y : M.F) (t : ℝ≥0) :
    dist (t • x) (t • y) = t * dist x y :=
  ArithmeticProofFramework.RadialMetricAction.distIdentity t x y

end ArtinLSeries.GaloisConjugateShifts.MeasureTheoryBigOperatorsTheory

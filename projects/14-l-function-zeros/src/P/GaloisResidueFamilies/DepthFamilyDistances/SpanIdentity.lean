module
public import P.GaloisResidueFamilies.DepthFamilyDistances.ZModLePow
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound
public import P.ResidueConePoints.ProfileSpans.ValuePos

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.SysDifNegTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L}

open Classical in
theorem spanIdentity_111 (P : Nat.Primes) {n : ℕ} {a a' : MeasurableBddAboveCarrier L} (ha : ∀ τ, MeasurableCondition n (a τ))
    (ha' : ∀ τ, MeasurableCondition n (a' τ)) (E : Unit × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n))
    (hE : IsUniformLocal fun o i => E i o) :
    (boxSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.derivationInProof.coneImpl P n ((a + a') p.2) (E p)) =
      (boxSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.derivationInProof.coneImpl P n (a p.2) (E p)) ⊞₂
        (boxSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.derivationInProof.coneImpl P n (a' p.2) (E p)) := by
  have hu : ∀ p, IsUniformLocal (E p) := ((iffCardSubmoduleIndep (E := E)).1 hE).1
  simp only [Pi.add_apply]
  unfold ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl
  by_cases h7 : 7 ≤ (P : ℕ)
  · simp only [dif_pos h7]
    obtain ⟨ℒ, hfl, hmem, -, -⟩ := (w.derivationInProof.sys P h7).matrixEqZero_5 (n := n) (E := E) hE
    have hx : ∀ p : Unit × (L ≃ₐ[ℚ] L), spanRange (w.derivationInProof.sys P h7) n (a p.2) (E p) ∈ ℒ :=
      fun p => hmem p _ (ZeroFreeHalfPlane.Cone.coneSpanRange _ (ha p.2))
    have hx' : ∀ p : Unit × (L ≃ₐ[ℚ] L), spanRange (w.derivationInProof.sys P h7) n (a' p.2) (E p) ∈ ℒ :=
      fun p => hmem p _ (ZeroFreeHalfPlane.Cone.coneSpanRange _ (ha' p.2))
    have haddImpl : ∀ p : Unit × (L ≃ₐ[ℚ] L), spanRange (w.derivationInProof.sys P h7) n (a p.2 + a' p.2) (E p) =
        spanRange (w.derivationInProof.sys P h7) n (a p.2) (E p) ⊞₂ spanRange (w.derivationInProof.sys P h7) n (a' p.2) (E p) :=
      fun p => ZeroFreeHalfPlane.Cone.addEqCastAdd _ (ha p.2) (ha' p.2) (hu p)
    have e1 := ZeroFreeHalfPlane.Core.spanIdentity_10 (w.derivationInProof.core P) Finset.univ
      fun p : Unit × (L ≃ₐ[ℚ] L) => spanRange (w.derivationInProof.sys P h7) n (a p.2 + a' p.2) (E p)
    have e2 := ZeroFreeHalfPlane.Core.spanIdentity_10 (w.derivationInProof.core P) Finset.univ
      fun p : Unit × (L ≃ₐ[ℚ] L) => spanRange (w.derivationInProof.sys P h7) n (a p.2) (E p)
    have e3Impl := ZeroFreeHalfPlane.Core.spanIdentity_10 (w.derivationInProof.core P) Finset.univ
      fun p : Unit × (L ≃ₐ[ℚ] L) => spanRange (w.derivationInProof.sys P h7) n (a' p.2) (E p)
    rw [← e1, ← e2, ← e3Impl, ← (w.derivationInProof.core P).coneIdentityMatrixEq, ZeroFreeHalfPlane.spanIdentity_45 hfl _ hx hx']
    simp only [haddImpl]
  · simp only [dif_neg h7, ZeroFreeHalfPlane.spanEqZero_6, RadialMetricAction.boxEqTop]

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.SysDifNegTheory

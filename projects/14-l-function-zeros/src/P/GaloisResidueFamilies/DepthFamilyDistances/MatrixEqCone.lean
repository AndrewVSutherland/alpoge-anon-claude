module

public import P.GaloisResidueFamilies.DepthFamilyDistances.ZModLePow
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.PowLeMatrix
public import P.ResidueConePoints.ProfileSpans.SumLeMatrix

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.SumMapToListSysTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrixEqCone_11 (w : PairMemDomUpperData L) (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ i, MeasurableCondition n (A i)) {E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} {Θ : Type} [Fintype Θ] [DecidableEq Θ]
    {Q : MixedSampleSpace → Θ} (hGt_9 : IsUniformLocal (pairVariables (fun o i => E i o) Q)) :
    conePairing (entropyFiltration (w.A.res P) (pairVariables (fun o i => E i o) Q)) (w.derivationInProof.lNeCard P n A E) = ∑ i, ZeroFreeHalfPlane.Cone.eNNRealLeMetric P n (A i) := by
  classical
  have mkRep : w.derivationInProof.lNeCard P n A E =
      (w.derivationInProof.core P).evalEqZero_2 (ZeroFreeHalfPlane.Cone.lNeCard (w.derivationInProof.sys P hP) n A fun o α => E α o) := by
    unfold ZeroFreeHalfPlane.PairMemDomUpperData.lNeCard ZeroFreeHalfPlane.Cone.lNeCard
    simp only [ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl, dif_pos hP]
    exact (ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.spanIdentity_16 _ _ _ _).symm
  have hF : (w.derivationInProof.core P).evalEqZero_2 (entropyFiltration (w.derivationInProof.core P).W' (pairVariables (fun o i => E i o) Q)) =
      entropyFiltration (w.A.res P) (pairVariables (fun o i => E i o) Q) := (w.derivationInProof.core P).rangeStepEq hGt_9.1
  rw [mkRep, ← hF]
  refine (((w.derivationInProof.core P).isometryDistEqEq_2 _ _).1).trans ?_
  have squarefreeInProof_10 : IsUniformLocal fun o i => E i o := submoduleSubmoduleHA hGt_9
  have hHyx : ∀ α, IsUniformLocal fun ω => E α ω := fun α => ((iffCardSubmoduleIndep (E := E)).1 squarefreeInProof_10).1 α
  have hcoord : ∀ α, IsDeterminedBy (fun ω => E α ω) (pairVariables (fun o i => E i o) Q) :=
    fun α ω ω' h => congrFun (submoduleInjective _ _ ω ω' h) α
  have hENNRealGt : ∀ α, conePairing (entropyFiltration (w.derivationInProof.core P).W' (pairVariables (fun o i => E i o) Q))
      (ZeroFreeHalfPlane.spanRange (w.derivationInProof.sys P hP) n (A α) fun ω => E α ω) = ZeroFreeHalfPlane.Cone.eNNRealLeMetric P n (A α) := by
    intro α
    obtain ⟨m, Y, hind, h₁, h₂⟩ := ZeroFreeHalfPlane.Cone.existsSubmoduleIndep hGt_9 (hHyx α) (hcoord α)
    rw [leAntisymmSetoidBoundEq h₂ h₁]
    exact ZeroFreeHalfPlane.Cone.matrixIdentity_72 (w.derivationInProof.sys P hP) (hA α) (hHyx α) hind
  have hfix : ∀ α ∈ (Finset.univ : Finset σ).toList, IsFixedByStabilizer (pairVariables (fun o i => E i o) Q)
      (ZeroFreeHalfPlane.spanRange (w.derivationInProof.sys P hP) n (A α) fun ω => E α ω) :=
    fun α _ => ((ZeroFreeHalfPlane.Cone.spanRange_4 (w.derivationInProof.sys P hP) (hA α)).eqv.aevalEqU (hHyx α)).mono (hcoord α)
  have h := (ZeroFreeHalfPlane.Cone.submoduleMatrixEqMatrix hGt_9 (fun α => ZeroFreeHalfPlane.spanRange (w.derivationInProof.sys P hP) n (A α) fun ω => E α ω) _
    hfix).2
  show conePairing _ (boxSum Finset.univ fun α => ZeroFreeHalfPlane.spanRange (w.derivationInProof.sys P hP) n (A α) fun ω => E α ω) = _
  rw [boxSum, h, Finset.sum_map_toList]
  exact Finset.sum_congr rfl fun α _ => hENNRealGt α

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.SumMapToListSysTheory

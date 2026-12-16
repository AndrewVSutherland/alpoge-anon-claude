module

public import P.GaloisResidueFamilies.DepthFamilyDistances.ZModLePow
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.PowLeMatrix
public import P.GaloisPrimeEstimates.ModulusChanges.ZModGtSubmodule

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.PropDecidableAddRightTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zModGt_54 (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) {n : ℕ} [NeZero ((P : ℕ) ^ n)]
    {Ω v : ℕ} [NeZero Ω] [NeZero v] {X : MixedSampleSpace → expIdentity w.D (Ω * v)} (hX : IsUniformLocal X) (hm : (P : ℕ) ^ n ≤ Ω) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n),
      w.ScCondition P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / Ω) E (fun _ => w.submoduleInProof_5 1 X) ∧
        Indep (fun o i => E i o) fun o => (zMod_63 w.D Ω v (X o)).2 := by
  letI : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨hU, -, hUV⟩ := zModGt_15 hX
  have locInProof_65 : Loc fun o => (zMod_63 w.D Ω v (X o)).2 := hUV.2.1
  obtain ⟨E', hEImpl, hByIdentity_25⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.ScHYTheory.zModGtSubmodule w hP n hm hU locInProof_65 hUV
  let g : (w.D → Fin v) → (Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) := fun k i =>
    w.fractionRingAlgebraMap P n (i.2 • ∑ c, (((Ω * (k c).val : ℕ) : ℤ)) • w.linearIndependentMemSubmodule 1 c)
  obtain ⟨submoduleSpanInProof_53, hIndepHE_2⟩ := Indep.mvPolynomialDvdAeval hEImpl.1 hByIdentity_25 fun k => Equiv.addRight (g k)
  refine ⟨fun i o => E' i o + g ((zMod_63 w.D Ω v (X o)).2) i, ⟨submoduleSpanInProof_53, fun α τ' => ?_⟩, hIndepHE_2⟩
  refine le_trans (measureRealMonoSubmoduleLe ?_) (hEImpl.2 α τ')
  intro o hNeInProof heq
  apply hNeInProof
  show E' (α, τ') o + g ((zMod_63 w.D Ω v (X o)).2) (α, τ') = w.fractionRingAlgebraMap P n (τ' • lieLeNorm (w.linearIndependentMemSubmodule 1) (X o))
  rw [heq, zModIdentity_113 (w.linearIndependentMemSubmodule 1) (X o), smul_add, map_add]

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.PropDecidableAddRightTheory

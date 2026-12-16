module
public import P.GaloisGaussianGeometry.BaseGeometryExistence.SectionsConesFramesSeparatesData
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.DegIdentity
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.AlgebraMapBound
public import P.RationalPointApproximation.RationalPointSteps.NeZeroSubmoduleZModDigitsData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

structure GaloisPrimeEstimateInputs : Prop where
  arith : ∃ A : ArithmeticGaussianGeometry, PreservesStepJoinsAtPrimes A ∧ IsFrobeniusRankInvariant A
  degree : ∀ A : ArithmeticGaussianGeometry, Nonempty (ArakelovDegree A)
  estimates : ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A), d.NumberFieldAlgebraMapCondition 2000
  params : IooCondition
  baseChange : NumberFieldIsGaloisCondition_4

def AlgebraMapCondition_11 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∀ c₀ : ℝ, ∃ w : PairMemDomUpperData L, c₀ ≤ w.algebraMapInProof

theorem arithDegree (h : GaloisPrimeEstimateInputs) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : AlgebraMapCondition_11 L := by
  classical
  intro c₀
  obtain ⟨A, hA, hF⟩ := h.arith
  obtain ⟨d⟩ := h.degree A
  obtain ⟨H, -, -⟩ := degIdentity_7 L A d (h.estimates A d) hA hF h.baseChange
  obtain ⟨algebraMapInProof, m0, hle, hframesInProof⟩ := H.algebraMapBound_3 c₀
  have hK : ∀ P : Nat.Primes, ∃ α : AlgebraicClosureZMod P, α ≠ 0 ∧ α ≠ 1 := fun P => by
    obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (AlgebraicClosureZMod P))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
    exact ⟨α, hα⟩
  let core : ∀ P : Nat.Primes, Core (H.A.res P) := fun P => (coreInProof_6 (hK P) (H.A.res P)).some
  let digits : ∀ P : Nat.Primes, PrimeDigitModel (p := (P : ℕ)) (core P).W' := fun P =>
    (nonempty_primeDigitModel (W := (core P).W')).some
  have hE : ∀ P : Nat.Primes, P ∉ (∅ : Set Nat.Primes) := fun P hP => hP
  refine ⟨
    { toSubmoduleMaskElimMaskData := H
      algebraMapInProof := algebraMapInProof
      m0 := m0
      algebraMapInProof_5 := hframesInProof
      fueterPolyaConjectureStatement := h.params
      core := core
      digits := digits
      sys := fun P hP => (ArithmeticProofFramework.PrimePowerModules.nonempty_primePowerFiltrationSystem_of_seven_le (digits P) hP).some
      submoduleAddSubmonoid := ∅
      valuationCondition := fun P hP => absurd hP (hE P)
      ι := fun P hP => absurd hP (hE P)
      primesZMod := fun P hP => absurd hP (hE P)
      primesInProof_2 := fun P hP => absurd hP (hE P)
      hPrimesZModIdentity := fun P hP => absurd hP (hE P) }, hle⟩

end ZeroFreeHalfPlane.Field.QuantitativeImpl

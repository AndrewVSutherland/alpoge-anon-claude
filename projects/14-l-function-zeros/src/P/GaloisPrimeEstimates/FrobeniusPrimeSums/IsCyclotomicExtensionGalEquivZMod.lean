module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.FrobeniusWeight

@[expose] public section

namespace ZeroFreeHalfPlane.EvalDistinctExpSymCondition

open NumberField Polynomial

def NumberFieldIsGaloisCondition_14 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
    WeightedPrimeSumBound (frobeniusWeight L) (identityFrobeniusPrimes L) δ

instance instIsCyclotomicExtensionCyclotomic (N : ℕ) [NeZero N] :
    IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) := by
  have h : @IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) _ _ (CyclotomicField.algebra N ℚ) :=
    inferInstance
  convert h
  exact Subsingleton.elim _ _

instance instIsGaloisCyclotomicField (N : ℕ) [NeZero N] : IsGalois ℚ (CyclotomicField N ℚ) :=
  IsCyclotomicExtension.isGalois {N} ℚ (CyclotomicField N ℚ)

instance instNeZeroConductor {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : NeZero χ.conductor :=
  ⟨χ.conductor_ne_zero⟩

noncomputable def isCyclotomicExtensionGalEquivZMod (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (c : CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ) : ℂ :=
  χ ((IsCyclotomicExtension.Rat.galEquivZMod N (CyclotomicField N ℚ) c : (ZMod N)ˣ) : ZMod N)

end ZeroFreeHalfPlane.EvalDistinctExpSymCondition

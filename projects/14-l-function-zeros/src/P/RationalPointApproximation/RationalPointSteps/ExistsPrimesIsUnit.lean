module
public import P.RationalPointApproximation.RationalPointSteps.NeZeroSubmoduleZModDigitsData
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.CardNeZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.IsGaloisNatCastZmodValTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existsPrimesIsUnit (ϖ : 𝓞 L) (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w : PairMemDomUpperData L, ∀ P : Nat.Primes, P ∈ w.submoduleAddSubmonoid → C ≤ ((P : ℕ) : ℝ) → ∀ n : ℕ,
      ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → IsUnit (w.fractionRingAlgebraMap P n (τ • ϖ) - w.fractionRingAlgebraMap P n (τ' • ϖ)) := by
  classical
  refine ⟨1 + ∑ τ : L ≃ₐ[ℚ] L, ∑ τ' : L ≃ₐ[ℚ] L, ((Algebra.norm ℤ (τ • ϖ - τ' • ϖ)).natAbs : ℝ), ?_, ?_⟩
  · have h : 0 ≤ ∑ τ : L ≃ₐ[ℚ] L, ∑ τ' : L ≃ₐ[ℚ] L, ((Algebra.norm ℤ (τ • ϖ - τ' • ϖ)).natAbs : ℝ) := by
      positivity
    linarith
  intro w P hP hC n τ τ' hNeInProof
  rw [← map_sub]
  set x : 𝓞 L := τ • ϖ - τ' • ϖ with hx
  have hx0 : x ≠ 0 := sub_ne_zero.2 (hconj τ τ' hNeInProof)
  have inlInr : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.2 hx0
  have hIdealEqBy_4 : ((Algebra.norm ℤ x).natAbs : ℝ) < ((P : ℕ) : ℝ) := by
    have hinImpl := Finset.single_le_sum (f := fun τ'' : L ≃ₐ[ℚ] L => ((Algebra.norm ℤ (τ • ϖ - τ'' • ϖ)).natAbs : ℝ))
      (fun _ _ => by positivity) (Finset.mem_univ τ')
    have hout := Finset.single_le_sum
      (f := fun τ'' : L ≃ₐ[ℚ] L => ∑ normNatAbs_2 : L ≃ₐ[ℚ] L, ((Algebra.norm ℤ (τ'' • ϖ - normNatAbs_2 • ϖ)).natAbs : ℝ))
      (fun _ _ => by positivity) (Finset.mem_univ τ)
    have h1 : ((Algebra.norm ℤ x).natAbs : ℝ) ≤
        ∑ τ : L ≃ₐ[ℚ] L, ∑ τ' : L ≃ₐ[ℚ] L, ((Algebra.norm ℤ (τ • ϖ - τ' • ϖ)).natAbs : ℝ) := hinImpl.trans hout
    linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (ZMod ((P : ℕ) ^ 0)) := by rw [pow_zero]; infer_instance
    exact isUnit_of_subsingleton _
  · by_contra hnuImpl
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hdvd := CastHomCompZsmulZeroTheory.neZeroPowNeZeroDvd P n _ hnuImpl
    have h1 : w.fractionRingAlgebraMap P 1 x = 0 := by
      rw [← w.zModIdentity_19 hP hn x, ← ZMod.natCast_zmod_val (w.fractionRingAlgebraMap P n x), map_natCast]
      exact (CharP.cast_eq_zero_iff (ZMod ((P : ℕ) ^ 1)) ((P : ℕ) ^ 1) _).2 (by rw [pow_one]; exact hdvd)
    have hd := w.normDivisibility hP h1
    have hle : (P : ℕ) ≤ (Algebra.norm ℤ x).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.2 inlInr) (Int.natCast_dvd.1 hd)
    have hle' : ((P : ℕ) : ℝ) ≤ (Algebra.norm ℤ x).natAbs := by exact_mod_cast hle
    linarith

end ArtinLSeries.GaloisConjugateShifts.IsGaloisNatCastZmodValTheory

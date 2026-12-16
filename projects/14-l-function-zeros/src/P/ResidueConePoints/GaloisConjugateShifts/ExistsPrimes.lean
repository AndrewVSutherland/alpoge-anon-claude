module

public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.CardNeZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ArtinLSeries.GaloisConjugateShifts.MeasureTheoryBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArtinLSeries.GaloisConjugateShifts

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem neZeroPowNeZeroEq (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) {n : ℕ} (hn : 1 ≤ n) (a : 𝓞 L) :
    w.ι P hP a = (((w.fractionRingAlgebraMap P n a).val : ℕ) : AlgebraicClosureZMod P) := by
  have : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h1 := w.zModIdentity_19 hP (j := 1) hn a
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1
  rw [w.hPrimesZModIdentity P hP a, ← w.spanIdentity_12 hP, ← h1, ZMod.val_natCast, pow_one]
  exact (CharP.natCast_eq_natCast (AlgebraicClosureZMod P) (P : ℕ)).2 (Nat.mod_modEq _ _)

theorem existsPrimes {ϖ : 𝓞 L} (elimNode : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : PairMemDomUpperData L) (P : Nat.Primes) (hP : P ∈ w.submoduleAddSubmonoid), C ≤ ((P : ℕ) : ℝ) →
      ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → w.ι P hP (τ • ϖ) ≠ (v : AlgebraicClosureZMod P) := by
  classical
  refine ⟨1 + ∑ τ : L ≃ₐ[ℚ] L, ∑ v ∈ Finset.Icc (1 : ℤ) 3,
      ((Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L))).natAbs : ℝ), by positivity, ?_⟩
  intro w P hP hC τ v hv1 hOneIdentity_14 heq
  have h0 : w.ι P hP (τ • ϖ - (v : 𝓞 L)) = 0 := by rw [map_sub, map_intCast, heq, sub_self]
  have hdvd := w.normDivisibility hP ((w.iffNeZeroPowNeZero hP _).1 h0)
  have hNeInProof : Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L)) ≠ 0 := by
    rw [Ne, Algebra.norm_eq_zero_iff, sub_eq_zero]
    exact elimNode τ v hv1 hOneIdentity_14
  have hle : (P : ℕ) ≤ (Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L))).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 hNeInProof) (Int.natCast_dvd.1 hdvd)
  have htermImpl : ((Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L))).natAbs : ℝ) ≤ ∑ τ' : L ≃ₐ[ℚ] L,
      ∑ v' ∈ Finset.Icc (1 : ℤ) 3, ((Algebra.norm ℤ (τ' • ϖ - (v' : 𝓞 L))).natAbs : ℝ) := by
    calc ((Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L))).natAbs : ℝ)
        ≤ ∑ v' ∈ Finset.Icc (1 : ℤ) 3, ((Algebra.norm ℤ (τ • ϖ - (v' : 𝓞 L))).natAbs : ℝ) :=
          Finset.single_le_sum (f := fun v' : ℤ => ((Algebra.norm ℤ (τ • ϖ - (v' : 𝓞 L))).natAbs : ℝ))
            (fun _ _ => by positivity) (Finset.mem_Icc.2 ⟨hv1, hOneIdentity_14⟩)
      _ ≤ _ := Finset.single_le_sum
          (f := fun τ' : L ≃ₐ[ℚ] L => ∑ v' ∈ Finset.Icc (1 : ℤ) 3,
            ((Algebra.norm ℤ (τ' • ϖ - (v' : 𝓞 L))).natAbs : ℝ))
          (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ τ)
  have hPle : ((P : ℕ) : ℝ) ≤ ((Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L))).natAbs : ℝ) := by exact_mod_cast hle
  linarith

end ArtinLSeries.GaloisConjugateShifts.MeasureTheoryBigOperatorsTheory

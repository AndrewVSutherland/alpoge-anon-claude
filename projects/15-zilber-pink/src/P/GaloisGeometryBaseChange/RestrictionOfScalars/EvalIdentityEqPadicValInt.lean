module
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.EvalIdentityEqPadicValInt2
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.AevalIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

namespace NumberFieldBasisFinrankActData
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : ArithmeticGaussianGeometry} (evalIdentity_4 : NumberFieldBasisFinrankActData L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem evalIdentityEqPadicValInt_2 (hb : ∀ j, b j = (ω j : L)) (deg : ArakelovDegree A) (ℓ : Nat.Primes) (S : evalIdentity_4.W.M.Sub κ)
    (a : 𝓞 L) (ha : a ≠ 0) :
    evalIdentity_4.matrixEvalIdentity_2 ω ℓ a S = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (FiniteMassSubmoduleSystem.rank S) := by
  set N : ℕ := padicValInt ℓ (Algebra.norm ℤ a) with hN
  have hfin := evalIdentity_4.evalIdentityNeTop ω hb ℓ a ha S
  have injectiveWord : ∀ S' : evalIdentity_4.W.M.Sub κ, evalIdentity_4.W.IsStepGenerated S' →
      (evalIdentity_4.matrixEvalIdentity_2 ω ℓ a S').toReal = (N : ℝ) * FiniteMassSubmoduleSystem.rank S' := by
    intro S' hS'
    rw [evalIdentity_4.evalIdentityEqPadicValInt ω hb deg ℓ S' hS' a ha, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (FiniteMassSubmoduleSystem.valueNonneg_5 _)]
  have hlg : ∀ S' : evalIdentity_4.W.M.Sub κ, |FiniteMassSubmoduleSystem.rank S - FiniteMassSubmoduleSystem.rank S'| ≤ RealValuedLattice.rankDistance S S' := by
    intro S'
    have h := RealValuedLattice.subBound S S'
    simpa only [FiniteMassSubmoduleSystem.subCardEq] using h
  have hNBound_4 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  set C : ℝ := (N : ℝ) * Fintype.card D + N + 1 with hC
  have hCPos : 0 < C := by positivity
  have key : (evalIdentity_4.matrixEvalIdentity_2 ω ℓ a S).toReal = (N : ℝ) * FiniteMassSubmoduleSystem.rank S := by
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨S', hS', hdist⟩ := evalIdentity_4.aevalIdentity_16 S (ε / C) (div_pos hε hCPos)
    have h1 := evalIdentity_4.evalIdentityToReal ω hb ℓ a ha S S'
    have h2 := hlg S'
    have h3 := injectiveWord S' hS'
    have hd1Impl : 0 ≤ RealValuedLattice.rankDistance S S' := RealValuedLattice.valueNonneg_8 _ _
    have carrierInProof_16 : C * RealValuedLattice.rankDistance S S' ≤ ε := by
      have := (lt_div_iff₀ hCPos).1 hdist
      nlinarith
    rw [Real.dist_eq]
    have h4 : |(N : ℝ) * FiniteMassSubmoduleSystem.rank S' - (N : ℝ) * FiniteMassSubmoduleSystem.rank S| ≤ (N : ℝ) * RealValuedLattice.rankDistance S S' := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hNBound_4, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left h2 hNBound_4
    calc |(evalIdentity_4.matrixEvalIdentity_2 ω ℓ a S).toReal - (N : ℝ) * FiniteMassSubmoduleSystem.rank S|
        = |((evalIdentity_4.matrixEvalIdentity_2 ω ℓ a S).toReal - (evalIdentity_4.matrixEvalIdentity_2 ω ℓ a S').toReal) +
            ((N : ℝ) * FiniteMassSubmoduleSystem.rank S' - (N : ℝ) * FiniteMassSubmoduleSystem.rank S)| := by rw [h3]; ring_nf
      _ ≤ |(evalIdentity_4.matrixEvalIdentity_2 ω ℓ a S).toReal - (evalIdentity_4.matrixEvalIdentity_2 ω ℓ a S').toReal| +
            |(N : ℝ) * FiniteMassSubmoduleSystem.rank S' - (N : ℝ) * FiniteMassSubmoduleSystem.rank S| := abs_add_le _ _
      _ ≤ (N : ℝ) * Fintype.card D * RealValuedLattice.rankDistance S S' + (N : ℝ) * RealValuedLattice.rankDistance S S' := add_le_add h1 h4
      _ ≤ C * RealValuedLattice.rankDistance S S' := by rw [hC]; nlinarith
      _ ≤ ε := carrierInProof_16
  rw [← ENNReal.ofReal_toReal hfin, key, ENNReal.ofReal_mul hNBound_4, ENNReal.ofReal_natCast]

end NumberFieldBasisFinrankActData

end ZeroFreeHalfPlane.Field

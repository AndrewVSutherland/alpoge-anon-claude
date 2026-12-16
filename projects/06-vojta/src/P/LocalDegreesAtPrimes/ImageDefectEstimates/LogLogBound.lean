import P.LocalDegreesAtPrimes.ImageDefectEstimates.SubDegCondition
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.ExistsIdealMvPolynomial

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
open ArithmeticProofFramework NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms

namespace SubDegCondition_3

variable {F : Type} [Field F] [NumberField F]

theorem mulEqOne_77 {R : Type} [CommRing R] (s : R) : matrixInProof_261 s * matrixInProof_261 (-s) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixInProof_261, Matrix.mul_apply, Fin.sum_univ_two]

theorem injectiveMulVec_8 {R : Type} [CommRing R] (s : R) (e : ℕ) :
    Function.Injective (symPowMatrix (matrixInProof_261 s) e).mulVec := by
  have h : symPowMatrix (matrixInProof_261 (-s)) e * symPowMatrix (matrixInProof_261 s) e = 1 := by
    rw [← matrixIdentity_16, mulEqOne_77, matrixEqOne_3]
  intro v w hvw
  have := congrArg (symPowMatrix (matrixInProof_261 (-s)) e).mulVec hvw
  simpa only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] using this

theorem houseBound_32 (s : 𝓞 F) (p n q : ℕ) :
    house (((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F)) : F) ≤ n * house (s : F) ^ p := by
  have : ((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F) : F) = (n : F) * (s : F) ^ p := by
    push_cast
    ring
  rw [this, house_nat_mul]
  gcongr
  exact (house_pow _ _).le

theorem logBound_357 (s : 𝓞 F) (e : ℕ) (k i : Fin e) :
    varLocalHeight (symPowMatrix (matrixInProof_261 s) e k i) ≤ e * (Real.log 2 + varLocalHeight s) := by
  set m : ℝ := max 1 (house (s : F)) with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hNormLeX : symPowMatrix (matrixInProof_261 s) e k i = s ^ ((i : ℕ) - k) * ((i : ℕ).choose k : 𝓞 F) * 1 ^ (e - 1 - i) :=
    FromColsSubTheory.matrixEqPow_7 s 1 k i
  have hch : ((i : ℕ).choose k : ℝ) ≤ 2 ^ e := by
    have h1 := Nat.choose_le_two_pow (i : ℕ) k
    have h2 : 2 ^ (i : ℕ) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) i.2.le
    exact_mod_cast h1.trans h2
  have hpowImpl : house (s : F) ^ ((i : ℕ) - k) ≤ m ^ e :=
    (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ hm1 (by omega))
  have hB : 1 ≤ 2 ^ e * m ^ e := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hm1)
  have hle : max 1 (house ((symPowMatrix (matrixInProof_261 s) e k i : 𝓞 F) : F)) ≤ 2 ^ e * m ^ e := by
    refine max_le hB ?_
    rw [hNormLeX]
    refine (houseBound_32 s _ _ _).trans ?_
    exact mul_le_mul hch hpowImpl (pow_nonneg (house_nonneg _) _) (by positivity)
  have differentiableOnEqExp := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at differentiableOnEqExp
  unfold varLocalHeight
  rw [← hm]
  linarith

end SubDegCondition_3

theorem logLogBound : SubDegCondition_3 := by
  intro A s e S hS
  have h := A.dg.matrixSub_7 (symPowMatrix (matrixInProof_261 s) e) S (e * (Real.log 2 + varLocalHeight s)) hS
    (SubDegCondition_3.injectiveMulVec_8 s e) (SubDegCondition_3.logBound_357 s e)
  rwa [Fintype.card_fin] at h

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory

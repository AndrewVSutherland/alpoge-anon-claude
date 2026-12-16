module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubmoduleEqvEqZero
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.SubalgebraGamPrimitiveElementData

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B} {K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl : ℕ}
  (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl)

theorem powLeSubalgebra {X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q} {Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'}
    (h : R.HaveISubalgebraCondition X Xb) (hQq : ((Q : ℝ) ^ R.r') ≤ subalgebraInProof.q) :
    radius (R.NumberFieldLamCondition X Xb) ^ 2 ≤ ((subalgebraInProof.I : ℝ) + Fintype.card R.cardCharZero) * Fintype.card subalgebraInProof.w.D * Real.log subalgebraInProof.q := by
  have := subalgebraInProof.neZeroInProof
  have hQ : NeZero (Q ^ R.r') := ⟨pow_ne_zero _ R.primeInProof_3.ne_zero⟩
  have hL := R.locGtExpIdentity_2 h
  rw [show R.NumberFieldLamCondition X Xb = entropyFiltration subalgebraInProof.w.W _ from rfl, radius_sq_entropyFiltration_eq_entropy hL]
  refine le_trans (ZeroFreeHalfPlane.logBound_3 hL) ?_
  simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  push_cast
  have hq1Impl : (1 : ℝ) ≤ subalgebraInProof.q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hQ1Impl : (0 : ℝ) < (Q : ℝ) ^ R.r' := pow_pos (by exact_mod_cast R.primeInProof_3.pos) _
  have hlq : 0 ≤ Real.log subalgebraInProof.q := Real.log_nonneg hq1Impl
  have logInProof_156 : Real.log ((Q : ℝ) ^ R.r') ≤ Real.log subalgebraInProof.q := Real.log_le_log hQ1Impl hQq
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  simp only [Real.log_pow] at logInProof_156 ⊢
  nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card subalgebraInProof.w.D), Nat.cast_nonneg (α := ℝ) subalgebraInProof.I,
    Nat.cast_nonneg (α := ℝ) (Fintype.card R.cardCharZero),
    mul_le_mul_of_nonneg_left logInProof_156 (mul_nonneg (Nat.cast_nonneg (α := ℝ) subalgebraInProof.I) (Nat.cast_nonneg (α := ℝ) (Fintype.card subalgebraInProof.w.D)))]

theorem submoduleInProof_27 {k : ℝ} (hk : 0 ≤ k) (hx : 1 ≤ subalgebraInProof.x) (hq : (R.q₀ : ℝ) ≤ 2 * subalgebraInProof.x ^ k) :
    (R.evalIdentity_12 : ℝ) ≤ 2 * k * subalgebraInProof.x + 4 := by
  have hη : 0 < subalgebraInProof.η := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) subalgebraInProof.hPowBound_8
  have rEqZero : 0 < R.valuationBound_2 := div_pos hη (by exact_mod_cast R.hValuePos_9)
  have hf1 : R.valuationBound_2 ≤ 1 / 50 := by
    have h6Impl : subalgebraInProof.x ^ (-6 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
    have := R.hSubalgebraBound_4
    have : subalgebraInProof.η * subalgebraInProof.x ^ (-6 : ℝ) ≤ subalgebraInProof.η := mul_le_of_le_one_right hη.le h6Impl
    show subalgebraInProof.η / R.M₀ ≤ 1 / 50
    linarith [subalgebraInProof.hLe_3]
  have hW : 1 / 2 ≤ R.valuationBound_2 * logInProof_59 R.valuationBound_2 := by
    have h1 : Real.log 2 / R.valuationBound_2 - 1 < logInProof_59 R.valuationBound_2 := Nat.sub_one_lt_floor _
    have h2 : R.valuationBound_2 * (Real.log 2 / R.valuationBound_2 - 1) = Real.log 2 - R.valuationBound_2 := by field_simp
    have h3 := Real.log_two_gt_d9
    nlinarith
  have hq0Impl : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.primeInProof_2.one_lt.le
  have hsh : 0 ≤ R.shiftLastCoord := Real.log_nonneg hq0Impl
  have hIndepIdentity_3 : R.shiftLastCoord ≤ 1 + k * subalgebraInProof.x := by
    have hxk : 0 < subalgebraInProof.x ^ k := Real.rpow_pos_of_pos (by linarith) _
    have h1 : R.shiftLastCoord ≤ Real.log (2 * subalgebraInProof.x ^ k) := Real.log_le_log (by linarith) hq
    rw [Real.log_mul (by norm_num) hxk.ne', Real.log_rpow (by linarith)] at h1
    have h2 : Real.log subalgebraInProof.x ≤ subalgebraInProof.x := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
    have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith
  have hy : R.shiftLastCoord / (R.valuationBound_2 * logInProof_59 R.valuationBound_2) ≤ 2 * R.shiftLastCoord := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hc := Nat.ceil_lt_add_one (show 0 ≤ R.shiftLastCoord / (R.valuationBound_2 * logInProof_59 R.valuationBound_2) from div_nonneg hsh (by linarith))
  show ((⌈R.shiftLastCoord / (R.valuationBound_2 * logInProof_59 R.valuationBound_2)⌉₊ + 1 : ℕ) : ℝ) ≤ _
  push_cast
  linarith

theorem subalgebraBound_11 : (subalgebraInProof.N : ℝ) ≤ subalgebraInProof.I * subalgebraInProof.x := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin subalgebraInProof.N)))
    (t := (Finset.univ : Finset (Fin subalgebraInProof.I))) (f := subalgebraInProof.detEqFromCols) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  push_cast
  calc (∑ b : Fin subalgebraInProof.I, ((Finset.univ.filter fun ν => subalgebraInProof.detEqFromCols ν = b).card : ℝ)) ≤ ∑ _b : Fin subalgebraInProof.I, subalgebraInProof.x :=
        Finset.sum_le_sum fun b _ => subalgebraInProof.hUnivLeX b
    _ = subalgebraInProof.I * subalgebraInProof.x := by simp

end ArtinLSeries.SubalgebraGamPrimitiveElementData

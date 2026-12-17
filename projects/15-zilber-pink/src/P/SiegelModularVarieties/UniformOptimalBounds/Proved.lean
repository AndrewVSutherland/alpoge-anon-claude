import P.SiegelModularVarieties.UniformOptimalBounds.HImageDisjoint
import P.SiegelThetaBounds.ThetaCharacteristics.TermMulNorm

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.InrInlCondition
open Matrix Complex SiegelModularVarieties.GaloisOrbitLemmas SiegelModularVarieties.ThetaGaloisAction

theorem submoduleMatrix_172 {g h : ℕ} (h0 : 0 < h) {τ : Pt g} (hτ : τ ∈ pNeEval g) (a b c d y : LtImpl g)
    (e : a + b + c + d + (2 : ℤ) • y = 0) : 2 ^ g * (submoduleInProof_74 h τ a * submoduleInProof_74 h τ b * submoduleInProof_74 h τ c * submoduleInProof_74 h τ d) =
    ∑ m : idealMvPowerSeries_2 g → Fin 2, matrixInProof_49 h (4 * h ^ 2 * 0 + 2 * h * aevalIdentity_2 y (relIndexIdentity m)) * (submoduleInProof_74 h τ (a + y + (h : ℤ) • relIndexIdentity m) *
      submoduleInProof_74 h τ (b + y + (h : ℤ) • relIndexIdentity m) * submoduleInProof_74 h τ (c + y + (h : ℤ) • relIndexIdentity m) * submoduleInProof_74 h τ (d + y + (h : ℤ) • relIndexIdentity m)) := by
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have u : ∀ a, submoduleInProof_74 h τ a = intermediateFieldInProof_2 τ ((2 * h : ℂ)⁻¹ • zeroLocusGt a) := fun a => (divEqInvMulAevalIdentityGt τ a _).trans (by push_cast; rfl)
  have v : ∀ a m : LtImpl g, (2 * h : ℂ)⁻¹ • zeroLocusGt (a + (h : ℤ) • m) = (2 * h : ℂ)⁻¹ • zeroLocusGt a + (2 : ℂ)⁻¹ • zeroLocusGt m := fun a m => by
    rw [map_add, matrixMatrixEq_2, smul_add, smul_smul]; congr 2; push_cast; field_simp
  · simp only [u, v]
    simp only [map_add, smul_add]
    rw [cardEqSum hτ (y := (2 * h : ℂ)⁻¹ • zeroLocusGt y) (by
      simp only [← smul_add, ← map_add]; rw [add_assoc _ y, ← two_smul ℤ y, e, map_zero, smul_zero])]
    refine Finset.sum_congr rfl fun m _ => congrArg (· * _) ?_
    rw [subringIdentityIdentity, aevalIdentityIdentity_28, matrixInProof_49]; congr 1; push_cast; field_simp; ring

theorem matrixEqPow_4 {h : ℕ} (h0 : 0 < h) (n : ℤ) : ∃ k : ℕ, matrixInProof_49 h n = mvPolynomialInProof_7 (2 * h) ^ k := by
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg n (show (8 * h ^ 2 : ℤ) ≠ 0 by positivity))
  refine ⟨k, ?_⟩
  rw [← Int.emod_add_mul_ediv n (8 * h ^ 2), hk, matrixInProof_49, mvPolynomialInProof_7, ex, ex, ← exp_nat_mul, exp_eq_exp_iff_exists_int]
  refine ⟨n / (8 * h ^ 2), ?_⟩
  generalize n / (8 * h ^ 2) = q
  push_cast
  field_simp
  ring

end SiegelModularVarieties.InrInlCondition

namespace SiegelOptimalBounds.U.MvPolynomialTopCondition
open SiegelModularVarieties SiegelModularVarieties.GaloisOrbitLemmas SiegelModularVarieties.InrInlCondition

theorem thetaLevelChangeIdentities : MvPolynomialTopCondition := by
  rintro g _ _ h0 ⟨f, rfl⟩ ⟨t, rfl⟩
  have t0 := Nat.pos_of_mul_pos_left h0
  have pairIdentity : 0 < f := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right h0)
  refine ⟨fun c => ⟨fun i => ⟨c i * t, Nat.mul_lt_mul_of_pos_right (c i).2 t0⟩, fun τ => congrArg (polynomialMvPolynomial τ)
    (funext fun i => by push_cast; field_simp)⟩, ?_⟩
  rw [mul_assoc]
  have h0 := Nat.mul_pos pairIdentity t0
  generalize f * t = h at h0
  intro x
  have p : (0 : ℤ) < 2 * h := by positivity
  have nu : ∀ τ (c : toLexInProof g (2 * h)), spanBound (2 * h) τ c = submoduleInProof_74 h τ fun i => (c i : ℕ) := fun τ c =>
    congrArg (polynomialMvPolynomial τ) (funext fun i => by push_cast; rfl)
  have dec : ∀ w : LtImpl g, ∃ (r : toLexInProof g (2 * h)) (n : LtImpl g), w = (fun i => ((r i : ℕ) : ℤ)) + (2 * h : ℤ) • n := fun w =>
    ⟨fun i => ⟨(w i % (2 * h)).toNat, by have := Int.emod_lt_of_pos (w i) p; omega⟩, fun i => w i / (2 * h),
      funext fun i => by simp [Int.emod_nonneg _ p.ne', Int.emod_add_mul_ediv]⟩
  let a : LtImpl g := fun i => (x i : ℕ)
  choose r n e using fun m => dec (a + a + (h : ℤ) • relIndexIdentity m)
  choose k hk using matrixEqPow_4 h0
  refine ⟨fun m => k (4 * h ^ 2 * 0 + 2 * h * aevalIdentity_2 a (relIndexIdentity m)) + k (4 * h ^ 2 * mvPolynomialPolynomial_3 (n m) + 2 * h * aevalIdentity_2 (n m) fun i =>
    (r m i : ℕ)), r, fun m i => ⟨m i * f, Nat.mul_lt_mul_of_pos_right (m i).2 pairIdentity⟩, fun τ hτ => ?_⟩
  have S := (castNeZeroNe_2 g h h0 τ hτ).1
  have := submoduleMatrix_172 h0 hτ a (-a) (-a) (-a) a (by rw [two_smul]; abel)
  rw [S.even] at this
  refine (congrArg _ (by rw [nu]; ring)).trans (this.trans (Finset.sum_congr rfl fun m _ => ?_))
  rw [e, S.mapsToIdentity, neg_add_cancel, zero_add, pow_add, ← hk, ← hk, nu, show submoduleInProof_74 h τ ((h : ℤ) • relIndexIdentity m) = spanBound (2 * f) τ
    fun i => ⟨m i * f, Nat.mul_lt_mul_of_pos_right (m i).2 pairIdentity⟩ from congrArg (polynomialMvPolynomial τ) (funext fun i => by
      simp only [relIndexIdentity, Pi.smul_apply, smul_eq_mul]; push_cast; field_simp)]
  ring

end SiegelOptimalBounds.U.MvPolynomialTopCondition

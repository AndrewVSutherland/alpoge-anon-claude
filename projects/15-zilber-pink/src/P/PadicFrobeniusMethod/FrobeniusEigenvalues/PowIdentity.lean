import P.PadicFrobeniusMethod.FrobeniusEigenvalues.MulEqDiagonal
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PrimeMatrixCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialPointFrobenius.SubgroupMatRangeMatData
open Matrix Polynomial
open Top (dualNumber)
theorem powEqOne_53 (n r : ℕ) [hr : Fact r.Prime] : PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 n).depGt (PureShimuraBounds.Y.subringInProof_5 r)) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun c => 0 < c ∧ ∀ d ≤ n, ∀ (ζ : FlipCondition d ℚ_[r]) (e : ℕ), 0 < e → ζ ^ e = 1 → ζ ^ c = 1 := by
  refine ⟨_, Nat.factorial_pos ((r ^ 2) ^ (n * n)), fun d l ζ e e0 h => ?_⟩
  have finsuppAntidiagIffDegree := minpoly.monic (Matrix.isIntegral ζ)
  have natDegreeBound : ∀ k, minpoly ℚ_[r] ζ ∣ (X ^ k - C 1 : ℤ_[r][X]).map (algebraMap _ _) ↔ ζ ^ k = 1 := fun k => by
    rw [minpoly.dvd_iff]; simp [sub_eq_zero]
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ_[r] (monic_X_pow_sub_C (1 : ℤ_[r]) e0.ne') ((natDegreeBound e).2 h)
  rw [finsuppAntidiagIffDegree.leadingCoeff, C_1, mul_one] at hm
  have inj := IsFractionRing.injective ℤ_[r] ℚ_[r]
  have modelInProof_6 : m.Monic := monic_of_injective inj (hm ▸ finsuppAntidiagIffDegree)
  let b := (AdjoinRoot.powerBasis' modelInProof_6).basis
  have k : ∀ k, ζ ^ k = 1 ↔ Algebra.leftMulMatrix b (AdjoinRoot.root m) ^ k = 1 := fun k => by
    rw [← natDegreeBound, ← hm, map_dvd_map _ inj modelInProof_6, ← AdjoinRoot.mk_eq_zero, ← map_pow, ← map_one (Algebra.leftMulMatrix b),
      (Algebra.leftMulMatrix_injective b).eq_iff, map_sub, map_pow, AdjoinRoot.mk_X, C_1, map_one, sub_eq_zero]
  have dg : m.natDegree ≤ n := by
    rcases subsingleton_or_nontrivial ℚ_[r] with _ | _
    · exact (not_subsingleton ℚ_[r] ‹_›).elim
    rw [← natDegree_map_eq_of_injective inj, hm]
    exact ((natDegree_le_of_dvd (minpoly_dvd_charpoly ζ) ζ.charpoly_monic.ne_zero).trans_eq (by simp)).trans l
  exact (k _).2 (castRingHomIdentity e0.ne' ((k e).1 h) (Nat.pow_le_pow_right (pow_pos hr.out.pos 2) (Nat.mul_le_mul dg dg)))
theorem leRflMatrix_2 : PrimeMatrixCondition_13 := fun n r _ => let (.intro (b := _) c ⟨a, b⟩) := powEqOne_53 n r; ⟨c, a, b n le_rfl⟩
theorem powIdentity_371 (D : ℕ) : PureShimuraBounds.Y.matrixInProof_7 (PureShimuraBounds.Y.subringInProof_5 D) (PureShimuraBounds.Y.mvPolynomialInProof_3 2) PureShimuraBounds.Y.subringInProof_5 fun w => 0 < w ∧ ∀ (L : dualNumber) [FiniteDimensional ℚ L], Module.finrank ℚ L ≤ D → ∀ x ∈ L, ∀ y ∈ L, ∀ e, 0 < e →
    y ≠ 0 → x ^ e = y ^ e → x ^ w = y ^ w := by
  obtain ⟨w, a, b⟩ := powEqOne_53 D 2
  refine ⟨w, a, fun L _ l x hx y hy e e0 y0Impl h => ?_⟩
  let f := (Rat.castHom ℚ_[2]).mapMatrix.comp (Algebra.leftMulMatrix (Module.finBasis ℚ L)).toRingHom
  have inj : Function.Injective f := (Matrix.map_injective (Rat.castHom ℚ_[2]).injective).comp (Algebra.leftMulMatrix_injective _)
  have k : ∀ k, f ⟨x / y, div_mem hx hy⟩ ^ k = 1 ↔ x ^ k = y ^ k := fun k => by
    rw [← map_pow, ← map_one f, inj.eq_iff, Subtype.ext_iff, ← div_eq_one_iff_eq (pow_ne_zero k y0Impl), ← div_pow]
    rfl
  exact (k w).1 (b _ l _ e e0 ((k e).2 h))
variable {n : ℕ} {δ : FlipCondition n ℚ}
end PureShimura.SpecialPointFrobenius.SubgroupMatRangeMatData

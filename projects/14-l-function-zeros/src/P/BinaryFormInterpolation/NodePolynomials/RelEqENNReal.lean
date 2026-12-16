module

public import P.BinaryFormInterpolation.NodePolynomials.Delta
public import P.BinaryFormInterpolation.NodePolynomials.RelIdentity

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.OfRealSumOfNonnegNodeTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)


theorem detNeZero_34 (v : Fin k) : (F.E.g v).det ≠ 0 := by
  have h1 := (Int.castRingHom ℚ).map_det (F.E.existsIsUnitFactorial v)
  rw [RingHom.mapMatrix_apply, F.E.one v] at h1
  rw [F.E.cast v]
  have : (intMatrixCast ℚ (F.E.existsIsUnitFactorial v)).det = 1 := by simpa [intMatrixCast] using h1.symm
  rw [this]; exact one_ne_zero

theorem matrixIdentity_670 (b : ℕ) :
    intMatrixCast ℚ (polyMulMatrix (Polynomial.X : ℤ[X]) b b) = polyMulMatrix (Polynomial.X : ℚ[X]) b b := by
  ext r j
  simp only [intMatrixCast, Matrix.map_apply, polyMulMatrix, ← pow_succ', Polynomial.coeff_X_pow]
  split_ifs <;> simp

theorem powNeZero_2 (v : Fin k) : F.metricStrictBound v ≠ 0 := by
  unfold NodeInjInjectiveNodeData.metricStrictBound NodeInjInjectiveNodeData.univErase
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem padicValIntIdentity_4 (ℓ : Nat.Primes) (d : ℤ) (i : ℕ) :
    padicValInt ℓ (d ^ i) = i * padicValInt ℓ d := by
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  unfold padicValInt
  rw [Int.natAbs_pow]
  exact padicValNat.pow _ i

theorem univEraseEqPow (v : Fin k) (i : ℕ) :
    (((F.univErase v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i).coeff 0 = F.metricStrictBound v ^ i := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_comp]
  simp [NodeInjInjectiveNodeData.metricStrictBound]

theorem relEqENNReal_39 (ℓ : Nat.Primes) (𝔟 : SaturatedFamily A.M) (b i : ℕ) :
    (A.pl ℓ).T.rel (SubmoduleSystem.Sub.pi fun v => A.realize ℓ (𝔟.supportMemIdeal (F.E.g v) b))
        (SubmoduleSystem.Sub.pi fun v => (A.realize ℓ (𝔟.supportMemIdeal (F.E.g v) b)).map
          (polyMulMatrix (((F.univErase v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b)) =
      ENNReal.ofReal (𝔟.rank * (i * b) * ∑ v, (padicValInt ℓ (F.metricStrictBound v) : ℝ)) := by
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rw [MeasuredSubmoduleSystem.relIdentity_12]
  have key : ∀ v, (A.pl ℓ).T.rel (A.realize ℓ (𝔟.supportMemIdeal (F.E.g v) b))
      ((A.realize ℓ (𝔟.supportMemIdeal (F.E.g v) b)).map
        (polyMulMatrix (((F.univErase v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b)) =
      ENNReal.ofReal ((i * (padicValInt ℓ (F.metricStrictBound v) : ℝ)) * FiniteMassSubmoduleSystem.rank (𝔟.supportMemIdeal (F.E.g v) b)) := by
    intro v
    have hJImpl : ((𝔟.supportMemIdeal (F.E.g v) b).map (intMatrixCast ℚ (polyMulMatrix (Polynomial.X : ℤ[X]) b b)) :
        A.M.Sub (Fin b)) ≤ 𝔟.supportMemIdeal (F.E.g v) b := by
      rw [matrixIdentity_670]; exact SaturatedFamily.chartMatrixLe 𝔟 (detNeZero_34 F v) _ b
    have hf : (((F.univErase v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i).coeff 0 ≠ 0 := by
      rw [univEraseEqPow F]; exact pow_ne_zero _ (powNeZero_2 F v)
    rw [relEqENNReal_30 ℓ hJImpl hf, univEraseEqPow F, padicValIntIdentity_4 ℓ]
    push_cast; ring_nf
  simp_rw [key]
  rw [← ENNReal.ofReal_sum_of_nonneg fun v _ => mul_nonneg (by positivity) (FiniteMassSubmoduleSystem.valueNonneg_5 _)]
  congr 1
  simp_rw [SaturatedFamily.mulIdentity_17 𝔟 (detNeZero_34 F _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end ArtinLSeries.NodeInterpolation.OfRealSumOfNonnegNodeTheory

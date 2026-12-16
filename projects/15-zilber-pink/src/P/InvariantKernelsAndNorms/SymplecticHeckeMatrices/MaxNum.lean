import P.InvariantKernelsAndNorms.WeightFiltrations.LieTry
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.ForallImpCoe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.R
open Matrix Complex PureShimura.L
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity matrixInProof_36 matrixInProof_37 toR derivationInProof matrixInProof_33 SubringIsHomogeneousOneData grpOver coefficientNormInProof_2 zmultiplesInProof)
open SiegelModularVarieties.ThetaGaloisAction (matrixInProof_12)
open W (PowLePowRightOneLeTwoCondition CardCondition subgroupRingAut matrixInProof_6 aevalIff_2 SecNilIsNilpotentSecData IsStarProjectionCondition DenMatrixCondition)
open AutomorphicForms (cardEqT kroneckerMapEqTrace adjoinEqA)
open AutomorphicForms.P (normLeC connectedComponentInEqCastGtEq cardEqLinearMap valuePos_30 mvPolynomialEqSum detIdentity_9 ringHomEqSupport E ofApplyEqRange renameEqCoeff)
variable {D : Dt} {g B : ℕ} {q : ℚ} {l : FlipCondition D.n ℚ} {r : Fin D.n → matrixSymplecticGroup g ℚ} {τ : MatrixMvPolynomialCondition D.n ℝ → Pt g} {x x' y v : MatrixMvPolynomialCondition D.n ℝ} {ξ : MatrixMvPolynomialCondition D.n ℂ}
variable (h : submonoidEnd_2 D l r τ B q)
include h
omit h in
theorem maxNumInProof_4 (k : ModelClosedConditionCondition) : MatrixSubringCondition_18 := fun n g q => by
  refine ⟨max (2 * q.num).toNat 1, q.den, by omega, q.den_pos, fun D l r τ B _ _ h => ?_⟩
  obtain e | ⟨y, hy⟩ := (subgroupRingAut D (matrixInProof_6 l)).eq_empty_or_nonempty
  · exact ⟨0, zero_mem (mvPolynomialInProof_2.differentiableAtGtTop D), by simp [e]⟩
  have e : (2 * q : ℝ) * q.den = (max (2 * q.num).toNat 1 : ℕ) := by
    have := Rat.num_pos.2 h.inv.2.2.2.2
    rw [show ((max (2 * q.num).toNat 1 : ℕ) : ℝ) = ((2 * q.num : ℤ) : ℝ) from mod_cast (by omega), mul_assoc]
    have := congrArg (Rat.cast : ℚ → ℝ) (Rat.mul_den_eq_num q)
    push_cast at this ⊢
    rw [this]
  generalize max (2 * q.num).toNat 1 = p, q.den = b at e
  obtain ⟨f, f1, f2⟩ := hkerImpl h k (grpOver (τ y))
  have mvPolynomialInProof := fun x hx => ((k D y hy.1).2.2.1 x hx).2.1
  refine ⟨fun x => (√(cardEqT D y ^ p / (4 ^ g * ((τ y).map im).det) ^ b) : ℝ) * f x ^ b / D.castGt (kroneckerMapEqTrace D y) x ^ p,
    AutomorphicForms.P.powGt ((mvPolynomialInProof_2.differentiableAtGtTop D).mul_mem ⟨_, differentiableOn_const _, fun _ _ => rfl⟩ ((mvPolynomialInProof_2.differentiableAtGtTop D).pow_mem f1 b)) (castGt_2 _) mvPolynomialInProof p, fun x hx => ?_⟩
  obtain ⟨ρ, ackBound_4, -, n1, n2Impl⟩ := castGtEqGrpOver h hx hy
  have y0Impl := (mvPolynomialPolynomial_3 h hy).2.det_pos
  have g0Impl := mvPolynomialIdentity_8 hy.1
  have k1Impl := norm_pos_iff.2 (mvPolynomialInProof x hx.1)
  replace n2Impl := congrArg (· ^ b) n2Impl
  replace n1 := congrArg (· ^ p) n1
  simp only [mul_pow, ← Real.rpow_mul_natCast ackBound_4.le, e, Real.rpow_natCast] at n1 n2Impl
  rw [norm_div, norm_mul, norm_pow, norm_pow, ← f2 x hx, norm_real, div_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), mul_pow]
  field_simp
  linear_combination (‖D.castGt (kroneckerMapEqTrace D y) x‖ ^ 2) ^ p * n2Impl - (‖(τ x - grpOver (τ y)).det‖ ^ 2) ^ b * n1
variable (k : ModelClosedConditionCondition) {𝒥 : MatrixMvPolynomialCondition D.n ℝ → ℂ} {C : ℝ} {p b : ℕ} (a : D.OpensDifferentiableAtToMulData 𝒥) (C0 : 0 < C)
  (e : ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), ‖𝒥 y‖ ^ 2 * cardEqT D y ^ p = C * ((τ y).map im).det ^ b)
include C0 e
include k a
end PureShimura.InvariantKernel.R

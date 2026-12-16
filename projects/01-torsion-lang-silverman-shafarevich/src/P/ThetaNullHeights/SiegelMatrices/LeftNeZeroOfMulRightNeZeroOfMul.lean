module
public import P.ThetaNullHeights.SiegelMatrices.MvPolynomialMatrixCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftPositivityCondition_2
open MvPolynomial Arithmetic.V.EffectiveForm Matrix

private theorem aevalIdentity_138 {σ : Type*} {w : σ → ℕ} {m : ℕ} {P : MvPolynomial σ ℤ}
    (hP : P.IsWeightedHomogeneous w m) (s : ℂ) (z : σ → ℂ) :
    aeval (fun v => s ^ w v * z v) P = s ^ m * aeval z P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hP (mem_support_iff.mp hd)
  have h1 : ∏ i ∈ d.support, (s ^ w i * z i) ^ d i =
      s ^ Finsupp.weight w d * ∏ i ∈ d.support, z i ^ d i := by
    rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul, smul_eq_mul, mul_comm (d i)]
  rw [h1, hw]
  ring

public theorem leftNeZeroOfMulRightNeZeroOfMul : MvPolynomialMatrixCondition_2 := by
  intro g M s R hR τ hτ E₀ distInProof_12 a κ μ B sinInProof_6 hB pairInProof_27
  have hκ : κ ≠ 0 := left_ne_zero_of_mul sinInProof_6
  have resInProof_20 : expInProof M τ a ≠ 0 := right_ne_zero_of_mul sinInProof_6
  have hQ : ∀ e e' : EvenCarrier g M, ∑ j, ∑ k, B j k *
      (prodCexp {j} M τ 0 e.1 * prodCexp {k} M τ 0 e'.1) = 0 := by
    intro e e'
    obtain ⟨hb, hWittVectorIdentity_8⟩ := hR a e e'
    have h := hWittVectorIdentity_8 τ hτ
    dsimp only at h
    obtain ⟨h1, h2⟩ := h
    simp only [prodCexp_4] at h2
    set r := fun c => aeval (fun o : Option (CharZeroDerivationRankGermData g M) => o.elim (expInProof_7 M) (expInProof M τ))
      (R a e e' c) with hr
    have evalEqNatDegree : ∀ c, aeval (fun o : Option (CharZeroDerivationRankGermData g M) => o.elim (expInProof_7 M) fun b =>
        κ * expInProof M τ b) (R a e e' c) = κ ^ 3 * r c := by
      intro c
      rw [show (fun o : Option (CharZeroDerivationRankGermData g M) => o.elim (expInProof_7 M) fun b => κ * expInProof M τ b) =
        fun v => κ ^ (v.elim 0 fun _ => 1) * v.elim (expInProof_7 M) (expInProof M τ) from
          funext fun o => by cases o <;> simp]
      exact aevalIdentity_138 (hb c).2 κ _
    set S := fun c => ∑ j, ∑ k, B j k * prodCexp {j, k} M τ 0 c with hS
    have hp := pairInProof_27 e e'
    simp only [evalEqNatDegree] at hp
    have hexpImpl : ∑ c, κ ^ 3 * r c * (μ * (κ * expInProof M τ c) + S c) =
        κ ^ 3 * μ * κ * ∑ c, r c * expInProof M τ c + κ ^ 3 * ∑ c, r c * S c := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    have hswap : ∑ c, r c * S c = ∑ j, ∑ k, B j k * ∑ c, r c * prodCexp {j, k} M τ 0 c := by
      simp only [hS, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => by ring
    have hsym : ∑ j, ∑ k, B j k * (prodCexp {k} M τ 0 e.1 * prodCexp {j} M τ 0 e'.1) =
        ∑ j, ∑ k, B j k * (prodCexp {j} M τ 0 e.1 * prodCexp {k} M τ 0 e'.1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hB.apply j k]
    have hzeroImpl : κ ^ 3 * (2 ^ g * expInProof M τ a ^ 2) * (2 * ∑ j, ∑ k, B j k *
        (prodCexp {j} M τ 0 e.1 * prodCexp {k} M τ 0 e'.1)) = 0 := by
      rw [← hp, hexpImpl, hswap, h1, mul_zero, zero_add]
      have h3 : ∑ j, ∑ k, B j k * ∑ c, r c * prodCexp {j, k} M τ 0 c =
          ∑ j, ∑ k, B j k * (2 ^ g * expInProof M τ a ^ 2 *
            (prodCexp {j} M τ 0 e.1 * prodCexp {k} M τ 0 e'.1 +
              prodCexp {k} M τ 0 e.1 * prodCexp {j} M τ 0 e'.1)) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [h2 j k]
      rw [h3]
      have hsplit : ∑ j, ∑ k, B j k * (2 ^ g * expInProof M τ a ^ 2 *
          (prodCexp {j} M τ 0 e.1 * prodCexp {k} M τ 0 e'.1 +
            prodCexp {k} M τ 0 e.1 * prodCexp {j} M τ 0 e'.1)) =
          2 ^ g * expInProof M τ a ^ 2 *
            ((∑ j, ∑ k, B j k * (prodCexp {j} M τ 0 e.1 * prodCexp {k} M τ 0 e'.1)) +
              ∑ j, ∑ k, B j k * (prodCexp {k} M τ 0 e.1 * prodCexp {j} M τ 0 e'.1)) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hsplit, hsym]
      ring
    have hNeInProof : κ ^ 3 * (2 ^ g * expInProof M τ a ^ 2) * 2 ≠ 0 := by
      have : (2 : ℂ) ≠ 0 := two_ne_zero
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hκ) (mul_ne_zero (pow_ne_zero _ this) (pow_ne_zero _ resInProof_20))) this
    rw [← mul_assoc] at hzeroImpl
    exact (mul_eq_zero.mp hzeroImpl).resolve_left hNeInProof
  set A : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i j => prodCexp {j} M τ 0 (E₀ i).1 with hA
  have hdetImpl : IsUnit A.det := isUnit_iff_ne_zero.mpr distInProof_12
  have hMulIdentity_435 : A * B * Aᵀ = 0 := by
    ext i i'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Finset.sum_mul]
    rw [Finset.sum_comm, ← hQ (E₀ i) (E₀ i')]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [hA, Matrix.of_apply]
    ring
  have matrixInProof_964 : IsUnit Aᵀ.det := by rwa [Matrix.det_transpose]
  calc B = A⁻¹ * (A * B * Aᵀ) * Aᵀ⁻¹ := by
        rw [Matrix.mul_assoc A, ← Matrix.mul_assoc A⁻¹, Matrix.nonsing_inv_mul A hdetImpl, Matrix.one_mul,
          Matrix.mul_assoc, Matrix.mul_nonsing_inv Aᵀ matrixInProof_964, Matrix.mul_one]
    _ = 0 := by rw [hMulIdentity_435, Matrix.mul_zero, Matrix.zero_mul]

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftPositivityCondition_2

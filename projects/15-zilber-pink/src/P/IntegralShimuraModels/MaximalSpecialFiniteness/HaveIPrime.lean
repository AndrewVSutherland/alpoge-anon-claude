import Mathlib
import P.IntegralShimuraModels.MaximalSpecialFiniteness.MatCommute

set_option autoImplicit false

namespace PureShimura.IntegralExpansions
open scoped Matrix

theorem mulIdentity_1542 {n : ℕ} (κ A A' : FlipCondition n ℤ) (j l : Fin n) :
    (Aᵀ * κ * A') j l = (fun i => A i j) ⬝ᵥ (κ *ᵥ fun i => A' i l) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem matrixTransposeApplyEq_4 {n : ℕ} (κ : FlipCondition n ℤ) (hκ : κᵀ = κ) (v w : MatrixMvPolynomialCondition n ℤ) :
    v ⬝ᵥ (κ *ᵥ w) = w ⬝ᵥ (κ *ᵥ v) := by
  have h : ∀ i j, κ i j = κ j i := fun i j => by rw [← Matrix.transpose_apply κ j i, hκ]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h]; ring

theorem addEqPow_42 {n : ℕ} (κ : FlipCondition n ℤ) (hκ : κᵀ = κ) (X c c' : MatrixMvPolynomialCondition n ℤ) (s s' P : ℤ) :
    (s • X + P • c) ⬝ᵥ (κ *ᵥ (s' • X + P • c')) =
      s * s' * (X ⬝ᵥ (κ *ᵥ X)) + P * (s * (X ⬝ᵥ (κ *ᵥ c')) + s' * (X ⬝ᵥ (κ *ᵥ c))) +
        P ^ 2 * (c ⬝ᵥ (κ *ᵥ c')) := by
  have h := matrixTransposeApplyEq_4 κ hκ c X
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  linear_combination P * s' * h

theorem addIdentity_977 {n p : ℕ} [NeZero p] (A : FlipCondition n ℤ) (x u : MatrixMvPolynomialCondition n (ZMod p))
    (h : A.map Int.cast = Matrix.vecMulVec x u) (j : Fin n) :
    ∃ c : MatrixMvPolynomialCondition n ℤ, (fun i => A i j) = ((u j).val : ℤ) • (fun i => ((x i).val : ℤ)) + (p : ℤ) • c := by
  have hd : ∀ i, (p : ℤ) ∣ A i j - ((u j).val : ℤ) * ((x i).val : ℤ) := by
    intro i
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    have h1 := congrFun (congrFun h i) j
    simp only [Matrix.map_apply, Matrix.vecMulVec_apply] at h1
    have e1 : ((((u j).val : ℕ) : ℤ) : ZMod p) = u j := by simp
    have e2 : ((((x i).val : ℕ) : ℤ) : ZMod p) = x i := by simp
    rw [Int.cast_sub, Int.cast_mul, e1, e2, h1, mul_comm, sub_self]
  choose c hc using hd
  refine ⟨c, funext fun i => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [hc i]

theorem pDvdA_4 {p : ℤ} (hp : p ≠ 0) {a b : ℤ} (h : p ^ 2 ∣ p * a + p ^ 2 * b) : p ∣ a := by
  have h2 : p ^ 2 ∣ p * a := by
    have := dvd_sub h (dvd_mul_right (p ^ 2) b)
    rwa [add_sub_cancel_right] at this
  rw [pow_two] at h2
  exact (mul_dvd_mul_iff_left hp).mp h2

theorem zModNeZero_49 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')

theorem powDivisibility_107 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (q u0 subalgebraInProof_4 subalgebraSubfield_3 generalPositionGt zMod_273 subalgebraSubfield_4 v0 subfieldInProof_4 subalgebraSubfield_2 polynomialMvPolynomial_3 dualNumber subalgebraSubfield C : ℤ)
    (hu0 : ((u0 : ℤ) : ZMod p) ≠ 0) (hv0Impl : ((v0 : ℤ) : ZMod p) ≠ 0)
    (h00Impl : (p : ℤ) ^ 2 ∣ u0 * u0 * q + p * (u0 * subalgebraInProof_4 + u0 * subalgebraInProof_4) + p ^ 2 * subalgebraSubfield_3)
    (hj0 : (p : ℤ) ^ 2 ∣ generalPositionGt * u0 * q + p * (generalPositionGt * subalgebraInProof_4 + u0 * zMod_273) + p ^ 2 * subalgebraSubfield_4)
    (integerInProof_33 : (p : ℤ) ^ 2 ∣ v0 * v0 * q + p * (v0 * subfieldInProof_4 + v0 * subfieldInProof_4) + p ^ 2 * subalgebraSubfield_2)
    (integerInProof_23 : (p : ℤ) ^ 2 ∣ polynomialMvPolynomial_3 * v0 * q + p * (polynomialMvPolynomial_3 * subfieldInProof_4 + v0 * dualNumber) + p ^ 2 * subalgebraSubfield) :
    (p : ℤ) ^ 2 ∣ generalPositionGt * polynomialMvPolynomial_3 * q + p * (generalPositionGt * dualNumber + polynomialMvPolynomial_3 * zMod_273) + p ^ 2 * C := by
  have h2 := zModNeZero_49 hp2
  have hP : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have zeroLocusGt : ∀ a : ℤ, (p : ℤ) ∣ a → ((a : ℤ) : ZMod p) = 0 :=
    fun a h => (CharP.intCast_eq_zero_iff (ZMod p) p a).mpr h
  have hq : (p : ℤ) ∣ q := by
    have h1 : (p : ℤ) ∣ u0 * u0 * q := by
      have h3 := (dvd_pow_self (p : ℤ) two_ne_zero).trans h00Impl
      have h4 : (p : ℤ) ∣ p * (u0 * subalgebraInProof_4 + u0 * subalgebraInProof_4) + p ^ 2 * subalgebraSubfield_3 :=
        dvd_add (dvd_mul_right _ _) ((dvd_pow_self (p : ℤ) two_ne_zero).trans (dvd_mul_right _ _))
      have h5 := dvd_sub h3 h4
      rwa [show u0 * u0 * q + p * (u0 * subalgebraInProof_4 + u0 * subalgebraInProof_4) + p ^ 2 * subalgebraSubfield_3 -
        (p * (u0 * subalgebraInProof_4 + u0 * subalgebraInProof_4) + p ^ 2 * subalgebraSubfield_3) = u0 * u0 * q by ring] at h5
    have h6Impl := zeroLocusGt _ h1
    push_cast at h6Impl
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    exact (mul_eq_zero.mp h6Impl).resolve_left (mul_ne_zero hu0 hu0)
  obtain ⟨q', rfl⟩ := hq
  have pairIdentity := zeroLocusGt _ (pDvdA_4 hP (a := u0 * u0 * q' + (u0 * subalgebraInProof_4 + u0 * subalgebraInProof_4)) (b := subalgebraSubfield_3)
    (by convert h00Impl using 1; ring))
  have fj := zeroLocusGt _ (pDvdA_4 hP (a := generalPositionGt * u0 * q' + (generalPositionGt * subalgebraInProof_4 + u0 * zMod_273)) (b := subalgebraSubfield_4)
    (by convert hj0 using 1; ring))
  have g0Impl := zeroLocusGt _ (pDvdA_4 hP (a := v0 * v0 * q' + (v0 * subfieldInProof_4 + v0 * subfieldInProof_4)) (b := subalgebraSubfield_2)
    (by convert integerInProof_33 using 1; ring))
  have existsCastSubmatrix := zeroLocusGt _ (pDvdA_4 hP (a := polynomialMvPolynomial_3 * v0 * q' + (polynomialMvPolynomial_3 * subfieldInProof_4 + v0 * dualNumber)) (b := subalgebraSubfield)
    (by convert integerInProof_23 using 1; ring))
  push_cast at pairIdentity fj g0Impl existsCastSubmatrix
  have a0 : 2 * (subalgebraInProof_4 : ZMod p) + u0 * q' = 0 := by
    have h7 : (u0 : ZMod p) * (2 * subalgebraInProof_4 + u0 * q') = 0 := by linear_combination pairIdentity
    exact (mul_eq_zero.mp h7).resolve_left hu0
  have evalFderiv : 2 * (zMod_273 : ZMod p) + generalPositionGt * q' = 0 := by
    have h7 : (u0 : ZMod p) * (2 * zMod_273 + generalPositionGt * q') = 0 := by
      linear_combination 2 * fj - (generalPositionGt : ZMod p) * a0
    exact (mul_eq_zero.mp h7).resolve_left hu0
  have b0Impl : 2 * (subfieldInProof_4 : ZMod p) + v0 * q' = 0 := by
    have h7 : (v0 : ZMod p) * (2 * subfieldInProof_4 + v0 * q') = 0 := by linear_combination g0Impl
    exact (mul_eq_zero.mp h7).resolve_left hv0Impl
  have fromBlocksIdentity : 2 * (dualNumber : ZMod p) + polynomialMvPolynomial_3 * q' = 0 := by
    have h7 : (v0 : ZMod p) * (2 * dualNumber + polynomialMvPolynomial_3 * q') = 0 := by
      linear_combination 2 * existsCastSubmatrix - (polynomialMvPolynomial_3 : ZMod p) * b0Impl
    exact (mul_eq_zero.mp h7).resolve_left hv0Impl
  have hG : (p : ℤ) ∣ generalPositionGt * polynomialMvPolynomial_3 * q' + (generalPositionGt * dualNumber + polynomialMvPolynomial_3 * zMod_273) := by
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    push_cast
    have h7 : (2 : ZMod p) * (generalPositionGt * polynomialMvPolynomial_3 * q' + (generalPositionGt * dualNumber + polynomialMvPolynomial_3 * zMod_273)) = 0 := by
      linear_combination (generalPositionGt : ZMod p) * fromBlocksIdentity + (polynomialMvPolynomial_3 : ZMod p) * evalFderiv
    exact (mul_eq_zero.mp h7).resolve_left h2
  obtain ⟨t, ht⟩ := hG
  exact ⟨t + C, by linear_combination (p : ℤ) * ht⟩

theorem haveIPrime_3 : ZModPrimeCondition := by
  intro n p κ B B' x hp hp2 hκ hA
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hB, u, hu, hBuImpl⟩ := hA B (Set.mem_insert _ _)
  obtain ⟨hB', u', hu', hPadicAlgCl_3⟩ := hA B' (Set.mem_insert_of_mem _ rfl)
  choose c hc using addIdentity_977 B x u hBuImpl
  choose c' hc' using addIdentity_977 B' x u' hPadicAlgCl_3
  have existsNeZeroInjective : ∀ A A' : FlipCondition n ℤ, expSym (p ^ 2) (Aᵀ * κ * A') 0 → ∀ j l,
      (p : ℤ) ^ 2 ∣ (fun i => A i j) ⬝ᵥ (κ *ᵥ fun i => A' i l) := by
    intro A A' h j l
    have h1 := h j l
    rw [sub_zero, mulIdentity_1542] at h1
    exact_mod_cast h1
  obtain ⟨j0Impl, hj0⟩ : ∃ j, u j ≠ 0 := by
    by_contra h; push_neg at h; exact hu (funext h)
  obtain ⟨analyticAtInProof, hAlgebraMapNeZero⟩ : ∃ l, u' l ≠ 0 := by
    by_contra h; push_neg at h; exact hu' (funext h)
  have comapIffValuation : ∀ a : ZMod p, ((((a.val : ℕ) : ℤ)) : ZMod p) = a := fun a => by simp
  have hu0 : ((((u j0Impl).val : ℤ)) : ZMod p) ≠ 0 := by rw [comapIffValuation]; exact hj0
  have hv0Impl : ((((u' analyticAtInProof).val : ℤ)) : ZMod p) ≠ 0 := by rw [comapIffValuation]; exact hAlgebraMapNeZero
  intro j l
  have h00Impl := existsNeZeroInjective B B hB j0Impl j0Impl
  rw [hc j0Impl, addEqPow_42 κ hκ] at h00Impl
  have hToNatEqToNatOfNonneg := existsNeZeroInjective B B hB j j0Impl
  rw [hc j, hc j0Impl, addEqPow_42 κ hκ] at hToNatEqToNatOfNonneg
  have integerInProof_33 := existsNeZeroInjective B' B' hB' analyticAtInProof analyticAtInProof
  rw [hc' analyticAtInProof, addEqPow_42 κ hκ] at integerInProof_33
  have integerInProof_23 := existsNeZeroInjective B' B' hB' l analyticAtInProof
  rw [hc' l, hc' analyticAtInProof, addEqPow_42 κ hκ] at integerInProof_23
  rw [sub_zero, mulIdentity_1542, hc j, hc' l, addEqPow_42 κ hκ]
  push_cast
  exact powDivisibility_107 hp2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu0 hv0Impl h00Impl hToNatEqToNatOfNonneg integerInProof_33 integerInProof_23

end PureShimura.IntegralExpansions

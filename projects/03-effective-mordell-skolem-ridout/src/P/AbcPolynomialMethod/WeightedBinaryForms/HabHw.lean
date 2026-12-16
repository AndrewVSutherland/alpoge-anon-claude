module
public import P.AbcPolynomialMethod.WeightedBinaryForms.PrimeCoprimeCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

private theorem powEqZ_4 {R : Type*} [CommRing R] [CharP R p] (z : ℤ) : (z : R) ^ p = z := by
  refine Int.induction_on z ?_ ?_ ?_
  · simp [zero_pow (Fact.out : p.Prime).ne_zero]
  · intro n ih
    push_cast at ih ⊢
    rw [add_pow_char, ih, one_pow]
  · intro n ih
    push_cast at ih ⊢
    rw [sub_pow_char, ih, one_pow]

private theorem powEqN_2 {R : Type*} [CommRing R] [CharP R p] (n : ℕ) : (n : R) ^ p = n := by
  have h := powEqZ_4 (p := p) (R := R) (n : ℤ)
  simpa using h

private theorem isWeightedHomogeneous_9 {w : Fin 2 → ℕ} {δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous w Φ δ) : IsWeightedHomogeneous w (castRingHomInProof p Φ) δ := by
  intro n hn
  apply hΦ
  intro h0
  apply hn
  simp [castRingHomInProof, coeff_map, h0]

private theorem pderivIsWeightedHomogeneous {w : Fin 2 → ℕ} {φ : intermediateFieldFrame p} {δ : ℕ}
    (h : φ.IsWeightedHomogeneous w δ) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (δ - w i) := by
  intro n hn
  rw [coeff_pderiv] at hn
  have h2 := h (left_ne_zero_of_mul hn)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

private theorem isWeightedHomogeneous_20 {w : Fin 2 → ℕ} {φ : intermediateFieldFrame p} {δ : ℕ} (c : intermediateFieldAlgebraicClosure p)
    (h : φ.IsWeightedHomogeneous w δ) : (C c * φ).IsWeightedHomogeneous w δ := by
  intro n hn
  rw [coeff_C_mul] at hn
  exact h (right_ne_zero_of_mul hn)

private theorem existsIsWeightedHomogeneous {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {l m : ZMod p}
    (hΦ : IsWeightedHomogeneous (Arithmetic.Roth.wt a b) Φ δ) (hab : a = b ∨ l * m = 0) :
    ∃ w : ℕ, (ContainsSpecialLinearCardCondition_3 p l m Φ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) w := by
  have h0 := pderivIsWeightedHomogeneous (isWeightedHomogeneous_9 (p := p) hΦ) 0
  have h1 := pderivIsWeightedHomogeneous (isWeightedHomogeneous_9 (p := p) hΦ) 1
  have e0 : Arithmetic.Roth.wt a b 0 = a := rfl
  have e1 : Arithmetic.Roth.wt a b 1 = b := rfl
  rw [e0] at h0
  rw [e1] at h1
  rcases hab with rfl | hlm
  · exact ⟨_, (isWeightedHomogeneous_20 _ h0).add (isWeightedHomogeneous_20 _ h1)⟩
  · rcases mul_eq_zero.1 hlm with rfl | rfl
    · refine ⟨δ - b, ?_⟩
      have : ContainsSpecialLinearCardCondition_3 p 0 m Φ = C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) m) * pderiv 1 (castRingHomInProof p Φ) := by simp [ContainsSpecialLinearCardCondition_3]
      rw [this]
      exact isWeightedHomogeneous_20 _ h1
    · refine ⟨δ - a, ?_⟩
      have : ContainsSpecialLinearCardCondition_3 p l 0 Φ = C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) l) * pderiv 0 (castRingHomInProof p Φ) := by simp [ContainsSpecialLinearCardCondition_3]
      rw [this]
      exact isWeightedHomogeneous_20 _ h0

private theorem powEqAlgebraMap (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) :
    ContainsSpecialLinearCardCondition_3 p l m Φ ^ p = C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) l) * pderiv 0 (castRingHomInProof p Φ) ^ p +
      C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) m) * pderiv 1 (castRingHomInProof p Φ) ^ p := by
  haveI : CharP (intermediateFieldAlgebraicClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p)).injective p
  haveI : CharP (intermediateFieldFrame p) p := charP_of_injective_algebraMap (algebraMap (intermediateFieldAlgebraicClosure p) (intermediateFieldFrame p)).injective p
  rw [ContainsSpecialLinearCardCondition_3, add_pow_char, mul_pow, mul_pow, ← C_pow, ← C_pow, ← map_pow (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p)),
    ← map_pow (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p)), ZMod.pow_card, ZMod.pow_card]

private theorem mvPolynomialIdentity_47 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (Arithmetic.Roth.wt a b) Φ δ) :
    (a : intermediateFieldFrame p) * X 0 ^ p * pderiv 0 (castRingHomInProof p Φ) ^ p + (b : intermediateFieldFrame p) * X 1 ^ p * pderiv 1 (castRingHomInProof p Φ) ^ p =
      (δ : intermediateFieldFrame p) * castRingHomInProof p Φ ^ p := by
  haveI : CharP (intermediateFieldAlgebraicClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p)).injective p
  haveI : CharP (intermediateFieldFrame p) p := charP_of_injective_algebraMap (algebraMap (intermediateFieldAlgebraicClosure p) (intermediateFieldFrame p)).injective p
  have h := (isWeightedHomogeneous_9 (p := p) hΦ).sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_two, Arithmetic.Roth.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    nsmul_eq_mul] at h
  have h2 := congrArg (· ^ p) h
  simp only [add_pow_char, mul_pow, powEqN_2] at h2
  linear_combination h2

private theorem polynomialIdentity_64 (a b : ℕ) (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) :
    polynomialAlgebraMap p a b l m Φ = Polynomial.C (ContainsSpecialLinearCardCondition_3 p l m Φ ^ p) * Polynomial.X +
      Polynomial.C (C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) l) * (C (b : intermediateFieldAlgebraicClosure p) * X 1 ^ p * castRingHomMvPolynomial p Φ) -
        C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) m) * (C (a : intermediateFieldAlgebraicClosure p) * X 0 ^ p * castRingHomMvPolynomial p Φ)) := by
  rw [powEqAlgebraMap, polynomialAlgebraMap, polynomialPderiv, polynomialPderiv_2]
  simp only [map_add, map_mul, map_sub, map_neg, map_pow]
  ring

private theorem polynomialIdentity_164 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (Arithmetic.Roth.wt a b) Φ δ) (l m l' m' : ZMod p) :
    Polynomial.C (ContainsSpecialLinearCardCondition_3 p l m Φ ^ p) * polynomialAlgebraMap p a b l' m' Φ = Polynomial.C (ContainsSpecialLinearCardCondition_3 p l' m' Φ ^ p) * polynomialAlgebraMap p a b l m Φ +
      Polynomial.C (castRingHomInProof p Φ ^ p * (castRingHomMvPolynomial p Φ * (C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) l') * C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) m) -
        C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) l) * C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) m')) * (δ : intermediateFieldFrame p))) := by
  have E := mvPolynomialIdentity_47 (p := p) hΦ
  have hR : ContainsSpecialLinearCardCondition_3 p l m Φ ^ p * (C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) l') * (C (b : intermediateFieldAlgebraicClosure p) * X 1 ^ p * castRingHomMvPolynomial p Φ) -
        C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) m') * (C (a : intermediateFieldAlgebraicClosure p) * X 0 ^ p * castRingHomMvPolynomial p Φ)) =
      ContainsSpecialLinearCardCondition_3 p l' m' Φ ^ p * (C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) l) * (C (b : intermediateFieldAlgebraicClosure p) * X 1 ^ p * castRingHomMvPolynomial p Φ) -
        C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) m) * (C (a : intermediateFieldAlgebraicClosure p) * X 0 ^ p * castRingHomMvPolynomial p Φ)) +
      castRingHomInProof p Φ ^ p * (castRingHomMvPolynomial p Φ * (C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) l') * C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) m) -
        C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) l) * C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) m')) * (δ : intermediateFieldFrame p)) := by
    rw [powEqAlgebraMap, powEqAlgebraMap]
    simp only [map_natCast]
    linear_combination (castRingHomMvPolynomial p Φ * (C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) l') * C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) m) -
        C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) l) * C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) m'))) * E
  rw [polynomialIdentity_64 a b l m, polynomialIdentity_64 a b l' m']
  have hC := congrArg (Polynomial.C : intermediateFieldFrame p → submoduleBinaryPolynomial p) hR
  simp only [map_mul, map_add, map_sub] at hC ⊢
  linear_combination hC

private theorem haveIDecompositionMonoid_6 {a b r w' : ℕ} {h u u' t : intermediateFieldFrame p} {om vMembership_5 Q : submoduleBinaryPolynomial p}
    (hu' : u'.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) w') (hrel : IsRelPrime u' h)
    (heq : Polynomial.C u * vMembership_5 = Polynomial.C u' * om + Polynomial.C (h ^ p * t))
    (hQ : IsWeightedHomogeneousArithmetic p a b h om r Q) : IsWeightedHomogeneousArithmetic p a b h vMembership_5 r Q := by
  haveI : DecompositionMonoid (intermediateFieldFrame p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (intermediateFieldFrame p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (intermediateFieldFrame p); exact inferInstance)
  obtain ⟨s, w, n, c, hs, hsh, hdvd, hSMemQ⟩ := hQ
  obtain ⟨y, hy⟩ : ∃ y : intermediateFieldFrame p, y = -(h ^ p * t) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℕ → intermediateFieldFrame p, ∀ j i, d j i = u ^ i * y ^ (j - i) * (j.choose i : intermediateFieldFrame p) :=
    ⟨_, fun _ _ => rfl⟩
  have hexpImpl : ∀ j ∈ Finset.range (n + 1), (Polynomial.C u' * om) ^ j =
      ∑ i ∈ Finset.range (n + 1), Polynomial.C (d j i) * vMembership_5 ^ i := by
    intro j hj
    have hjn : j < n + 1 := Finset.mem_range.1 hj
    have e1 : Polynomial.C u' * om = Polynomial.C u * vMembership_5 + Polynomial.C y := by
      rw [heq, hy, map_neg]
      ring
    rw [e1]
    calc (Polynomial.C u * vMembership_5 + Polynomial.C y) ^ j
        = ∑ i ∈ Finset.range (j + 1), (Polynomial.C u * vMembership_5) ^ i * Polynomial.C y ^ (j - i) *
            (j.choose i : submoduleBinaryPolynomial p) := add_pow _ _ _
      _ = ∑ i ∈ Finset.range (n + 1), (Polynomial.C u * vMembership_5) ^ i * Polynomial.C y ^ (j - i) *
            (j.choose i : submoduleBinaryPolynomial p) := by
          apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
          intro i _ hi
          rw [Finset.mem_range, not_lt] at hi
          rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
      _ = ∑ i ∈ Finset.range (n + 1), Polynomial.C (d j i) * vMembership_5 ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hd, map_mul, map_pow, map_natCast]
          ring
  refine ⟨u' ^ n * s, n • w' + w, n, fun i => ∑ j ∈ Finset.range (n + 1), c j * u' ^ (n - j) * d j i,
    (hu'.pow n).mul hs, hrel.pow_left.mul_left hsh, ?_, ?_⟩
  · intro i
    apply Finset.dvd_sum
    intro j _
    by_cases hij : i ≤ j
    · have hpy : y ^ (j - i) = h ^ (p * (j - i)) * (-t) ^ (j - i) := by
        rw [hy, ← mul_neg, mul_pow, pow_mul]
      have hle : r - p * i ≤ (r - p * j) + p * (j - i) := by
        have e : p * (j - i) + p * i = p * j := by rw [← mul_add, Nat.sub_add_cancel hij]
        omega
      refine (pow_dvd_pow h hle).trans ?_
      rw [pow_add]
      have e2 : c j * u' ^ (n - j) * d j i =
          c j * h ^ (p * (j - i)) * (u' ^ (n - j) * u ^ i * (-t) ^ (j - i) * (j.choose i : intermediateFieldFrame p)) := by
        rw [hd, hpy]
        ring
      rw [e2]
      exact (mul_dvd_mul (hdvd j) (dvd_refl _)).mul_right _
    · have e3Impl : (j.choose i : intermediateFieldFrame p) = 0 := by
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      rw [hd, e3Impl, mul_zero, mul_zero]
      exact dvd_zero _
  · calc Polynomial.C (u' ^ n * s) * Q = Polynomial.C (u' ^ n) * (Polynomial.C s * Q) := by
          rw [map_mul]
          ring
      _ = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j * u' ^ (n - j)) * (Polynomial.C u' * om) ^ j := by
          rw [hSMemQ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          have e4 : u' ^ n = u' ^ (n - j) * u' ^ j := by rw [← pow_add, Nat.sub_add_cancel hjn]
          rw [e4]
          simp only [map_mul, map_pow, mul_pow]
          ring
      _ = ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
            Polynomial.C (c j * u' ^ (n - j) * d j i) * vMembership_5 ^ i := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hexpImpl j hj, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul Polynomial.C (c j * u' ^ (n - j)) (d j i)]
          ring
      _ = ∑ i ∈ Finset.range (n + 1),
            Polynomial.C (∑ j ∈ Finset.range (n + 1), c j * u' ^ (n - j) * d j i) * vMembership_5 ^ i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum, Finset.sum_mul]

theorem habHw : PrimeMvPolynomialCondition_33 := by
  intro p _ a b δ r Φ l m l' m' Q hD _ _ _ _ hEvalIdentity_2 hab' hQ
  obtain ⟨w', hw'⟩ := existsIsWeightedHomogeneous (p := p) hD.iso hab'
  exact haveIDecompositionMonoid_6 (hw'.pow p) hEvalIdentity_2.pow_left (polynomialIdentity_164 hD.iso l m l' m') hQ

end Arithmetic.Roth.WittDerivationOperator

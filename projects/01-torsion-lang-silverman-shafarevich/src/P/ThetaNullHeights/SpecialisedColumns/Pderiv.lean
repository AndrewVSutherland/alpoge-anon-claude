module
public import P.ThetaNullHeights.SpecialisedColumns.MvPolynomialPrimeCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.CharZeroRelCondition

open MvPolynomial Module Fintype

variable {κ σ L : Type} [Fintype κ] [Field L]

def pderivInProof_4 (φ : MvPolynomial κ ℚ →+* L) (v : κ → L) (p : MvPolynomial κ ℚ) : L :=
  ∑ j, φ (pderiv j p) * v j

variable (φ : MvPolynomial κ ℚ →+* L) (v : κ → L)

theorem pderivIdentity_28 (p r : MvPolynomial κ ℚ) :
    pderivInProof_4 φ v (p + r) = pderivInProof_4 φ v p + pderivInProof_4 φ v r := by
  simp only [pderivInProof_4, map_add, add_mul, Finset.sum_add_distrib]

theorem pderivIdentity_17 (p r : MvPolynomial κ ℚ) :
    pderivInProof_4 φ v (p - r) = pderivInProof_4 φ v p - pderivInProof_4 φ v r := by
  simp only [pderivInProof_4, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem pderivIdentity_16 (p r : MvPolynomial κ ℚ) :
    pderivInProof_4 φ v (p * r) = φ p * pderivInProof_4 φ v r + φ r * pderivInProof_4 φ v p := by
  simp only [pderivInProof_4, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem pderivEqZero_23 (c : ℚ) : pderivInProof_4 φ v (C c) = 0 := by
  simp [pderivInProof_4]

theorem pderivEqZero_43 : pderivInProof_4 φ v 1 = 0 := by
  simp [pderivInProof_4]

theorem pderivIdentity_13 [DecidableEq κ] (k : κ) : pderivInProof_4 φ v (X k) = v k := by
  rw [pderivInProof_4, Finset.sum_eq_single k]
  · simp [pderiv_X_self]
  · intro j _ hj
    simp [pderiv_X, Pi.single_apply, hj, Ne.symm hj]
  · simp

theorem pderivIdentity_43 (p : MvPolynomial κ ℚ) (n : ℕ) :
    pderivInProof_4 φ v (p ^ n) = n * φ p ^ (n - 1) * pderivInProof_4 φ v p := by
  induction n with
  | zero => simp [pderivEqZero_43]
  | succ n ih =>
    rw [pow_succ, pderivIdentity_16, ih]
    rcases n with _ | n
    · simp
    · simp only [map_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

theorem pderivEqZero_13 {q : Ideal (MvPolynomial κ ℚ)} (hφ : ∀ x, φ x = 0 ↔ x ∈ q)
    (s : Set (MvPolynomial κ ℚ)) (hs : ∀ g ∈ s, pderivInProof_4 φ v g = 0) (hsq : Ideal.span s ≤ q)
    {a : MvPolynomial κ ℚ} (ha : a ∈ Ideal.span s) : pderivInProof_4 φ v a = 0 := by
  induction ha using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => simp [pderivInProof_4]
  | add x y _ _ hx hy => rw [pderivIdentity_28, hx, hy, add_zero]
  | smul c x hxm hx =>
    rw [smul_eq_mul, pderivIdentity_16, hx, (hφ x).2 (hsq hxm)]
    ring

theorem pderivEqRename [Fintype σ] [DecidableEq σ] [DecidableEq κ] (t : σ → κ) (g : MvPolynomial σ ℚ) :
    pderivInProof_4 φ v (rename t g) = ∑ j, φ (rename t (pderiv j g)) * v (t j) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [pderivEqZero_23]
  | add p r hp hr =>
    simp only [map_add, pderivIdentity_28, hp, hr, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, rename_X, pderivIdentity_16, pderivIdentity_13, hp]
    have h1 : ∑ j, φ (rename t p) * φ (rename t (pderiv j (X i))) * v (t j) = φ (rename t p) * v (t i) := by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [pderiv_X, Pi.single_apply, hj, Ne.symm hj])
        (by simp)]
      simp
    rw [← h1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_add, map_mul, map_mul,
      rename_X]
    ring

theorem evalIdentity_280 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (ρ : A →+* B) (ψ : B →+* C)
    (G : Polynomial A) (x : B) : ψ ((G.map ρ).eval x) = (G.map (ψ.comp ρ)).eval (ψ x) := by
  rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]

theorem pderivEqDerivative (ρ : MvPolynomial σ ℚ →+* MvPolynomial κ ℚ)
    (hρ : ∀ g, pderivInProof_4 φ v (ρ g) = 0) (x : MvPolynomial κ ℚ) (G : Polynomial (MvPolynomial σ ℚ)) :
    pderivInProof_4 φ v ((G.map ρ).eval x) = φ ((G.map ρ).derivative.eval x) * pderivInProof_4 φ v x := by
  induction G using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [Polynomial.map_add, Polynomial.eval_add, Polynomial.derivative_add, pderivIdentity_28, hp, hr,
      map_add, add_mul]
  | monomial n c =>
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.derivative_monomial,
      pderivIdentity_16, pderivIdentity_43, hρ, map_mul, map_pow, map_natCast]
    ring

theorem coeffEqOne_2 {A : Type} [CommRing A] [CharZero L] (ψ : A →+* L) (x : L) (G : Polynomial A)
    (hG : G.map ψ ≠ 0) (hx : (G.map ψ).eval x = 0) :
    ∃ H : Polynomial A, (H.map ψ).eval x = 0 ∧ (H.derivative.map ψ).eval x ≠ 0 := by
  obtain ⟨d, hd⟩ : ∃ d, (G.map ψ).natDegree = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing G with
  | _ d ih =>
    by_cases h0 : (G.derivative.map ψ).eval x = 0
    · have hdegImpl : (G.map ψ).natDegree ≠ 0 := by
        intro h
        rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.eval_C] at hx
        apply hG
        rw [Polynomial.eq_C_of_natDegree_eq_zero h, hx, map_zero]
      have hNeInProof : G.derivative.map ψ ≠ 0 := by
        rw [← Polynomial.derivative_map]
        exact fun h => hdegImpl (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)
      have hlt : (G.derivative.map ψ).natDegree < d := by
        rw [← Polynomial.derivative_map, ← hd]
        exact Polynomial.natDegree_derivative_lt hdegImpl
      exact ih _ hlt G.derivative hNeInProof h0 rfl
    · exact ⟨G, hx, h0⟩

end Arithmetic.AbelianHeights.ThetaNullHeight.CharZeroRelCondition

import Mathlib

noncomputable section
namespace ExplicitBounds
open MvPolynomial

section Carry
variable (p : ℕ) [hp : Fact p.Prime]

def mvPolynomialInProof_182 : MvPolynomial (Fin 2) ℤ :=
  aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0)
    (WittVector.wittAdd p 1)

theorem mvPolynomialNeZero_7 (σ : Type) : (p : MvPolynomial σ ℤ) ≠ 0 := by
  rw [← map_natCast (C : ℤ →+* MvPolynomial σ ℤ) p]
  exact (map_ne_zero_iff _ (C_injective σ ℤ)).mpr (mod_cast hp.out.ne_zero)

theorem mvPolynomialIdentity_166 :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittAdd p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) + (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (1, 1) +
        (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p + (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p -
        ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) + X (1, 0)) ^ p := by
  have h := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X, map_natCast]
    at h
  rw [show wittStructureInt p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) + X (1, 0) from
    WittVector.wittAdd_zero (p := p)] at h
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 + X 1) 1 = _
  linear_combination h

theorem mvPolynomialIdentity_97 :
    (p : MvPolynomial (Fin 2) ℤ) * mvPolynomialInProof_182 p =
      (X 0 : MvPolynomial (Fin 2) ℤ) ^ p + (X 1 : MvPolynomial (Fin 2) ℤ) ^ p -
        ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ p := by
  simpa [mvPolynomialInProof_182] using congrArg
    (aeval fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0)
    (mvPolynomialIdentity_166 p)

theorem wittVectorEqMvPolynomial_2 :
    WittVector.wittAdd p 1 = (X (0, 1) : MvPolynomial (Fin 2 × ℕ) ℤ) + X (1, 1) +
      rename (fun i : Fin 2 => (i, (0 : ℕ))) (mvPolynomialInProof_182 p) := by
  apply mul_left_cancel₀ (mvPolynomialNeZero_7 p _)
  have h := congrArg (rename fun i : Fin 2 => (i, (0 : ℕ))) (mvPolynomialIdentity_97 p)
  simp only [map_mul, map_natCast, map_add, map_sub, map_pow, rename_X] at h
  rw [mvPolynomialIdentity_166]
  linear_combination -h

theorem mvPolynomialIdentity_68 :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittMul p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
        (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
        (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1)) := by
  have h := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X, map_natCast]
    at h
  rw [show wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) from
    WittVector.wittMul_zero (p := p)] at h
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 * X 1) 1 = _
  linear_combination h

theorem wittVectorEqMvPolynomial :
    WittVector.wittMul p 1 = (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
      (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) :=
  mul_left_cancel₀ (mvPolynomialNeZero_7 p _) (mvPolynomialIdentity_68 p)

theorem coeffIdentity_13 {R : Type} [CommRing R] (x y : WittVector p R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 +
      eval₂Hom (Int.castRingHom R) ![x.coeff 0, y.coeff 0] (mvPolynomialInProof_182 p) := by
  rw [WittVector.add_coeff, wittVectorEqMvPolynomial_2]
  have hf : (Function.uncurry ![x.coeff, y.coeff] ∘ fun i : Fin 2 => (i, (0 : ℕ))) =
      ![x.coeff 0, y.coeff 0] := by
    funext i; fin_cases i <;> rfl
  simp only [WittVector.peval, map_add, aeval_X, aeval_rename, hf]
  rfl

theorem powerSeriesIdentity_3 {R : Type} [CommRing R] [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  rw [WittVector.mul_coeff, wittVectorEqMvPolynomial]
  simp [WittVector.peval, Function.uncurry]

end Carry

section Chain

theorem pderivEqEval {σ R : Type} [CommRing R] (c : MvPolynomial (Fin 2) ℤ)
    (v : Fin 2 → MvPolynomial σ R) (j : σ) :
    pderiv j (eval₂Hom (Int.castRingHom _) v c) =
      eval₂Hom (Int.castRingHom _) v (pderiv 0 c) * pderiv j (v 0) +
        eval₂Hom (Int.castRingHom _) v (pderiv 1 c) * pderiv j (v 1) := by
  induction c using MvPolynomial.induction_on with
  | C n =>
    rw [show eval₂Hom (Int.castRingHom (MvPolynomial σ R)) v (C n) = C (n : R) by simp, pderiv_C]
    simp
  | add f g hf hg =>
    simp only [map_add, hf, hg]
    ring
  | mul_X f i hf =>
    simp only [map_mul, coe_eval₂Hom, eval₂_X, Derivation.leibniz, smul_eq_mul] at hf ⊢
    rw [hf]
    fin_cases i <;> simp [pderiv_X] <;> ring

theorem evalIdentity_89 {A B : Type} [CommRing A] [CommRing B] (k : A →+* B)
    (c : MvPolynomial (Fin 2) ℤ) (g h : A) :
    k (eval₂Hom (Int.castRingHom A) ![g, h] c) = eval₂Hom (Int.castRingHom B) ![k g, k h] c := by
  induction c using MvPolynomial.induction_on with
  | C n => simp
  | add f₁ f₂ hf₁ hf₂ => simp only [map_add, hf₁, hf₂]
  | mul_X f i hf =>
    simp only [map_mul, hf]
    congr 1
    fin_cases i <;> simp

theorem evalCastRingHom {σ R : Type} [CommRing R] {w : σ → ℕ}
    {c : MvPolynomial (Fin 2) ℤ} {n : ℕ} (hc : c.IsHomogeneous n) {g h : MvPolynomial σ R} {e : ℕ}
    (hg : g.IsWeightedHomogeneous w e) (hh : h.IsWeightedHomogeneous w e) :
    (eval₂Hom (Int.castRingHom _) ![g, h] c).IsWeightedHomogeneous w (n * e) := by
  rw [c.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  have hdegImpl : d 0 + d 1 = n := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
      hc (mem_support_iff.mp hd)
  rw [coe_eval₂Hom, eval₂_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    Fin.prod_univ_two, eq_intCast, ← map_intCast (C : R →+* MvPolynomial σ R)]
  have key :=
    (isWeightedHomogeneous_C w ((c.coeff d : ℤ) : R)).mul ((hg.pow (d 0)).mul (hh.pow (d 1)))
  rwa [show 0 + (d 0 • e + d 1 • e) = n * e by rw [← hdegImpl]; simp only [smul_eq_mul]; ring] at key

end Chain

section wittStructureIntInProof
variable (p : ℕ) [hp : Fact p.Prime]

theorem mvPolynomialIsHomogeneous_6 : (mvPolynomialInProof_182 p).IsHomogeneous p := by
  have h1 := (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) p).add (isHomogeneous_X_pow (R := ℤ) 1 p)
  have h2 : (((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ p).IsHomogeneous p := by
    simpa using ((isHomogeneous_X ℤ (0 : Fin 2)).add (isHomogeneous_X ℤ (1 : Fin 2))).pow p
  have hR := (h1.sub h2 : (_ - _ : MvPolynomial (Fin 2) ℤ).IsHomogeneous p)
  intro d hd
  apply hR
  rw [← mvPolynomialIdentity_97, ← map_natCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) p, coeff_C_mul]
  exact mul_ne_zero (mod_cast hp.out.ne_zero) hd

theorem pderivEqMvPolynomial_4 :
    pderiv 0 (mvPolynomialInProof_182 p) = (X 0 : MvPolynomial (Fin 2) ℤ) ^ (p - 1) -
      ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ (p - 1) := by
  apply mul_left_cancel₀ (mvPolynomialNeZero_7 p _)
  have h := congrArg (pderiv (0 : Fin 2)) (mvPolynomialIdentity_97 p)
  simp [Derivation.leibniz_pow, pderiv_X, nsmul_eq_mul] at h
  linear_combination h

theorem pderivEqMvPolynomial_3 :
    pderiv 1 (mvPolynomialInProof_182 p) = (X 1 : MvPolynomial (Fin 2) ℤ) ^ (p - 1) -
      ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ (p - 1) := by
  apply mul_left_cancel₀ (mvPolynomialNeZero_7 p _)
  have h := congrArg (pderiv (1 : Fin 2)) (mvPolynomialIdentity_97 p)
  simp [Derivation.leibniz_pow, pderiv_X, nsmul_eq_mul] at h
  linear_combination h

end wittStructureIntInProof

end ExplicitBounds


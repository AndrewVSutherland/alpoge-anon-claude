module
public import P.DiophantineApplications.OrbitPrimitiveDivisors.FormHomogeneous

@[expose] public section

noncomputable section

namespace Corollaries

open MvPolynomial

namespace IsHomogeneousSquarefreeCondition

section SubgroupCoreConditionCondition

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem aevalEqAlgebraMap_2 {n : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous n) (c : S) (x : Fin 2 → S) : aeval (c • x) G = c ^ n * aeval x G := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [← hG.degree_eq_sum_deg_support hm]
  ring

theorem aevalIdentity_117 {n : ℕ} {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous n)
    (x : Fin 2 → S) :
    x 0 * aeval x (pderiv 0 G) + x 1 * aeval x (pderiv 1 G) = n * aeval x G := by
  have := congrArg (aeval x) hG.sum_X_mul_pderiv
  simpa [Fin.sum_univ_two] using this

theorem pderivEqBind (Ψ : Fin 2 → MvPolynomial (Fin 2) R) (G : MvPolynomial (Fin 2) R)
    (i : Fin 2) : pderiv i (bind₁ Ψ G) = ∑ j, bind₁ Ψ (pderiv j G) * pderiv i (Ψ j) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    fin_cases j <;> simp [Fin.sum_univ_two, hp, pderiv_X, Pi.single_apply] <;> ring

theorem aevalIdentity_165 {Ψ : Fin 2 → MvPolynomial (Fin 2) R} {n : ℕ}
    {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous n) {x y : Fin 2 → S}
    (hy : ∀ j, aeval x (Ψ j) = y j) (hG0Impl : aeval y G = 0) :
    y 1 * aeval x (pderiv 0 (bind₁ Ψ G)) = aeval y (pderiv 0 G) *
        (y 1 * aeval x (pderiv 0 (Ψ 0)) - y 0 * aeval x (pderiv 0 (Ψ 1))) ∧
      y 0 * aeval x (pderiv 0 (bind₁ Ψ G)) = -(aeval y (pderiv 1 G) *
        (y 1 * aeval x (pderiv 0 (Ψ 0)) - y 0 * aeval x (pderiv 0 (Ψ 1)))) := by
  have hxy : (fun j => aeval x (Ψ j)) = y := funext hy
  have e := aevalIdentity_117 hG y
  rw [hG0Impl, mul_zero] at e
  simp only [pderivEqBind, Fin.sum_univ_two, map_add, map_mul, aeval_bind₁, hxy]
  constructor
  · linear_combination aeval x (pderiv 0 (Ψ 1)) * e
  · linear_combination aeval x (pderiv 0 (Ψ 0)) * e

end SubgroupCoreConditionCondition

section EtaleCoordinates

variable {F : Type} [Field F] {K : Type*} [Field K] [Algebra F K]

theorem polynomialEqAeval_15 (G : MvPolynomial (Fin 2) F) (a : K) :
    Polynomial.aeval a (FormMvPolynomialHomogeneousFormData.pNeTotalDegree G) = aeval ![a, 1] G := by
  have : (Polynomial.aeval a).comp (aeval ![Polynomial.X, 1] : MvPolynomial (Fin 2) F →ₐ[F] _) =
      aeval ![a, 1] := by
    ext e; fin_cases e <;> simp
  exact DFunLike.congr_fun this G

theorem polynomialEqPderiv (G : MvPolynomial (Fin 2) F) :
    Polynomial.derivative (FormMvPolynomialHomogeneousFormData.pNeTotalDegree G) = FormMvPolynomialHomogeneousFormData.pNeTotalDegree (pderiv 0 G) := by
  simp only [FormMvPolynomialHomogeneousFormData.pNeTotalDegree]
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    fin_cases j
    · simp [hp, pderiv_X]; ring
    · simp [hp, pderiv_X]

theorem supportIdentity_21 (G : MvPolynomial (Fin 2) F) :
    FormMvPolynomialHomogeneousFormData.pNeTotalDegree G =
      ∑ m ∈ G.support, Polynomial.C (G.coeff m) * Polynomial.X ^ (m 0) := by
  conv_lhs => rw [G.as_sum]
  simp only [FormMvPolynomialHomogeneousFormData.pNeTotalDegree, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [Polynomial.C_eq_algebraMap]

theorem natDegreeLeN_7 {n : ℕ} {G : MvPolynomial (Fin 2) F} (hG : G.IsHomogeneous n) :
    (FormMvPolynomialHomogeneousFormData.pNeTotalDegree G).natDegree ≤ n := by
  rw [supportIdentity_21]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  have := hG (mem_support_iff.mp hm)
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at this
  omega

theorem coeffEqEval_2 {n : ℕ} {G : MvPolynomial (Fin 2) F}
    (hG : G.IsHomogeneous n) : (FormMvPolynomialHomogeneousFormData.pNeTotalDegree G).coeff n = eval ![1, 0] G := by
  rw [supportIdentity_21, Polynomial.finsetSum_coeff, eval_eq']
  refine Finset.sum_congr rfl fun m hm => ?_
  have := hG (mem_support_iff.mp hm)
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at this
  rw [Polynomial.coeff_C_mul_X_pow, Fin.prod_univ_two]
  by_cases h : m 1 = 0
  · have h0 : n = m 0 := by omega
    simp [h, h0]
  · have h0 : n ≠ m 0 := by omega
    simp [h, h0]

end EtaleCoordinates

end IsHomogeneousSquarefreeCondition

open IsHomogeneousSquarefreeCondition

namespace FormMvPolynomialHomogeneousFormData

variable {F : Type} [Field F] {d : ℕ} (f : FormMvPolynomialHomogeneousFormData F d)

theorem mvPolynomialEqForm : f.mvPolynomialInProof_90 1 = f.form := by
  funext e; simp [mvPolynomialInProof_90]

theorem mvPolynomialEqBind (a b : ℕ) (e : Fin 2) :
    f.mvPolynomialInProof_90 (a + b) e = bind₁ (f.mvPolynomialInProof_90 b) (f.mvPolynomialInProof_90 a e) := by
  induction a generalizing e with
  | zero => simp [mvPolynomialInProof_90]
  | succ a ih =>
    rw [Nat.succ_add]
    change bind₁ (f.mvPolynomialInProof_90 (a + b)) (f.form e) =
      bind₁ (f.mvPolynomialInProof_90 b) (bind₁ (f.mvPolynomialInProof_90 a) (f.form e))
    rw [bind₁_bind₁, show f.mvPolynomialInProof_90 (a + b) = _ from funext ih]

theorem addEqBind (β : F) (a b : ℕ) :
    f.mvPolynomialInProof_110 β (a + b) = bind₁ (f.mvPolynomialInProof_90 b) (f.mvPolynomialInProof_110 β a) := by
  simp [mvPolynomialInProof_110, mvPolynomialEqBind]

theorem isHomogeneousInProof_16 (β : F) (i : ℕ) :
    (f.mvPolynomialInProof_110 β i).IsHomogeneous (d ^ i) :=
  (mvPolynomialIsHomogeneous_8 f i 0).sub ((mvPolynomialIsHomogeneous_8 f i 1).C_mul β)

end FormMvPolynomialHomogeneousFormData

end Corollaries

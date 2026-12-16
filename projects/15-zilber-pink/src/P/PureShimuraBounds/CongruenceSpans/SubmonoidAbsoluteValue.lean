import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne
import P.PureShimuraBounds.CongruenceSpans.MulEqCoeff

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.AndMaxSizeTheory
open Polynomial PureShimuraBounds.K AckLeAckLtAckRightTheory
variable {κ : Type} [Fintype κ] {R : ℕ} {g : MvPolynomial (κ ⊕ Unit) ℂ}
theorem mvPolynomialMatrix_7 (κ : Type) [Fintype κ] (R : ℕ) : {P : MvPolynomial κ ℂ | matrixInProof_9 R P}.Finite := by
  classical
  exact ((Set.Finite.pi' fun _ : subringInProof_17 κ R => primePadicAlgCl_2.polynomialBUnionRootsFinite (K := ℂ) R).image valuationLtOne_3).subset fun P h => ⟨_, fun _ => h.2 _, subringEqP h.1⟩
def mvPolynomialIdentity_8 (ζ : κ → ℂ) : MvPolynomial (κ ⊕ Unit) ℂ →ₐ[ℂ] ℂ[X] := MvPolynomial.aeval (Sum.elim (fun i => C (ζ i)) fun _ => X)
omit [Fintype κ] in
theorem evalEqMvPolynomial_5 (ζ : κ → ℂ) (t : ℂ) (g) : (mvPolynomialIdentity_8 ζ g).eval t = MvPolynomial.eval (Sum.elim ζ fun _ => t) g :=
  (MvPolynomial.comp_aeval_apply _ (aeval t) g).trans (congrArg (MvPolynomial.eval · g) (funext (Sum.rec (by simp) (by simp))))
def IsHomogeneousIsNoetherianRing (d : ℕ) (g : MvPolynomial (κ ⊕ Unit) ℂ) : Prop := ∀ (s : ℂ) ζ, mvPolynomialIdentity_8 (s • ζ) g = C (s ^ d) * mvPolynomialIdentity_8 ζ g
theorem zMemRange (h : matrixInProof_9 R g) {isOfFinOrderInProof_8} (n : mvPolynomialIdentity_8 isOfFinOrderInProof_8 g ≠ 0) : ∃ d ≤ R, ∃ g', matrixInProof_9 R g' ∧ mvPolynomialIdentity_8 isOfFinOrderInProof_8 g' ≠ 0 ∧ IsHomogeneousIsNoetherianRing d g' ∧
    ∀ ζ t, (∀ s : ℂ, s ≠ 0 → (mvPolynomialIdentity_8 (s • ζ) g).eval t = 0) → (mvPolynomialIdentity_8 ζ g').eval t = 0 := by
  classical
  let w : κ ⊕ Unit → ℕ := Sum.elim 1 0
  let c := fun d => MvPolynomial.weightedHomogeneousComponent w d g
  have co := fun d => MvPolynomial.coeff_weightedHomogeneousComponent (w := w) d g
  have e : g = ∑ d ∈ Finset.range (R + 1), c d := MvPolynomial.ext _ _ fun μ => by
    simp only [MvPolynomial.coeff_sum, c, co, Finset.sum_ite_eq, Finset.mem_range]
    refine (ite_eq_left_iff.2 fun z => by_contra fun q => z (Nat.lt_succ_of_le (le_trans ?_
      ((MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 (Ne.symm q))).trans h.1)))).symm
    exact Finset.sum_le_sum fun i _ => by cases i <;> simp [w]
  have hg : ∀ d, IsHomogeneousIsNoetherianRing d (c d) := fun d s ζ => by
    rw [(c d).as_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ m => ?_
    rw [← MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous d g (MvPolynomial.mem_support_iff.1 m)]
    simp [mvPolynomialIdentity_8, MvPolynomial.aeval_monomial, Finsupp.weight_apply, Finsupp.sum_fintype, w, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, mul_left_comm, mul_assoc]
  obtain ⟨d, m, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((map_sum (mvPolynomialIdentity_8 isOfFinOrderInProof_8) c _).symm.trans_ne (e ▸ n))
  refine ⟨d, Nat.le_of_lt_succ (Finset.mem_range.1 m), c d, ⟨(MvPolynomial.totalDegree_le_of_support_subset fun μ => ?_).trans h.1, fun μ => ?_⟩,
    n, hg d, fun ζ t z => ?_⟩
  · simp +contextual [c, co]
  · rw [co]; split_ifs; exacts [h.2 μ, subringCard (oneLeR (h.2 μ))]
  have := congrArg (coeff · d) (eq_zero_of_infinite_isRoot (∑ k ∈ Finset.range (R + 1), monomial k ((mvPolynomialIdentity_8 ζ (c k)).eval t))
    ((Set.finite_singleton 0).infinite_compl.mono fun s q => Eq.trans (by
      conv_rhs => rw [e]
      simp [eval_finset_sum, hg _ s ζ, mul_comm]) (z s q)))
  simpa [coeff_monomial, Finset.mem_range.1 m] using this
theorem matrixInProof_265 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} (n : Fintype.card σ ≤ R) (h : matrixInProof_9 R P) {e : ℕ} (l : e ≤ R) : matrixInProof_9 (finrankEqSubmodule^[8] R) (P ^ e) := by
  simpa using submoduleMemCard n (s := Finset.range e) (by simpa) fun _ _ => h
def submonoidAbsoluteValue (R : ℕ) (u : (κ → ℂ) × ℂ) : Prop := ∃ (g : {g : MvPolynomial (κ ⊕ Unit) ℂ // matrixInProof_9 R g}) (i j : Fin (R + 1)) (p h : Fin (R + 1) → ℂ),
  (∀ t, (∑ k, p k * t ^ k.1) * ∑ k, h k * t ^ k.1 = MvPolynomial.eval (Sum.elim u.1 fun _ => t) g.1) ∧ u.2 = p i * h j
theorem haveIToSubtype (ζ : κ → ℂ) : {c | submonoidAbsoluteValue R (ζ, c)}.Finite := by
  haveI := (mvPolynomialMatrix_7 (κ ⊕ Unit) R).to_subtype
  refine (Set.finite_iUnion fun v : {g : MvPolynomial (κ ⊕ Unit) ℂ | matrixInProof_9 R g} × Fin (R + 1) × Fin (R + 1) => mulEqCoeff_2 (mvPolynomialIdentity_8 ζ v.1) v.2.1 v.2.2).subset
    fun c ⟨g, i, j, p, h, e, q⟩ => Set.mem_iUnion_of_mem (g, i, j) ⟨∑ k, monomial k.1 (p k), ∑ k, monomial k.1 (h k), Polynomial.funext fun t => ?_, ?_⟩
  · simpa [eval_finset_sum, evalEqMvPolynomial_5] using e t
  · simpa [coeff_monomial, Fin.val_inj] using q
omit [Fintype κ] in
theorem coeffInProof_30 (k : matrixInProof_9 R g) {ζ p h} (n : mvPolynomialIdentity_8 ζ g ≠ 0) (e : p * h = mvPolynomialIdentity_8 ζ g) {i j} (l : i ≤ R) (l' : h.coeff j ≠ 0) : submonoidAbsoluteValue R (ζ, p.coeff i * h.coeff j) := by
  have d : (mvPolynomialIdentity_8 ζ g).natDegree ≤ R := (MvPolynomial.aeval_natDegree_le (n := 1) _ k.1 _ (Sum.rec (by simp) (by simp))).trans_eq (mul_one R)
  have d1 := Nat.lt_succ_of_le ((natDegree_le_of_dvd ⟨_, e.symm⟩ n).trans d)
  have d2 := Nat.lt_succ_of_le ((natDegree_le_of_dvd (Dvd.intro_left _ e) n).trans d)
  exact ⟨⟨g, k⟩, ⟨i, Nat.lt_succ_of_le l⟩, ⟨j, (le_natDegree_of_ne_zero l').trans_lt d2⟩, fun k => p.coeff k, fun k => h.coeff k, fun t => by
    rw [← evalEqMvPolynomial_5, ← e, eval_mul, eval_eq_sum_range' d1, eval_eq_sum_range' d2, Finset.sum_range, Finset.sum_range], rfl⟩
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 400000 in
theorem mvPolynomialEval_30 (B : ContainsSpecialLinearImpl R) (n : Fintype.card κ ≤ R) : ElimCardValuationSubringCondition (A 1 R) (submonoidAbsoluteValue (κ := κ) R) := by
  classical
  rintro w a w' a' e ⟨g, i, j, k⟩
  refine ⟨g, i, j, (?_ : ElimCardValuationSubringCondition (A 1 R) fun u : (κ → ℂ) × ℂ => ∃ p h : Fin (R + 1) → ℂ, (∀ t, (∑ k, p k * t ^ k.1) * ∑ k, h k * t ^ k.1 =
    MvPolynomial.eval (Sum.elim u.1 fun _ => t) g.1) ∧ u.2 = p i * h j) w a w' a' e k⟩
  have : mulIdentity (cardGt B) (Fintype.card κ) 0 := ⟨n⟩
  have := valuationSubringInProof.aevalEqEval (s := cardGt B) g.2
  exact addSubmonoidImp B
end PureShimuraBounds.M.AndMaxSizeTheory

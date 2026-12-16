import Mathlib
import P.SiegelModularVarieties.SiegelComplexStructures.SliceLie
import P.SiegelModularVarieties.SiegelComplexStructures.ContainsSpecialLinearCardCondition
set_option autoImplicit false

open Matrix Complex MvPolynomial

namespace SiegelModularVarieties.QuotientGroupMkOutEqMulTheory

private theorem mvPolynomialIdentity_5 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (s : ℂ) (x : σ → ℂ) : eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : d.degree = k := by
    by_contra h
    exact (mem_support_iff.1 hd) (hP.coeff_eq_zero h)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, hdegImpl]
  ring

private theorem evalEqZero_29 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ}
    {x : σ → ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • x) P = 0) (k : ℕ) :
    eval x (homogeneousComponent k P) = 0 := by
  classical
  let Q : Polynomial ℂ := ∑ j ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (eval x (homogeneousComponent j P)) * Polynomial.X ^ j
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun s hs => ?_
    have hs0 := h s (Set.mem_compl_singleton_iff.1 hs)
    rw [← sum_homogeneousComponent P, map_sum] at hs0
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Q, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← hs0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mvPolynomialIdentity_5 (homogeneousComponent_isHomogeneous j P), mul_comm]
  by_cases hk : k ∈ Finset.range (P.totalDegree + 1)
  · have hc := congrArg (fun p : Polynomial ℂ => p.coeff k) hQ
    simpa [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hk] using hc
  · rw [homogeneousComponent_eq_zero k P (by simpa [Nat.lt_succ_iff] using hk), map_zero]

end SiegelModularVarieties.QuotientGroupMkOutEqMulTheory

theorem SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.coefficientNormSubmoduleMatrix_3 : SiegelModularVarieties.coefficientNormImpl → SiegelModularVarieties.LieSubmoduleSubmoduleCondition_3 → SiegelModularVarieties.submoduleMatrix_4 → SiegelModularVarieties.BasisAevalIdentityCondition → SiegelModularVarieties.ClosedSubgroupCondition := by
  intro _ frameInProof_16 _ tailInProof_8 g M 𝒯 hstabInProof b u hu
  have baseInProof_25 : ∃ c', Base g M c' 𝒯 := by
    obtain ⟨-, -, -, c', -, -, -, -, -, -, hB⟩ := hstabInProof
    exact ⟨c', hB⟩
  obtain ⟨c', hB⟩ := baseInProof_25
  refine ⟨{f | f ∈ univSubgroup M ∧ ∀ τ ∈ pNeEval g, u τ = 0 → f τ = 0}, fun f hf => hf.1, ?_⟩
  ext τ
  constructor
  · rintro ⟨hτ, hu0⟩
    exact ⟨hτ, fun f hf => hf.2 τ hτ hu0⟩
  rintro ⟨hτ, hf⟩
  refine ⟨hτ, ?_⟩
  obtain ⟨-, -, 𝔰, hAdm, hdom, -⟩ := (frameInProof_16 g τ).2.2.2 hτ
  obtain ⟨ofPowerSeriesInProof_2, hws, -⟩ := (frameInProof_16 g τ).2.1 𝔰 hAdm
  have hIsAdmissibleEqMemConsOfMem : submoduleSubmodule 𝔰 τ = pNeEval g := hws.symm.trans hdom
  have key := tailInProof_8 g M 𝒯 hstabInProof 𝔰 τ ofPowerSeriesInProof_2 Unit (fun _ => b) (fun _ => u) (fun _ => hu)
  simp only [hIsAdmissibleEqMemConsOfMem] at key
  set A := coneImpl (Sum.elim (fun _ => 1) fun _ : Unit => b)
    (Sum.elim (fun i τ => spanBound M τ i) fun _ : Unit => u) (pNeEval g)
  let cut : MvPolynomial (toLexInProof g M ⊕ Unit) ℂ → MvPolynomial (toLexInProof g M) ℂ :=
    fun R => aeval (Sum.elim X fun _ => 0) R
  have hCutEqMin : ∀ R (y : toLexInProof g M → ℂ), eval y (cut R) = aeval (Sum.elim y fun _ => 0) R := by
    intro R y
    induction R using MvPolynomial.induction_on with
    | C a => simp [cut]
    | add p q hp hq => simp_all [cut]
    | mul_X p i hp => cases i <;> simp_all [cut]
  have hzeroImpl : Sum.elim (spanBound M τ) (fun _ => (0 : ℂ)) ∈ zeroLocus ℂ (vanishingIdeal ℂ A) := by
    rw [mem_zeroLocus_iff]
    intro R hR
    rw [← hCutEqMin, ← sum_homogeneousComponent (cut R), map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    refine hf (fun τ' => eval (spanBound M τ') (homogeneousComponent k (cut R)))
      ⟨⟨k, _, homogeneousComponent_isHomogeneous k _, fun _ => trivial, rfl⟩, ?_⟩
    intro τ' hτ' hu'
    refine evalEqZero_29 (fun s hs => ?_) k
    rw [hCutEqMin]
    refine (mem_vanishingIdeal_iff.1 hR) _ ⟨s, hs, τ', hτ', fun i => ?_⟩
    cases i <;> simp [hu']
  obtain ⟨T, hT, hT0Impl⟩ := hB.aevalIdentity_3 τ hτ
  obtain ⟨s, hs, τ', hτ', hx⟩ := key _ hzeroImpl ⟨T, hT, by simpa using hT0Impl⟩
  have hθ : spanBound M τ = s • spanBound M τ' := by
    funext i
    simpa using hx (.inl i)
  have hu' : u τ' = 0 := by
    have h0 := hx (.inr ())
    simp only [Sum.elim_inr] at h0
    exact (mul_eq_zero.1 h0.symm).resolve_left (pow_ne_zero _ hs)
  rw [hu.inv τ' hτ' τ hτ s hθ, hu', mul_zero]

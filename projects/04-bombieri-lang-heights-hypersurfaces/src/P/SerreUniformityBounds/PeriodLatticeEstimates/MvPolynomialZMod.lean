module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.EvalIffLogCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairLatticeTheory

open AbcStatement Real Module MvPolynomial

namespace CorollariesCondition_258

noncomputable def mvPolynomialZMod (p : ℕ) [NeZero p] : MvPolynomial (Option (ZMod p)) ℤ :=
  ∑ t : ZMod p, C 6 * X (some t) ^ 2 - C (p : ℤ) * X none

variable {p : ℕ} [NeZero p]

theorem aevalEqZMod (v : Option (ZMod p) → ℂ) :
    aeval v (mvPolynomialZMod p) = ∑ t : ZMod p, 6 * v (some t) ^ 2 - p * v none := by
  simp [mvPolynomialZMod]

theorem coeffEqZMod (m : Option (ZMod p) →₀ ℕ) :
    (mvPolynomialZMod p).coeff m = (∑ t : ZMod p, if Finsupp.single (some t) 2 = m then 6 else 0) -
      if Finsupp.single none 1 = m then (p : ℤ) else 0 := by
  classical
  rw [mvPolynomialZMod, coeff_sub, coeff_sum, coeff_C_mul, coeff_X]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]

theorem totalDegreeBound_42 : (mvPolynomialZMod p).totalDegree ≤ 2 := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun t _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X_pow]
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X]
    norm_num

theorem supportEqMul :
    ∑ m ∈ (mvPolynomialZMod p).support, |((mvPolynomialZMod p).coeff m : ℝ)| = 7 * p := by
  classical
  set T : Finset (Option (ZMod p) →₀ ℕ) :=
    insert (Finsupp.single none 1) (Finset.univ.image fun t : ZMod p => Finsupp.single (some t) 2)
  have hsq : ∀ t s : ZMod p, Finsupp.single (some t) 2 = Finsupp.single (some s) 2 ↔ t = s := by
    intro t s
    constructor
    · intro h
      exact Option.some_injective _ (Finsupp.single_left_injective two_ne_zero h)
    · rintro rfl
      rfl
  have hNeInProof : ∀ t : ZMod p, Finsupp.single (some t) 2 ≠ Finsupp.single (none : Option (ZMod p)) 1 := by
    intro t h
    have := congrArg (fun f : Option (ZMod p) →₀ ℕ => f none) h
    simp at this
  have hsub : (mvPolynomialZMod p).support ⊆ T := by
    intro m hm
    by_contra hT
    apply (mem_support_iff.1 hm)
    simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists] at hT
    rw [coeffEqZMod, ite_eq_right (Ne.symm hT.1), Finset.sum_eq_zero fun t _ => ite_eq_right (hT.2 t)]
    simp
  rw [Finset.sum_subset hsub fun m _ hm => by rw [notMem_support_iff.1 hm]; simp]
  rw [Finset.sum_insert (by simpa using fun t => hNeInProof t),
    Finset.sum_image fun t _ s _ h => (hsq t s).1 h]
  have h1 : (mvPolynomialZMod p).coeff (Finsupp.single none 1) = -p := by
    rw [coeffEqZMod, ite_eq_left rfl, Finset.sum_eq_zero fun t _ => ite_eq_right (hNeInProof t)]
    simp
  have h2 : ∀ s : ZMod p, (mvPolynomialZMod p).coeff (Finsupp.single (some s) 2) = 6 := by
    intro s
    rw [coeffEqZMod, ite_eq_right (hNeInProof s).symm]
    simp [hsq]
  simp only [h1, h2]
  simp
  ring

end CorollariesCondition_258

open CorollariesCondition_258 in
theorem zModElim_2 : CorollariesCondition_258 := by
  intro hL p _ L _ j Λ ν h γ hp hred hMem_20 hγ hValueNonneg_24
  obtain ⟨-, -, hlv⟩ := hL p L j Λ (matrixZMod_6 ν) _ hp hred hMem_20 rfl
  set v : Option (ZMod p) → ℂ := fun i =>
    i.elim (Λ.g₂ / 2) fun t => Λ.weierstrassP (elimCexp_2 Λ h (t • ν)) with hvImpl
  have hvalImpl : ∀ i, v i = Λ.g₂ / 2 ∨ ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p),
      v i = Λ.weierstrassP (elimCexp_2 Λ h a) ∨ v i = Λ.derivWeierstrassP (elimCexp_2 Λ h a) := by
    rintro (_ | t)
    · exact Or.inl rfl
    · exact Or.inr ⟨h, t • ν, Or.inl rfl⟩
  have heval : ((γ : AlgebraicImpl) : ℂ) = aeval v (mvPolynomialZMod p) := by
    rw [hγ, aevalEqZMod, Finset.sum_sub_distrib]
    simp [hvImpl, Finset.card_univ, ZMod.card]
  have key := hlv _ (mvPolynomialZMod p) v γ hvalImpl heval hValueNonneg_24
  rw [supportEqMul] at key
  refine le_trans ?_ key
  have hdegImpl : ((mvPolynomialZMod p).totalDegree : ℝ) ≤ 2 := by exact_mod_cast totalDegreeBound_42
  have hFinrankIdentity : 0 ≤ ht j := by
    unfold ht
    positivity
  have hl : 0 ≤ evalIff (finrank ℚ L) (ht j) p := by
    unfold evalIff
    have : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    positivity
  nlinarith

end Corollaries.EllipticTranscendence.PeriodPairLatticeTheory

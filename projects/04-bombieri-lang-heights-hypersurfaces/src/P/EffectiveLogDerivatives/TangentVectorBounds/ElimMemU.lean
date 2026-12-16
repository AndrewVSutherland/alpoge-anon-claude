module
public import P.EffectiveLogDerivatives.TangentVectorBounds.DualConditionEtaleCoordinates

@[expose] public section

namespace Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition

namespace EtaleCoordinatesRelativeInequality

private theorem aevalIdentity_53 {α ι F : Type} [Fintype α] [Fintype ι] [Field F] {f : α → ι}
    (hf : Function.Injective f) (v w : ι → F) (p : MvPolynomial α ℤ) :
    ∑ l, v l * aeval w (pderiv l (rename f p)) = ∑ a, v (f a) * aeval (w ∘ f) (pderiv a p) := by
  classical
  symm
  refine Fintype.sum_of_injective f hf _ _ (fun l hl => ?_) (fun a => ?_)
  · rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
    intro h
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (vars_rename f p h)
    exact hl ⟨a, rfl⟩
  · rw [pderiv_rename hf, aeval_rename]

private theorem aevalIdentity_15 {π ι F : Type} [Field F] (p : π → F) (x : ι → F) (q : MvPolynomial (π ⊕ ι) ℤ) :
    aeval x (subst p q) = aeval (Sum.elim p x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q r hq hr => simp only [subst, map_add] at hq hr ⊢; rw [hq, hr]
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

private theorem pderivEqAeval_2 {π ι F : Type} [Field F] (p : π → F) (l : ι) (q : MvPolynomial (π ⊕ ι) ℤ) :
    pderiv l (subst p q) = subst p (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q r hq hr => simp only [subst, map_add] at hq hr ⊢; rw [hq, hr]
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

private theorem aevalEqElim_2 {π ι F : Type} [Fintype π] [Fintype ι] [Field F] (p : π → F) (v x : ι → F)
    (q : MvPolynomial (π ⊕ ι) ℤ) :
    ∑ l, v l * aeval x (pderiv l (subst p q)) =
      ∑ l, Sum.elim (fun _ => (0 : F)) v l * aeval (Sum.elim p x) (pderiv l q) := by
  simp [Fintype.sum_sum_type, pderivEqAeval_2, aevalIdentity_15]

end EtaleCoordinatesRelativeInequality

open EtaleCoordinatesRelativeInequality in
theorem elimMemU : EtaleCoordinatesRelativeInequality := by
  intro X τ _ ω S c a isIntegralInProof_181 hT ha
  classical
  set p : Fin X.m ⊕ Fin X.s → ℚ := X.z.val ∘ X.y
  set t₀ : Fin X.s ⊕ τ → ℚ := Sum.elim (X.z.val ∘ X.T) ω
  have memU : ∀ j, (Sum.inl j : S.γ ⊕ τ) ∈ mvPolynomialElimInr X S a ↔ j ∈ S.U ∧ ∀ k, a k ≠ j := by
    intro j; simp [mvPolynomialElimInr]
  have yMemT : ∀ t, (Sum.inr t : S.γ ⊕ τ) ∈ mvPolynomialElimInr X S a ↔ (Sum.inr t : Fin X.s ⊕ τ) ∈ S.T := by
    intro t; simp [mvPolynomialElimInr]
  have hpc : ∀ k, p (.inl k) = c (a k) := fun k => ((ha k).2).symm
  have hpT : Sum.elim p (Sum.elim c ω) ∘ (Sum.elim (fun l => Sum.inr (Sum.inl l))
      (Sum.elim (fun i => Sum.inl (Sum.inr i)) fun t' => Sum.inr (Sum.inr t')) :
        S.γ ⊕ (Fin X.s ⊕ τ) → (Fin X.m ⊕ Fin X.s) ⊕ (S.γ ⊕ τ)) = Sum.elim c t₀ := by
    ext (j | i | t) <;> rfl
  have hInjectiveGtInr : Function.Injective (Sum.elim (fun l => Sum.inr (Sum.inl l))
      (Sum.elim (fun i => Sum.inl (Sum.inr i)) fun t' => Sum.inr (Sum.inr t')) :
        S.γ ⊕ (Fin X.s ⊕ τ) → (Fin X.m ⊕ Fin X.s) ⊕ (S.γ ⊕ τ)) := by
    rintro (a | a | a) (b | b | b) h <;> simp_all
  have hByIdentity_778 : Function.Injective (fun l => Sum.inr (Sum.inl l) : S.γ → (Fin X.m ⊕ Fin X.s) ⊕ (S.γ ⊕ τ)) := by
    intro a b h; simpa using h
  have hH : ∀ j, j ∉ S.U → mvPolynomialInProof_183 X S a (.inl j) = rename (fun l => Sum.inr (Sum.inl l)) (S.H j) := by
    intro j hj
    have hk : ¬ ∃ k, a k = j := by rintro ⟨k, rfl⟩; exact hj (ha k).1
    simp [mvPolynomialInProof_183, hk, hj]
  have hR : ∀ t, (Sum.inr t : Fin X.s ⊕ τ) ∉ S.T → mvPolynomialInProof_183 X S a (.inr t) =
      rename (Sum.elim (fun l => Sum.inr (Sum.inl l))
        (Sum.elim (fun i => Sum.inl (Sum.inr i)) fun t' => Sum.inr (Sum.inr t'))) (S.R (.inr t)) := by
    intro t ht
    simp [mvPolynomialInProof_183, ht]
  have hA : ∀ j (h : ∃ k, a k = j), mvPolynomialInProof_183 X S a (.inl j) =
      MvPolynomial.X (.inr (.inl j)) - MvPolynomial.X (.inl (.inl h.choose)) := by
    intro j h
    simp [mvPolynomialInProof_183, h]
  refine ⟨fun l hl => ?_, fun v hvImpl hsum => ?_⟩
  · beta_reduce
    rcases l with j | t
    · by_cases h : ∃ k, a k = j
      · rw [hA j h, aevalIdentity_15]
        simp [hpc, h.choose_spec]
      · have hj : j ∉ S.U := fun hj => hl ((memU j).2 ⟨hj, fun k hk => h ⟨k, hk⟩⟩)
        rw [hH j hj, aevalIdentity_15, aeval_rename]
        exact isIntegralInProof_181.1.1 j hj
    · have ht : (Sum.inr t : Fin X.s ⊕ τ) ∉ S.T := fun h => hl ((yMemT t).2 h)
      rw [hR t ht, aevalIdentity_15, aeval_rename, hpT]
      have h₂ : aeval t₀ (subst c (S.R (.inr t))) = 0 := isIntegralInProof_181.2.1 (.inr t) ht
      rwa [aevalIdentity_15] at h₂
  have hc : (fun j => v (.inl j)) = 0 := by
    refine isIntegralInProof_181.1.2 _ (fun j hj => ?_) (fun j hj => ?_)
    · by_cases h : ∃ k, a k = j
      · have := hsum (.inl j) (fun hm => ((memU j).1 hm).2 _ h.choose_spec)
        beta_reduce at this
        rw [hA j h, aevalEqElim_2] at this
        simpa [Fintype.sum_sum_type, pderiv_X, Pi.single_apply] using this
      · exact hvImpl _ ((memU j).2 ⟨hj, fun k hk => h ⟨k, hk⟩⟩)
    · have := hsum (.inl j) (fun hm => hj ((memU j).1 hm).1)
      beta_reduce at this
      rw [hH j hj, aevalEqElim_2, aevalIdentity_53 hByIdentity_778] at this
      exact this
  have hc' : ∀ j, v (.inl j) = 0 := fun j => congrFun hc j
  have hτ : (Sum.elim (fun _ => (0 : ℚ)) (fun t => v (.inr t)) : Fin X.s ⊕ τ → ℚ) = 0 := by
    refine isIntegralInProof_181.2.2 _ (fun l hl => ?_) (fun i hi => ?_)
    · rcases l with i | t
      · rfl
      · exact hvImpl _ ((yMemT t).2 hl)
    · rcases i with i | t
      · exact absurd (hT i) hi
      · have := hsum (.inr t) (fun hm => hi ((yMemT t).1 hm))
        beta_reduce at this
        rw [hR t hi, aevalEqElim_2, aevalIdentity_53 hInjectiveGtInr, hpT, Fintype.sum_sum_type,
          Finset.sum_eq_zero (fun j _ => by simp [hc']), zero_add] at this
        change ∑ l, _ * aeval t₀ (pderiv l (subst c (S.R (.inr t)))) = 0
        simp only [pderivEqAeval_2, aevalIdentity_15]
        refine (Finset.sum_congr rfl fun l _ => ?_).trans this
        rcases l with i | t <;> rfl
  funext l
  rcases l with j | t
  · exact hc' j
  · exact congrFun hτ (.inr t)

end Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory

module
public import P.EffectiveLogDerivatives.TangentVectorBounds.DualConditionCharZeroCondition

@[expose] public section

namespace Arithmetic.Variants.LogDerivativeLemmas.Field.FieldCharZeroCharZeroContractionData
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm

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

private theorem aevalIdentity_37 {γ σ F : Type} [Field F] (c : γ → F) (t : σ → F)
    (p : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval t (aeval (Sum.elim (fun j => C (c j)) X) p : MvPolynomial σ F) = aeval (Sum.elim c t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, hp, aeval_X]
    rcases n with j | i <;> simp

private theorem pderivEqAeval_6 {γ σ F : Type} [Field F] (c : γ → F) (s : σ)
    (p : MvPolynomial (γ ⊕ σ) ℤ) :
    pderiv s (aeval (Sum.elim (fun j => C (c j)) X) p : MvPolynomial σ F) =
      aeval (Sum.elim (fun j => C (c j)) X) (pderiv (Sum.inr s) p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    rcases n with j | i
    · simp [hp]
    · by_cases h : i = s <;> simp [hp, h]

theorem memUInl : MvPolynomialAevalCondition_42 := by
  intro σ ν F _ _ _ _ _ ρ S x c hρ hdetImpl isIntegralInProof_181
  classical
  have memU : ∀ j, (Sum.inl j : S.γ ⊕ (σ ⊕ ν)) ∈ disjSumEmbedding ν S ↔ j ∈ S.U := by simp [disjSumEmbedding]
  have yMemT : ∀ i, (Sum.inr (Sum.inl i) : S.γ ⊕ (σ ⊕ ν)) ∈ disjSumEmbedding ν S ↔ i ∈ S.T := by simp [disjSumEmbedding]
  have hInrIdentity_42 : ∀ k, (Sum.inr (Sum.inr k) : S.γ ⊕ (σ ⊕ ν)) ∉ disjSumEmbedding ν S := by simp [disjSumEmbedding]
  have hinj : Function.Injective (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) : S.γ ⊕ σ → S.γ ⊕ (σ ⊕ ν)) := by
    rintro (a | a) (b | b) h <;> simp_all
  have hcomp : (Sum.elim c x ∘ Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) : S.γ ⊕ σ → F) =
      Sum.elim c (x ∘ Sum.inl) := by
    ext (a | a) <;> rfl
  refine ⟨fun l hl => ?_, fun v hvImpl hsum => ?_⟩
  · rcases l with j | i | k
    · simp only [mvPolynomialInProof_365, Sum.elim_inl, aeval_rename, Sum.elim_comp_inl]
      exact isIntegralInProof_181.1.1 j fun h => hl ((memU j).2 h)
    · simp only [mvPolynomialInProof_365, Sum.elim_inr, Sum.elim_inl, aeval_rename, hcomp, ← aevalIdentity_37]
      exact isIntegralInProof_181.2.1 i fun h => hl ((yMemT i).2 h)
    · simp only [mvPolynomialInProof_365, Sum.elim_inr, aeval_rename, Sum.elim_comp_inr]
      exact hρ k
  have hc : (fun j => v (.inl j)) = 0 := by
    refine isIntegralInProof_181.1.2 _ (fun j hj => hvImpl _ ((memU j).2 hj)) fun j hj => ?_
    have := hsum (.inl j) fun h => hj ((memU j).1 h)
    simp only [mvPolynomialInProof_365, Sum.elim_inl] at this
    rwa [aevalIdentity_53 Sum.inl_injective, Sum.elim_comp_inl] at this
  have hc' : ∀ j, v (.inl j) = 0 := fun j => congrFun hc j
  have hs : (fun i => v (.inr (.inl i))) = 0 := by
    refine isIntegralInProof_181.2.2 _ (fun i hi => hvImpl _ ((yMemT i).2 hi)) fun i hi => ?_
    have := hsum (.inr (.inl i)) fun h => hi ((yMemT i).1 h)
    simp only [mvPolynomialInProof_365, Sum.elim_inr, Sum.elim_inl] at this
    rw [aevalIdentity_53 hinj, hcomp, Fintype.sum_sum_type] at this
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, hc', zero_mul, Finset.sum_const_zero,
      zero_add] at this
    simpa only [pderivEqAeval_6, aevalIdentity_37] using this
  have hs' : ∀ i, v (.inr (.inl i)) = 0 := fun i => congrFun hs i
  have hν : (fun k => v (.inr (.inr k))) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero hdetImpl (funext fun k => ?_)
    have := hsum (.inr (.inr k)) (hInrIdentity_42 k)
    simp only [mvPolynomialInProof_365, Sum.elim_inr] at this
    rw [aevalIdentity_53 Sum.inr_injective, Sum.elim_comp_inr, Fintype.sum_sum_type] at this
    simp only [hs', zero_mul, Finset.sum_const_zero, zero_add] at this
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  funext l
  rcases l with j | i | k
  · exact hc' j
  · exact hs' i
  · exact congrFun hν k

end Arithmetic.Variants.LogDerivativeLemmas.Field.FieldCharZeroCharZeroContractionData

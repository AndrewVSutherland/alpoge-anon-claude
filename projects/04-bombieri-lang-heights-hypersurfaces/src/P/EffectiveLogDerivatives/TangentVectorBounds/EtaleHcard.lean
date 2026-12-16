module
public import P.EffectiveLogDerivatives.TangentVectorBounds.DualConditionEtaleCoordinates
public import P.EffectiveLogDerivatives.TangentVectorBounds.MemUInl
public import P.EffectiveLogDerivatives.TangentVectorBounds.ElimInl

@[expose] public section

namespace Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition
open Arithmetic.Variants.LogDerivativeLemmas.Field.FieldCharZeroCharZeroContractionData Arithmetic.Variants.LogDerivativeLemmas.Field.FieldCharZeroCharZeroContractionData.MemDisjSumInrMemDisjSumTheory
open Fintype (card)

private theorem pointEq {K F : Type} [Field K] [Field F] (z : PointImpl K F) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ :=
  dif_pos h

private theorem mvPolynomialIdentity_16 {ι K F : Type} [Field K] [Field F] (z : PointImpl K F) (w : ι → K)
    (hw : ∀ i, w i ∈ z.A) (f : MvPolynomial ι ℤ) :
    aeval w f ∈ z.A ∧ z.val (aeval w f) = aeval (z.val ∘ w) f := by
  let w₀ : ι → z.A := fun i => ⟨w i, hw i⟩
  have key : ((aeval w₀ f : z.A) : K) = aeval w f := comp_aeval_apply w₀ z.A.subtype.toIntAlgHom f
  rw [← key]
  refine ⟨(aeval w₀ f).2, ?_⟩
  rw [pointEq z (aeval w₀ f).2]
  have hφ := comp_aeval_apply w₀ z.φ.toIntAlgHom f
  have hvImpl : (fun i => z.φ.toIntAlgHom (w₀ i)) = z.val ∘ w := funext fun i => (pointEq z (hw i)).symm
  rw [hvImpl] at hφ
  exact hφ

private theorem specialisesInProof_14 {ι K F : Type} [Field K] [Field F] (z : PointImpl K F) (w : ι → K) (t : ι → F)
    (h : ∀ i, w i ∈ z.A ∧ z.val (w i) = t i) : Specialises w t := by
  intro f hf
  have hz := (mvPolynomialIdentity_16 z w (fun i => (h i).1) f).2
  have h0 : z.val (0 : K) = 0 := by
    rw [pointEq z z.A.zero_mem]
    exact map_zero z.φ
  have ht : z.val ∘ w = t := funext fun i => (h i).2
  rw [hf, h0, ht] at hz
  exact hz.symm

theorem etaleHcard : EtaleCoordinatesCharZeroCondition_5 := by
  classical
  intro etale G hG X g τ _ ω S c a K' _ _ _ x' z' hcard hS isIntegralInProof_181 hT ha hvalImpl hx' heq
  let W : S.γ ⊕ ((Fin X.s ⊕ τ) ⊕ Empty) → K' :=
    Sum.elim (x' ∘ .inl) (Sum.elim (Sum.elim (algebraMap X.K K' ∘ X.T) (x' ∘ .inr)) Empty.elim)
  let t : (Fin X.s ⊕ τ) ⊕ Empty → ℚ := Sum.elim (Sum.elim (X.z.val ∘ X.T) ω) Empty.elim
  have hWt : ∀ i, W i ∈ z'.A ∧ z'.val (W i) = Sum.elim c t i := by
    rintro (j | ((i | s) | k))
    · exact hx' (.inl j)
    · exact hvalImpl _ (X.mem.2.2 i)
    · exact hx' (.inr s)
    · exact k.elim
  have hH : ∀ j ∉ S.U, aeval (x' ∘ .inl) (S.H j) = 0 := by
    intro j hj
    have transcendentalAlgebraMap_9 : (Sum.inl j : S.γ ⊕ τ) ∉ mvPolynomialElimInr X S a := by simp [mvPolynomialElimInr, hj]
    have hna : ¬ ∃ k, a k = j := fun ⟨k, hk⟩ => hj (hk ▸ (ha k).1)
    have h := heq _ transcendentalAlgebraMap_9
    simp only [mvPolynomialInProof_183, Sum.elim_inl, dif_neg hna, if_neg hj, aeval_rename] at h
    exact h
  have hR : ∀ i ∉ S.T,
      aeval (Sum.elim (x' ∘ .inl) (Sum.elim (algebraMap X.K K' ∘ X.T) (x' ∘ .inr))) (S.R i) = 0 := by
    rintro (i | s) hi
    · exact absurd (hT i) hi
    · have transcendentalAlgebraMap_9 : (Sum.inr s : S.γ ⊕ τ) ∉ mvPolynomialElimInr X S a := by simp [mvPolynomialElimInr, hi]
      have h := heq _ transcendentalAlgebraMap_9
      simp only [mvPolynomialInProof_183, Sum.elim_inr, if_neg hi, aeval_rename]  at h
      convert h using 3
      funext l
      rcases l with l | i | s <;> rfl
  have hE : AevalPderivCondition S.U S.H (x' ∘ .inl) :=
    etale S.γ K' ℚ S.U S.H (x' ∘ .inl) c (specialisesInProof_14 z' _ _ fun j => hx' (.inl j)) hH isIntegralInProof_181.1
  have hJImpl : AevalPderivCondition (disjSumEmbedding Empty S) (mvPolynomialInProof_365 (fun k : Empty => k.elim) S) (Sum.elim c t) :=
    memUInl (Fin X.s ⊕ τ) Empty ℚ (fun k => k.elim) S t c (fun k => k.elim) (by simp) isIntegralInProof_181
  have hzeroImpl : ∀ i ∉ disjSumEmbedding Empty S, aeval W (mvPolynomialInProof_365 (fun k : Empty => k.elim) S i) = 0 := by
    rintro (j | i | k) hi
    · simp only [mvPolynomialInProof_365, Sum.elim_inl, aeval_rename]
      exact hH j fun h => hi (by simp [disjSumEmbedding, h])
    · simp only [mvPolynomialInProof_365, Sum.elim_inr, Sum.elim_inl, aeval_rename]
      convert hR i (fun h => hi (by simp [disjSumEmbedding, h])) using 3
      funext l
      rcases l with l | l <;> rfl
    · exact k.elim
  have hIndepGt_3 := etale _ K' ℚ (disjSumEmbedding Empty S) (mvPolynomialInProof_365 (fun k : Empty => k.elim) S) W (Sum.elim c t)
    (specialisesInProof_14 z' W _ hWt) hzeroImpl hJImpl
  have hsize : ∀ i, AlgOfSize (G (3 * g)) (elimInl_4 X S x') (W i) := fun i =>
    algOfSize_21 (Equiv.ofBijective _ (bijectiveElimInl Empty S)) (by rintro (p | p) <;> rfl)
      (hG (3 * g) _ K' (disjSumEmbedding Empty S) (mvPolynomialInProof_365 (fun k : Empty => k.elim) S) W
        (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty]; have := hS.1; omega)
        (fun i _ => boundedDegree (by omega) (boundedDegree_84 (fun k => k.elim) hS i)) hIndepGt_3 i)
  refine ⟨fun j => hG (3 * g) S.γ K' S.U S.H (x' ∘ .inl) (by have := hS.1; omega)
    (fun j _ => boundedDegree (by omega) (hS.2.1 j)) hE j, ?_⟩
  rintro (j | s)
  · exact hsize (.inl j)
  · exact hsize (.inr (.inl (.inr s)))

end Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory

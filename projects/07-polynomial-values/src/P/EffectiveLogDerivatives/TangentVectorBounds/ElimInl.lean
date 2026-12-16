module
public import P.EffectiveLogDerivatives.TangentVectorBounds.DualConditionCharZeroCondition

@[expose] public section

namespace Arithmetic.Variants.LogDerivativeLemmas.Field.FieldCharZeroCharZeroContractionData
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field
open Fintype (card)

namespace MemDisjSumInrMemDisjSumTheory

theorem boundedDegree {g g' : ℕ} {α : Type} {P : MvPolynomial α ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem boundedDegreeRename {g : ℕ} {α β : Type} {f : α → β} (hf : Function.Injective f) {P : MvPolynomial α ℤ}
    (hP : Bounded g P) : Bounded g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem algOfSize_21 {g : ℕ} {τ τ' K : Type} [CommRing K] {y : τ → K} {y' : τ' → K} {x : K}
    (e : τ' ≃ τ) (hy : ∀ p, y' p = y (e p)) (hx : AlgOfSize g y x) : AlgOfSize g y' x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  have hinj : Function.Injective (Option.map e.symm) := Option.map_injective e.symm.injective
  refine ⟨rename (Option.map e.symm) H, ?_, boundedDegreeRename hinj hb, ?_⟩
  · exact fun h => hH (rename_injective _ hinj (by rw [h, map_zero]))
  · rw [aeval_rename]
    convert hz using 3
    funext o
    cases o with
    | none => rfl
    | some t => simp [hy]

def elimInl_18 {σ : Type} (ν : Type) (S : MvPolynomialSmallAevalIsLeftData σ) : S.U ⊕ S.T → disjSumEmbedding ν S :=
  Sum.elim (fun u => ⟨.inl u, Finset.inl_mem_disjSum.2 u.2⟩)
    fun t => ⟨.inr (.inl t), Finset.inr_mem_disjSum.2 (Finset.mem_map_of_mem _ t.2)⟩

theorem bijectiveElimInl {σ : Type} (ν : Type) (S : MvPolynomialSmallAevalIsLeftData σ) : Function.Bijective (elimInl_18 ν S) := by
  constructor
  · refine Function.Injective.of_comp (f := Subtype.val) ?_
    have hvalImpl : Subtype.val ∘ elimInl_18 ν S = Sum.map Subtype.val (Sum.inl ∘ Subtype.val) := by
      funext p
      rcases p with p | p <;> rfl
    rw [hvalImpl]
    exact Sum.map_injective.2 ⟨Subtype.val_injective, Sum.inl_injective.comp Subtype.val_injective⟩
  · rintro ⟨x, hx⟩
    rcases Finset.mem_disjSum.1 hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact ⟨.inl ⟨a, ha⟩, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hb
      exact ⟨.inr ⟨t, ht⟩, rfl⟩

theorem boundedDegree_84 {g : ℕ} {σ ν : Type} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {S : MvPolynomialSmallAevalIsLeftData σ}
    (hρ : ∀ i, Bounded g (ρ i)) (hS : S.CardNatAbsCondition g) (i : S.γ ⊕ (σ ⊕ ν)) : Bounded g (mvPolynomialInProof_365 ρ S i) := by
  rcases i with j | i | k
  · exact boundedDegreeRename Sum.inl_injective (hS.2.1 j)
  · refine boundedDegreeRename ?_ (hS.2.2 i)
    rintro (a | a) (b | b) h <;> simp_all
  · exact boundedDegreeRename Sum.inr_injective (hρ k)

end MemDisjSumInrMemDisjSumTheory

open MemDisjSumInrMemDisjSumTheory in
theorem hcardInl_3 : CharZeroMvPolynomialCondition_63 := by
  intro G hG g σ ν K _ _ _ _ _ _ ρ S w hcard hρ hS padicValNatInProof_3 hAevalEqAlgebraMap_4
  refine ⟨fun j => ?_, fun l => ?_⟩
  · exact hG (2 * g) S.γ K S.U S.H (w ∘ .inl) (by have := hS.1; omega)
      (fun j _ => boundedDegree (by omega) (hS.2.1 j)) hAevalEqAlgebraMap_4 j
  · have hsize := hG (2 * g) (S.γ ⊕ (σ ⊕ ν)) K (disjSumEmbedding ν S) (mvPolynomialInProof_365 ρ S) w
      (by rw [Fintype.card_sum]; have := hS.1; omega)
      (fun i _ => boundedDegree (by omega) (boundedDegree_84 hρ hS i)) padicValNatInProof_3 l
    refine algOfSize_21 (Equiv.ofBijective _ (bijectiveElimInl ν S)) ?_ hsize
    rintro (p | p) <;> rfl

end Arithmetic.Variants.LogDerivativeLemmas.Field.FieldCharZeroCharZeroContractionData

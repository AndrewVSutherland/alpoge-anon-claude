module

public import P.Framework.DyadicCycleBound.MatchingTransfer.Transfer

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompValTheory
open Finset hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

section
variable {D i u m m' : ℕ} {p : AddMonoidAlgebraData} {X A dualNumber : Type} [Fintype A] [Fintype dualNumber] {f : X → submoduleInProof_3}
  {f' : X → A → submoduleInProof_3} {n : X → A → Bool → ℕ}
lemma condNeInl (h : ∀ x, FilterExpCondition_2 D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x) :
    FilterExpCondition_2 D i p u m f f' n :=
  fun x => h x ()
lemma constAevalIffGt (h : FilterExpCondition_2 D i p u m f f' n) (x : X) :
    FilterExpCondition_2 D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x :=
  fun _ => h x
lemma constAevalIff (h : ∀ x, f x = 0) (h' : ∀ x a, f' x a = 0) : FilterExpCondition_2 D i p u m f f' n :=
  ((FilterExpCondition_2.const (f := fun _ : X => (0 : submoduleInProof_3)) (m := 0) (fun _ => CoeffSupportCondition.aevalIff) fun _ => by simp).mono
    (Nat.zero_le _) (Nat.zero_le _)).congr h fun _ _ => by simp [h']
lemma addGtMul_2 (h : FilterExpCondition_2 D i p u m f f' n) (M : X → submoduleInProof_3) (he : ∀ x, CoeffSupportCondition 0 i (M x))
    (hn : ∀ x, idealEqLog D (M x) ≤ 2 ^ m') :
    FilterExpCondition_2 D i p u (m' + m) (fun x => M x * f x) (fun x a => M x * f' x a) n :=
  (h.comapAlgebraMap (fun x (_ : Unit) => M x) (fun x _ => x) (fun x _ => he x) fun x => by
    simpa using hn x).congr (fun _ => by simp) fun _ _ => by simp [Fintype.sum_prod_type]
lemma sumCongrExacts (h : FilterExpCondition_2 D i p u m f f' n) {n' : X → A → Bool → ℕ}
    (e : ∀ x a, f' x a ≠ 0 → n' x a = n x a) :
    FilterExpCondition_2 D i p u m f f' n' :=
  h.congr (fun _ => rfl) fun x _ => sum_congr rfl fun a _ => by
    by_cases z : f' x a = 0 <;> simp [z, e]
lemma inrGt_4 {f' : X → (A → F) → submoduleInProof_3} {g : X → (A → F) → Bool × dualNumber → F}
    (h : FilterExpCondition_2 D i p u m f f' fun x a c => wt fun j => g x a (c, j)) :
    FilterExpCondition_2 D i p u m f (fun x (a : A ⊕ Bool × dualNumber → F) =>
      adjoinEqTop ((fun q => a (.inr q)) = g x fun k => a (.inl k)) * f' x fun k => a (.inl k))
      fun _ a c => wt fun j => a (.inr (c, j)) := by
  refine h.congr (fun _ => rfl) fun x k => ?_
  rw [sumEqElim]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single (g x a) fun b hb => by simp [hb]]
  simp
end

section
variable {J V : Type} [Fintype J] [Fintype V] {π : J → J} {R : J → Prop}
lemma prodIdentity_24 (h : ∀ j, π (π j) = j ∧ (π j = j → R j) ∧ (π j ≠ j → (R (π j) ↔ ¬ R j)))
    (G : ({j // R j} → V) → submoduleInProof_3) (f : J → V → submoduleInProof_3) :
    ∑ u : J → V, G (fun j => u j) * (adjoinEqTop (∀ j, u j = u (π j)) * ∏ j, f j (u j)) =
      ∑ v : {j // R j} → V,
        G v * ∏ j : {j // R j}, (f j (v j) * if π j = j then 1 else f (π j) (v j)) := by
  have hπ : ∀ j, ¬ R j → R (π j) := by grind
  let φ : ({j // R j} → V) → J → V := fun v j => if c : R j then v ⟨j, c⟩ else v ⟨π j, hπ j c⟩
  have hR : ∀ v (j : {j // R j}), φ v j = v j := fun v j => by simp [φ, j.2]
  have hP : ∀ v j, φ v (π j) = φ v j := fun v j => by simp only [φ]; split_ifs <;> grind
  symm
  refine sum_of_injOn φ (fun v _ w _ e => funext fun j => by simpa only [hR] using congrFun e j)
    (by simp) (fun u _ hu => ?_) fun v _ => ?_
  · rw [valueEqZero_9, zero_mul, mul_zero]
    refine fun hc => hu ⟨fun j => u j, by simp, funext fun j => ?_⟩
    by_cases c : R j <;> simp [φ, c, hc j]
  · rw [oneIdentity_2 fun j => (hP v j).symm, one_mul, prod_pair h]
    simp only [hR, hP]
end

section
variable {I I' : Type} [Fintype I] [Fintype I']
lemma sumIdentity_41 (a : I → F) : wt a = ∑ j, if a j = 1 then 1 else 0 := by
  simp [wt]
lemma inlIdentity_9 (a : I ⊕ I' → F) : wt a = wt (fun j => a (.inl j)) + wt fun j => a (.inr j) := by
  simp only [sumIdentity_41, Fintype.sum_sum_type]
lemma submoduleMembership_15 (a : I × I' → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [sumIdentity_41, Fintype.sum_prod_type]
lemma sumIdentity_79 (a : I → I' → F) : ∑ i, wt (a i) = ∑ j, wt fun i => a i j := by
  simp only [sumIdentity_41]
  exact sum_comm
lemma valueEqZero_103 : wt (fun _ : I => (0 : F)) = 0 := by
  simp [wt]
lemma eNNRealLeMul (a : I → F) : wt a ≤ card I :=
  card_le_univ _
end

section
variable {K J T T' V : Type} [Fintype K] (e : K ⊕ T ↪ T') (detBound : J → K)
def toRingHomEqFinrank (y : J × ((Bool ⊕ T) ⊕ V) → F) (p : J × ((Bool ⊕ T') ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => y (p.1, .inl (.inl b)))
    (Function.extend e (Sum.elim (fun κ => adjoinEqTop (κ = detBound p.1)) fun t => y (p.1, .inl (.inr t))) 0))
    fun v => y (p.1, .inr v)
lemma detBoundEqProd {I : K → Type} (ν : ∀ κ, I κ → J) (hk : ∀ κ i, detBound (ν κ i) = κ)
    (hi : ∀ κ, (ν κ).Injective) (hs : ∀ j, ∃ i, ν (detBound j) i = j) (y : J × ((Bool ⊕ T) ⊕ V) → F) :
    PrImpl (toRingHomEqFinrank e detBound y) = ∏ κ, PrImpl fun p : I κ × _ => y (ν κ p.1, p.2) := by
  refine prodIdentity_6 (fun κ p => y (ν κ p.1, p.2)) _ ν (fun j hj => ?_) fun κ i _ =>
    ⟨fun _ => rfl, fun _ => rfl, fun κ' j m => ?_, fun j _ => ⟨fun q => hi κ q, ?_⟩⟩
  · obtain ⟨i, q⟩ := hs j
    exact ⟨detBound j, i, by rw [q]; exact hj, q⟩
  · have q := m.2.2 (e (.inl κ))
    simp only [toRingHomEqFinrank, Sum.elim_inl, Sum.elim_inr, e.injective.extend_apply, hk] at q
    exact pIff.1 (q.symm.trans (oneIdentity_2 trivial))
  · simp only [toRingHomEqFinrank, Sum.elim_inl, Sum.elim_inr]
    rw [extendIff]
    simp [Sum.forall, hk]
lemma detBoundGt {ι : Type} [Nonempty ι] {y : (ι → F) → J × ((Bool ⊕ T) ⊕ V) → F}
    (h : ∀ p, CompCondition (y · p)) (p) :
    CompCondition fun z => toRingHomEqFinrank e detBound (y z) p := by
  obtain ⟨j, (b | t) | v⟩ := p
  · exact h (j, .inl (.inl b))
  · by_cases q : ∃ a, e a = t
    · obtain ⟨a | t, rfl⟩ := q <;>
        simp only [toRingHomEqFinrank, Sum.elim_inl, Sum.elim_inr, e.injective.extend_apply]
      exacts [CompCondition.const _, h (j, .inl (.inr t))]
    · simp only [toRingHomEqFinrank, Sum.elim_inl, Sum.elim_inr, Function.extend_apply' _ _ _ q, Pi.zero_apply]
      exact CompCondition.const _
  · exact h (j, .inr v)
end

lemma inlIdentity_36 {K K' I I' T T' V : Type} [Fintype K] [Fintype K'] (e : (K ⊕ K') ⊕ T ↪ T')
    (y : (K × I ⊕ K' × I') × ((Bool ⊕ T) ⊕ V) → F) :
    PrImpl (toRingHomEqFinrank e (Sum.map Prod.fst Prod.fst) y) =
      (∏ κ, PrImpl fun p : I × _ => y (.inl (κ, p.1), p.2)) *
        ∏ κ, PrImpl fun p : I' × _ => y (.inr (κ, p.1), p.2) :=
  (detBoundEqProd e _ (I := Sum.elim (fun _ => I) fun _ => I')
    (fun | .inl κ => fun i => .inl (κ, i) | .inr κ => fun i => .inr (κ, i))
    (by rintro (κ | κ) i <;> rfl) (by rintro (κ | κ) a b ⟨⟩ <;> rfl)
    (by rintro (⟨κ, i⟩ | ⟨κ, i⟩) <;> exact ⟨i, rfl⟩) y).trans (Fintype.prod_sum_type _)

end
end ArithmeticProofFramework.DyadicCycleBound.CompValTheory

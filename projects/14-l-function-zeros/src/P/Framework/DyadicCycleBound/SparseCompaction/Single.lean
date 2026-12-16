module
public import P.Framework.DyadicCycleBound.SparseCompaction.SumFinEqSumRangeExtendInjective

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aevalEqZero_2

def singleInProof_19 {l : ℕ} (L : Finset (Fin l)) (s : zMod l) : zMod l := ∑ i ∈ L, Pi.single i (s i)

private lemma inlGt_5 {ι B : Type} {f : (ι → F) → F} (h : CompCondition f) : CompCondition fun y : ι ⊕ B → F => f fun j => y (.inl j) := by
  obtain ⟨i, φ, hφ⟩ := h
  exact ⟨.inl i, φ, fun y => hφ _⟩

private lemma compCondition {ι : Type} (i : ι) : CompCondition fun x : ι → F => x i := ⟨i, id, fun _ => rfl⟩

lemma submoduleGtSingle {l : ℕ} {Q K : Type} [Fintype Q] [Fintype K] (r : K → zMod l × Q) (L : Finset (Fin l)) :
    ∀ {ι : Type} {s : (ι → F) → zMod l} {u : (ι → F) → zMod l × Q → F} {v : (ι → F) → K → F},
      (∀ i, CompCondition (s · i)) → (∀ p, CompCondition (u · p)) → (∀ k, CompCondition (v · k)) →
      submoduleInProof_14 (129 * #L * card (zMod l × Q) + card K) fun x =>
        adjoinEqTop (∀ k, v x k = u x ((r k).1 + singleInProof_19 L (s x), (r k).2)) := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    intro ι s u v hs hu hvImpl
    refine (submoduleGt fun k => submoduleGt_2 (hvImpl k) (hu (r k)) (hvImpl k) fun a b _ => a = b).mono (by simp) fun x => ?_
    simp [singleInProof_19]
  | @insert i L hi ih =>
    intro ι s u v hs hu hvImpl
    have matrixEqAeval : submoduleInProof_14 (card (zMod l × Q) * 128) fun y : ι ⊕ (zMod l × Q) → F =>
        adjoinEqTop (∀ p : zMod l × Q, y (.inr p) = if s (fun j => y (.inl j)) i = 1
          then u (fun j => y (.inl j)) (p.1 + Pi.single i 1, p.2) else u (fun j => y (.inl j)) p) :=
      submoduleGt fun p => submoduleGt_10 (compCondition (Sum.inr p : ι ⊕ (zMod l × Q))) (inlGt_5 (hs i)) (inlGt_5 (hu p)) (inlGt_5 (hu _))
        fun a b c e => a = if b = 1 then e else c
    have h := submoduleGt_3 matrixEqAeval (ih (ι := ι ⊕ (zMod l × Q)) (s := fun y => s fun j => y (.inl j))
      (u := fun y p => y (.inr p)) (v := fun y => v fun j => y (.inl j)) (fun j => inlGt_5 (hs j))
      (fun p => compCondition (Sum.inr p : ι ⊕ (zMod l × Q))) (fun k => inlGt_5 (hvImpl k)))
    refine submoduleInProof_27 (submoduleGt_6 (q := fun x => ∀ k, v x k = u x ((r k).1 + singleInProof_19 (insert i L) (s x), (r k).2)) h
      (fun x p => u x (p.1 + Pi.single i (s x i), p.2)) fun x b => ?_) ?_
    · simp only [Sum.elim_inl, Sum.elim_inr]
      have hsum : singleInProof_19 (insert i L) (s x) = singleInProof_19 L (s x) + Pi.single i (s x i) := by
        rw [singleInProof_19, singleInProof_19, Finset.sum_insert hi, add_comm]
      constructor
      · rintro ⟨h1, h2⟩
        have hb : b = fun p => u x (p.1 + Pi.single i (s x i), p.2) := by
          funext p
          rcases aIdentity_3 (s x i) with h | h <;> simp [h, h1 p]
        refine ⟨hb, fun k => ?_⟩
        rw [h2 k, hb, hsum]
        simp only [add_assoc]
      · rintro ⟨rfl, h⟩
        refine ⟨fun p => ?_, fun k => ?_⟩
        · rcases aIdentity_3 (s x i) with h | h <;> simp [h]
        · rw [h k, hsum]
          simp only [add_assoc]
    · rw [Finset.card_insert_of_notMem hi]
      apply le_of_eq
      ring

lemma submoduleGtAdd_3 {l : ℕ} {Q K ι : Type} [Fintype Q] [Fintype K] (r : K → zMod l × Q) {s : (ι → F) → zMod l}
    {u : (ι → F) → zMod l × Q → F} {v : (ι → F) → K → F} (hs : ∀ i, CompCondition (s · i)) (hu : ∀ p, CompCondition (u · p))
    (hvImpl : ∀ k, CompCondition (v · k)) :
    submoduleInProof_14 (129 * l * card (zMod l × Q) + card K) fun x => adjoinEqTop (∀ k, v x k = u x ((r k).1 + s x, (r k).2)) := by
  simpa [singleInProof_19, Finset.univ_sum_single] using submoduleGtSingle r Finset.univ hs hu hvImpl

lemma inlGt_12 {l T : ℕ} (τ : zMod l → zMod T) (Q K : Type) [Fintype Q] [Fintype K] (r : K → zMod l × Q) :
    subalgebraInProof_7 (card (zMod l × Q) + ((129 * l * card (zMod l × Q) + card (zMod l × Q)) +
      (129 * l * card (zMod l × Q) + card K))) fun z : zMod T → Fin l ⊕ zMod l × Q ⊕ K → F =>
      adjoinEqTop (∀ g k, ∀ d, d = (r k).1 + (fun i => z g (.inl i)) →
        z g (.inr (.inr k)) = z (g + τ d) (.inr (.inl (d + fun i => z (g + τ d) (.inl i), (r k).2)))) := by
  classical
  have h1 := submoduleGtAdd_3 (ι := zMod T × ((Fin l ⊕ zMod l × Q ⊕ K) ⊕ zMod l × Q)) (K := zMod l × Q) id
    (s := fun x i => x (0, .inl (.inl i))) (u := fun x p => x (0, .inl (.inr (.inl p))))
    (v := fun x p => x (0, .inr p)) (fun _ => compCondition _) (fun _ => compCondition _) (fun _ => compCondition _)
  have h2 := submoduleGtAdd_3 (ι := zMod T × ((Fin l ⊕ zMod l × Q ⊕ K) ⊕ zMod l × Q)) r
    (s := fun x i => x (0, .inl (.inl i))) (u := fun x p => x (τ p.1, .inr p))
    (v := fun x k => x (0, .inl (.inr (.inr k)))) (fun _ => compCondition _) (fun _ => compCondition _) (fun _ => compCondition _)
  refine submoduleArg (elimGt_2 (B := zMod l × Q) (prodGt_3 (T := T) (submoduleGt_3 h1 h2))) le_rfl fun z => ?_
  simp only [← submoduleEqProd]
  symm
  refine submoduleSubmoduleGt_5.sumEqCountP (fun g p => z g (.inr (.inl (p.1 + fun i => z g (.inl i), p.2)))) fun b => ?_
  simp only [add_zero, Sum.elim_inl, Sum.elim_inr, id]
  constructor
  · intro H
    have hb : b = fun g p => z g (.inr (.inl (p.1 + fun i => z g (.inl i), p.2))) :=
      funext fun g => funext fun p => (H g).1 p
    refine ⟨hb, fun g k d hd => ?_⟩
    subst hd
    rw [(H g).2 k, hb]
  · rintro ⟨rfl, H⟩
    exact fun g => ⟨fun p => rfl, fun k => H g k _ rfl⟩

theorem inrGt_5 {T' l T : ℕ} (ε : zMod T' × zMod l ≃+ zMod T) (Q : Type) [Fintype Q] (S : zMod l → Prop) :
    ArgCondition (1000 * (l + 1) * 2 ^ l * card Q) T fun x : zMod T → zMod l × Q ⊕ Q × {j // S j} → F =>
      adjoinEqTop (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := by
  classical
  have two : ∀ a : zMod l, a + a = 0 := fun a => funext fun i => by
    simp only [Pi.add_apply, Pi.zero_apply]
    generalize a i = x
    revert x
    decide
  have hε : ∀ g' (a d : zMod l), ε (g', a) + ε (0, d) = ε (g', a + d) := fun g' a d => by
    rw [← map_add, Prod.mk_add_mk, add_zero]
  have hl : l ≤ T := by
    have h := Fintype.card_congr ε.toEquiv
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add] at h
    have := Nat.pow_right_injective (le_refl 2) h
    omega
  have h := inlGt_12 (fun d => ε (0, d)) Q (Q × {j // S j}) fun k => (k.2.1, k.1)
  refine ⟨Fin l, inferInstance, _, fun _ g i => (ε.symm g).2 i, by simpa using hl, submoduleArg h ?_ fun _ => rfl, ?_⟩
  · have hK : card (Q × {j // S j}) ≤ 2 ^ l * card Q := by
      rw [Fintype.card_prod, mul_comm]
      exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans (by simp))
    have hB : card (zMod l × Q) = 2 ^ l * card Q := by simp
    rw [hB]
    calc _ ≤ 1000 * (l + 1) * (2 ^ l * card Q) := by nlinarith [Nat.zero_le (l * (2 ^ l * card Q))]
      _ = _ := by ring
  · intro _ x
    show adjoinEqTop _ = adjoinEqTop _
    congr 1
    apply propext
    simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · intro H g' a q j
      have := H (ε (g', a)) (q, j) (j.1 + a) (by simp)
      rw [hε, add_comm a, add_assoc, two, add_zero] at this
      simpa [add_comm j.1 a, add_assoc, two] using this
    · intro H g k d hd
      obtain ⟨⟨g', a⟩, rfl⟩ := ε.surjective g
      obtain ⟨q, j⟩ := k
      simp only [AddEquiv.symm_apply_apply] at hd
      subst hd
      rw [hε, add_comm _ a, ← add_assoc, two, zero_add]
      simpa [add_comm j.1 a, add_assoc, two] using H g' a q j

end
end ArithmeticProofFramework.DyadicCycleBound

module
public import P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.matrixAddSubgroup
open Finset hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section
variable [Val] {ι J B : Type} {D i s s' : ℕ} {Φ Ψ : (ι → F) → submoduleInProof_3}

omit [Val] in
lemma sumEqAdd_6 (f : (Unit → F) → submoduleInProof_3) : ∑ b, f b = f (fun _ => 0) + f fun _ => 1 := by
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  exact Fin.sum_univ_two _

lemma addGt_87 {p : (ι → F) → Prop} (h : submoduleInProof_14 s fun x => adjoinEqTop (p x)) : submoduleInProof_14 (10 * s + 11) fun x => adjoinEqTop (¬ p x) := by
  have h1 : submoduleInProof_14 (1 + s) fun y : ι ⊕ Unit → F => (-1 : submoduleInProof_3) * adjoinEqTop (p fun i => y (Sum.inl i)) :=
    (submoduleInProof_14.val (CompCondition.existsArithmeticAbelianHeights (Sum.inr ())) (CompCondition.existsArithmeticAbelianHeights (Sum.inr ())) (CompCondition.existsArithmeticAbelianHeights (Sum.inr ())) fun _ _ _ => -1).mul (submoduleGt_5 h Sum.inl)
  refine submoduleInProof_14.mono (submoduleCard (B := Unit) (submoduleIdentity_8 (CompCondition.existsArithmeticAbelianHeights (Sum.inr ())) (oneGt (s := 0)) h1)) (by simp; omega) fun x => ?_
  rw [sumEqAdd_6]
  by_cases hp : p x <;> simp [adjoinEqTop, hp]

lemma sumIdentity_419 [Fintype J] (f : J → submoduleInProof_3) :
    ∑ e : J → F, adjoinEqTop (∀ q : J × J, q.1 ≠ q.2 → e q.1 = 1 → e q.2 = 0) * adjoinEqTop (¬ ∀ j, e j = 0) *
      ∏ j, (if e j = 1 then f j else 1) = ∑ j, f j := by
  refine (Fintype.sum_of_injective (fun j k => (adjoinEqTop (k = j) : F)) (fun j j' e => ?_) _ _ (fun e he => ?_)
    fun j => ?_).symm
  · simpa [adjoinEqTop] using congrFun e j
  · by_contra h0
    obtain ⟨h1, h2⟩ : (∀ q : J × J, q.1 ≠ q.2 → e q.1 = 1 → e q.2 = 0) ∧ ¬ ∀ j, e j = 0 :=
      prodIdentityIndep (K := submoduleInProof_3) (by rw [submoduleEqMul]; exact left_ne_zero_of_mul h0)
    obtain ⟨j, hj⟩ := not_forall.mp h2
    have hj1 : e j = 1 := (aIdentity_3 _).resolve_left hj
    refine he ⟨j, funext fun k => ?_⟩
    by_cases hk : k = j
    · simp [adjoinEqTop, hk, hj1]
    · simp [adjoinEqTop, hk, h1 (j, k) (Ne.symm hk) hj1]
  · rw [Finset.prod_eq_single j (fun k _ hk => by simp [adjoinEqTop, hk]) (by simp)]
    simp [adjoinEqTop]

lemma cardGtSum_3 [Fintype J] {Φ : J → (ι → F) → submoduleInProof_3} (h : ∀ j, submoduleInProof_14 s (Φ j)) :
    submoduleInProof_14 (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  have hp : submoduleInProof_14 (Fintype.card (J × J) * 1) fun y : ι ⊕ J → F =>
      adjoinEqTop (∀ q : J × J, q.1 ≠ q.2 → y (Sum.inr q.1) = 1 → y (Sum.inr q.2) = 0) :=
    submoduleGt fun q => submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (Sum.inr q.1)) (CompCondition.existsArithmeticAbelianHeights (Sum.inr q.2)) (CompCondition.existsArithmeticAbelianHeights (Sum.inr q.2))
      fun a b _ => q.1 ≠ q.2 → a = 1 → b = 0
  have hz : submoduleInProof_14 (10 * (Fintype.card J * 1) + 11) fun y : ι ⊕ J → F => adjoinEqTop (¬ ∀ j, y (Sum.inr j) = 0) :=
    addGt_87 (submoduleGt fun j => submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (Sum.inr j)) (CompCondition.existsArithmeticAbelianHeights (Sum.inr j)) (CompCondition.existsArithmeticAbelianHeights (Sum.inr j)) fun a _ _ => a = 0)
  have hq : submoduleInProof_14 (Fintype.card J * (10 * s)) fun y : ι ⊕ J → F =>
      ∏ j, if y (Sum.inr j) = 1 then Φ j (fun i => y (Sum.inl i)) else 1 :=
    submoduleGtProd fun j => actOutMatrix _ _ _ _ (CompCondition.existsArithmeticAbelianHeights (Sum.inr j)) (submoduleGt_5 (h j) Sum.inl)
  refine submoduleInProof_14.mono (submoduleCard (B := J) ((hp.mul hz).mul hq)) (le_of_eq ?_) fun x => ?_
  · simp only [Fintype.card_prod]; ring
  · exact sumIdentity_419 (J := J) fun j => Φ j x

def subgroupInProof_3 (D i s : ℕ) (Φ : (ι → F) → submoduleInProof_3) : Prop :=
  submoduleInProof_14 s Φ ∧ ∀ y, CoeffSupportCondition i (i + 1) (Φ y) ∧ idealEqLog D (Φ y) ≤ 2 ^ (2 * s)

omit [Val] in
private lemma sumLePow_9 {κ : Type} [Fintype κ] {f : κ → submoduleInProof_3} {a c : ℕ} (h : ∀ k, idealEqLog D (f k) ≤ 2 ^ c)
    (ha : Fintype.card κ ≤ 2 ^ a) : idealEqLog D (∑ k, f k) ≤ 2 ^ (a + c) := by
  refine (sumBound_2 _ _).trans ((sum_le_card_nsmul _ _ _ fun k _ => h k).trans ?_)
  rw [nsmul_eq_mul, card_univ, pow_add]
  gcongr
  exact_mod_cast ha

namespace subgroupInProof_3
lemma mono (h : subgroupInProof_3 D i s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : subgroupInProof_3 D i s' Ψ := by
  refine ⟨submoduleInProof_14.mono h.1 hs e, fun y => ?_⟩
  rw [← e]
  exact ⟨(h.2 y).1, (h.2 y).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩
lemma fderivBound {p : (ι → F) → Prop} (h : submoduleInProof_14 s fun x => adjoinEqTop (p x)) : subgroupInProof_3 D i s fun x => adjoinEqTop (p x) := by
  refine ⟨h, fun y => ⟨?_, (oneBound_3 _).trans (one_le_pow₀ one_le_two)⟩⟩
  show CoeffSupportCondition i (i + 1) (adjoinEqTop (p y))
  by_cases hp : p y
  · rw [oneIdentity_2 hp]; simpa using CoeffSupportCondition.natAbsMvPolynomial (lo := i) (hi := i + 1) 1
  · rw [valueEqZero_9 hp]; exact CoeffSupportCondition.aevalIff
lemma comp {κ : Type} (h : subgroupInProof_3 D i s Φ) {g : (κ → F) → ι → F} (hg : ∀ j, CompCondition fun x => g x j) :
    subgroupInProof_3 D i s fun x => Φ (g x) :=
  ⟨h.1.comp hg, fun x => h.2 (g x)⟩
lemma mul (h : subgroupInProof_3 D i s Φ) (h' : subgroupInProof_3 D i s' Ψ) : subgroupInProof_3 D i (s + s') fun x => Φ x * Ψ x := by
  refine ⟨h.1.mul h'.1, fun y => ⟨(h.2 y).1.mul (h'.2 y).1, ?_⟩⟩
  calc idealEqLog D (Φ y * Ψ y) ≤ idealEqLog D (Φ y) * idealEqLog D (Ψ y) := mulLeCard
    _ ≤ 2 ^ (2 * s) * 2 ^ (2 * s') := mul_le_mul (h.2 y).2 (h'.2 y).2 (valueNonneg _ _) (by positivity)
    _ = 2 ^ (2 * (s + s')) := by rw [mul_add, pow_add]
lemma mprInProof [Fintype B] {Φ : (ι ⊕ B → F) → submoduleInProof_3} (h : subgroupInProof_3 D i s Φ) :
    subgroupInProof_3 D i (card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := by
  refine ⟨submoduleCard h.1, fun y => ⟨CoeffSupportCondition.mprInProof fun b _ => (h.2 _).1, ?_⟩⟩
  refine (sumLePow_9 (a := Fintype.card B) (fun b => (h.2 _).2) (by simp)).trans
    (pow_le_pow_right₀ one_le_two (by omega))
lemma xGtFromCols [Fintype J] {Φ : J → (ι → F) → submoduleInProof_3} (h : ∀ j, subgroupInProof_3 D i s (Φ j)) :
    subgroupInProof_3 D i (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  refine ⟨cardGtSum_3 fun j => (h j).1, fun y => ⟨CoeffSupportCondition.mprInProof fun j _ => ((h j).2 y).1, ?_⟩⟩
  rcases Nat.eq_zero_or_pos (Fintype.card J) with hJImpl | hJImpl
  · have := Fintype.card_eq_zero_iff.mp hJImpl
    simp
  refine (sumLePow_9 (a := Fintype.card J) (fun j => ((h j).2 y).2) Nat.lt_two_pow_self.le).trans
    (pow_le_pow_right₀ one_le_two (by nlinarith))
end subgroupInProof_3

end
end ArithmeticProofFramework.DyadicCycleBound.matrixAddSubgroup

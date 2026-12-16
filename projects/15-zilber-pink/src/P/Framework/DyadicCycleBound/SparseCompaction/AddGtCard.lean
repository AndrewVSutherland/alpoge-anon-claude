module
public import P.Framework.DyadicCycleBound.SparseCompaction.ValuationConditionGt

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.PlaceImpl
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aevalEqZero_2

variable {O P Q G J J' : Type}

abbrev valuationStrictBound [Fintype O] (φ : O → Option P) (v : O → F) (p : P) : F := existsMatrixFull (fun _ => 1) φ v (some p)

def PlaceCondition_4 (φ : O → Option P) : Prop := ∀ a b p, φ a = some p → φ b = some p → a = b

section
variable [Fintype O] {φ : O → Option P} {v : O → F} {p : P}

lemma sumIdentity_32 (φ : O → Option P) (v : O → F) (p : P) : valuationStrictBound φ v p = ∑ o, adjoinEqTop (φ o = some p) * v o := by
  simp [valuationStrictBound, existsMatrixFull]

lemma sumEqSingleZeroMulEq (h : PlaceCondition_4 φ) {o : O} (e : φ o = some p) : valuationStrictBound φ v p = v o := by
  rw [sumIdentity_32, sum_eq_single o (fun b _ hb => by rw [valueEqZero_9 (fun e' => hb (h _ _ _ e' e)), zero_mul]) (by simp)]
  rw [oneIdentity_2 e, one_mul]

lemma valueEqZero_228 (e : ∀ o, φ o ≠ some p) : valuationStrictBound φ v p = 0 := by
  rw [sumIdentity_32]
  exact sum_eq_zero fun o _ => by rw [valueEqZero_9 (e o), zero_mul]

lemma existsZeroNeOne (e : valuationStrictBound φ v p = 1) : ∃ o, φ o = some p := by
  by_contra hn
  exact zero_ne_one ((valueEqZero_228 fun o ho => hn ⟨o, ho⟩).symm.trans e)

lemma sumIdentityEq_2 {φ' : O → Option Q} {q : Q} (e : ∀ o, φ o = some p ↔ φ' o = some q) : valuationStrictBound φ v p = valuationStrictBound φ' v q := by
  rw [sumIdentity_32, sumIdentity_32]
  exact sum_congr rfl fun o _ => by rw [propextExactsEq (e o)]

lemma bindIdentity_7 [Fintype P] (φ : O → Option P) (ψ : P → Option Q) (v : O → F) (q : Q) :
    valuationStrictBound ψ (valuationStrictBound φ v) q = valuationStrictBound (fun o => (φ o).bind ψ) v q := by
  simp only [sumIdentity_32, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  rw [← sum_mul]
  congr 1
  rcases φ o with _ | p₀
  · simp
  · rw [sum_eq_single p₀ (fun b _ hb => by rw [valueEqZero_9 (p := some p₀ = some b) (by simpa using Ne.symm hb), mul_zero]) (by simp)]
    simp
end

def mvPolynomialEqT (Ψ : O → Option (G × (J ⊕ P))) (o : O) : Option (G × J) :=
  (Ψ o).bind fun p => p.2.elim (fun s => some (p.1, s)) fun _ => none

lemma inlIff_2 {Ψ : O → Option (G × (J ⊕ P))} {o : O} {p : G × J} : mvPolynomialEqT Ψ o = some p ↔ Ψ o = some (p.1, .inl p.2) := by
  unfold mvPolynomialEqT
  rcases Ψ o with _ | ⟨g, s | j⟩ <;> simp [Prod.ext_iff]

lemma PlaceCondition_4.mvPolynomialEqT {Ψ : O → Option (G × (J ⊕ P))} (h : PlaceCondition_4 Ψ) : PlaceCondition_4 (mvPolynomialEqT Ψ) := by
  intro a b p ha hb
  rw [inlIff_2] at ha hb
  exact h a b _ ha hb

def aevalIdentity_5 (Ψ : O → Option (G × (J ⊕ P))) (toAffinePoint_50 : G × J → Option (G × Q)) (o : O) : Option (G × (Q ⊕ P)) :=
  (Ψ o).bind fun p => p.2.elim (fun s => (toAffinePoint_50 (p.1, s)).map (Prod.map id .inl)) fun j => some (p.1, .inr j)

section
variable {Ψ : O → Option (G × (J ⊕ P))} {toAffinePoint_50 : G × J → Option (G × Q)} {o : O} {g : G}

lemma aevalIdentityIffBind {q : Q} : aevalIdentity_5 Ψ toAffinePoint_50 o = some (g, .inl q) ↔ (mvPolynomialEqT Ψ o).bind toAffinePoint_50 = some (g, q) := by
  unfold aevalIdentity_5 mvPolynomialEqT
  rcases Ψ o with _ | ⟨g', s | j⟩ <;> simp

lemma aevalIdentityIffInr {j : P} : aevalIdentity_5 Ψ toAffinePoint_50 o = some (g, .inr j) ↔ Ψ o = some (g, .inr j) := by
  unfold aevalIdentity_5
  rcases Ψ o with _ | ⟨g', s | j'⟩ <;> simp

lemma PlaceCondition_4.aevalIdentity_5 (h : PlaceCondition_4 Ψ) (h' : PlaceCondition_4 toAffinePoint_50) : PlaceCondition_4 (aevalIdentity_5 Ψ toAffinePoint_50) := by
  rintro a b ⟨g, q | j⟩ ha hb
  · rw [aevalIdentityIffBind, Option.bind_eq_some_iff] at ha hb
    obtain ⟨x, hx, hx'⟩ := ha
    obtain ⟨y, hy, hy'⟩ := hb
    obtain rfl := h' _ _ _ hx' hy'
    exact h.mvPolynomialEqT a b _ hx hy
  · rw [aevalIdentityIffInr] at ha hb
    exact h _ _ _ ha hb

lemma aevalIdentityNeNone (h : Ψ o ≠ none) (h' : ∀ p, mvPolynomialEqT Ψ o = some p → toAffinePoint_50 p ≠ none) : aevalIdentity_5 Ψ toAffinePoint_50 o ≠ none := by
  obtain ⟨⟨g', s | j⟩, e⟩ := Option.ne_none_iff_exists'.mp h
  · obtain ⟨r, erImpl⟩ := Option.ne_none_iff_exists'.mp (h' (g', s) (inlIff_2.mpr e))
    simp [aevalIdentity_5, e, erImpl]
  · simp [aevalIdentity_5, e]

variable [Fintype O] [Fintype G] [Fintype J] (v : O → F)
lemma aevalIdentityIdentity_41 (q : Q) : valuationStrictBound (aevalIdentity_5 Ψ toAffinePoint_50) v (g, .inl q) = valuationStrictBound toAffinePoint_50 (valuationStrictBound (mvPolynomialEqT Ψ) v) (g, q) := by
  rw [bindIdentity_7]
  exact sumIdentityEq_2 fun o => aevalIdentityIffBind
lemma aevalIdentityEqInr (j : P) : valuationStrictBound (aevalIdentity_5 Ψ toAffinePoint_50) v (g, .inr j) = valuationStrictBound Ψ v (g, .inr j) := by
  exact sumIdentityEq_2 fun o => aevalIdentityIffInr
lemma inlIdentity_35 (p : G × J) : valuationStrictBound (mvPolynomialEqT Ψ) v p = valuationStrictBound Ψ v (p.1, .inl p.2) := by
  exact sumIdentityEq_2 fun o => inlIff_2
end

def addGtCard {T : ℕ} (d : P → zMod T) (φ : zMod T → J → Option P) (o : zMod T × J) : Option (zMod T × P) :=
  (φ o.1 o.2).map fun p => (o.1 + d p, p)

section
variable {T : ℕ} {d : P → zMod T} {φ : zMod T → J → Option P}
lemma latticeEqPeriodPair {o : zMod T × J} {p : zMod T × P} : addGtCard d φ o = some p ↔ φ o.1 o.2 = some p.2 ∧ o.1 + d p.2 = p.1 := by
  unfold addGtCard
  rcases φ o.1 o.2 with _ | r
  · simp
  · simp only [Option.map_some, Option.some.injEq, Prod.ext_iff]
    constructor
    · rintro ⟨h1, rfl⟩
      exact ⟨rfl, h1⟩
    · rintro ⟨rfl, h1⟩
      exact ⟨h1, rfl⟩

lemma PlaceCondition_4.addGtCard (h : ∀ g, PlaceCondition_4 (φ g)) : PlaceCondition_4 (addGtCard d φ) := by
  intro a b p ha hb
  rw [latticeEqPeriodPair] at ha hb
  have e1 : a.1 = b.1 := add_right_cancel (ha.2.trans hb.2.symm)
  have e2 : a.2 = b.2 := h b.1 _ _ _ (by rw [← e1]; exact ha.1) hb.1
  exact Prod.ext e1 e2

lemma addIdentity_222 [Fintype J] (v : zMod T × J → F) (g : zMod T) (p : P) :
    valuationStrictBound (addGtCard d φ) v (g + d p, p) = valuationStrictBound (φ g) (fun a => v (g, a)) p := by
  rw [sumIdentity_32, sumIdentity_32, Fintype.sum_prod_type, sum_eq_single g]
  · refine sum_congr rfl fun a _ => ?_
    congr 1
    exact propextExactsEq (by rw [latticeEqPeriodPair]; simp)
  · intro x _ hx
    refine sum_eq_zero fun a _ => ?_
    rw [valueEqZero_9, zero_mul]
    rw [latticeEqPeriodPair]
    rintro ⟨-, e⟩
    exact hx (by simpa using e)
  · simp
end

end
end ArithmeticProofFramework.DyadicCycleBound.PlaceImpl

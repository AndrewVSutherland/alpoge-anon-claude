module

public import P.Framework.DyadicCycleBound.SparseCompaction.ValuationConditionGt
public import P.Framework.DyadicCycleBound.SparseCompaction.ActFind

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.IntermediateFieldSubmoduleRangeData
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aevalEqZero_2

abbrev snocLast (submoduleSubmonoidEnd Kv : Type) := (Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv
abbrev arithmeticActionImpl {submoduleSubmonoidEnd Kv : Type} : snocLast submoduleSubmonoidEnd Kv := .inl (.inl true)

section
variable {J P V submoduleSubmonoidEnd Kv : Type} [Fintype J] {S : J → F} {ν : J → P}

lemma sumEqSingleMulEqZeroOfLeftEq (h : Set.InjOn ν {i | S i = 1}) {i : J} (hi : S i = 1) (v : J → F) :
    existsMatrixFull S ν v (ν i) = v i := by
  rw [existsMatrixFull, Fintype.sum_eq_single i fun j hj => by
    rw [valueEqZero_9 fun e => hj (h e.1 hi e.2), zero_mul]]
  simp [hi]

lemma valueEqZero_673 {p : P} (h : ¬ ∃ i, S i = 1 ∧ ν i = p) (v : J → F) : existsMatrixFull S ν v p = 0 :=
  sum_eq_zero fun j _ => by rw [valueEqZero_9 fun e => h ⟨j, e⟩, zero_mul]

lemma oneIdentity_42 {x : P × snocLast submoduleSubmonoidEnd Kv → F} (h : ∀ i, x (i, arithmeticActionImpl) ≠ 1) : PrImpl x = 1 :=
  oneIdentity_2 ⟨fun i hi => absurd hi (h i), fun i _ m => absurd m.1 (h i)⟩

lemma arithmeticActionProdIdentityGt (x : J × snocLast submoduleSubmonoidEnd Kv → F) (hS : ∀ i, S i = x (i, arithmeticActionImpl))
    (h : Set.InjOn ν {i | S i = 1}) :
    PrImpl (fun p : P × snocLast submoduleSubmonoidEnd Kv => existsMatrixFull S ν (fun i => x (i, p.2)) p.1) = PrImpl x := by
  rw [prodIdentity_6 (K := Unit) (fun _ => x) _ (fun _ => ν) (fun p hp => by_contra fun n =>
    zero_ne_one ((valueEqZero_673 (fun ⟨i, a, b⟩ => n ⟨(), i, (hS i).symm.trans a, b⟩) _).symm.trans
      hp)) fun _ i hi => ?_, Fintype.prod_unique]
  have e := sumEqSingleMulEqZeroOfLeftEq h ((hS _).trans hi)
  exact ⟨fun _ => e _, fun _ => e _, fun _ _ _ => rfl, fun j hj =>
    ⟨h ((hS _).trans hi) ((hS _).trans hj), forall_congr' fun _ => by
      dsimp only; rw [e, sumEqSingleMulEqZeroOfLeftEq h ((hS _).trans hj)]⟩⟩

lemma prodIdentity_26 [Fintype P] (h : Set.InjOn ν {i | S i = 1}) (Y : J → V → F)
    (Φ : (V → F) → submoduleInProof_3) (h0 : Φ 0 = 1) :
    ∏ p, Φ (fun c => existsMatrixFull S ν (Y · c) p) = ∏ i, if S i = 1 then Φ (Y i) else 1 := by
  rw [← prod_filter]
  refine (prod_of_injOn ν (by simpa using h)
    (fun _ _ => mem_univ _) (fun p _ hp => ?_) fun i hi => ?_).symm
  · rw [← h0]; congr 1; funext c
    exact valueEqZero_673 (fun ⟨i, a, b⟩ => hp ⟨i, by simpa using a, b⟩) _
  · congr 1; funext c; exact (sumEqSingleMulEqZeroOfLeftEq h (by simpa using hi) (Y · c)).symm
end

lemma submoduleIdentity_79 : ∃ c, ∀ (a j k κ : ℕ) (J submoduleSubmonoidEnd Kv : Type) [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv],
    card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j →
    ∃ (J₁ : Type) (_ : Fintype J₁) (Y : (J × snocLast submoduleSubmonoidEnd Kv → F) → J₁ × snocLast submoduleSubmonoidEnd Kv → F),
      card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ x, MvPolynomialSubringCondition a κ (wt fun i => x (i, arithmeticActionImpl)) → PrImpl (Y x) = PrImpl x) ∧
      submoduleInProof_4 (c * (j + 1) ^ 2 * 2 ^ j * a * (card submoduleSubmonoidEnd + card Kv + k + 1))
        fun x => Sum.elim (fun _ : Unit => adjoinEqTop (MvPolynomialSubringCondition a κ (wt fun i => x (i, arithmeticActionImpl)))) (Y x) := by
  obtain ⟨c, hc⟩ := isIntegralToSubring
  refine ⟨60 * c + 300, fun a j k κ J submoduleSubmonoidEnd Kv _ _ _ hJImpl ha a0 hκ => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hκ
  have hJ' : card J ≤ 2 ^ i * (2 ^ κ * a) := hJImpl.trans_eq (by rw [pow_add]; ring)
  obtain ⟨J₁, _, ν, c1, c2, c3Impl⟩ := hc J (snocLast submoduleSubmonoidEnd Kv) i (2 ^ κ * a) (κ + k) hJ'
    (by rw [pow_add]; exact Nat.mul_le_mul_left _ ha)
  refine ⟨J₁, inferInstance, fun x => if MvPolynomialSubringCondition a κ (wt fun i => x (i, arithmeticActionImpl)) then
      fun q => existsMatrixFull (fun i => x (i, arithmeticActionImpl)) (ν fun i => x (i, arithmeticActionImpl)) (fun i => x (i, q.2)) q.1
    else 0, ?_, fun x hx => ?_, ?_⟩
  · exact c1.trans (by rw [← mul_assoc]; gcongr <;> omega)
  · simp only [hx, ↓reduceIte]; exact arithmeticActionProdIdentityGt x (fun _ => rfl) (c2 _ hx.le)
  unfold submoduleInProof_4
  refine submoduleInProof_14.mono (submoduleInProof_14.mul (submoduleGtAct_3 (act := fun z i => z (.inl (i, arithmeticActionImpl)))
    (o := fun z => z (.inr (.inl ()))) (fun _ => CompCondition.existsArithmeticAbelianHeights _) (CompCondition.existsArithmeticAbelianHeights _) hJImpl ha hκ)
    (submoduleIdentity_8 (CompCondition.existsArithmeticAbelianHeights (.inr (.inl ())))
    (submoduleGt_5 c3Impl (Sum.elim (fun j => .inl (j, arithmeticActionImpl)) fun q => Sum.elim (fun j => .inl (j, q.2))
      (fun p => .inr (.inr (p, q.2))) q.1))
    (submoduleGt_8 (f := fun z q => z (.inr (.inr q))) (g := fun _ _ => 0) (fun _ => CompCondition.existsArithmeticAbelianHeights _)
      fun _ => (CompCondition.existsArithmeticAbelianHeights (.inr (.inl ()))).map fun _ => 0))) ?_ fun z => ?_
  · have e1 : card J₁ ≤ c * (κ + i + 1) * (2 ^ i * (2 ^ κ * a)) :=
      c1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left c (by omega))
        (Nat.le_mul_of_pos_left _ (by positivity)))
    have e2 : 0 < 2 ^ i * (2 ^ κ * a) := by positivity
    have hM : κ + i + k + 1 + (card submoduleSubmonoidEnd + card Kv) ≤ (κ + i + 1) * (card submoduleSubmonoidEnd + card Kv + k + 1) := by
      nlinarith [Nat.zero_le ((κ + i) * (card submoduleSubmonoidEnd + card Kv + k))]
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool]
    calc _ ≤ (60 * c + 300) * ((κ + i + 1) * ((2 ^ i * (2 ^ κ * a)) *
          ((κ + i + 1) * (card submoduleSubmonoidEnd + card Kv + k + 1)))) := ?_
      _ = _ := by ring
    generalize 2 ^ i * (2 ^ κ * a) = N at hJ' e1 e2 ⊢
    generalize (κ + i + 1) * (card submoduleSubmonoidEnd + card Kv + k + 1) = M at hM ⊢
    calc _ ≤ 50 * (2 * N) * (2 * M) + (10 * (c * (κ + i + 1) * N * (3 * M)) +
          10 * (c * (κ + i + 1) * N * (3 * M))) := by gcongr <;> omega
      _ ≤ _ := by nlinarith [Nat.le_mul_of_pos_left (N * M) (show 0 < κ + i + 1 by omega),
        Nat.zero_le (N * M)]
  · have key : ∀ g h : Unit ⊕ J₁ × snocLast submoduleSubmonoidEnd Kv → F,
        g = h ↔ g (.inl ()) = h (.inl ()) ∧ ∀ q, g (.inr q) = h (.inr q) :=
      fun _ _ => ⟨fun e => e ▸ ⟨rfl, fun _ => rfl⟩, fun ⟨a, b⟩ => funext fun t => by
        rcases t with _ | q; exacts [a, b q]⟩
    simp only [submoduleInProof_163, mulIdentity_11, key, Sum.elim_inl, Sum.elim_inr]
    refine propextExactsEq ?_
    by_cases hC : MvPolynomialSubringCondition a κ (wt fun i => z (.inl (i, arithmeticActionImpl))) <;>
      by_cases ho : z (.inr (.inl ())) = 1 <;>
      simp [hC, ho, MvPolynomialSubringCondition.le, existsMatrixFull, funext_iff, Prod.forall]

end
end ArithmeticProofFramework.DyadicCycleBound.IntermediateFieldSubmoduleRangeData

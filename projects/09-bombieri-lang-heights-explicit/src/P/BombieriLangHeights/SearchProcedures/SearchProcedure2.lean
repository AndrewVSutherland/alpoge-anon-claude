import P.BombieriLangHeights.SearchProcedures.IsSaturated

noncomputable section

namespace Arithmetic.SearchHeights

open MvPolynomial V.SchemeSetting Encodable

namespace ArithmeticSearchHeightsCondition_2

def evenOrOdd (v : ℕ → ℕ) : ℕ → ℕ := fun j => if j % 2 = 0 then 2 * v (j / 2) else j

def pairInProof_11 (e : ℕ) : ℕ → ℕ := fun j => if j % 2 = 0 then j else 2 * Nat.pair e (j / 2) + 1

def pairInProof_13 (e : ℕ) : ℕ → ℕ := fun j => if j % 2 = 0 then j else 2 * (1 + Nat.pair e (j / 2 + 1)) + 1

def pairInProof_15 (e : ℕ) : ℕ := 2 * (1 + Nat.pair e 0) + 1

def evenOrOdd_2 : ℕ → ℕ := fun j => if j % 4 = 0 then j / 2 else if j % 4 = 2 then j - 1 else 2 * j + 1

def searchProcedure_5 (E : List SearchProcedure) (e : ℕ) : List SearchProcedure := E.map fun c => pre (pairInProof_15 e) (supportEqAlgebraMap (pairInProof_13 e) c)

def searchProcedure_8 (l : List ℕ) : SearchProcedure := (l.map fun e => (false, [1, pairInProof_15 e])) ++ [(true, [])]

theorem yIdentity (x y : ℕ → ℂ) : normLeBoundedContinuousFunction x y 1 = y 0 := addIdentity_38 x y 0

theorem evenOrOddCompApplyGt (v : ℕ → ℕ) (x y : ℕ → ℂ) : normLeBoundedContinuousFunction x y ∘ evenOrOdd v = normLeBoundedContinuousFunction (fun i => x (v i)) y := by
  funext j
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have e : 2 * k / 2 = k := by omega
    have h : evenOrOdd v (2 * k) = 2 * v k := by simp only [evenOrOdd, e]; split_ifs <;> omega
    simp only [Function.comp_apply, h, mulIdentity_58]
  · have h : evenOrOdd v (2 * k + 1) = 2 * k + 1 := by simp only [evenOrOdd]; split_ifs <;> omega
    simp only [Function.comp_apply, h, addIdentity_38]

theorem pairIdentity_9 (e : ℕ) (x y : ℕ → ℂ) : normLeBoundedContinuousFunction x y ∘ pairInProof_11 e = normLeBoundedContinuousFunction x fun j => y (Nat.pair e j) := by
  funext j
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have h : pairInProof_11 e (2 * k) = 2 * k := by simp only [pairInProof_11]; split_ifs <;> omega
    simp only [Function.comp_apply, h, mulIdentity_58]
  · have d : (2 * k + 1) / 2 = k := by omega
    have h : pairInProof_11 e (2 * k + 1) = 2 * Nat.pair e k + 1 := by simp only [pairInProof_11, d]; split_ifs <;> omega
    simp only [Function.comp_apply, h, addIdentity_38]

theorem pairIdentity_7 (e : ℕ) (x y : ℕ → ℂ) :
    normLeBoundedContinuousFunction x y ∘ pairInProof_13 e = normLeBoundedContinuousFunction x fun j => y (1 + Nat.pair e (j + 1)) := by
  funext j
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have h : pairInProof_13 e (2 * k) = 2 * k := by simp only [pairInProof_13]; split_ifs <;> omega
    simp only [Function.comp_apply, h, mulIdentity_58]
  · have d : (2 * k + 1) / 2 = k := by omega
    have h : pairInProof_13 e (2 * k + 1) = 2 * (1 + Nat.pair e (k + 1)) + 1 := by
      simp only [pairInProof_13, d]; split_ifs <;> omega
    simp only [Function.comp_apply, h, addIdentity_38]

theorem pairIdentity_11 (e : ℕ) (x y : ℕ → ℂ) : normLeBoundedContinuousFunction x y (pairInProof_15 e) = y (1 + Nat.pair e 0) := addIdentity_38 _ _ _

theorem evenOrOddCompApplyEq (x y w : ℕ → ℂ) : normLeBoundedContinuousFunction x (normLeBoundedContinuousFunction y w) ∘ evenOrOdd_2 = normLeBoundedContinuousFunction (normLeBoundedContinuousFunction x y) w := by
  funext j
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
    · have h : evenOrOdd_2 (2 * (2 * i)) = 2 * i := by simp only [evenOrOdd_2]; split_ifs <;> omega
      simp only [Function.comp_apply, h, mulIdentity_58]
    · have h : evenOrOdd_2 (2 * (2 * i + 1)) = 2 * (2 * i) + 1 := by simp only [evenOrOdd_2]; split_ifs <;> omega
      simp only [Function.comp_apply, h, mulIdentity_58, addIdentity_38]
  · have h : evenOrOdd_2 (2 * k + 1) = 2 * (2 * k + 1) + 1 := by simp only [evenOrOdd_2]; split_ifs <;> omega
    simp only [Function.comp_apply, h, addIdentity_38]

theorem isSaturatedIffPair (E : List SearchProcedure) (e : ℕ) (z : ℕ → ℂ) :
    IsSaturatedImpl (searchProcedure_5 E e) z ↔ ∀ c ∈ E, z (pairInProof_15 e) * c.val (z ∘ pairInProof_13 e) = 0 := by
  simp only [IsSaturatedImpl, searchProcedure_5, List.forall_mem_map, preEqMul, searchProcedureCompDefEq]

theorem searchProcedureEqPair (l : List ℕ) (z : ℕ → ℂ) :
    (searchProcedure_8 l).val z = z 1 * (l.map fun e => z (pairInProof_15 e)).sum - 1 := by
  induction l with
  | nil => simp [searchProcedure_8, SearchProcedure.val]
  | cons e l ih =>
    simp only [searchProcedure_8, SearchProcedure.val, List.map_cons, List.cons_append, List.sum_cons] at ih ⊢
    rw [ih]; simp; ring

theorem sumEqFilter {β : Type} (l : List β) (b : β) {d : ∀ b', Decidable (b' = b)} :
    (l.map fun b' => @ite ℂ (b' = b) (d b') 1 0).sum = ((l.filter fun b' => @decide (b' = b) (d b')).length : ℂ) := by
  induction l with
  | nil => simp
  | cons h t ih =>
    by_cases hb : h = b
    · simp [hb, ih]; ring
    · simp [hb, ih]

theorem encodeInProof_2 {α : Type} [Primcodable α] {R S : α → (ℕ → ℂ) → Prop} (hR : ComputableEncodeBoundCondition R)
    (h : ∀ a x, R a x ↔ S a x) : ComputableEncodeBoundCondition S := by
  obtain ⟨E, hE, hAlgebraMapMembership⟩ := hR
  exact ⟨E, hE, fun a x => (h a x).symm.trans (hAlgebraMapMembership a x)⟩

section Computability

variable {γ : Type} [Primcodable γ]

theorem computableGt_59 {v : γ × ℕ → ℕ} (hvImpl : Computable v) :
    Computable fun p : γ × ℕ => evenOrOdd (fun i => v (p.1, i)) p.2 := by
  simp only [evenOrOdd]
  exact ComputableAlgebraicNumbers.affineHeightIdeal.computableGt_2 (ComputableAlgebraicNumbers.affineHeightIdeal.computablePredIdentity (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

theorem computableGtPair_2 {k : γ → ℕ} (hk : Computable k) : Computable fun p : γ × ℕ => pairInProof_11 (k p.1) p.2 := by
  simp only [pairInProof_11]
  exact ComputableAlgebraicNumbers.affineHeightIdeal.computableGt_2 (ComputableAlgebraicNumbers.affineHeightIdeal.computablePredIdentity (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

theorem computableGtPair_3 {k : γ → ℕ} (hk : Computable k) : Computable fun p : γ × ℕ => pairInProof_13 (k p.1) p.2 := by
  simp only [pairInProof_13]
  exact ComputableAlgebraicNumbers.affineHeightIdeal.computableGt_2 (ComputableAlgebraicNumbers.affineHeightIdeal.computablePredIdentity (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

theorem computableGt_68 : Computable fun p : γ × ℕ => evenOrOdd_2 p.2 := by
  simp only [evenOrOdd_2]
  exact ComputableAlgebraicNumbers.affineHeightIdeal.computableGt_2 (ComputableAlgebraicNumbers.affineHeightIdeal.computablePredIdentity (by fun_prop) (by fun_prop)) (by fun_prop)
    (ComputableAlgebraicNumbers.affineHeightIdeal.computableGt_2 (ComputableAlgebraicNumbers.affineHeightIdeal.computablePredIdentity (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop))

end Computability

end ArithmeticSearchHeightsCondition_2

end Arithmetic.SearchHeights

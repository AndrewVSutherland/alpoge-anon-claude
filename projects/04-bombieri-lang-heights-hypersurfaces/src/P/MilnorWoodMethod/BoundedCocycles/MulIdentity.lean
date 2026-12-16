import P.MilnorWoodMethod.BoundedCocycles.BirationalData

namespace Arithmetic.MilnorWood.Order

private def modLt_4 (d k : ℕ) : Fin (d + 2) := ⟨k % (d + 2), Nat.mod_lt _ (by omega)⟩

private lemma modLtEqAdd (d k : ℕ) : (modLt_4 d k).val = k % (d + 2) := rfl

private def rangeModLt (d n : ℕ) : List (Fin (d + 2)) := (List.range n).map fun k => modLt_4 d k

private lemma mulIdentity_80 {d : ℕ} (l l' : List (Fin d)) : matrixNeNatAbs (l ++ l') = matrixNeNatAbs l * matrixNeNatAbs l' := by
  simp [matrixNeNatAbs]

private lemma genEqOrder_2 {d : ℕ} (a : Fin d) : gen a * gen a = 1 := by
  rw [gen, PresentedGroup.of, ← map_mul]
  exact PresentedGroup.one_of_mem ⟨a, rfl⟩

private lemma addIdentity_1074 (D i : ℕ) (hD : 0 < D) :
    (i + 1) % D = i % D + 1 ∨ ((i + 1) % D = 0 ∧ i % D + 1 = D) := by
  have hr := Nat.mod_lt i hD
  have hi : i + 1 = (i % D + 1) + D * (i / D) := by have := Nat.mod_add_div i D; omega
  rw [hi, Nat.add_mul_mod_self_left]
  rcases Nat.lt_or_ge (i % D + 1) D with h | h
  · left; exact Nat.mod_eq_of_lt h
  · right
    have h' : i % D + 1 = D := by omega
    rw [h', Nat.mod_self]
    exact ⟨rfl, rfl⟩

private lemma signIdentity_8 (x y : ℕ) :
    Int.sign ((x : ℤ) - y) = if y < x then 1 else if x < y then -1 else 0 := by
  split_ifs with h1 h2
  · exact Int.sign_eq_one_of_pos (by omega)
  · exact Int.sign_eq_neg_one_of_neg (by omega)
  · have : (x : ℤ) - y = 0 := by omega
    rw [this, Int.sign_zero]

private lemma getLastEqModLt (d j : ℕ) : (rangeModLt d (j + 1)).getLast? = some (modLt_4 d j) := by
  simp [rangeModLt, List.range_succ]

private lemma succModLt (d n : ℕ) : KillingFormToSubmoduleCondition (rangeModLt d n) := by
  induction n with
  | zero => simp [rangeModLt, KillingFormToSubmoduleCondition]
  | succ n ih =>
    have h : rangeModLt d (n + 1) = rangeModLt d n ++ [modLt_4 d n] := by simp [rangeModLt, List.range_succ]
    rw [KillingFormToSubmoduleCondition, h, List.isChain_append]
    refine ⟨ih, by simp, ?_⟩
    intro x hx y hy
    rcases n with _ | i
    · simp [rangeModLt] at hx
    · rw [getLastEqModLt] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx hy
      subst hx hy
      intro hxy
      have := congrArg Fin.val hxy
      rw [modLtEqAdd, modLtEqAdd] at this
      rcases addIdentity_1074 (d + 2) i (by omega) with h1 | ⟨h1, h2⟩ <;> omega

private lemma addIdentity_1039 (d q : ℕ) :
    matrixNeNatAbs (rangeModLt d ((d + 2) * q)) = cardLeAdd (d := d + 2) Finset.univ ^ q := by
  induction q with
  | zero => simp [rangeModLt, matrixNeNatAbs]
  | succ q ih =>
    have h : rangeModLt d ((d + 2) * (q + 1)) = rangeModLt d ((d + 2) * q) ++ List.finRange (d + 2) := by
      rw [Nat.mul_succ, rangeModLt, List.range_add, List.map_append, ← rangeModLt, List.map_map]
      congr 1
      rw [← List.map_coe_finRange_eq_range, List.map_map]
      conv_rhs => rw [← List.map_id (List.finRange (d + 2))]
      apply List.map_congr_left
      intro k _
      apply Fin.ext
      simp only [Function.comp_apply, id_eq, modLtEqAdd]
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
    rw [h, mulIdentity_80, ih, pow_succ]
    simp [cardLeAdd]

private lemma modLtIdentity (d j k : ℕ) (h : j < k) :
    ∃ sumMemSubmodule_2, rangeModLt d k = rangeModLt d j ++ modLt_4 d j :: sumMemSubmodule_2 := by
  obtain ⟨r, rfl⟩ : ∃ r, k = j + (r + 1) := ⟨k - j - 1, by omega⟩
  refine ⟨(List.range r).map fun i => modLt_4 d (j + (i + 1)), ?_⟩
  simp [rangeModLt, List.range_add, List.range_succ_eq_map, Function.comp_def]

private lemma mEqRange {α : Type} (f : ℕ → α) (m : List α) :
    m = (List.range m.length).map f ∨ ∃ j e m', m = (List.range j).map f ++ e :: m' ∧ e ≠ f j := by
  induction m generalizing f with
  | nil => simp
  | cons a m ih =>
    by_cases ha : a = f 0
    · rcases ih (fun i => f (i + 1)) with h | ⟨j, e, m', h, he⟩
      · left
        rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, ← ha]
        exact congrArg (a :: ·) h
      · right
        refine ⟨j + 1, e, m', ?_, he⟩
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, ← ha, List.cons_append]
        exact congrArg (a :: ·) h
    · right
      exact ⟨0, a, m, by simp, ha⟩

private lemma mulIdentity_828 {d : ℕ} (y : List (Fin d)) : ∀ x : List (Fin d), KillingFormToSubmoduleCondition x → KillingFormToSubmoduleCondition y →
    ∃ x₁ x₂ y₂, x = x₁ ++ x₂ ∧ x₂.length ≤ y.length ∧ KillingFormToSubmoduleCondition (x₁ ++ y₂) ∧
      matrixNeNatAbs (x₁ ++ y₂) = matrixNeNatAbs x * matrixNeNatAbs y := by
  induction y with
  | nil => intro x hx _; exact ⟨x, [], [], by simp, by simp, by simpa using hx, by simp [matrixNeNatAbs]⟩
  | cons a y ih =>
    intro x hx hy
    have hy' : KillingFormToSubmoduleCondition y := hy.tail
    by_cases hl : x.getLast? = some a
    · obtain ⟨x₀, rfl⟩ := List.getLast?_eq_some_iff.1 hl
      have hx₀ : KillingFormToSubmoduleCondition x₀ := (List.isChain_append.1 hx).1
      obtain ⟨x₁, x₂, y₂, h1, h2, h3, h4⟩ := ih x₀ hx₀ hy'
      refine ⟨x₁, x₂ ++ [a], y₂, by simp [h1], by simp; omega, h3, ?_⟩
      rw [h4, mulIdentity_80, show a :: y = [a] ++ y from rfl, mulIdentity_80]
      simp only [matrixNeNatAbs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [mul_assoc, ← mul_assoc (gen a), genEqOrder_2, one_mul]
    · refine ⟨x, [], a :: y, by simp, by simp, ?_, by simp [mulIdentity_80]⟩
      rw [KillingFormToSubmoduleCondition, List.isChain_append]
      refine ⟨hx, hy, ?_⟩
      intro u hu v hvImpl hNeInProof
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hvImpl
      subst hvImpl hNeInProof
      exact hl hu

private lemma polynomialIdentityEqOne_7 {d : ℕ} (j : ℕ) (e : Fin (d + 2)) (he : e ≠ modLt_4 d j)
    (hr : ∀ a, (rangeModLt d j).getLast? = some a → e ≠ a) :
    polynomialIdentity_2 (rangeModLt d j).getLast? (some (modLt_4 d j)) + polynomialIdentity_2 (some (modLt_4 d j)) (some e) -
      polynomialIdentity_2 (rangeModLt d j).getLast? (some e) = 1 := by
  have hlt := e.isLt
  rcases j with _ | i
  · have h0 : e.val ≠ 0 := fun h => he (Fin.ext (by simp [h, modLtEqAdd]))
    simp only [rangeModLt, List.range_zero, List.map_nil, List.getLast?_nil, polynomialIdentity_2, modLtEqAdd, Nat.zero_mod, signIdentity_8]
    split_ifs <;> omega
  · rw [getLastEqModLt]
    have h1 : e.val ≠ i % (d + 2) := fun h => hr _ (getLastEqModLt d i) (Fin.ext (by simp [h, modLtEqAdd]))
    have h2 : e.val ≠ (i + 1) % (d + 2) := fun h => he (Fin.ext (by simp [h, modLtEqAdd]))
    have hi := Nat.mod_lt i (show 0 < d + 2 by omega)
    simp only [polynomialIdentity_2, modLtEqAdd, signIdentity_8]
    rcases addIdentity_1074 (d + 2) i (by omega) with h | ⟨h, h'⟩ <;> rw [h] at h2 ⊢ <;>
      split_ifs <;> omega

private lemma polynomialIdentityEqOne_3 {d : ℕ} (k : ℕ) (hk : k % (d + 2) ≠ 0) :
    polynomialIdentity_2 (rangeModLt d k).getLast? (some (modLt_4 d k)) + polynomialIdentity_2 (some (modLt_4 d k)) none -
      polynomialIdentity_2 (rangeModLt d k).getLast? none = 1 := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by rcases k with _ | k <;> simp_all⟩
  rw [getLastEqModLt]
  have hi := Nat.mod_lt i (show 0 < d + 2 by omega)
  simp only [polynomialIdentity_2, modLtEqAdd, signIdentity_8]
  rcases addIdentity_1074 (d + 2) i (by omega) with h | ⟨h, h'⟩ <;> rw [h] at hk ⊢ <;>
    split_ifs <;> omega

theorem mulIdentity_618 : ArithmeticOrderCondition_13 := by
  intro hN hB d g h hh
  obtain ⟨p, ⟨hp, rfl⟩, -⟩ := hN (d + 2) g
  obtain ⟨m, ⟨hm, rfl⟩, -⟩ := hN (d + 2) h
  obtain ⟨-, -, -, -, aMemB⟩ := hB (d + 2)
  obtain ⟨n, hn⟩ : ∃ n, n = p.length + m.length + 1 := ⟨_, rfl⟩
  refine ⟨n, ?_⟩
  obtain ⟨x₁, x₂, y₂, hx, hlen, hred, hw⟩ := mulIdentity_828 p (rangeModLt d ((d + 2) * n)) (succModLt d _) hp
  rw [← addIdentity_1039, ← hw]
  have hN' : n ≤ (d + 2) * n := Nat.le_mul_of_pos_left n (by omega)
  have hl : x₁.length + x₂.length = (d + 2) * n := by
    have := congrArg List.length hx
    simp [rangeModLt] at this
    omega
  have hk : x₁ = rangeModLt d x₁.length := by
    have := congrArg (List.take x₁.length) hx
    rw [List.take_left] at this
    conv_lhs => rw [← this]
    rw [rangeModLt, ← List.map_take, List.take_range, min_eq_left (by omega)]
    rfl
  rcases mEqRange (fun k => modLt_4 d k) m with hA | ⟨j, e, m', hm', he⟩
  · obtain ⟨k, injRingHom⟩ : ∃ k, m.length = k := ⟨_, rfl⟩
    change m = rangeModLt d m.length at hA
    rw [injRingHom] at hA
    subst hA
    have existsDenCast : (rangeModLt d k).length = k := by simp [rangeModLt]
    by_cases hdvd : (d + 2) ∣ k
    · obtain ⟨q, rfl⟩ := hdvd
      exact absurd (by rw [addIdentity_1039]; exact Subgroup.npow_mem_zpowers _ q) hh
    · obtain ⟨sumMemSubmodule_2, hrestImpl⟩ := modLtIdentity d k x₁.length (by omega)
      have hsplit : x₁ ++ y₂ = rangeModLt d k ++ modLt_4 d k :: (sumMemSubmodule_2 ++ y₂) := by
        rw [hk, hrestImpl]; simp
      have submoduleInProof_281 := aMemB (rangeModLt d k) (modLt_4 d k :: (sumMemSubmodule_2 ++ y₂)) [] (hsplit ▸ hred) (by simpa using hm)
        (by simp)
      rw [List.append_nil] at submoduleInProof_281
      rw [hsplit, submoduleInProof_281]
      exact polynomialIdentityEqOne_3 _ (fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0))
  · change m = rangeModLt d j ++ e :: m' at hm'
    have hj : j < x₁.length := by
      have := congrArg List.length hm'
      simp [rangeModLt] at this
      omega
    obtain ⟨sumMemSubmodule_2, hrestImpl⟩ := modLtIdentity d j x₁.length hj
    have hsplit : x₁ ++ y₂ = rangeModLt d j ++ modLt_4 d j :: (sumMemSubmodule_2 ++ y₂) := by
      rw [hk, hrestImpl]; simp
    have hr : ∀ a, (rangeModLt d j).getLast? = some a → e ≠ a := by
      intro a ha hSingleIdentityDivisibility
      have := (List.isChain_append.1 (hm' ▸ hm : KillingFormToSubmoduleCondition (rangeModLt d j ++ e :: m'))).2.2 a ha e (by simp)
      exact this hSingleIdentityDivisibility.symm
    rw [hsplit, hm', aMemB _ _ _ (hsplit ▸ hred) (hm' ▸ hm) (by
      intro a ha; simp only [List.head?_cons, Option.some.injEq] at ha ⊢; rw [← ha]; exact fun h => he (Option.some.inj h))]
    exact polynomialIdentityEqOne_7 j e he hr

end Arithmetic.MilnorWood.Order

import P.MilnorWoodMethod.BoundedCocycles.BirationalData

namespace Arithmetic.MilnorWood.Order

variable {d : ℕ}

private lemma polynomialIdentityIdentity_93 (a b : Fin d) :
    polynomialIdentity_2 (some a) (some b) = if (a : ℕ) < b then 1 else if (b : ℕ) < a then -1 else 0 := by
  simp only [polynomialIdentity_2]
  split_ifs with h₁ h₂
  · exact Int.sign_eq_one_of_pos (by omega)
  · exact Int.sign_eq_neg_one_of_neg (by omega)
  · have h : ((b : ℕ) : ℤ) - (a : ℕ) = 0 := by omega
    rw [h]
    rfl

private lemma polynomialIdentityEqZero_4 (y : Option (Fin d)) : polynomialIdentity_2 none y = 0 := rfl

private lemma polynomialIdentityEqZero_8 (x : Option (Fin d)) : polynomialIdentity_2 x none = 0 := by
  cases x <;> rfl

private lemma polynomialIdentityIdentity_59 (x y z : Option (Fin d))
    (hxy : ∀ c ∈ x, ∀ a ∈ y, c ≠ a) (hxz : ∀ c ∈ x, ∀ b ∈ z, c ≠ b)
    (hyz : ∀ a ∈ y, ∀ b ∈ z, a ≠ b) (hYDistinct : y ≠ none ∨ z ≠ none)
    (hx : x ≠ none ∨ (y ≠ none ∧ z ≠ none)) :
    polynomialIdentity_2 x y + polynomialIdentity_2 y z - polynomialIdentity_2 x z = 1 ∨ polynomialIdentity_2 x y + polynomialIdentity_2 y z - polynomialIdentity_2 x z = -1 := by
  have hvalImpl : ∀ p q : Fin d, p ≠ q → (p : ℕ) ≠ q := fun p q h h' => h (Fin.ext h')
  rcases x with _ | c <;> rcases y with _ | a <;> rcases z with _ | b
  · simp at hYDistinct
  · simp at hx
  · simp at hx
  · have := hvalImpl a b (hyz a rfl b rfl)
    simp only [polynomialIdentityEqZero_4, polynomialIdentityIdentity_93]
    split_ifs <;> omega
  · simp at hYDistinct
  · have := hvalImpl c b (hxz c rfl b rfl)
    simp only [polynomialIdentityEqZero_4, polynomialIdentityEqZero_8, polynomialIdentityIdentity_93]
    split_ifs <;> omega
  · have := hvalImpl c a (hxy c rfl a rfl)
    simp only [polynomialIdentityEqZero_8, polynomialIdentityIdentity_93]
    split_ifs <;> omega
  · have := hvalImpl a b (hyz a rfl b rfl)
    have := hvalImpl c b (hxz c rfl b rfl)
    have := hvalImpl c a (hxy c rfl a rfl)
    simp only [polynomialIdentityIdentity_93]
    split_ifs <;> omega

private lemma polynomialIdentityEqOne_6 (x z : Option (Fin d)) (a : Fin d)
    (hxa : ∀ c ∈ x, (a : ℕ) = c + 1) (hx0 : x = none → (a : ℕ) = 0) (hza : z ≠ some a)
    (hxz : ∀ c ∈ x, ∀ b ∈ z, c ≠ b) (hz : x = none → z ≠ none) :
    polynomialIdentity_2 x (some a) + polynomialIdentity_2 (some a) z - polynomialIdentity_2 x z = 1 := by
  have hvalImpl : ∀ p q : Fin d, p ≠ q → (p : ℕ) ≠ q := fun p q h h' => h (Fin.ext h')
  rcases x with _ | c <;> rcases z with _ | b
  · exact absurd rfl (hz rfl)
  · have h0 := hx0 rfl
    have := hvalImpl b a fun h => hza (h ▸ rfl)
    simp only [polynomialIdentityEqZero_4, polynomialIdentityIdentity_93]
    split_ifs <;> omega
  · have := hxa c rfl
    simp only [polynomialIdentityEqZero_8, polynomialIdentityIdentity_93]
    split_ifs <;> omega
  · have := hxa c rfl
    have := hvalImpl b a fun h => hza (h ▸ rfl)
    have := hvalImpl c b (hxz c rfl b rfl)
    simp only [polynomialIdentityIdentity_93]
    split_ifs <;> omega

private lemma oneIdentity_66 : matrixNeNatAbs ([] : List (Fin d)) = 1 := by
  simp [matrixNeNatAbs]

private lemma aDistinct_8 {u v : List (Fin d)} (h : KillingFormToSubmoduleCondition (u ++ v)) :
    ∀ c ∈ u.getLast?, ∀ a ∈ v.head?, c ≠ a :=
  (List.isChain_append.1 h).2.2

private lemma finRangeEqAdd (n : ℕ) :
    (List.finRange n).IsChain fun a b : Fin n => (b : ℕ) = a + 1 :=
  List.isChain_iff_getElem.2 fun i h => by simp

private lemma finRangeInProof_3 (n : ℕ) : KillingFormToSubmoduleCondition (List.finRange n) :=
  (finRangeEqAdd n).imp fun a b h hab => by subst hab; omega

private lemma univFinRange (n : ℕ) : cardLeAdd (d := n) Finset.univ = matrixNeNatAbs (List.finRange n) := by
  simp [cardLeAdd]

private lemma finRangeEqLast (n : ℕ) :
    (List.finRange (n + 1)).getLast? = some (Fin.last n) := by
  simp [List.getLast?_eq_getElem?, Fin.ext_iff]

private lemma finRangeIdentity_3 (n : ℕ) : (List.finRange (n + 1)).head? = some 0 := by
  simp [List.finRange_succ]

theorem hsplitHl : ArithmeticOrderCondition_8 := by
  intro hN hB hC d
  obtain ⟨-, -, hinv, hsplit, hMvPolynomial_13⟩ := hB (d + 2)
  refine ⟨hinv, ?_, ?_, fun g _ h hh => hC d g h hh⟩
  · intro g h hg hh hgh
    obtain ⟨l, hl, rfl⟩ := (hN (d + 2) g).exists
    obtain ⟨l', hl', rfl⟩ := (hN (d + 2) h).exists
    obtain ⟨u, v, w, rfl, rfl, hvw⟩ := hsplit l l'
    rw [hMvPolynomial_13 u v w hl hl' hvw]
    refine polynomialIdentityIdentity_59 _ _ _ (aDistinct_8 hl)
      (aDistinct_8 hl') (fun a ha b hb hab => hvw a ha (hab ▸ hb)) ?_ ?_
    · by_contra hcon
      simp only [ne_eq, List.head?_eq_none_iff, not_not, not_or] at hcon
      obtain ⟨rfl, rfl⟩ := hcon
      exact hgh rfl
    · by_contra hcon
      simp only [ne_eq, List.getLast?_eq_none_iff, List.head?_eq_none_iff, not_or, not_and,
        not_not] at hcon
      obtain ⟨rfl, hcon⟩ := hcon
      by_cases hvImpl : v = []
      · subst hvImpl
        exact hg (by simp [oneIdentity_66])
      · exact hh (by simp [hcon hvImpl, oneIdentity_66])
  · intro g hg hgd
    obtain ⟨l, hl, rfl⟩ := (hN (d + 2) g).exists
    rw [univFinRange] at hgd ⊢
    obtain ⟨u, v, w, huv, rfl, hvw⟩ := hsplit (List.finRange (d + 2)) l
    have hred := finRangeInProof_3 (d + 2)
    rw [huv] at hred hgd ⊢
    rw [hMvPolynomial_13 u v w hred hl hvw]
    have hsucc := finRangeEqAdd (d + 2)
    rw [huv] at hsucc
    have hIsChainAppendIdentity := (List.isChain_append.1 hsucc).2.2
    rcases v with _ | ⟨a, v⟩
    · rw [List.append_nil] at huv hgd
      have hlast : u.getLast? = some (Fin.last (d + 1)) := by rw [← huv, finRangeEqLast]
      have hw : w ≠ [] := by
        rintro rfl
        exact hgd (by simp)
      obtain ⟨b, w, rfl⟩ := List.exists_cons_of_ne_nil hw
      have hb := aDistinct_8 hl _ hlast b rfl
      rw [hlast]
      simp only [List.head?_nil, List.head?_cons, polynomialIdentityEqZero_4, polynomialIdentityEqZero_8, polynomialIdentityIdentity_93,
        Fin.val_last, zero_add, zero_sub]
      have hb' : (b : ℕ) ≠ d + 1 := fun h => hb (Fin.ext (by simp [h]))
      have := b.isLt
      split_ifs <;> omega
    · refine polynomialIdentityEqOne_6 _ _ a (fun c hc => hIsChainAppendIdentity c hc a rfl) ?_ (hvw a rfl)
        (aDistinct_8 hl) ?_
      · intro hu
        rw [List.getLast?_eq_none_iff] at hu
        subst hu
        have h0 : (List.finRange (d + 2)).head? = some 0 := finRangeIdentity_3 (d + 1)
        rw [huv] at h0
        simp only [List.nil_append, List.head?_cons, Option.some.injEq] at h0
        simp [h0]
      · intro hu
        rw [List.getLast?_eq_none_iff] at hu
        subst hu
        rw [ne_eq, List.head?_eq_none_iff]
        rintro rfl
        exact hg (by simp [oneIdentity_66])

end Arithmetic.MilnorWood.Order

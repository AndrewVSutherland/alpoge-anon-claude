import P.MilnorWoodMethod.HurwitzSystems.CarryLiftFlatNormalFormData
import P.MilnorWoodMethod.HurwitzSystems.PowIdentity

namespace Arithmetic.MilnorWood.TranspositionSystems
open Arithmetic.MilnorWood.Order Arithmetic.MilnorWood.TranspositionSystems.BoundaryWalkTheory

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma colIdentity_22 {m : ℕ} {col : Fin (d + 2) → ℕ} {φ : MulAut (Order.DualNumberInProof (d + 2))}
    (hφ : GenColCondition col m φ) (a : Fin (d + 2)) (l : List (Fin (d + 2))) (hl : ∀ i ∈ l, col i = col a) :
    φ (matrixNeNatAbs l) = (cardLeAdd (elimEqMatrix col a) ^ m)⁻¹ * matrixNeNatAbs l * cardLeAdd (elimEqMatrix col a) ^ m := by
  induction l with
  | nil => simp [matrixNeNatAbs]
  | cons i l ih =>
    have hb : elimEqMatrix col i = elimEqMatrix col a := by
      unfold elimEqMatrix
      rw [hl i (by simp)]
    have hw : matrixNeNatAbs (i :: l) = gen i * matrixNeNatAbs l := by simp [matrixNeNatAbs]
    rw [hw, map_mul, hφ i, hb, ih fun j hj => hl j (by simp [hj])]
    group

omit [Fintype V] in
private lemma vIdentity_58 {e : Sym2 V} {v : V} (h : v ∉ e) : matrixGeneralLinearGroup e v = v := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [Sym2.mem_iff, not_or] at h
    exact Equiv.swap_apply_of_ne_of_ne h.1 h.2

private lemma genIdentity_37 (hW : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V) {m : ℕ} {col : Fin (d + 2) → ℕ}
    {φ : MulAut (Order.DualNumberInProof (d + 2))} (hm : (Fintype.card V).factorial ∣ m) (hφ : GenColCondition col m φ)
    (v : V) (i : Fin (d + 2)) : subalgebraMatrixInl ε v (φ (gen i)) = matrixGeneralLinearGroup (ε i) v := by
  rw [hφ i, mulIdentity_445 hW ε, mulIdentity_445 hW ε, powEqV hW ε m hm, powEqV_3 hW ε m hm,
    ((hW d V ε v).2.2.2.1 i).1]

private lemma genEqOne_5 (hW : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V) {m : ℕ} {col : Fin (d + 2) → ℕ}
    {φ : MulAut (Order.DualNumberInProof (d + 2))} (hm : (Fintype.card V).factorial ∣ m) (hφ : GenColCondition col m φ)
    (v : V) (i : Fin (d + 2)) (hvImpl : v ∉ ε i) : endInProof_2 ε v (φ (gen i)) = 1 := by
  have hg := (hW d V ε v).2.2.2.1 i
  simp only [hvImpl, ↓reduceIte, vIdentity_58 hvImpl] at hg
  have h1 := mulIdentity_382 hW ε v (cardLeAdd (elimEqMatrix col i) ^ m)⁻¹ (cardLeAdd (elimEqMatrix col i) ^ m)
  rw [inv_mul_cancel, oneIdentity_93 hW ε, powEqV hW ε m hm] at h1
  rw [hφ i, mulIdentity_382 hW ε, mulIdentity_382 hW ε, mulIdentity_445 hW ε, powEqV hW ε m hm, hg.1, hg.2,
    mul_one, h1]

private lemma nilConsEq_10 (hW : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V) {m : ℕ} {col : Fin (d + 2) → ℕ}
    {φ : MulAut (Order.DualNumberInProof (d + 2))} (hm : (Fintype.card V).factorial ∣ m) (hφ : GenColCondition col m φ)
    (v : V) (l : List (Fin (d + 2))) : subalgebraMatrixInl ε v (φ (matrixNeNatAbs l)) = (cardEqPos ε v l).1 := by
  induction l generalizing v with
  | nil => simp [matrixNeNatAbs, cardEqPos, vIdentity_25 hW ε]
  | cons i l ih =>
    have hw : matrixNeNatAbs (i :: l) = gen i * matrixNeNatAbs l := by simp [matrixNeNatAbs]
    rw [hw, map_mul, mulIdentity_445 hW ε, genIdentity_37 hW ε hm hφ, ih]
    by_cases hvImpl : v ∈ ε i
    · simp [cardEqPos, hvImpl]
    · simp [cardEqPos, hvImpl, vIdentity_58 hvImpl]

private lemma nilConsEq_6 (hW : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V) {m : ℕ}
    {col : Fin (d + 2) → ℕ} {φ : MulAut (Order.DualNumberInProof (d + 2))} (hm : (Fintype.card V).factorial ∣ m)
    (hφ : GenColCondition col m φ) (v : V) (l : List (Fin (d + 2))) :
    endInProof_2 ε v (φ (matrixNeNatAbs l)) = endInProof_2 ε v (φ (matrixNeNatAbs (cardEqPos ε v l).2)) := by
  induction l generalizing v with
  | nil => simp [cardEqPos]
  | cons i l ih =>
    have hw : ∀ l' : List (Fin (d + 2)), matrixNeNatAbs (i :: l') = gen i * matrixNeNatAbs l' := fun l' => by simp [matrixNeNatAbs]
    rw [hw, map_mul, mulIdentity_382 hW ε, genIdentity_37 hW ε hm hφ, ih]
    by_cases hvImpl : v ∈ ε i
    · simp only [cardEqPos, hvImpl, ↓reduceIte]
      rw [hw, map_mul, mulIdentity_382 hW ε, genIdentity_37 hW ε hm hφ]
    · simp only [cardEqPos, hvImpl, ↓reduceIte]
      rw [genEqOne_5 hW ε hm hφ v i hvImpl, one_mul, vIdentity_58 hvImpl]

private lemma gIdentity_7 (hN : MvPolynomialHouseExpHouseData) (g : Order.DualNumberInProof (d + 2)) : KillingFormToSubmoduleCondition (existsNumberFieldFinrank g) ∧ matrixNeNatAbs (existsNumberFieldFinrank g) = g :=
  Classical.epsilon_spec (p := fun l => KillingFormToSubmoduleCondition l ∧ matrixNeNatAbs l = g) (hN _ g).exists

private lemma polynomialIdentityEqSign {col : Fin (d + 2) → ℕ} (hcol : Monotone col) {a b : Fin (d + 2)}
    (h : col a ≠ col b) : polynomialIdentity_2 (some a) (some b) = Int.sign ((col b : ℤ) - col a) := by
  simp only [polynomialIdentity_2]
  rcases lt_trichotomy a b with hab | hab | hab
  · have h1 : col a < col b := lt_of_le_of_ne (hcol hab.le) h
    have h2 : (a : ℕ) < (b : ℕ) := hab
    rw [Int.sign_eq_one_of_pos (by omega), Int.sign_eq_one_of_pos (by omega)]
  · exact absurd (congrArg col hab) h
  · have h1 : col b < col a := lt_of_le_of_ne (hcol hab.le) (Ne.symm h)
    have h2 : (b : ℕ) < (a : ℕ) := hab
    rw [Int.sign_eq_neg_one_of_neg (by omega), Int.sign_eq_neg_one_of_neg (by omega)]

private lemma polynomialIdentityEqZero_4 (y : Option (Fin (d + 2))) : polynomialIdentity_2 none y = 0 := rfl

private lemma polynomialIdentityEqZero_8 (x : Option (Fin (d + 2))) : polynomialIdentity_2 x none = 0 := by
  cases x <;> rfl

private lemma addEqOne_35 : matrixNeNatAbs ([] : List (Fin (d + 2))) = 1 := by simp [matrixNeNatAbs]

private lemma mulIdentity_1557 (l₁ l₂ : List (Fin (d + 2))) : matrixNeNatAbs (l₁ ++ l₂) = matrixNeNatAbs l₁ * matrixNeNatAbs l₂ := by
  simp [matrixNeNatAbs]

private lemma isChainNil_2 : KillingFormToSubmoduleCondition ([] : List (Fin (d + 2))) := List.IsChain.nil

private lemma kIdentity_2 (hN : MvPolynomialHouseExpHouseData) {l : List (Fin (d + 2))} (hl : KillingFormToSubmoduleCondition l) : existsNumberFieldFinrank (matrixNeNatAbs l) = l :=
  (hN _ (matrixNeNatAbs l)).unique (gIdentity_7 hN (matrixNeNatAbs l)) ⟨hl, rfl⟩

private lemma toFinsetMembership (S : Finset (Fin (d + 2))) :
    ∀ l : List (Fin (d + 2)), (∀ i ∈ l, i ∈ S) → matrixNeNatAbs l ∈ intermediateFieldGt S
  | [], _ => by rw [addEqOne_35]; exact one_mem _
  | i :: l, h => by
    have : matrixNeNatAbs (i :: l) = gen i * matrixNeNatAbs l := by simp [matrixNeNatAbs]
    rw [this]
    exact mul_mem (Subgroup.subset_closure ⟨i, h i (by simp), rfl⟩)
      (toFinsetMembership S l fun j hj => h j (by simp [hj]))

omit [Fintype V] in
private lemma consAppendEq (ε : Fin (d + 2) → Sym2 V) (l₁ l₂ : List (Fin (d + 2))) (v : V) :
    cardEqPos ε v (l₁ ++ l₂) =
      ((cardEqPos ε (cardEqPos ε v l₁).1 l₂).1, (cardEqPos ε v l₁).2 ++ (cardEqPos ε (cardEqPos ε v l₁).1 l₂).2) := by
  induction l₁ generalizing v with
  | nil => simp [cardEqPos]
  | cons i l ih =>
    simp only [List.cons_append, cardEqPos]
    split_ifs <;> simp [ih]

omit [Fintype V] in
private lemma sublistInProof (ε : Fin (d + 2) → Sym2 V) :
    ∀ (l : List (Fin (d + 2))) (v : V), List.Sublist (cardEqPos ε v l).2 l
  | [], v => by simp [cardEqPos]
  | i :: l, v => by
    simp only [cardEqPos]
    split_ifs
    · exact (sublistInProof ε l _).cons_cons i
    · exact (sublistInProof ε l _).cons i

omit [Fintype V] in
private lemma dsimpSublistEq (ε : Fin (d + 2) → Sym2 V) (l₁ l₂ : List (Fin (d + 2))) (v : V)
    (h : (cardEqPos ε v (l₁ ++ l₂)).2 = l₁ ++ l₂) :
    (cardEqPos ε v l₁).2 = l₁ ∧ (cardEqPos ε (cardEqPos ε v l₁).1 l₂).2 = l₂ := by
  rw [consAppendEq] at h
  dsimp only at h
  have s₁ := (sublistInProof ε l₁ v).length_le
  have s₂ := (sublistInProof ε l₂ (cardEqPos ε v l₁).1).length_le
  have hl := congrArg List.length h
  simp only [List.length_append] at hl
  have e₁ : (cardEqPos ε v l₁).2.length = l₁.length := by omega
  exact ⟨(sublistInProof ε l₁ v).eq_of_length e₁,
    (sublistInProof ε l₂ _).eq_of_length (by omega)⟩

private lemma dropWhileEqFalse {α : Type} (p : α → Bool) :
    ∀ (l : List α), ∀ x ∈ (l.dropWhile p).head?, p x = false
  | [] => by simp
  | b :: l => by
    intro x hx
    by_cases hb : p b = true
    · rw [List.dropWhile_cons_of_pos hb] at hx
      exact dropWhileEqFalse p l x hx
    · rw [List.dropWhile_cons_of_neg hb] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx
      simpa using hb

private lemma cardIdentityIdentity_17 (hB : AnalyticOnNhdSubfieldCondition) {col : Fin (d + 2) → ℕ} (hcol : Monotone col)
    (p X Y : List (Fin (d + 2))) (hX : KillingFormToSubmoduleCondition (p ++ X)) (hY : KillingFormToSubmoduleCondition (p ++ Y)) (x y : Fin (d + 2))
    (hx : X.head? = some x) (hy : Y.head? = some y) (hxy : col x = col y)
    (hp : ∀ l ∈ p.getLast?, col l ≠ col x) :
    cardIdentity_7 epsilonInProof (matrixNeNatAbs (p ++ X)) (matrixNeNatAbs (p ++ Y)) = cardIdentity_7 epsilonInProof (matrixNeNatAbs X) (matrixNeNatAbs Y) := by
  obtain ⟨s, x', y', rfl, rfl, hNeInProof⟩ := (hB (d + 2)).2.2.2.1 X Y
  have F := (hB (d + 2)).2.2.2.2
  rw [← List.append_assoc, ← List.append_assoc,
    F (p ++ s) x' y' (by simpa [List.append_assoc] using hX) (by simpa [List.append_assoc] using hY) hNeInProof,
    F s x' y' hX.right_of_append hY.right_of_append hNeInProof]
  by_cases hs : s = []
  · subst hs
    simp only [List.nil_append] at hx hy
    rw [List.append_nil, List.getLast?_nil, hx, hy, polynomialIdentityEqZero_4, polynomialIdentityEqZero_4]
    rcases hl : p.getLast? with _ | l
    · rw [polynomialIdentityEqZero_4, polynomialIdentityEqZero_4]
    · have hLogLeLx : col l ≠ col x := hp l hl
      have hLogBound_51 : col l ≠ col y := by rw [← hxy]; exact hLogLeLx
      have e : polynomialIdentity_2 (some l) (some x) = polynomialIdentity_2 (some l) (some y) := by
        rw [polynomialIdentityEqSign hcol hLogLeLx, polynomialIdentityEqSign hcol hLogBound_51, hxy]
      rw [e]
      ring
  · rw [List.getLast?_append_of_ne_nil _ hs]

private lemma cardIdentityIdentity_16 (hB : AnalyticOnNhdSubfieldCondition) {col : Fin (d + 2) → ℕ} (hcol : Monotone col)
    (A B X Y : List (Fin (d + 2))) (k : ℕ) (modInProof : KillingFormToSubmoduleCondition (A ++ X)) (matrixInProof_88 : KillingFormToSubmoduleCondition (B ++ Y))
    (hA : ∀ i ∈ A, col i = k) (hB' : ∀ i ∈ B, col i = k) (hX : ∀ x ∈ X.head?, col x ≠ k)
    (hY : ∀ y ∈ Y.head?, col y ≠ k) (hADistinct_2 : A ≠ []) (hBDistinct : B ≠ []) (hAB : A ≠ B) :
    cardIdentity_7 epsilonInProof (matrixNeNatAbs (A ++ X)) (matrixNeNatAbs (B ++ Y)) = cardIdentity_7 epsilonInProof (matrixNeNatAbs A) (matrixNeNatAbs B) := by
  obtain ⟨s, x', y', rfl, rfl, hNeInProof⟩ := (hB (d + 2)).2.2.2.1 A B
  have F := (hB (d + 2)).2.2.2.2
  have hlast : ∀ l ∈ s.getLast?, col l = k := fun l hl =>
    hA l (List.mem_append_left _ (List.mem_of_getLast? hl))
  rcases x' with _ | ⟨a, x''⟩ <;> rcases y' with _ | ⟨b, y''⟩
  · exact absurd rfl hAB
  · obtain ⟨l, hl⟩ : ∃ l, s.getLast? = some l := by
      rcases h : s.getLast? with _ | l
      · exact absurd (by simpa using List.getLast?_eq_none_iff.1 h) hADistinct_2
      · exact ⟨l, rfl⟩
    have hlk := hlast l hl
    have hbkImpl := hB' b (by simp)
    have G := F s [] (b :: y'') modInProof.left_of_append matrixInProof_88.left_of_append (by simp)
    have H := F s X (b :: (y'' ++ Y)) (by simpa using modInProof) (by simpa [List.append_assoc] using matrixInProof_88)
      (fun x hx h => by
        simp only [List.head?_cons, Option.some.injEq] at h
        subst h
        exact hX b hx hbkImpl)
    rw [List.append_nil] at G modInProof ⊢
    rw [List.append_assoc, List.cons_append, H, G, hl]
    simp only [List.head?_cons, List.head?_nil, polynomialIdentityEqZero_4, polynomialIdentityEqZero_8]
    rcases hxh : X.head? with _ | x
    · rw [polynomialIdentityEqZero_4, polynomialIdentityEqZero_8]
    · have hxk := hX x hxh
      have e : polynomialIdentity_2 (some l) (some x) + polynomialIdentity_2 (some x) (some b) = 0 := by
        rw [polynomialIdentityEqSign hcol (by omega : col l ≠ col x), polynomialIdentityEqSign hcol (by omega : col x ≠ col b),
          hlk, hbkImpl, show ((k : ℤ) - col x) = -((col x : ℤ) - k) by ring, Int.sign_neg]
        ring
      omega
  · obtain ⟨l, hl⟩ : ∃ l, s.getLast? = some l := by
      rcases h : s.getLast? with _ | l
      · exact absurd (by simpa using List.getLast?_eq_none_iff.1 h) hBDistinct
      · exact ⟨l, rfl⟩
    have hlk := hlast l hl
    have hak := hA a (by simp)
    have G := F s (a :: x'') [] modInProof.left_of_append matrixInProof_88.left_of_append (by simp)
    have H := F s (a :: (x'' ++ X)) Y (by simpa [List.append_assoc] using modInProof) (by simpa using matrixInProof_88)
      (fun x hx h => by
        simp only [List.head?_cons, Option.some.injEq] at hx
        subst hx
        exact hY a h hak)
    rw [List.append_nil] at G matrixInProof_88 ⊢
    rw [List.append_assoc, List.cons_append, H, G, hl]
    simp only [List.head?_cons, List.head?_nil, polynomialIdentityEqZero_8]
    rcases hyh : Y.head? with _ | y
    · rw [polynomialIdentityEqZero_8, polynomialIdentityEqZero_8]
    · have hyk := hY y hyh
      have e : polynomialIdentity_2 (some a) (some y) = polynomialIdentity_2 (some l) (some y) := by
        rw [polynomialIdentityEqSign hcol (by omega : col a ≠ col y), polynomialIdentityEqSign hcol (by omega : col l ≠ col y),
          hlk, hak]
      rw [e]
      ring
  · rw [List.append_assoc, List.append_assoc, List.cons_append, List.cons_append,
      F s (a :: (x'' ++ X)) (b :: (y'' ++ Y)) (by simpa [List.append_assoc] using modInProof)
        (by simpa [List.append_assoc] using matrixInProof_88) (by simpa using hNeInProof),
      F s (a :: x'') (b :: y'') modInProof.left_of_append matrixInProof_88.left_of_append (by simpa using hNeInProof)]
    simp

private lemma colIdentity_25 (hN : MvPolynomialHouseExpHouseData) (hB : AnalyticOnNhdSubfieldCondition) (hC : EpsilonUnivCondition) (hW : ForAllDataGenCondition) (pderivInProof_11 : MvPolynomialReflMoveIntegerCases)
    (ε : Fin (d + 2) → Sym2 V) {m : ℕ} {col : Fin (d + 2) → ℕ} {φ : MulAut (Order.DualNumberInProof (d + 2))}
    (hm : (Fintype.card V).factorial ∣ m) (hcol : Monotone col) (hφ : GenColCondition col m φ) :
    ∀ (n : ℕ) (K : List (Fin (d + 2))) (v : V), K.length ≤ n → KillingFormToSubmoduleCondition K → (cardEqPos ε v K).2 = K →
      (endInProof_2 ε v (φ (matrixNeNatAbs K)) = matrixNeNatAbs K ∨ cardIdentity_7 epsilonInProof (matrixNeNatAbs K) (endInProof_2 ε v (φ (matrixNeNatAbs K))) = 1) ∧
      ∀ a, K.head? = some a → ∃ b, (existsNumberFieldFinrank (endInProof_2 ε v (φ (matrixNeNatAbs K)))).head? = some b ∧ col b = col a := by
  intro n
  induction n with
  | zero =>
    intro K v hlen _ _
    have hK : K = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hK
    refine ⟨Or.inl ?_, by simp⟩
    rw [addEqOne_35, map_one, oneIdentity_93 hW]
  | succ n ih =>
    intro K v hlen hred hLeadDistinct
    rcases K with _ | ⟨a, K'⟩
    · refine ⟨Or.inl ?_, by simp⟩
      rw [addEqOne_35, map_one, oneIdentity_93 hW]
    set p : Fin (d + 2) → Bool := fun i => decide (col i = col a) with hp
    set r := a :: K'.takeWhile p with hr
    set X := K'.dropWhile p with hAlgebraMapEqEval
    set S := elimEqMatrix col a with hS
    have hAppendAssoc_6 : a :: K' = r ++ X := by simp [r, X]
    have hColIdentity_8 : ∀ i ∈ r, col i = col a := by
      intro i hi
      rcases List.mem_cons.1 hi with h | h
      · rw [h]
      · simpa [p] using List.mem_takeWhile_imp h
    have hAppendAssoc_8 : ∀ i ∈ r, i ∈ S := fun i hi => by simp [S, elimEqMatrix, hColIdentity_8 i hi]
    have hRNeConsNeNil : r ≠ [] := List.cons_ne_nil _ _
    have hColDistinct_2 : ∀ x ∈ X.head?, col x ≠ col a := fun x hx => by
      simpa [p] using dropWhileEqFalse p K' x hx
    have hByIdentity_611 : X.length ≤ n := by
      have : X.length ≤ K'.length := (List.dropWhile_suffix p).length_le
      simp only [List.length_cons] at hlen
      omega
    rw [hAppendAssoc_6] at hred hLeadDistinct ⊢
    have hLeftOfAppendIdentity : KillingFormToSubmoduleCondition r := hred.left_of_append
    have hRightOfAppendIdentity : KillingFormToSubmoduleCondition X := hred.right_of_append
    obtain ⟨hAppendAssoc_9, hAppendAssoc_10⟩ := dsimpSublistEq ε r X v hLeadDistinct
    set u₁ := (cardEqPos ε v r).1 with hu₁
    have hAppendAssoc_7 : endInProof_2 ε v (matrixNeNatAbs r) = matrixNeNatAbs r := by
      rw [((hW d V ε v).1 r).2, hAppendAssoc_9]
    set c := cardLeAdd S ^ m with hc
    have htwImpl : φ (matrixNeNatAbs r) = c⁻¹ * matrixNeNatAbs r * c := colIdentity_22 hφ a r hColIdentity_8
    have hsplit : endInProof_2 ε v (φ (matrixNeNatAbs (r ++ X))) = endInProof_2 ε v (c⁻¹ * matrixNeNatAbs r * c) * endInProof_2 ε u₁ (φ (matrixNeNatAbs X)) := by
      rw [mulIdentity_1557, map_mul, mulIdentity_382 hW, nilConsEq_10 hW ε hm hφ, htwImpl]
    have hr_sub : matrixNeNatAbs r ∈ intermediateFieldGt S := toFinsetMembership S r hAppendAssoc_8
    have SubringEqvCondition := powIdentity_411 hC hW pderivInProof_11 ε m hm S v (matrixNeNatAbs r) hr_sub
    rw [hAppendAssoc_7] at SubringEqvCondition
    set R' := endInProof_2 ε v (c⁻¹ * matrixNeNatAbs r * c) with hR'
    have hMulIdentity_326 : c⁻¹ * matrixNeNatAbs r * c ∈ intermediateFieldGt S :=
      mul_mem (mul_mem (inv_mem (pow_mem (unfoldSubgroupMem S) m)) hr_sub) (pow_mem (unfoldSubgroupMem S) m)
    have hAppendAssoc : R' ∈ intermediateFieldGt S := (((hW d V ε v).2.2.2.2 _).2.2.2.2.2 S hMulIdentity_326).1
    have hAppendAssoc_3 : ∀ i ∈ existsNumberFieldFinrank R', i ∈ S := (((hW d V ε v).2.2.2.2 R').2.2.2.2.2 S hAppendAssoc).2
    have hColIdentity_9 : ∀ i ∈ existsNumberFieldFinrank R', col i = col a := fun i hi => by
      simpa [S, elimEqMatrix] using hAppendAssoc_3 i hi
    obtain ⟨IH1, IH2⟩ := ih X u₁ hByIdentity_611 hRightOfAppendIdentity hAppendAssoc_10
    set Y' := endInProof_2 ε u₁ (φ (matrixNeNatAbs X)) with hY'
    have lastInProof_6 := gIdentity_7 hN R'
    have logInProof_161 := gIdentity_7 hN Y'
    have hAppendAssoc_4 : matrixNeNatAbs r ≠ 1 := by
      intro h
      have := (hN _ (1 : Order.DualNumberInProof (d + 2))).unique ⟨hLeftOfAppendIdentity, h⟩ ⟨isChainNil_2, addEqOne_35⟩
      exact hRNeConsNeNil this
    have hAppendAssoc_2 : R' ≠ 1 := by
      rcases SubringEqvCondition with h | h
      · rw [h]; exact hAppendAssoc_4
      · exact (aDistinct_7 hC _ _ h).2
    have hAppendAssoc_5 : existsNumberFieldFinrank R' ≠ [] := by
      intro h
      apply hAppendAssoc_2
      rw [← lastInProof_6.2, h, addEqOne_35]
    have hColDistinct : ∀ y ∈ (existsNumberFieldFinrank Y').head?, col y ≠ col a := by
      intro y hy
      rcases hXe : X with _ | ⟨x, t⟩
      · exfalso
        have hHahnSeriesIdentity : Y' = 1 := by
          rcases IH1 with h | h
          · rw [h, hXe, addEqOne_35]
          · rw [hXe, addEqOne_35] at h
            exact absurd rfl (aDistinct_7 hC _ _ h).1
        rw [hHahnSeriesIdentity, show (1 : Order.DualNumberInProof (d + 2)) = matrixNeNatAbs [] from addEqOne_35.symm, kIdentity_2 hN isChainNil_2] at hy
        simp at hy
      · obtain ⟨b, hb, hbx⟩ := IH2 x (by rw [hXe]; rfl)
        rw [hb] at hy
        simp only [Option.mem_def, Option.some.injEq] at hy
        subst hy
        rw [hbx]
        exact hColDistinct_2 x (by rw [hXe]; rfl)
    have hByIdentity_852 : KillingFormToSubmoduleCondition (existsNumberFieldFinrank R' ++ existsNumberFieldFinrank Y') := by
      refine List.IsChain.append lastInProof_6.1 logInProof_161.1 ?_
      intro x hx y hy hxy
      subst hxy
      exact hColDistinct x hy (hColIdentity_9 x (List.mem_of_getLast? hx))
    have hnew : endInProof_2 ε v (φ (matrixNeNatAbs (r ++ X))) = matrixNeNatAbs (existsNumberFieldFinrank R' ++ existsNumberFieldFinrank Y') := by
      rw [hsplit, mulIdentity_1557, lastInProof_6.2, logInProof_161.2]
    rw [hnew, kIdentity_2 hN hByIdentity_852]
    refine ⟨?_, ?_⟩
    · rcases SubringEqvCondition with h | h
      · have sqrtCard_3 : existsNumberFieldFinrank R' = r := by rw [h, kIdentity_2 hN hLeftOfAppendIdentity]
        rw [sqrtCard_3]
        rcases IH1 with h' | h'
        · left
          rw [h', kIdentity_2 hN hRightOfAppendIdentity]
        · right
          have hXne : X ≠ [] := by
            intro hClosedBallMembership
            rw [hClosedBallMembership, addEqOne_35] at         h'
            exact (aDistinct_7                   hC _ _ h').1 rfl
          obtain ⟨x, t, hXe⟩ := List.exists_cons_of_ne_nil hXne
          obtain ⟨b, hb, hbx⟩ := IH2         x (by rw [hXe]; rfl)
          rw [cardIdentityIdentity_17 hB hcol                r X (existsNumberFieldFinrank Y') hred (by rw [← sqrtCard_3]; exact hByIdentity_852) x b
            (by rw [hXe]; rfl) hb hbx.symm,  logInProof_161.2]
          · exact h'
          · intro l hl
            rw [hColIdentity_8 l (List.mem_of_getLast? hl)]
            exact fun e => hColDistinct_2 x         (by rw [hXe]; rfl) e.symm
      · right
        have hNeInProof : r ≠ existsNumberFieldFinrank R' := by
          intro e
          rw [← lastInProof_6.2, ← e] at h
          have h0 := (hC d).inv 1
          rw [inv_one] at h0
          simp only [cardIdentity_7, inv_mul_cancel] at h
          omega
        rw [cardIdentityIdentity_16 hB hcol r (existsNumberFieldFinrank R') X (existsNumberFieldFinrank Y') (col a) hred hByIdentity_852 hColIdentity_8 hColIdentity_9 hColDistinct_2
          hColDistinct hRNeConsNeNil hAppendAssoc_5 hNeInProof, lastInProof_6.2]
        exact h
    · intro a' ha'
      rw [hr, List.cons_append, List.head?_cons, Option.some.injEq] at ha'
      subst ha'
      obtain ⟨b, t, hb⟩ := List.exists_cons_of_ne_nil hAppendAssoc_5
      refine ⟨b, by rw [hb]; rfl, hColIdentity_9 b (by rw [hb]; simp)⟩


theorem colGIdentity : ArithmeticCondition_426 := by
  intro hN hB hC hW pderivInProof_11 d V _ _ ε m col φ hm hcol hφ v g
  have hK := gIdentity_7 hN (endInProof_2 ε v g)
  have hLeadDistinct : (cardEqPos ε v (existsNumberFieldFinrank (endInProof_2 ε v g))).2 = existsNumberFieldFinrank (endInProof_2 ε v g) := ((hW d V ε v).2.2.2.2 g).2.2.2.1
  have hg : endInProof_2 ε v (φ g) = endInProof_2 ε v (φ (matrixNeNatAbs (existsNumberFieldFinrank (endInProof_2 ε v g)))) := by
    conv_lhs => rw [← (gIdentity_7 hN g).2]
    rw [nilConsEq_6 hW ε hm hφ v, hK.2, ← ((hW d V ε v).1 (existsNumberFieldFinrank g)).2, (gIdentity_7 hN g).2]
  have key := (colIdentity_25 hN hB hC hW pderivInProof_11 ε hm hcol hφ _ _ v le_rfl hK.1 hLeadDistinct).1
  rw [hK.2] at hg key
  rw [← hg] at key
  refine ⟨?_, key⟩
  rcases key with h | h
  · rw [h]
  · obtain ⟨h1, h2⟩ := aDistinct_7 hC _ _ h
    exact ⟨fun h' => absurd h' h2, fun h' => absurd h' h1⟩

end Arithmetic.MilnorWood.TranspositionSystems

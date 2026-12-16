import P.MilnorWoodMethod.BoundedCocycles.BirationalData

namespace Arithmetic.MilnorWood.Order

variable {d : ℕ}

private lemma genEqOrder (x : Fin d) : gen x * gen x = 1 := by
  show PresentedGroup.mk _ (FreeGroup.of x) * PresentedGroup.mk _ (FreeGroup.of x) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨x, rfl⟩

private lemma genEqG (x : Fin d) (g : DualNumberInProof d) : gen x * (gen x * g) = g := by
  rw [← mul_assoc, genEqOrder, one_mul]

private lemma oneIdentity_66 : matrixNeNatAbs ([] : List (Fin d)) = 1 := by simp [matrixNeNatAbs]

private lemma genIdentity_3 (x : Fin d) (l : List (Fin d)) : matrixNeNatAbs (x :: l) = gen x * matrixNeNatAbs l := by
  simp [matrixNeNatAbs]

private lemma mulIdentity_80 (l m : List (Fin d)) : matrixNeNatAbs (l ++ m) = matrixNeNatAbs l * matrixNeNatAbs m := by
  simp [matrixNeNatAbs]

private lemma polynomialIdentityIdentity_24 (x : Fin d) (l : List (Fin d)) :
    toFunInvFun (x :: l) = polynomialIdentity_2 (some x) l.head? + toFunInvFun l := by
  cases l <;> rfl

private lemma polynomialIdentityIdentity_96 (x y : Fin d) : polynomialIdentity_2 (some x) (some y) =
    if (x : ℕ) < y then 1 else if (y : ℕ) < x then -1 else 0 := by
  show Int.sign (((y : ℕ) : ℤ) - (x : ℕ)) = _
  split_ifs with h1 h2
  · exact Int.sign_eq_one_of_pos (by omega)
  · exact Int.sign_eq_neg_one_of_neg (by omega)
  · have h : ((y : ℕ) : ℤ) - (x : ℕ) = 0 := by omega
    rw [h]
    rfl

private lemma polynomialIdentityIdentity_43 {a b x y z : Fin d} (hab : (b : ℕ) = a + 1) (hxa : x ≠ a)
    (hxb : x ≠ b) (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
    polynomialIdentity_2 (some x) (some y) = polynomialIdentity_2 (some x) (some z) := by
  have hApproxIdentity : (x : ℕ) ≠ a := fun h => hxa (Fin.ext h)
  have hAbvIdentity_2 : (x : ℕ) ≠ b := fun h => hxb (Fin.ext h)
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp only [polynomialIdentityIdentity_96] <;>
    split_ifs <;> omega

private lemma polynomialIdentityIdentity_80 {a b x y z : Fin d} (hab : (b : ℕ) = a + 1) (hxa : x ≠ a)
    (hxb : x ≠ b) (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
    polynomialIdentity_2 (some y) (some x) = polynomialIdentity_2 (some z) (some x) := by
  have hApproxIdentity : (x : ℕ) ≠ a := fun h => hxa (Fin.ext h)
  have hAbvIdentity_2 : (x : ℕ) ≠ b := fun h => hxb (Fin.ext h)
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp only [polynomialIdentityIdentity_96] <;>
    split_ifs <;> omega

private lemma polynomialIdentityIdentity_71 {a b x y z : Fin d} (hab : (b : ℕ) = a + 1) (hx : x = a ∨ x = b)
    (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
    polynomialIdentity_2 (some x) (some y) + polynomialIdentity_2 (some y) (some z) = polynomialIdentity_2 (some x) (some z) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    simp only [polynomialIdentityIdentity_96] <;> split_ifs <;> omega

private lemma lEqK {a b x y z : Fin d} (hx : x = a ∨ x = b) (hy : y = a ∨ y = b)
    (hz : z = a ∨ z = b) (hzx : z ≠ x) (hxy : x ≠ y) : z = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    first | rfl | exact absurd rfl hzx | exact absurd rfl hxy

private lemma polynomialIdentityIdentity_69 {a b : Fin d} (hab : (b : ℕ) = a + 1) :
    ∀ (B : List (Fin d)) (x : Fin d), KillingFormToSubmoduleCondition (x :: B) → (∀ y ∈ x :: B, y = a ∨ y = b) →
      toFunInvFun (x :: B) = polynomialIdentity_2 (some x) (some ((x :: B).getLast (List.cons_ne_nil x B)))
  | [], x, _, _ => by simp [toFunInvFun, polynomialIdentityIdentity_96]
  | y :: B, x, hr, hx => by
    have hr' := List.isChain_cons_cons.mp hr
    have ih := polynomialIdentityIdentity_69 hab B y hr'.2 (fun z hz => hx z (List.mem_cons_of_mem _ hz))
    rw [show toFunInvFun (x :: y :: B) = polynomialIdentity_2 (some x) (some y) + toFunInvFun (y :: B) from rfl, ih,
      List.getLast_cons_cons]
    exact polynomialIdentityIdentity_71 hab (hx x (by simp)) (hx y (by simp))
      (hx _ (List.mem_cons_of_mem _ (List.getLast_mem _)))

private lemma genIdentity_38 {a b : Fin d} {φ : MulAut (DualNumberInProof d)} (hφ : EquivSwapCondition a b φ) (x : Fin d)
    (hx : x = a ∨ x = b) : φ (gen x) = gen b * gen a * gen x := by
  rcases hx with rfl | rfl
  · rw [hφ.2.1, mul_assoc, genEqOrder, mul_one]
  · rw [hφ.2.2.1]

private lemma genIdentity_31 {a b : Fin d} (x : Fin d) (hx : x = a ∨ x = b) :
    gen b * gen a * gen x * (gen b * gen a) = gen x := by
  rcases hx with rfl | rfl <;> simp only [mul_assoc, genEqOrder, genEqG, mul_one]

private lemma getLastConsNeNil {a b : Fin d} {φ : MulAut (DualNumberInProof d)} (hφ : EquivSwapCondition a b φ) :
    ∀ (B : List (Fin d)) (x : Fin d), KillingFormToSubmoduleCondition (x :: B) → (∀ y ∈ x :: B, y = a ∨ y = b) →
      ((x :: B).getLast (List.cons_ne_nil x B) = x → φ (matrixNeNatAbs (x :: B)) = gen b * gen a * matrixNeNatAbs (x :: B)) ∧
      ((x :: B).getLast (List.cons_ne_nil x B) ≠ x → φ (matrixNeNatAbs (x :: B)) = matrixNeNatAbs (x :: B))
  | [], x, _, hx => by
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    simp only [genIdentity_3, oneIdentity_66, mul_one]
    exact genIdentity_38 hφ x (hx x (by simp))
  | y :: B, x, hr, hx => by
    have hr' := List.isChain_cons_cons.mp hr
    have ih := getLastConsNeNil hφ B y hr'.2 (fun z hz => hx z (List.mem_cons_of_mem _ hz))
    have hxab := hx x (by simp)
    have hIccEqIooSubsetIccSelf := hx y (by simp)
    have hMemConsOfMemIdentity_2 := hx _ (List.mem_cons_of_mem _ (List.getLast_mem (List.cons_ne_nil y B)))
    rw [List.getLast_cons_cons]
    constructor
    · intro hzx
      have hzy : (y :: B).getLast (List.cons_ne_nil y B) ≠ y := by
        rw [hzx]
        exact hr'.1
      rw [genIdentity_3, map_mul, ih.2 hzy, genIdentity_38 hφ x hxab, mul_assoc (gen b * gen a)]
    · intro hzx
      have hzy := lEqK hxab hIccEqIooSubsetIccSelf hMemConsOfMemIdentity_2 hzx hr'.1
      rw [genIdentity_3, map_mul, ih.1 hzy, genIdentity_38 hφ x hxab]
      calc gen b * gen a * gen x * (gen b * gen a * matrixNeNatAbs (y :: B))
          = gen b * gen a * gen x * (gen b * gen a) * matrixNeNatAbs (y :: B) := by simp only [mul_assoc]
        _ = gen x * matrixNeNatAbs (y :: B) := by rw [genIdentity_31 x hxab]

private lemma existsGetLastConsNeNil {a b : Fin d} (hab : (b : ℕ) = a + 1) {φ : MulAut (DualNumberInProof d)}
    (hφ : EquivSwapCondition a b φ) (x : Fin d) (B : List (Fin d)) (hr : KillingFormToSubmoduleCondition (x :: B))
    (hx : ∀ y ∈ x :: B, y = a ∨ y = b) :
    ∃ c C, KillingFormToSubmoduleCondition (c :: C) ∧ (∀ y ∈ c :: C, y = a ∨ y = b) ∧ matrixNeNatAbs (c :: C) = φ (matrixNeNatAbs (x :: B)) ∧
      toFunInvFun (c :: C) = toFunInvFun (x :: B) := by
  have hNeInProof : a ≠ b := fun h => by rw [h] at hab; omega
  have hGenIdentity := getLastConsNeNil hφ B x hr hx
  have htBImpl := polynomialIdentityIdentity_69 hab B x hr hx
  by_cases hzx : (x :: B).getLast (List.cons_ne_nil x B) = x
  · rcases hx x (by simp) with hxa | hxb
    · subst hxa
      rcases B with _ | ⟨y, C⟩
      · refine ⟨b, [], List.isChain_singleton _, by simp, ?_, rfl⟩
        rw [genIdentity_3, genIdentity_3, oneIdentity_66, mul_one, mul_one, hφ.2.1]
      · have hr' := List.isChain_cons_cons.mp hr
        have hy : y = b := by
          rcases hx y (by simp) with h | h
          · exact absurd h.symm hr'.1
          · exact h
        subst hy
        rcases C with _ | ⟨w, D⟩
        · exact absurd (by simpa using hzx) hNeInProof.symm
        · have rInProof_3 := List.isChain_cons_cons.mp hr'.2
          have hDerivativeEqPos : ∀ t ∈ w :: D, t = x ∨ t = y := fun t ht => hx t (by simp [ht])
          have hw : w = x := by
            rcases hDerivativeEqPos w (by simp) with h | h
            · exact h
            · exact absurd h.symm rInProof_3.1
          refine ⟨w, D, rInProof_3.2, hDerivativeEqPos, ?_, ?_⟩
          · rw [hGenIdentity.1 hzx]
            simp only [genIdentity_3, mul_assoc, genEqG]
          · rw [polynomialIdentityIdentity_69 hab D w rInProof_3.2 hDerivativeEqPos, htBImpl, hzx]
            simp only [List.getLast_cons_cons] at hzx
            rw [hzx, hw]
    · subst hxb
      refine ⟨x, a :: x :: B, ?_, ?_, ?_, ?_⟩
      · exact List.isChain_cons_cons.mpr ⟨hNeInProof.symm, List.isChain_cons_cons.mpr ⟨hNeInProof, hr⟩⟩
      · intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with h | h | h
        · exact Or.inr h
        · exact Or.inl h
        · exact hx t (by simp [h])
      · rw [hGenIdentity.1 hzx, genIdentity_3, genIdentity_3, mul_assoc]
      · have hB' : KillingFormToSubmoduleCondition (x :: a :: x :: B) :=
          List.isChain_cons_cons.mpr ⟨hNeInProof.symm, List.isChain_cons_cons.mpr ⟨hNeInProof, hr⟩⟩
        have hab' : ∀ t ∈ x :: a :: x :: B, t = a ∨ t = x := by
          intro t ht
          simp only [List.mem_cons] at ht
          rcases ht with h | h | h
          · exact Or.inr h
          · exact Or.inl h
          · exact hx t (by simp [h])
        rw [polynomialIdentityIdentity_69 hab (a :: x :: B) x hB' hab', htBImpl, List.getLast_cons_cons,
          List.getLast_cons_cons]
  · exact ⟨x, B, hr, hx, (hGenIdentity.2 hzx).symm, rfl⟩

private lemma arithmeticOrderMem (a b : Fin d) :
    ∀ l : List (Fin d), ∃ B m, l = B ++ m ∧ (∀ y ∈ B, y = a ∨ y = b) ∧
      ∀ y ∈ m.head?, ¬ (y = a ∨ y = b)
  | [] => ⟨[], [], rfl, by simp, by simp⟩
  | x :: l => by
    by_cases hx : x = a ∨ x = b
    · obtain ⟨B, m, rfl, hB, hm⟩ := arithmeticOrderMem a b l
      exact ⟨x :: B, m, rfl, by simpa [hx] using hB, hm⟩
    · exact ⟨[], x :: l, rfl, by simp, fun y hy => by simp at hy; exact hy ▸ hx⟩

private lemma eqNilOfLengthEqZeroIsChainNilLe (hB : AnalyticOnNhdSubfieldCondition) {a b : Fin d} (hab : (b : ℕ) = a + 1)
    {φ : MulAut (DualNumberInProof d)} (hφ : EquivSwapCondition a b φ) :
    ∀ (n : ℕ) (l : List (Fin d)), l.length ≤ n → KillingFormToSubmoduleCondition l → ∃ l', KillingFormToSubmoduleCondition l' ∧ matrixNeNatAbs l' = φ (matrixNeNatAbs l) ∧
      toFunInvFun l' = toFunInvFun l ∧ (l = [] → l' = []) ∧
      (∀ y, l.head? = some y → y ≠ a → y ≠ b → l'.head? = some y) ∧
      (∀ y, l.head? = some y → (y = a ∨ y = b) → ∃ y', l'.head? = some y' ∧ (y' = a ∨ y' = b)) := by
  intro n
  induction n with
  | zero =>
    intro l hl _
    have h : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h
    exact ⟨[], List.isChain_nil, by simp [oneIdentity_66], rfl, fun _ => rfl, by simp, by simp⟩
  | succ n ih =>
    intro l hl hred
    obtain ⟨B, m, rfl, isChainConsCons_2, hm⟩ := arithmeticOrderMem a b l
    rcases B with _ | ⟨x, B⟩
    · rcases m with _ | ⟨x, m⟩
      · exact ⟨[], List.isChain_nil, by simp [oneIdentity_66], rfl, fun _ => rfl, by simp, by simp⟩
      · have hx : ¬ (x = a ∨ x = b) := hm x rfl
        push Not at hx
        have primeCondition_25 : KillingFormToSubmoduleCondition (x :: m) := hred
        have hlen : m.length ≤ n := by simp at hl; omega
        obtain ⟨m', hr', hw', ht', hnil, hout, hinImpl⟩ := ih m hlen (List.isChain_cons.mp primeCondition_25).2
        have hhead : ∀ y ∈ m'.head?, x ≠ y := by
          intro y hy
          rcases houseInProof_8 : m.head? with _ | w
          · rw [hnil (List.head?_eq_none_iff.mp houseInProof_8)] at hy
            simp at hy
          · by_cases hw : w = a ∨ w = b
            · obtain ⟨y', hy', isChainConsCons⟩ := hinImpl w houseInProof_8 hw
              rw [hy'] at hy
              have hyyImpl : y' = y := Option.some.inj hy
              rw [← hyyImpl]
              rintro rfl
              rcases isChainConsCons with h | h
              · exact hx.1 h
              · exact hx.2 h
            · push Not at hw
              rw [hout w houseInProof_8 hw.1 hw.2] at hy
              have hwy : w = y := Option.some.inj hy
              rw [← hwy]
              exact (List.isChain_cons.mp primeCondition_25).1 w houseInProof_8
        have hstepImpl : polynomialIdentity_2 (some x) m'.head? = polynomialIdentity_2 (some x) m.head? := by
          rcases houseInProof_8 : m.head? with _ | w
          · rw [hnil (List.head?_eq_none_iff.mp houseInProof_8)]
            rfl
          · by_cases hw : w = a ∨ w = b
            · obtain ⟨y', hy', isChainConsCons⟩ := hinImpl w houseInProof_8 hw
              rw [hy']
              exact polynomialIdentityIdentity_43 hab hx.1 hx.2 isChainConsCons hw
            · push Not at hw
              rw [hout w houseInProof_8 hw.1 hw.2]
        refine ⟨x :: m', List.isChain_cons.mpr ⟨hhead, hr'⟩, ?_, ?_, by simp, ?_, ?_⟩
        · rw [List.nil_append, genIdentity_3, genIdentity_3, map_mul, hw', hφ.2.2.2 x hx.1 hx.2]
        · rw [List.nil_append]
          rw [polynomialIdentityIdentity_24, polynomialIdentityIdentity_24, hstepImpl, ht']
        · intro y hy _ _
          simpa using hy
        · intro y hy hIccEqIooSubsetIccSelf
          simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hy
          subst hy
          exact absurd hIccEqIooSubsetIccSelf (by push Not; exact hx)
    · have primeCondition_25 := List.isChain_append.mp hred
      obtain ⟨bInProof_3, hrm, -⟩ := primeCondition_25
      have hlen : m.length ≤ n := by simp at hl; omega
      obtain ⟨m', hr', hw', ht', hnil, hout, -⟩ := ih m hlen hrm
      have hmm : m'.head? = m.head? := by
        rcases houseInProof_8 : m.head? with _ | w
        · rw [hnil (List.head?_eq_none_iff.mp houseInProof_8)]
          rfl
        · have hw := hm w houseInProof_8
          push Not at hw
          exact hout w houseInProof_8 hw.1 hw.2
      obtain ⟨c, C, hFinrankEqIsIntegralClosure, hIsChainConsCons, hwCImpl, hValueEqZero_37⟩ := existsGetLastConsNeNil hab hφ x B bInProof_3 isChainConsCons_2
      have hlast : ∀ p q : Fin d, (p = a ∨ p = b) → (q = a ∨ q = b) →
          polynomialIdentity_2 (some p) m.head? = polynomialIdentity_2 (some q) m.head? := by
        intro p q hp hq
        rcases houseInProof_8 : m.head? with _ | w
        · rfl
        · have hw := hm w houseInProof_8
          push Not at hw
          exact polynomialIdentityIdentity_80 hab hw.1 hw.2 hp hq
      refine ⟨(c :: C) ++ m', ?_, ?_, ?_, by simp, ?_, ?_⟩
      · refine List.isChain_append.mpr ⟨hFinrankEqIsIntegralClosure, hr', fun p hp q hq => ?_⟩
        rw [hmm] at hq
        have hpab := hIsChainConsCons p (List.mem_of_getLast? hp)
        rintro rfl
        exact hm p hq hpab
      · rw [mulIdentity_80, mulIdentity_80, map_mul, hwCImpl, hw']
      · rw [(hB d).2.1 (c :: C) m', (hB d).2.1 (x :: B) m, hValueEqZero_37, ht', hmm,
          List.getLast?_eq_some_getLast (List.cons_ne_nil c C),
          List.getLast?_eq_some_getLast (List.cons_ne_nil x B),
          hlast _ _ (hIsChainConsCons _ (List.getLast_mem _)) (isChainConsCons_2 _ (List.getLast_mem _))]
      · intro y hy hya hyb
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hy
        rcases isChainConsCons_2 x (by simp) with h | h
        · exact absurd (hy.symm.trans h) hya
        · exact absurd (hy.symm.trans h) hyb
      · intro y _ _
        exact ⟨c, rfl, hIsChainConsCons c (by simp)⟩

theorem hrHw : ArithmeticOrderCondition_12 := by
  intro hNF hB d a b φ hφ g
  obtain ⟨l, ⟨hl, rfl⟩, -⟩ := hNF d g
  obtain ⟨l', hr', hw', ht', -⟩ := eqNilOfLengthEqZeroIsChainNilLe hB hφ.1 hφ l.length l le_rfl hl
  rw [← hw', (hB d).1 l' hr', (hB d).1 l hl, ht']

end Arithmetic.MilnorWood.Order

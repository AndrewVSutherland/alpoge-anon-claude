import P.MilnorWoodMethod.HurwitzSystems.CarryLiftFlatNormalFormData
import P.MilnorWoodMethod.HurwitzSystems.GenGenIdentityEq

noncomputable section

namespace Arithmetic.MilnorWood.TranspositionSystems
open Arithmetic.MilnorWood.Order Equiv SwapApplyApplyMapMkTheory_2

variable {d : ℕ} {V : Type} [DecidableEq V]

section Cut
variable [Fintype V] {a b : Fin (d + 2)}

private def arithmeticInProof_283 (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.DualNumberInProof (d + 2))) (w : V) (t : Order.DualNumberInProof (d + 2)) :
    List (Fin (d + 2)) :=
  existsNumberFieldFinrank (endInProof_2 E w (ψ t))

private def orderDualNumber_2 (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.DualNumberInProof (d + 2))) :
    List (V × Order.DualNumberInProof (d + 2) × Fin (d + 2)) → List (Fin (d + 2))
  | [] => []
  | (w, t, x) :: s => orderDualNumber_2 E ψ s ++ arithmeticInProof_283 E ψ w t ++ [x]

private def orderDualNumber_4 (ε : Fin (d + 2) → Sym2 V) (v : V) : V → List (V × Order.DualNumberInProof (d + 2) × Fin (d + 2)) → Prop
  | w, [] => w = v
  | w, (w₀, t₀, x) :: s => w = matrixGeneralLinearGroup (ε x) (subalgebraMatrixInl ε w₀ t₀) ∧ orderDualNumber_4 ε v w₀ s

private def SubalgebraEndTopIntIdemData (a b : Fin (d + 2)) (ε : Fin (d + 2) → Sym2 V) (v : V) (g : Order.DualNumberInProof (d + 2))
    (s : List (V × Order.DualNumberInProof (d + 2) × Fin (d + 2))) (w : V) (t : Order.DualNumberInProof (d + 2)) : Prop :=
  t ∈ intermediateFieldGt {a, b} ∧ (∀ e ∈ s, e.2.1 ∈ intermediateFieldGt {a, b} ∧ e.2.2 ≠ a ∧ e.2.2 ≠ b) ∧ orderDualNumber_4 ε v w s ∧
    subalgebraMatrixInl ε v g = subalgebraMatrixInl ε w t

private def ArithmeticCondition_665 (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.DualNumberInProof (d + 2))) (v : V) (g : Order.DualNumberInProof (d + 2))
    (s : List (V × Order.DualNumberInProof (d + 2) × Fin (d + 2))) (w : V) (t : Order.DualNumberInProof (d + 2)) : Prop :=
  endInProof_2 E v (ψ g) = matrixNeNatAbs (orderDualNumber_2 E ψ s ++ arithmeticInProof_283 E ψ w t) ∧ KillingFormToSubmoduleCondition (orderDualNumber_2 E ψ s ++ arithmeticInProof_283 E ψ w t)

private def arithmeticInProof_353 (a b : Fin (d + 2)) (ε : Fin (d + 2) → Sym2 V) (u : V → ℤ) : V → List (Fin (d + 2)) → ℤ
  | _, [] => 0
  | v, i :: l => (if i = a ∨ i = b then u (matrixGeneralLinearGroup (ε i) v) - u v else 0) + arithmeticInProof_353 a b ε u (matrixGeneralLinearGroup (ε i) v) l

private def GenCondition_5 (a b : Fin (d + 2)) (ε E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.DualNumberInProof (d + 2))) : Prop :=
  (∀ w g, subalgebraMatrixInl E w (ψ g) = subalgebraMatrixInl ε w g) ∧ (∀ t ∈ intermediateFieldGt {a, b}, ψ t ∈ intermediateFieldGt {a, b}) ∧
    (∀ x, x ≠ a → x ≠ b → ψ (gen x) = gen x ∧ E x = ε x) ∧
    ∀ w, ∀ t ∈ intermediateFieldGt {a, b}, (endInProof_2 E w (ψ t) = 1 ↔ endInProof_2 ε w t = 1)

private def ArithmeticCondition_629 (a b : Fin (d + 2)) (o : Option (Fin (d + 2))) : Prop := ∀ x, o = some x → x ≠ a ∧ x ≠ b

private def ArithmeticConditionCondition_119 (a b : Fin (d + 2)) (o o' : Option (Fin (d + 2))) : Prop :=
  (o = o' ∧ ArithmeticCondition_629 a b o) ∨ ∃ p q, o = some p ∧ o' = some q ∧ (p = a ∨ p = b) ∧ (q = a ∨ q = b)

omit [Fintype V] in
private lemma genCondition_7 (ε : Fin (d + 2) → Sym2 V) : GenCondition_5 a b ε ε 1 :=
  ⟨fun _ _ => rfl, fun _ ht => ht, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => Iff.rfl⟩

omit [Fintype V] in
private lemma getLastIdentity_2 (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.DualNumberInProof (d + 2)))
    (s : List (V × Order.DualNumberInProof (d + 2) × Fin (d + 2))) : (orderDualNumber_2 E ψ s).getLast? = s.head?.map fun e => e.2.2 := by
  cases s with
  | nil => rfl
  | cons e s =>
    obtain ⟨w, t, x⟩ := e
    simp [orderDualNumber_2]

omit [Fintype V] in
private lemma iffNilCons (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.DualNumberInProof (d + 2)))
    (s : List (V × Order.DualNumberInProof (d + 2) × Fin (d + 2))) : orderDualNumber_2 E ψ s = [] ↔ s = [] := by
  cases s with
  | nil => simp [orderDualNumber_2]
  | cons e s =>
    obtain ⟨w, t, x⟩ := e
    simp [orderDualNumber_2]

omit [Fintype V] in
private lemma gIdentityEq (hN : MvPolynomialHouseExpHouseData) (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.DualNumberInProof (d + 2))) (w : V)
    (t : Order.DualNumberInProof (d + 2)) : matrixNeNatAbs (arithmeticInProof_283 E ψ w t) = endInProof_2 E w (ψ t) :=
  (gIdentity_7 hN _).2

private lemma xIdentity_195 (hw : ForAllDataGenCondition) {ε E : Fin (d + 2) → Sym2 V} {ψ : MulAut (Order.DualNumberInProof (d + 2))}
    (hc : GenCondition_5 a b ε E ψ) {w : V} {t : Order.DualNumberInProof (d + 2)} (ht : t ∈ intermediateFieldGt {a, b}) :
    ∀ x ∈ arithmeticInProof_283 E ψ w t, x = a ∨ x = b := by
  intro x hx
  have := (arithmeticMem_5 hw E (v := w) (hc.2.1 t ht)).2 x hx
  simpa using this

omit [Fintype V] in
private lemma arithmeticIff (hN : MvPolynomialHouseExpHouseData) {ε E : Fin (d + 2) → Sym2 V} {ψ : MulAut (Order.DualNumberInProof (d + 2))}
    (hc : GenCondition_5 a b ε E ψ) {w : V} {t : Order.DualNumberInProof (d + 2)} (ht : t ∈ intermediateFieldGt {a, b}) :
    arithmeticInProof_283 E ψ w t = [] ↔ endInProof_2 ε w t = 1 := by
  rw [← hc.2.2.2 w t ht]
  constructor
  · intro h
    rw [← gIdentityEq hN E ψ w t, h]
    simp [matrixNeNatAbs]
  · intro h
    simp only [arithmeticInProof_283, h, dualNumberIdentity_2 hN]

private lemma genMemAdd {i : Fin (d + 2)} (hi : i = a ∨ i = b) : gen i ∈ intermediateFieldGt ({a, b} : Finset (Fin (d + 2))) :=
  Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩

omit [Fintype V] in
private lemma xDistinct_12 {E : Fin (d + 2) → Sym2 V} {ψ : MulAut (Order.DualNumberInProof (d + 2))}
    {s : List (V × Order.DualNumberInProof (d + 2) × Fin (d + 2))}
    (hs : ∀ e ∈ s, e.2.1 ∈ intermediateFieldGt {a, b} ∧ e.2.2 ≠ a ∧ e.2.2 ≠ b) :
    ∀ x ∈ (orderDualNumber_2 E ψ s).getLast?, x ≠ a ∧ x ≠ b := by
  intro x hx
  rw [getLastIdentity_2] at hx
  cases s with
  | nil => simp at hx
  | cons e s =>
    simp only [List.head?_cons, Option.map_some, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact (hs e (by simp)).2

private lemma isChainAppend {P R : List (Fin (d + 2))} (h : KillingFormToSubmoduleCondition (P ++ R)) : KillingFormToSubmoduleCondition P :=
  (List.isChain_append.mp h).1

private lemma isChainAppendMemOfMemHead {P R : List (Fin (d + 2))} (hP : KillingFormToSubmoduleCondition P)
    (hXDistinct : ∀ x ∈ P.getLast?, x ≠ a ∧ x ≠ b) (hR : KillingFormToSubmoduleCondition R) (hYIdentity_9 : ∀ y ∈ R, y = a ∨ y = b) : KillingFormToSubmoduleCondition (P ++ R) := by
  refine List.isChain_append.mpr ⟨hP, hR, fun x hx y hy => ?_⟩
  have h1 := hXDistinct x hx
  have h2 := hYIdentity_9 y (List.mem_of_mem_head? hy)
  rcases h2 with rfl | rfl
  · exact h1.1
  · exact h1.2

section BoundCondition
variable (hN : MvPolynomialHouseExpHouseData) (hw : ForAllDataGenCondition) {ε E : Fin (d + 2) → Sym2 V} {ψ : MulAut (Order.DualNumberInProof (d + 2))}
  (hc : GenCondition_5 a b ε E ψ) {v : V} {g : Order.DualNumberInProof (d + 2)} {s : List (V × Order.DualNumberInProof (d + 2) × Fin (d + 2))}
  {w : V} {t : Order.DualNumberInProof (d + 2)} (hB : SubalgebraEndTopIntIdemData a b ε v g s w t) (hG : ArithmeticCondition_665 E ψ v g s w t) {i : Fin (d + 2)}
include hN hw hc hB hG

private lemma genInProof_17 (hi : i = a ∨ i = b) : ArithmeticCondition_665 E ψ v (g * gen i) s w (t * gen i) := by
  have hd : subalgebraMatrixInl E v (ψ g) = subalgebraMatrixInl E w (ψ t) := by rw [hc.1, hc.1, hB.2.2.2]
  have ht' : t * gen i ∈ intermediateFieldGt {a, b} := mul_mem hB.1 (genMemAdd hi)
  refine ⟨?_, ?_⟩
  · rw [mulIdentity_80, gIdentityEq hN, map_mul, map_mul, mulEqAdd_8 hw, mulEqAdd_8 hw, hG.1, mulIdentity_80, gIdentityEq hN, hd,
      mul_assoc]
  · exact isChainAppendMemOfMemHead (isChainAppend hG.2) (xDistinct_12 hB.2.1) (gIdentity_7 hN _).1 (xIdentity_195 hw hc ht')

omit hN in
private lemma genInProof_18 (hia : i ≠ a) (hib : i ≠ b) (hy : subalgebraMatrixInl ε w t ∉ ε i) : ArithmeticCondition_665 E ψ v (g * gen i) s w t := by
  have hψ := hc.2.2.1 i hia hib
  refine ⟨?_, hG.2⟩
  rw [map_mul, mulEqAdd_8 hw, hψ.1, genIdentity_21 hw, hψ.2, hc.1, hB.2.2.2, ite_eq_right_of_eq_false _ _ (eq_false hy), mul_one, hG.1]

private lemma genInProof_21 (hia : i ≠ a) (hib : i ≠ b) (hy : subalgebraMatrixInl ε w t ∈ ε i)
    (hn : ¬(endInProof_2 ε w t = 1 ∧ (s.head?.map fun e => e.2.2) = some i)) :
    ArithmeticCondition_665 E ψ v (g * gen i) ((w, t, i) :: s) (matrixGeneralLinearGroup (ε i) (subalgebraMatrixInl ε w t)) 1 := by
  have hψ := hc.2.2.1 i hia hib
  have hArithmeticIdentity_42 : arithmeticInProof_283 E ψ (matrixGeneralLinearGroup (ε i) (subalgebraMatrixInl ε w t)) 1 = [] := by
    simp only [arithmeticInProof_283, map_one, oneIdentity_38 hw, dualNumberIdentity_2 hN]
  have hL : orderDualNumber_2 E ψ ((w, t, i) :: s) ++ arithmeticInProof_283 E ψ (matrixGeneralLinearGroup (ε i) (subalgebraMatrixInl ε w t)) 1 =
      (orderDualNumber_2 E ψ s ++ arithmeticInProof_283 E ψ w t) ++ [i] := by
    rw [hArithmeticIdentity_42, List.append_nil]
    rfl
  unfold ArithmeticCondition_665
  rw [hL]
  refine ⟨?_, ?_⟩
  · rw [map_mul, mulEqAdd_8 hw, hψ.1, genIdentity_21 hw, hψ.2, hc.1, hB.2.2.2, ite_eq_left_of_eq_true _ _ (eq_true hy), hG.1, mulIdentity_80 (_ ++ _)]
    simp [matrixNeNatAbs]
  · refine List.isChain_append.mpr ⟨hG.2, List.isChain_singleton _, fun x hx y hy' => ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy'
    subst hy'
    by_cases hr : arithmeticInProof_283 E ψ w t = []
    · have h1 : endInProof_2 ε w t = 1 := (arithmeticIff hN hc hB.1).mp hr
      rw [hr, List.append_nil, getLastIdentity_2] at hx
      intro hxi
      subst hxi
      exact hn ⟨h1, hx⟩
    · rw [List.getLast?_append_of_ne_nil _ hr] at hx
      rcases xIdentity_195 hw hc hB.1 x (List.mem_of_getLast? hx) with rfl | rfl
      · exact fun h => hia h.symm
      · exact fun h => hib h.symm

private lemma genInProof_20 (hia : i ≠ a) (hib : i ≠ b) (hy : subalgebraMatrixInl ε w t ∈ ε i) (h1 : endInProof_2 ε w t = 1) {w₀ : V}
    {t₀ : Order.DualNumberInProof (d + 2)} {s₀ : List (V × Order.DualNumberInProof (d + 2) × Fin (d + 2))} (hs : s = (w₀, t₀, i) :: s₀) :
    ArithmeticCondition_665 E ψ v (g * gen i) s₀ w₀ t₀ := by
  subst hs
  have hψ := hc.2.2.1 i hia hib
  have hr : arithmeticInProof_283 E ψ w t = [] := (arithmeticIff hN hc hB.1).mpr h1
  have hG1Impl := hG.1
  have hG2Impl := hG.2
  simp only [orderDualNumber_2, hr, List.append_nil] at hG1Impl hG2Impl
  refine ⟨?_, isChainAppend hG2Impl⟩
  rw [map_mul, mulEqAdd_8 hw, hψ.1, genIdentity_21 hw, hψ.2, hc.1, hB.2.2.2, ite_eq_left_of_eq_true _ _ (eq_true hy), hG1Impl, mulIdentity_80 (_ ++ _)]
  simp [matrixNeNatAbs, mul_assoc, genEqOrder]

end BoundCondition

section getLastInProof_3
variable (hw : ForAllDataGenCondition) {ε : Fin (d + 2) → Sym2 V} {v : V} {g : Order.DualNumberInProof (d + 2)}
  {s : List (V × Order.DualNumberInProof (d + 2) × Fin (d + 2))} {w : V} {t : Order.DualNumberInProof (d + 2)} (hB : SubalgebraEndTopIntIdemData a b ε v g s w t)
  {i : Fin (d + 2)}
include hw hB

private lemma genInProof_22 (hi : i = a ∨ i = b) : SubalgebraEndTopIntIdemData a b ε v (g * gen i) s w (t * gen i) := by
  refine ⟨mul_mem hB.1 (genMemAdd hi), hB.2.1, hB.2.2.1, ?_⟩
  rw [mulIdentity_121 hw, mulIdentity_121 hw, hB.2.2.2]

private lemma genInProof_19 (hy : subalgebraMatrixInl ε w t ∉ ε i) : SubalgebraEndTopIntIdemData a b ε v (g * gen i) s w t := by
  refine ⟨hB.1, hB.2.1, hB.2.2.1, ?_⟩
  rw [mulIdentity_121 hw, genIdentity_20 hw, hB.2.2.2, vIdentity_20 hy]

private lemma genInProof_16 (hia : i ≠ a) (hib : i ≠ b) :
    SubalgebraEndTopIntIdemData a b ε v (g * gen i) ((w, t, i) :: s) (matrixGeneralLinearGroup (ε i) (subalgebraMatrixInl ε w t)) 1 := by
  refine ⟨one_mem _, ?_, ⟨rfl, hB.2.2.1⟩, ?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hB.1, hia, hib⟩
    · exact hB.2.1 e he
  · rw [mulIdentity_121 hw, genIdentity_20 hw, hB.2.2.2, vIdentity_8 hw]

private lemma genInProof_23 (h1 : endInProof_2 ε w t = 1) {w₀ : V} {t₀ : Order.DualNumberInProof (d + 2)}
    {s₀ : List (V × Order.DualNumberInProof (d + 2) × Fin (d + 2))} (hs : s = (w₀, t₀, i) :: s₀) :
    SubalgebraEndTopIntIdemData a b ε v (g * gen i) s₀ w₀ t₀ := by
  subst hs
  obtain ⟨hw0, hch⟩ := hB.2.2.1
  have he := hB.2.1 (w₀, t₀, i) (by simp)
  refine ⟨he.1, fun e heImpl => hB.2.1 e (List.mem_cons_of_mem _ heImpl), hch, ?_⟩
  rw [mulIdentity_121 hw, genIdentity_20 hw, hB.2.2.2, vIdentity_35 hw ε h1, hw0, SwapApplyApplyMapMkTheory_2.eIdentity_4]

end getLastInProof_3

private lemma signIdentity_7 {m n : ℤ} (h : (0 < m ∧ 0 < n) ∨ (m < 0 ∧ n < 0)) :
    Int.sign m = Int.sign n := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Int.sign_eq_one_of_pos h1, Int.sign_eq_one_of_pos h2]
  · rw [Int.sign_eq_neg_one_of_neg h1, Int.sign_eq_neg_one_of_neg h2]

private lemma polynomialIdentityIdentity_97 (hab : (b : ℕ) = a + 1) {o o' r : Option (Fin (d + 2))} (h : ArithmeticConditionCondition_119 a b o o')
    (hr : ArithmeticCondition_629 a b r) : polynomialIdentity_2 o r = polynomialIdentity_2 o' r := by
  rcases h with ⟨rfl, -⟩ | ⟨p, q, rfl, rfl, hp, hq⟩
  · rfl
  cases r with
  | none => rfl
  | some x =>
    obtain ⟨hxa, hxb⟩ := hr x rfl
    have hApproxIdentity : (x : ℕ) ≠ a := fun h => hxa (Fin.ext h)
    have hAbvIdentity_2 : (x : ℕ) ≠ b := fun h => hxb (Fin.ext h)
    show Int.sign (((x : ℕ) : ℤ) - (p : ℕ)) = Int.sign (((x : ℕ) : ℤ) - (q : ℕ))
    apply signIdentity_7
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> omega

private lemma polynomialIdentityIdentity_78 (hab : (b : ℕ) = a + 1) {o r r' : Option (Fin (d + 2))} (ho : ArithmeticCondition_629 a b o)
    (h : ArithmeticConditionCondition_119 a b r r') : polynomialIdentity_2 o r = polynomialIdentity_2 o r' := by
  rcases h with ⟨rfl, -⟩ | ⟨p, q, rfl, rfl, hp, hq⟩
  · rfl
  cases o with
  | none => rfl
  | some x =>
    obtain ⟨hxa, hxb⟩ := ho x rfl
    have hApproxIdentity : (x : ℕ) ≠ a := fun h => hxa (Fin.ext h)
    have hAbvIdentity_2 : (x : ℕ) ≠ b := fun h => hxb (Fin.ext h)
    show Int.sign (((p : ℕ) : ℤ) - (x : ℕ)) = Int.sign (((q : ℕ) : ℤ) - (x : ℕ))
    apply signIdentity_7
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> omega

private lemma polynomialIdentityIdentity_65 (hbasisInr : AnalyticOnNhdSubfieldCondition) (L : List (Fin (d + 2))) (i : Fin (d + 2)) :
    toFunInvFun (L ++ [i]) = toFunInvFun L + polynomialIdentity_2 L.getLast? (some i) := by
  rw [(hbasisInr (d + 2)).2.1 L [i]]
  rw [List.head?_cons, show toFunInvFun [i] = 0 from rfl, add_zero]

private lemma genConditionInl (hN : MvPolynomialHouseExpHouseData) (hw : ForAllDataGenCondition) {ε E : Fin (d + 2) → Sym2 V}
    {ψ : MulAut (Order.DualNumberInProof (d + 2))} (hc : GenCondition_5 a b ε E ψ) {w : V} {t : Order.DualNumberInProof (d + 2)}
    (ht : t ∈ intermediateFieldGt {a, b}) : ArithmeticConditionCondition_119 a b (arithmeticInProof_283 ε 1 w t).head? (arithmeticInProof_283 E ψ w t).head? := by
  by_cases h : endInProof_2 ε w t = 1
  · rw [(arithmeticIff hN (genCondition_7 ε) ht).mpr h, (arithmeticIff hN hc ht).mpr h]
    exact Or.inl ⟨rfl, fun x hx => by cases hx⟩
  · rcases hr : arithmeticInProof_283 ε 1 w t with _ | ⟨p, L⟩
    · exact absurd ((arithmeticIff hN (genCondition_7 ε) ht).mp hr) h
    rcases hr' : arithmeticInProof_283 E ψ w t with _ | ⟨q, L'⟩
    · exact absurd ((arithmeticIff hN hc ht).mp hr') h
    refine Or.inr ⟨p, q, rfl, rfl, xIdentity_195 hw (genCondition_7 ε) ht p (by rw [hr]; simp),
      xIdentity_195 hw hc ht q (by rw [hr']; simp)⟩

private lemma getLastInProof_2 (hN : MvPolynomialHouseExpHouseData) (hw : ForAllDataGenCondition) {ε E : Fin (d + 2) → Sym2 V}
    {ψ : MulAut (Order.DualNumberInProof (d + 2))} (hc : GenCondition_5 a b ε E ψ) {v : V} {g : Order.DualNumberInProof (d + 2)}
    {s : List (V × Order.DualNumberInProof (d + 2) × Fin (d + 2))} {w : V} {t : Order.DualNumberInProof (d + 2)} (hB : SubalgebraEndTopIntIdemData a b ε v g s w t) :
    ArithmeticConditionCondition_119 a b (orderDualNumber_2 ε 1 s ++ arithmeticInProof_283 ε 1 w t).getLast? (orderDualNumber_2 E ψ s ++ arithmeticInProof_283 E ψ w t).getLast? := by
  have ht := hB.1
  by_cases h : endInProof_2 ε w t = 1
  · rw [(arithmeticIff hN (genCondition_7 ε) ht).mpr h, (arithmeticIff hN hc ht).mpr h, List.append_nil,
      List.append_nil, getLastIdentity_2, getLastIdentity_2]
    refine Or.inl ⟨rfl, fun x hx => ?_⟩
    cases s with
    | nil => cases hx
    | cons e s =>
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hx
      subst hx
      exact (hB.2.1 e (List.mem_cons_self ..)).2
  · have h1 : arithmeticInProof_283 ε 1 w t ≠ [] := fun h' => h ((arithmeticIff hN (genCondition_7 ε) ht).mp h')
    have h2 : arithmeticInProof_283 E ψ w t ≠ [] := fun h' => h ((arithmeticIff hN hc ht).mp h')
    rw [List.getLast?_append_of_ne_nil _ h1, List.getLast?_append_of_ne_nil _ h2,
      List.getLast?_eq_some_getLast h1, List.getLast?_eq_some_getLast h2]
    exact Or.inr ⟨_, _, rfl, rfl, xIdentity_195 hw (genCondition_7 ε) ht _ (List.getLast_mem h1),
      xIdentity_195 hw hc ht _ (List.getLast_mem h2)⟩

private lemma addIdentity_1181 (hw : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V) (u : V → ℤ) (l m : List (Fin (d + 2))) (v : V) :
    arithmeticInProof_353 a b ε u v (l ++ m) = arithmeticInProof_353 a b ε u v l + arithmeticInProof_353 a b ε u (subalgebraMatrixInl ε v (matrixNeNatAbs l)) m := by
  induction l generalizing v with
  | nil => simp [arithmeticInProof_353, matrixNeNatAbs, vIdentity_8 hw]
  | cons i l ih =>
    rw [List.cons_append]
    simp only [arithmeticInProof_353]
    rw [ih, genIdentity_3, mulIdentity_121 hw, genIdentity_20 hw]
    ring

end Cut

section Main
variable [Fintype V] {a b : Fin (d + 2)} {φ : MulAut (Order.DualNumberInProof (d + 2))} {ε ε' : Fin (d + 2) → Sym2 V}

private lemma subIdentity_239 (hbasisInr : AnalyticOnNhdSubfieldCondition) (hab : (b : ℕ) = a + 1) {L L' : List (Fin (d + 2))} {i : Fin (d + 2)}
    (h : ArithmeticConditionCondition_119 a b L.getLast? L'.getLast?) (hia : i ≠ a) (hib : i ≠ b) :
    toFunInvFun (L' ++ [i]) - toFunInvFun (L ++ [i]) = toFunInvFun L' - toFunInvFun L := by
  rw [polynomialIdentityIdentity_65 hbasisInr, polynomialIdentityIdentity_65 hbasisInr,
    polynomialIdentityIdentity_97 hab h (fun x hx => by cases hx; exact ⟨hia, hib⟩)]
  ring

private lemma genEqSub (hN : MvPolynomialHouseExpHouseData) (hw : ForAllDataGenCondition) (hbasisInr : AnalyticOnNhdSubfieldCondition) (hab : (b : ℕ) = a + 1)
    (hc : GenCondition_5 a b ε ε' φ) (u : V → ℤ)
    (hu : ∀ w, ∀ t ∈ intermediateFieldGt {a, b}, epsilonInProof (endInProof_2 ε' w (φ t)) = epsilonInProof (endInProof_2 ε w t) + u (subalgebraMatrixInl ε w t) - u w)
    {v : V} {g : Order.DualNumberInProof (d + 2)} {s : List (V × Order.DualNumberInProof (d + 2) × Fin (d + 2))} {w : V}
    {t : Order.DualNumberInProof (d + 2)} (hB : SubalgebraEndTopIntIdemData a b ε v g s w t) {i : Fin (d + 2)} (hi : i = a ∨ i = b) :
    toFunInvFun (orderDualNumber_2 ε' φ s ++ arithmeticInProof_283 ε' φ w (t * gen i)) - toFunInvFun (orderDualNumber_2 ε 1 s ++ arithmeticInProof_283 ε 1 w (t * gen i)) =
      toFunInvFun (orderDualNumber_2 ε' φ s ++ arithmeticInProof_283 ε' φ w t) - toFunInvFun (orderDualNumber_2 ε 1 s ++ arithmeticInProof_283 ε 1 w t) +
        (u (matrixGeneralLinearGroup (ε i) (subalgebraMatrixInl ε w t)) - u (subalgebraMatrixInl ε w t)) := by
  have hout : ArithmeticCondition_629 a b (orderDualNumber_2 ε 1 s).getLast? := by
    rw [getLastIdentity_2]
    intro x hx
    cases s with
    | nil => simp at hx
    | cons e s =>
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hx
      subst hx
      exact (hB.2.1 e (List.mem_cons_self ..)).2
  have hti : t * gen i ∈ intermediateFieldGt {a, b} :=
    mul_mem hB.1 (Subgroup.subset_closure ⟨i, by rcases hi with rfl | rfl <;> simp, rfl⟩)
  have hl : (orderDualNumber_2 ε' φ s).getLast? = (orderDualNumber_2 ε 1 s).getLast? := by rw [getLastIdentity_2, getLastIdentity_2]
  have ht1Impl : ∀ t', toFunInvFun (arithmeticInProof_283 ε 1 w t') = epsilonInProof (endInProof_2 ε w t') := fun t' => rfl
  have ht2Impl : ∀ t', toFunInvFun (arithmeticInProof_283 ε' φ w t') = epsilonInProof (endInProof_2 ε' w (φ t')) := fun t' => rfl
  have hsplit : ∀ (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.DualNumberInProof (d + 2))) (t' : Order.DualNumberInProof (d + 2)),
      toFunInvFun (orderDualNumber_2 E ψ s ++ arithmeticInProof_283 E ψ w t') = toFunInvFun (orderDualNumber_2 E ψ s) + polynomialIdentity_2 (orderDualNumber_2 E ψ s).getLast? (arithmeticInProof_283 E ψ w t').head? +
        toFunInvFun (arithmeticInProof_283 E ψ w t') := fun E ψ t' => (hbasisInr (d + 2)).2.1 _ _
  rw [hsplit, hsplit, hsplit, hsplit, hl,
    ← polynomialIdentityIdentity_78 hab hout (genConditionInl hN hw hc hti), ← polynomialIdentityIdentity_78 hab hout (genConditionInl hN hw hc hB.1),
    ht1Impl, ht1Impl, ht2Impl, ht2Impl, hu w _ hti, hu w _ hB.1, mulIdentity_121 hw, genIdentity_20 hw]
  ring

private lemma pderivEqAeval (hN : MvPolynomialHouseExpHouseData) (hw : ForAllDataGenCondition) (hbasisInr : AnalyticOnNhdSubfieldCondition) (hab : (b : ℕ) = a + 1)
    (hc : GenCondition_5 a b ε ε' φ) (u : V → ℤ)
    (hu : ∀ w, ∀ t ∈ intermediateFieldGt {a, b}, epsilonInProof (endInProof_2 ε' w (φ t)) = epsilonInProof (endInProof_2 ε w t) + u (subalgebraMatrixInl ε w t) - u w)
    (v : V) (l : List (Fin (d + 2))) : ∃ s w t, SubalgebraEndTopIntIdemData a b ε v (matrixNeNatAbs l) s w t ∧ ArithmeticCondition_665 ε 1 v (matrixNeNatAbs l) s w t ∧
      ArithmeticCondition_665 ε' φ v (matrixNeNatAbs l) s w t ∧
      toFunInvFun (orderDualNumber_2 ε' φ s ++ arithmeticInProof_283 ε' φ w t) - toFunInvFun (orderDualNumber_2 ε 1 s ++ arithmeticInProof_283 ε 1 w t) = arithmeticInProof_353 a b ε u v l := by
  induction l using List.reverseRecOn with
  | nil =>
    have hr : ∀ (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.DualNumberInProof (d + 2))), arithmeticInProof_283 E ψ v 1 = [] := by
      intro E ψ
      simp [arithmeticInProof_283, oneIdentity_38 hw, dualNumberIdentity_2 hN]
    refine ⟨[], v, 1, ⟨one_mem _, by simp, rfl, by simp [matrixNeNatAbs]⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · simp [orderDualNumber_2, hr, matrixNeNatAbs, oneIdentity_38 hw]
    · simp [orderDualNumber_2, hr, KillingFormToSubmoduleCondition]
    · simp [orderDualNumber_2, hr, matrixNeNatAbs, oneIdentity_38 hw]
    · simp [orderDualNumber_2, hr, KillingFormToSubmoduleCondition]
    · simp [orderDualNumber_2, hr, arithmeticInProof_353, toFunInvFun]
  | append_singleton l i ih =>
    obtain ⟨s, w, t, hB, hG1Impl, hG2Impl, hT⟩ := ih
    have injectiveWord : matrixNeNatAbs (l ++ [i]) = matrixNeNatAbs l * gen i := by rw [mulIdentity_80]; simp [matrixNeNatAbs]
    have hDt : arithmeticInProof_353 a b ε u v (l ++ [i]) = arithmeticInProof_353 a b ε u v l +
        (if i = a ∨ i = b then u (matrixGeneralLinearGroup (ε i) (subalgebraMatrixInl ε w t)) - u (subalgebraMatrixInl ε w t) else 0) := by
      rw [addIdentity_1181 hw, hB.2.2.2]
      simp [arithmeticInProof_353]
    rw [injectiveWord, hDt]
    by_cases hi : i = a ∨ i = b
    · refine ⟨s, w, t * gen i, genInProof_22 hw hB hi, genInProof_17 hN hw (genCondition_7 ε) hB hG1Impl hi,
        genInProof_17 hN hw hc hB hG2Impl hi, ?_⟩
      rw [genEqSub hN hw hbasisInr hab hc u hu hB hi, hT]
      simp only [hi, ↓reduceIte]
    simp only [hi, ↓reduceIte, add_zero]
    have hia : i ≠ a := fun h => hi (Or.inl h)
    have hib : i ≠ b := fun h => hi (Or.inr h)
    by_cases hy : subalgebraMatrixInl ε w t ∈ ε i
    · by_cases hp : endInProof_2 ε w t = 1 ∧ (s.head?.map fun e => e.2.2) = some i
      · obtain ⟨h1, hs⟩ := hp
        cases s with
        | nil => simp at hs
        | cons e s₀ =>
          obtain ⟨w₀, t₀, x⟩ := e
          simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hs
          subst hs
          have hB' := genInProof_23 hw hB h1 rfl
          refine ⟨s₀, w₀, t₀, hB', genInProof_20 hN hw (genCondition_7 ε) hB hG1Impl hia hib hy h1 rfl,
            genInProof_20 hN hw hc hB hG2Impl hia hib hy h1 rfl, ?_⟩
          rw [← hT, orderDualNumber_2, orderDualNumber_2, (arithmeticIff hN (genCondition_7 ε) hB.1).2 h1, (arithmeticIff hN hc hB.1).2 h1,
            List.append_nil, List.append_nil, subIdentity_239 hbasisInr hab (getLastInProof_2 hN hw hc hB') hia hib]
      · refine ⟨(w, t, i) :: s, matrixGeneralLinearGroup (ε i) (subalgebraMatrixInl ε w t), 1, genInProof_16 hw hB hia hib,
          genInProof_21 hN hw (genCondition_7 ε) hB hG1Impl hia hib hy hp, genInProof_21 hN hw hc hB hG2Impl hia hib hy hp, ?_⟩
        have hr : ∀ (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.DualNumberInProof (d + 2))) (w' : V), arithmeticInProof_283 E ψ w' 1 = [] := by
          intro E ψ w'
          simp [arithmeticInProof_283, oneIdentity_38 hw, dualNumberIdentity_2 hN]
        rw [← hT, orderDualNumber_2, orderDualNumber_2, hr, hr, List.append_nil, List.append_nil,
          subIdentity_239 hbasisInr hab (getLastInProof_2 hN hw hc hB) hia hib]
    · exact ⟨s, w, t, genInProof_19 hw hB hy, genInProof_18 hw (genCondition_7 ε) hB hG1Impl hia hib hy,
        genInProof_18 hw hc hB hG2Impl hia hib hy, hT⟩

end Main

theorem hbasisInrComap : ArithmeticCondition_487 := by
  intro hN hbasisInr hS hw hSB d V _ _ ε a b φ ε' hφ hb ha ho
  obtain ⟨u, hu⟩ := hSB d V ε a b φ ε' hφ hb ha
  have hab : (b : ℕ) = a + 1 := hφ.1
  have hVIdentity := genGenIdentityEq hN hw hφ hb ha ho
  have hle : intermediateFieldGt {a, b} ≤ (intermediateFieldGt {a, b}).comap φ.toMonoidHom := by
    rw [intermediateFieldGt, Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have hga : gen a ∈ intermediateFieldGt {a, b} := Subgroup.subset_closure ⟨a, by simp, rfl⟩
    have hgb : gen b ∈ intermediateFieldGt {a, b} := Subgroup.subset_closure ⟨b, by simp, rfl⟩
    rcases hx with rfl | rfl
    · simp only [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, hφ.2.1]
      exact hgb
    · simp only [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, hφ.2.2.1]
      exact mul_mem (mul_mem hgb hga) hgb
  have hc : GenCondition_5 a b ε ε' φ :=
    ⟨hVIdentity, fun t ht => hle ht, fun x h1 h2 => ⟨hφ.2.2.2 x h1 h2, ho x h1 h2⟩, fun w t ht => (hu w t ht).2.1⟩
  have hLinearIndependentEqBy_2 : ∀ w, ∀ t ∈ intermediateFieldGt {a, b}, epsilonInProof (endInProof_2 ε' w (φ t)) = epsilonInProof (endInProof_2 ε w t) + u (subalgebraMatrixInl ε w t) - u w :=
    fun w t ht => (hu w t ht).2.2
  have hD : ∀ v l, epsilonInProof (endInProof_2 ε' v (φ (matrixNeNatAbs l))) - epsilonInProof (endInProof_2 ε v (matrixNeNatAbs l)) = arithmeticInProof_353 a b ε u v l := by
    intro v l
    obtain ⟨s, w, t, -, hG1Impl, hG2Impl, hT⟩ := pderivEqAeval hN hw hbasisInr hab hc u hLinearIndependentEqBy_2 v l
    have h1 := hG1Impl.1
    simp only [MulAut.one_apply] at h1
    rw [hG2Impl.1, h1, lIdentityEq hN hG2Impl.2, lIdentityEq hN hG1Impl.2, hT]
  have honeImpl : ∀ v g, (endInProof_2 ε' v (φ g) = 1 ↔ endInProof_2 ε v g = 1) := by
    intro v g
    obtain ⟨s, w, t, hB, hG1Impl, hG2Impl, -⟩ := pderivEqAeval hN hw hbasisInr hab hc u hLinearIndependentEqBy_2 v (existsNumberFieldFinrank g)
    rw [(gIdentity_7 hN g).2] at hB hG1Impl hG2Impl
    have key : ∀ (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.DualNumberInProof (d + 2))), GenCondition_5 a b ε E ψ →
        ArithmeticCondition_665 E ψ v g s w t → (endInProof_2 E v (ψ g) = 1 ↔ s = [] ∧ endInProof_2 ε w t = 1) := by
      intro E ψ hc' hG
      rw [hG.1, ← iffNilCons E ψ s, ← arithmeticIff hN hc' hB.1, ← List.append_eq_nil_iff]
      exact ⟨lIdentity_12 hN hG.2, fun h => by rw [h]; simp [matrixNeNatAbs]⟩
    have k1Impl := key ε 1 (genCondition_7 ε) hG1Impl
    simp only [MulAut.one_apply] at k1Impl
    rw [key ε' φ hc hG2Impl, k1Impl]
  refine ⟨?_, fun v g => ⟨hVIdentity v g, honeImpl v g, fun h => ?_⟩⟩
  · rw [((hS (d + 2) a b).2 φ hφ).1 Finset.univ (fun _ => Finset.mem_univ _), Finset.map_univ_equiv]
  · have e1 : endInProof_2 ε v h = endInProof_2 ε v g * endInProof_2 ε (subalgebraMatrixInl ε v g) (g⁻¹ * h) := by
      rw [← mulEqAdd_8 hw, mul_inv_cancel_left]
    have e2 : endInProof_2 ε' v (φ h) = endInProof_2 ε' v (φ g) * endInProof_2 ε' (subalgebraMatrixInl ε v g) (φ (g⁻¹ * h)) := by
      rw [← hVIdentity v g, ← mulEqAdd_8 hw, ← map_mul, mul_inv_cancel_left]
    have m1 : (endInProof_2 ε v g)⁻¹ * endInProof_2 ε v h = endInProof_2 ε (subalgebraMatrixInl ε v g) (g⁻¹ * h) := by
      rw [e1, inv_mul_cancel_left]
    have prodEqMul : (endInProof_2 ε' v (φ g))⁻¹ * endInProof_2 ε' v (φ h) = endInProof_2 ε' (subalgebraMatrixInl ε v g) (φ (g⁻¹ * h)) := by
      rw [e2, inv_mul_cancel_left]
    unfold cardIdentity_7
    rw [m1, prodEqMul]
    have Dg := hD v (existsNumberFieldFinrank g)
    have mvPowerSeries_7 := hD (subalgebraMatrixInl ε v g) (existsNumberFieldFinrank (g⁻¹ * h))
    have mkSingle := hD v (existsNumberFieldFinrank g ++ existsNumberFieldFinrank (g⁻¹ * h))
    rw [(gIdentity_7 hN g).2] at Dg
    rw [(gIdentity_7 hN (g⁻¹ * h)).2] at mvPowerSeries_7
    rw [addIdentity_1181 hw, mulIdentity_80, (gIdentity_7 hN g).2, (gIdentity_7 hN (g⁻¹ * h)).2, mul_inv_cancel_left] at mkSingle
    linarith

end Arithmetic.MilnorWood.TranspositionSystems

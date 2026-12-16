module
public import P.Framework.DyadicCycleBound.SumProductFormulas.CutOutInWeight

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open Fintype (card)
noncomputable section

section
variable {S A B J C C' : Type} [Fintype S] [Fintype A] [Fintype B] [Fintype J]

def SubmoduleConditionCondition_28 (c : S → C) (v : S → submoduleInProof_3) (n : A → C) (v' : A → submoduleInProof_3) : Prop :=
  ∀ k, ∑ s, adjoinEqTop (c s = k) * v s = ∑ a, adjoinEqTop (n a = k) * v' a

namespace SubmoduleConditionCondition_28
variable {c : S → C} {v : S → submoduleInProof_3} {n : A → C} {v' : A → submoduleInProof_3}

private lemma pairEqExpBound (G : C → submoduleInProof_3) {T : Finset C} (hT : ∀ s, c s ∈ T) :
    ∑ s, G (c s) * v s = ∑ k ∈ T, G k * ∑ s, adjoinEqTop (c s = k) * v s := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single_of_mem (c s) (hT s)]
  · rw [oneIdentity_2 rfl, one_mul]
  · intro k _ hk
    rw [valueEqZero_9 (Ne.symm hk), zero_mul, mul_zero]

lemma expBound (h : SubmoduleConditionCondition_28 c v n v') (G : C → submoduleInProof_3) : ∑ s, G (c s) * v s = ∑ a, G (n a) * v' a := by
  rw [pairEqExpBound G (T := univ.image c ∪ univ.image n) fun s => mem_union_left _ (mem_image_of_mem _ (mem_univ _)),
    pairEqExpBound (c := n) (v := v') G fun a => mem_union_right _ (mem_image_of_mem _ (mem_univ _))]
  exact sum_congr rfl fun k _ => by rw [h k]

lemma productSubmodules {S : J → Type} [∀ j, Fintype (S j)] {c : ∀ j, S j → C} {v : ∀ j, S j → submoduleInProof_3} {n : J → A → C}
    {v' : J → A → submoduleInProof_3} (h : ∀ j, SubmoduleConditionCondition_28 (c j) (v j) (n j) (v' j)) :
    SubmoduleConditionCondition_28 (fun (s : ∀ j, S j) j => c j (s j)) (fun s => ∏ j, v j (s j)) (fun (a : J → A) j => n j (a j))
      fun a => ∏ j, v' j (a j) := by
  intro k
  have e1 : ∀ s : ∀ j, S j, (adjoinEqTop ((fun j => c j (s j)) = k) : submoduleInProof_3) * ∏ j, v j (s j) =
      ∏ j, adjoinEqTop (c j (s j) = k j) * v j (s j) := fun s => by
    rw [prod_mul_distrib, prodIdentity, propextExactsEq funext_iff]
  have e2 : ∀ a : J → A, (adjoinEqTop ((fun j => n j (a j)) = k) : submoduleInProof_3) * ∏ j, v' j (a j) =
      ∏ j, adjoinEqTop (n j (a j) = k j) * v' j (a j) := fun a => by
    rw [prod_mul_distrib, prodIdentity, propextExactsEq funext_iff]
  rw [sum_congr rfl fun s _ => e1 s, sum_congr rfl fun a _ => e2 a,
    sumIdentity_8 (fun j x => (adjoinEqTop (c j x = k j) : submoduleInProof_3) * v j x),
    sumIdentity_8 (X := fun _ => A) (fun j x => (adjoinEqTop (n j x = k j) : submoduleInProof_3) * v' j x)]
  exact prod_congr rfl fun j _ => h j (k j)
end SubmoduleConditionCondition_28
end

def submoduleCondition_18 {U : Type} [Fintype U] (st : U → addMonoidAlgebra) (c : Bool) : ℕ := #{v | st v = some c}

def SubmoduleCondition_53 (D i : ℕ) (p : AddMonoidAlgebraData) (U : Type) [Fintype U] (m : ℕ) {A : Type} [Fintype A] (w : submoduleInProof_3) (w' : A → submoduleInProof_3)
    (n : A → Bool → ℕ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (L : Y → submoduleInProof_3) (I : Y → U → Prop) (g : Y → U → addMonoidAlgebra → submoduleInProof_3),
    (∀ y, CoeffSupportCondition 0 i (L y)) ∧ ∑ y, idealEqLog D (L y) ≤ 2 ^ m ∧ (∀ y v, ConstVarSaturationData D i p (I y v) (g y v)) ∧
    w = ∑ y, L y * ∏ v, adjoinEqTop (I y v) ∧
    ∀ G : (Bool → ℕ) → submoduleInProof_3, ∑ y, L y * ∑ st : U → addMonoidAlgebra, G (submoduleCondition_18 st) * ∏ v, g y v (st v) = ∑ a, G (n a) * w' a

section
variable {U U' J Y : Type} [Fintype U] [Fintype U'] [Fintype J] [Fintype Y]
lemma cardFilterSumCompGt (e : U' ≃ U) (st : U → addMonoidAlgebra) : submoduleCondition_18 (fun v => st (e v)) = submoduleCondition_18 st := by
  funext b
  simp only [submoduleCondition_18, card_filter]
  exact e.sum_comp fun v => if st v = some b then 1 else 0
lemma elimIdentity_46 (st : U → addMonoidAlgebra) : submoduleCondition_18 (Sum.elim st fun _ : U' => none) = submoduleCondition_18 st := by
  funext b
  simp only [submoduleCondition_18, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte,
    sum_const_zero, add_zero]
  exact sum_congr rfl fun a _ => by congr
lemma sumIdentity_431 (st : J × U → addMonoidAlgebra) : submoduleCondition_18 st = ∑ j, submoduleCondition_18 fun v => st (j, v) := by
  funext b
  simp only [submoduleCondition_18, card_filter, Finset.sum_apply, Fintype.sum_prod_type]

lemma sumProdTypeMulSumEq (L : Y → submoduleInProof_3) (g : Y → U → addMonoidAlgebra → submoduleInProof_3) (G : (Bool → ℕ) → submoduleInProof_3) :
    ∑ y, L y * ∑ st : U → addMonoidAlgebra, G (submoduleCondition_18 st) * ∏ v, g y v (st v) =
      ∑ t : Y × (U → addMonoidAlgebra), G (submoduleCondition_18 t.2) * (L t.1 * ∏ v, g t.1 v (t.2 v)) := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun y _ => by rw [mul_sum]; exact sum_congr rfl fun st _ => mul_left_comm _ _ _
end

namespace SubmoduleCondition_53
variable {D i u m m' : ℕ} {p : AddMonoidAlgebraData} {U U' A B J : Type} [Fintype U] [Fintype U'] [Fintype A] [Fintype B]
  [Fintype J] {w : submoduleInProof_3} {w' : A → submoduleInProof_3} {n : A → Bool → ℕ}

lemma rename (h : SubmoduleCondition_53 D i p U m w w' n) (e : U' ≃ U) : SubmoduleCondition_53 D i p U' m w w' n := by
  obtain ⟨Y, _, L, I, g, hL, hN, hT, hw, hG⟩ := h
  refine ⟨Y, inferInstance, L, fun y v => I y (e v), fun y v => g y (e v), hL, hN, fun y v => hT y (e v), ?_, ?_⟩
  · rw [hw]
    exact sum_congr rfl fun y _ => by rw [e.prod_comp fun v => (adjoinEqTop (I y v) : submoduleInProof_3)]
  · intro G
    rw [← hG G]
    refine sum_congr rfl fun y _ => congrArg (L y * ·) ?_
    refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl addMonoidAlgebra)) _ _ fun st => ?_
    show _ = G (submoduleCondition_18 fun v => st (e.symm v)) * ∏ v, g y v (st (e.symm v))
    rw [cardFilterSumCompGt e.symm st, ← e.prod_comp fun v => g y v (st (e.symm v))]
    simp

lemma mvPolynomialIdentity_6 (h : SubmoduleCondition_53 D i p U m w w' n) (U' : Type) [Fintype U'] : SubmoduleCondition_53 D i p (U ⊕ U') m w w' n := by
  obtain ⟨Y, _, L, I, g, hL, hN, hT, hw, hG⟩ := h
  refine ⟨Y, inferInstance, L, fun y => Sum.elim (I y) fun _ => True,
    fun y => Sum.elim (g y) fun _ s => adjoinEqTop (s = none), hL, hN, fun y v => ?_, ?_, ?_⟩
  · cases v with
    | inl u => exact hT y u
    | inr _ => exact ConstVarSaturationData.sumSmallGt p
  · rw [hw]
    refine sum_congr rfl fun y _ => ?_
    rw [Fintype.prod_sum_type]
    simp
  · intro G
    rw [← hG G]
    refine sum_congr rfl fun y _ => congrArg (L y * ·) ?_
    rw [inlEqSum]
    refine sum_congr rfl fun s _ => ?_
    have key : ∀ t : U' → addMonoidAlgebra,
        G (submoduleCondition_18 (Sum.elim s t)) * ∏ v, Sum.elim (g y) (fun _ (x : addMonoidAlgebra) => (adjoinEqTop (x = none) : submoduleInProof_3)) v (Sum.elim s t v)
          = adjoinEqTop (t = fun _ => none) * (G (submoduleCondition_18 (Sum.elim s t)) * ∏ u, g y u (s u)) := fun t => by
      rw [Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [prodIdentity, propextExactsEq (p := ∀ x, t x = none) (q := t = fun _ => none)
        ⟨fun h => funext h, fun h x => by rw [h]⟩]
      ring
    refine (sum_congr rfl fun t _ => key t).trans ?_
    rw [sumIdentity_4, elimIdentity_46]

lemma fin (h : SubmoduleCondition_53 D i p U m w w' n) (hu : card U ≤ u) : SubmoduleCondition_53 D i p (Fin u) m w w' n := by
  exact (h.mvPolynomialIdentity_6 (Fin (u - card U))).rename
    (Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_sum]; omega))

lemma inlMemInr {w : J → submoduleInProof_3} {w' : J → A → submoduleInProof_3} {n : J → A → Bool → ℕ} (h : ∀ j, SubmoduleCondition_53 D i p U m (w j) (w' j) (n j)) :
    SubmoduleCondition_53 D i p (J × U) (card J * m) (∏ j, w j) (fun a : J → A => ∏ j, w' j (a j)) fun a => ∑ j, n j (a j) := by
  choose Y hY L I g hL hN hT hw hG using h
  let _ : ∀ j, Fintype (Y j) := hY
  refine ⟨∀ j, Y j, inferInstance, fun y => ∏ j, L j (y j), fun y v => I v.1 (y v.1) v.2,
    fun y v => g v.1 (y v.1) v.2, fun y => CoeffSupportCondition.inlMemInr fun j _ => hL j (y j), ?_, fun y v => hT v.1 (y v.1) v.2, ?_, ?_⟩
  · calc ∑ y : (∀ j, Y j), idealEqLog D (∏ j, L j (y j)) ≤ ∑ y : (∀ j, Y j), ∏ j, idealEqLog D (L j (y j)) :=
          sum_le_sum fun y _ => prodBound _ _
      _ = ∏ j, ∑ y, idealEqLog D (L j y) := sumIdentity_8 fun j y => idealEqLog D (L j y)
      _ ≤ ∏ _j : J, (2 : ℝ) ^ m := prod_le_prod₀ (fun j _ => sum_nonneg fun y _ => valueNonneg _ _) fun j _ => hN j
      _ = 2 ^ (card J * m) := by rw [prod_const, card_univ, ← pow_mul, mul_comm m]
  · rw [prod_congr rfl fun j _ => hw j, ← sumIdentity_8 fun j y => L j y * ∏ v, (adjoinEqTop (I j y v) : submoduleInProof_3)]
    refine sum_congr rfl fun y _ => ?_
    rw [prod_mul_distrib, Fintype.prod_prod_type]
  · intro G
    have ht : ∀ j, SubmoduleConditionCondition_28 (fun t : Y j × (U → addMonoidAlgebra) => submoduleCondition_18 t.2) (fun t => L j t.1 * ∏ u, g j t.1 u (t.2 u))
        (n j) (w' j) := fun j k => by
      have hk := hG j fun x => adjoinEqTop (x = k)
      rw [sumProdTypeMulSumEq (L j) (g j) fun x => adjoinEqTop (x = k)] at hk
      exact hk
    have hw2Impl := (SubmoduleConditionCondition_28.productSubmodules ht).expBound fun f => G (∑ j, f j)
    let e : (∀ j, Y j × (U → addMonoidAlgebra)) ≃ (∀ j, Y j) × (J × U → addMonoidAlgebra) :=
      { toFun := fun s => (fun j => (s j).1, fun v => (s v.1).2 v.2)
        invFun := fun t j => (t.1 j, fun u => t.2 (j, u))
        left_inv := fun s => rfl
        right_inv := fun t => rfl }
    rw [sumProdTypeMulSumEq]
    refine (Fintype.sum_equiv e _ _ fun s => ?_).symm.trans hw2Impl
    show _ = G (submoduleCondition_18 fun v : J × U => (s v.1).2 v.2) *
      ((∏ j, L j (s j).1) * ∏ v : J × U, g v.1 (s v.1).1 v.2 ((s v.1).2 v.2))
    rw [sumIdentity_431, prod_mul_distrib, Fintype.prod_prod_type]

lemma comapAlgebraMap {w : B → submoduleInProof_3} {w' : B → A → submoduleInProof_3} {n : B → A → Bool → ℕ} (h : ∀ b, SubmoduleCondition_53 D i p U m (w b) (w' b) (n b))
    (M : B → submoduleInProof_3) (he : ∀ b, CoeffSupportCondition 0 i (M b)) (hM : ∑ b, idealEqLog D (M b) ≤ 2 ^ m') :
    SubmoduleCondition_53 D i p U (m' + m) (∑ b, M b * w b) (fun a : B × A => M a.1 * w' a.1 a.2) fun a => n a.1 a.2 := by
  choose Y hY L I g hL hN hT hw hG using h
  let _ : ∀ b, Fintype (Y b) := hY
  refine ⟨Σ b, Y b, inferInstance, fun x => M x.1 * L x.1 x.2, fun x => I x.1 x.2, fun x => g x.1 x.2,
    fun x => (he x.1).mul (hL x.1 x.2), ?_, fun x => hT x.1 x.2, ?_, ?_⟩
  · calc ∑ x : (Σ b, Y b), idealEqLog D (M x.1 * L x.1 x.2) ≤ ∑ x : (Σ b, Y b), idealEqLog D (M x.1) * idealEqLog D (L x.1 x.2) :=
          sum_le_sum fun x _ => mulLeCard
      _ = ∑ b, idealEqLog D (M b) * ∑ y, idealEqLog D (L b y) := by rw [Fintype.sum_sigma]; simp_rw [mul_sum]
      _ ≤ ∑ b, idealEqLog D (M b) * 2 ^ m := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hN b) (valueNonneg _ _)
      _ = (∑ b, idealEqLog D (M b)) * 2 ^ m := (sum_mul ..).symm
      _ ≤ 2 ^ m' * 2 ^ m := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = 2 ^ (m' + m) := (pow_add ..).symm
  · rw [Fintype.sum_sigma]
    refine sum_congr rfl fun b _ => ?_
    rw [hw b, mul_sum]
    simp only [mul_assoc]
  · intro G
    rw [Fintype.sum_sigma, Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => ?_
    calc ∑ y, M b * L b y * ∑ st : U → addMonoidAlgebra, G (submoduleCondition_18 st) * ∏ v, g b y v (st v)
        = M b * ∑ y, L b y * ∑ st : U → addMonoidAlgebra, G (submoduleCondition_18 st) * ∏ v, g b y v (st v) := by
          rw [mul_sum]; simp only [mul_assoc]
      _ = ∑ a, G (n b a) * (M b * w' b a) := by
          rw [hG b G, mul_sum]; exact sum_congr rfl fun a _ => mul_left_comm _ _ _
end SubmoduleCondition_53

end
end ArithmeticProofFramework.DyadicCycleBound

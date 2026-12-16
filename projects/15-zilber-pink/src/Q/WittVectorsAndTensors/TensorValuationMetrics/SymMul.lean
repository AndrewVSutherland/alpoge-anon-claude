module
public import Q.WittVectorsAndTensors.TensorValuationMetrics.ValueEqZero
public import Mathlib.Data.Nat.Choose.Sum
public import Q.WittVectorsAndTensors.TensorValuationMetrics.Push
public import Q.WittVectorsAndTensors.TensorValuationMetrics.PowIdentity
public import Q.WittVectorsAndTensors.TensorValuationMetrics.MvPolynomialPolynomial
public import Q.WittVectorsAndTensors.TensorValuationMetrics.Matrix
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Q.WittVectorsAndTensors.TensorValuationMetrics.Module
public import Mathlib.Data.Sym.Card

@[expose] public section

namespace MulUnusedSectionVarsTheory
open Finset
set_option linter.unusedSectionVars false

variable {K V W X Y ι : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Inhabited V] [Fintype W] [DecidableEq W] [Inhabited W] [Fintype ι] {φ : DerivationConstLinOrdCases K V → ℝ}
  {Q : Finset V} {a b c : V}

noncomputable def detNeAlgebraMap (K X : Type) [Field K] (Q : Finset V) (x : V → X) : K :=
  adjoinEqTop (∀ u ∈ Q, ∀ v ∈ Q, x u = x v)
noncomputable def valuationLtIsAlgebraic (φ : DerivationConstLinOrdCases K V → ℝ) (Q : Finset V) : ℝ :=
  Real.log (φ (matrixInProof_26 (detNeAlgebraMap K Bool Q))) / Real.log 2

lemma submoduleAddSubmonoid.matrixBound_15 (h : submoduleAddSubmonoid φ) (hc : Fintype.card X ≤ Fintype.card Y) (Q) :
    φ (matrixInProof_26 (detNeAlgebraMap K X Q)) ≤ φ (matrixInProof_26 (detNeAlgebraMap K Y Q)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.intermediateFieldGt (fun _ => e) fun x => by simp [detNeAlgebraMap, e.injective.eq_iff]

lemma submoduleAddSubmonoid.matrixIdentity_687 (h : submoduleAddSubmonoid φ) (n Q) :
    φ (matrixInProof_26 (detNeAlgebraMap K (Fin n → X) Q)) = φ (matrixInProof_26 (detNeAlgebraMap K X Q)) ^ n := by
  rw [← h.pow]
  congr 2
  funext z
  simp only [finrankEqSubmodule, detNeAlgebraMap, prodIdentity, funext_iff]
  congr 1
  exact propext ⟨fun H i u hu v hvImpl => H u hu v hvImpl i, fun H u hu v hvImpl i => H i u hu v hvImpl⟩

lemma submoduleAddSubmonoid.oneLeMatrix_2 (h : submoduleAddSubmonoid φ) [Nonempty X] (Q) : 1 ≤ φ (matrixInProof_26 (detNeAlgebraMap K X Q)) :=
  h.logBound_2 _ (fun _ => Classical.arbitrary X) (by simp [detNeAlgebraMap, adjoinEqTop])

lemma submoduleAddSubmonoid.valueNonneg_202 (h : submoduleAddSubmonoid φ) (Q) : 0 ≤ valuationLtIsAlgebraic φ Q :=
  div_nonneg (Real.log_nonneg (h.oneLeMatrix_2 (X := Bool) Q)) (Real.log_nonneg one_le_two)

lemma submoduleAddSubmonoid.matrixEqPow_18 (h : submoduleAddSubmonoid φ) (Q) : φ (matrixInProof_26 (detNeAlgebraMap K Bool Q)) = 2 ^ valuationLtIsAlgebraic φ Q := by
  rw [valuationLtIsAlgebraic, Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
    Real.exp_log (by linarith [h.oneLeMatrix_2 (X := Bool) Q])]

lemma submoduleAddSubmonoid.matrixEqCard_8 (h : submoduleAddSubmonoid φ) [Nonempty X] (Q) :
    φ (matrixInProof_26 (detNeAlgebraMap K X Q)) = (Fintype.card X : ℝ) ^ valuationLtIsAlgebraic φ Q := by
  have s0 := h.valueNonneg_202 Q
  have hp : ∀ (t : ℝ) (k : ℕ), 0 ≤ t → (t ^ valuationLtIsAlgebraic φ Q) ^ k = (t ^ k) ^ valuationLtIsAlgebraic φ Q := fun t k ht => by
    rw [← Real.rpow_mul_natCast ht, mul_comm, Real.rpow_natCast_mul ht]
  have key : ∀ n : ℕ, ∃ k : ℕ, (2 : ℝ) ^ k ≤ (Fintype.card X : ℝ) ^ n ∧
      (Fintype.card X : ℝ) ^ n ≤ 2 ^ (k + 1) ∧ (2 ^ valuationLtIsAlgebraic φ Q) ^ k ≤ φ (matrixInProof_26 (detNeAlgebraMap K X Q)) ^ n ∧
      φ (matrixInProof_26 (detNeAlgebraMap K X Q)) ^ n ≤ 2 ^ valuationLtIsAlgebraic φ Q * (2 ^ valuationLtIsAlgebraic φ Q) ^ k := fun n => by
    have h1 := Nat.pow_log_le_self 2 (pow_ne_zero n (Fintype.card_ne_zero (α := X)))
    have h2 := Nat.lt_pow_succ_log_self one_lt_two (Fintype.card X ^ n)
    refine ⟨_, by exact_mod_cast h1, by exact_mod_cast h2.le, ?_, ?_⟩
    · rw [← h.matrixEqPow_18, ← h.matrixIdentity_687, ← h.matrixIdentity_687]
      exact h.matrixBound_15 (by simpa using h1) Q
    · rw [← h.matrixEqPow_18, ← pow_succ', ← h.matrixIdentity_687, ← h.matrixIdentity_687]
      exact h.matrixBound_15 (by simpa using h2.le) Q
  apply le_antisymm
  · refine aNonpos (C := 2 ^ valuationLtIsAlgebraic φ Q) 0 (by positivity) fun n => ?_
    obtain ⟨k, h1, -, -, h4⟩ := key n
    rw [pow_zero, mul_one, hp _ _ (by positivity)]
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hp _ _ zero_le_two]
    exact Real.rpow_le_rpow (by positivity) h1 s0
  · refine aNonpos (C := 2 ^ valuationLtIsAlgebraic φ Q) 0 (by linarith [h.oneLeMatrix_2 (X := X) Q]) fun n => ?_
    obtain ⟨k, -, h2, h3, -⟩ := key n
    rw [pow_zero, mul_one, hp _ _ (by positivity)]
    calc _ ≤ ((2 : ℝ) ^ (k + 1)) ^ valuationLtIsAlgebraic φ Q := Real.rpow_le_rpow (by positivity) h2 s0
      _ = 2 ^ valuationLtIsAlgebraic φ Q * (2 ^ valuationLtIsAlgebraic φ Q) ^ k := by rw [← hp _ _ zero_le_two, pow_succ']
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

lemma unfoldAevalIdentityEq_2 (u v w : V) : valuationLtIsAlgebraic φ {u, v, w} = g φ u v w := by
  have : detNeAlgebraMap K Bool {u, v, w} = aevalIdentity K Bool u v w := by
    funext x
    simp only [detNeAlgebraMap, aevalIdentity]
    congr 1
    apply propext
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    grind
  simp only [valuationLtIsAlgebraic, g, this]
lemma insertMulIdentityEq (u v : V) : valuationLtIsAlgebraic φ {u, v} = d φ u v := by
  rw [d, ← unfoldAevalIdentityEq_2, insert_eq_of_mem (mem_singleton_self v)]
lemma insertEqMul (ha : a ∈ Q) (x : V → X) :
    detNeAlgebraMap K X (insert c Q) x = adjoinEqTop (x a = x c) * detNeAlgebraMap K X Q x := by
  rw [detNeAlgebraMap, detNeAlgebraMap, mulIdentity_11]
  congr 1
  simp only [mem_insert, eq_iff_iff]
  grind
lemma submoduleAddSubmonoid.insertLeAdd (h : submoduleAddSubmonoid φ) (ha : a ∈ Q) (c) : valuationLtIsAlgebraic φ (insert c Q) ≤ d φ a c + valuationLtIsAlgebraic φ Q := by
  apply indAllInProof
  rw [← h.matrixEqPow_18 (insert c Q), show detNeAlgebraMap K Bool (insert c Q) = fun x => adjoinEqTop (x a = x c) *
    detNeAlgebraMap K Bool Q x from funext (insertEqMul ha)]
  have := h.matrixLePow_10 _ _ (h.logLePow_11 (r := 1) (by simp) a c id id) (h.matrixEqPow_18 Q).le
  rw [one_mul] at this
  exact this

omit [Fintype X] in
lemma MeasureSubgroupEquivCondition.univInProof_22 {S : ι → (V → X) → K} {T : (V → Y) → K} (h : ∀ t, MeasureSubgroupEquivCondition (S t) T) :
    MeasureSubgroupEquivCondition (∑ t, S t) (kroneckerMapEqTrace (detNeAlgebraMap K ι univ) T) :=
  MeasureSubgroupEquivCondition.name (Z := fun _ => Y) (fun _ p => (p.1, p.2))
    (fun t => (h t).trans (MeasureSubgroupEquivCondition.sub' (fun _ y => y) fun y => by simp [kroneckerMapEqTrace, detNeAlgebraMap, adjoinEqTop]))
    fun z hz v => by
      by_contra hvImpl
      apply hz
      simp only [kroneckerMapEqTrace, detNeAlgebraMap, adjoinEqTop]
      rw [if_neg (by simp only [mem_univ, true_implies, not_forall]; exact ⟨v, default, hvImpl⟩),
        zero_mul]

lemma submoduleAddSubmonoid.pull (h : submoduleAddSubmonoid φ) (σ : W → V) :
    ∃ ψ : DerivationConstLinOrdCases K W → ℝ, submoduleAddSubmonoid ψ ∧ ∀ a b, d ψ a b = d φ (σ a) (σ b) := by
  have hψ : submoduleAddSubmonoid fun S : DerivationConstLinOrdCases K W => φ (matrixInProof_26 (push σ S.f)) :=
    { mono := fun S T H => h.finrankBound (MeasureSubgroupEquivCondition.push σ H)
      add := fun X _ F G => h.add _ (push σ F) (push σ G)
      zero := fun X _ => h.zero _
      one := by
        show φ (matrixInProof_26 (push σ fun _ : W → Unit => (1 : K))) = 1
        rw [← h.one]
        exact le_antisymm (h.intermediateFieldGt (fun _ _ => ()) fun _ => rfl)
          (h.intermediateFieldGt (fun _ _ _ => ()) fun _ => rfl)
      mul := fun S T => by
        show φ (matrixInProof_26 (push σ (kroneckerMapEqTrace S.f T.f))) = φ (matrixInProof_26 (push σ S.f)) * φ (matrixInProof_26 (push σ T.f))
        rw [← h.mul']
        exact le_antisymm (h.intermediateFieldGt (fun _ z => (fun w => (z w).1, fun w => (z w).2)) fun _ => rfl)
          (h.intermediateFieldGt (fun _ y w => (y.1 w, y.2 w)) fun _ => rfl) }
  refine ⟨_, hψ, fun a b => le_antisymm (indAllInProof ?_) (indAllInProof ?_)⟩ <;> unfold d
  · rw [← hψ.matrixEqPow_5]
    show φ (matrixInProof_26 (push σ (aevalIdentity K Bool a b b))) ≤ _
    have e : push σ (aevalIdentity K Bool a b b) = fun z : V → W → Bool => adjoinEqTop (z (σ a) a = z (σ b) b) := by
      funext z
      simp only [push, aevalIdentity, and_self]
    rw [e]
    have := h.logLePow_11 (r := 1) (by simp) (σ a) (σ b) (fun f : W → Bool => f a) fun f => f b
    rw [one_mul] at this
    exact this
  · rw [← h.matrixEqPow_5, ← hψ.matrixEqPow_5]
    exact h.intermediateFieldGt (fun _ x _ => x) fun _ => rfl

abbrev Sub (k j : ℕ) := {B : Finset (Fin k) // #B = j}
lemma isLeftIff {k i j : ℕ} (e : k = i + j) : ∃ E : Sub k i → (Fin i ⊕ Fin j ≃ Fin k),
    ∀ B t, E B t ∈ B.1 ↔ t.isLeft := by
  classical
  have eA : ∀ B : Sub k i, Fin i ≃ {a // a ∈ B.1} := fun B =>
    (Fintype.equivFinOfCardEq (by simp [B.2])).symm
  have eB : ∀ B : Sub k i, Fin j ≃ {a // a ∉ B.1} := fun B => (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, B.2, Fintype.card_fin]; omega)).symm
  refine ⟨fun B => ((eA B).sumCongr (eB B)).trans (Equiv.sumCompl _), fun B t => ?_⟩
  rcases t with t | t
  · simpa using (eA B t).2
  · simpa using (eB B t).2
lemma prodEqSub (k : ℕ) (F G : Fin k → K) : ∏ i, (F i + G i) =
    ∑ j : Fin (k + 1), ∑ B : Sub k j, ∏ i, if i ∈ B.1 then F i else G i := by
  classical
  rw [Fintype.prod_add, ← Fintype.sum_fiberwise fun B : Finset (Fin k) =>
    (⟨#B, Nat.lt_succ_of_le ((card_le_univ B).trans_eq (Fintype.card_fin k))⟩ : Fin (k + 1))]
  refine Fintype.sum_congr _ _ fun j => Fintype.sum_equiv
    (Equiv.subtypeEquivRight fun B => by simp [Fin.ext_iff]) _ _ fun B => ?_
  rw [prod_ite]
  congr 2 <;> ext <;> simp
lemma prodEqInl {k i j : ℕ} {B : Sub k i} {E : Fin i ⊕ Fin j ≃ Fin k}
    (hE : ∀ t, E t ∈ B.1 ↔ t.isLeft) (F G : Fin k → K) :
    (∏ t, if t ∈ B.1 then F t else G t) = (∏ t, F (E (.inl t))) * ∏ t, G (E (.inr t)) := by
  rw [← E.prod_comp, Fintype.prod_sum_type]
  congr 1 <;> refine Fintype.prod_congr _ _ fun t => ?_ <;> simp [hE]
lemma subInProof_136 {k j : ℕ} (h : j ≤ k) : Nonempty (Sub k j) :=
  Fintype.card_pos_iff.1 (by rw [Fintype.card_finset_len, Fintype.card_fin]; exact Nat.choose_pos h)

lemma submoduleAddSubmonoid.matrixLeUniv_2 (h : submoduleAddSubmonoid φ) (F G : (V → X) → K) {A : ℝ} (hF : φ (matrixInProof_26 F) ≤ 2 ^ A)
    (hG : φ (matrixInProof_26 G) ≤ 2 ^ A) : φ (matrixInProof_26 (F + G)) ≤ 2 ^ (valuationLtIsAlgebraic φ univ + A) := by
  refine aNonpos (C := 1) 1 (by positivity) fun n => ?_
  rw [← h.pow, one_mul, pow_one]
  refine (h.infinitePlaceLeLogHeight (b := (2 ^ (valuationLtIsAlgebraic φ univ + A)) ^ n) (fun j : Fin (n + 1) =>
      ∑ B : Sub n j, fun z : V → Fin n → X =>
        ∏ i, if i ∈ B.1 then F (fun v => z v i) else G fun v => z v i)
    (fun z => by simp only [Finset.sum_apply]; exact prodEqSub n _ _) fun j => ?_).trans_eq
    (by simp)
  have hj := j.isLt
  obtain ⟨E, hE⟩ := isLeftIff (show n = j + (n - j) by omega)
  have := subInProof_136 (show (j : ℕ) ≤ n by omega)
  refine (h.finrankBound (MeasureSubgroupEquivCondition.univInProof_22 (T := kroneckerMapEqTrace (finrankEqSubmodule j F) (finrankEqSubmodule (n - j) G)) fun B =>
    MeasureSubgroupEquivCondition.sub' (fun _ (x : Fin n → X) => (fun t => x (E B (.inl t)), fun t => x (E B (.inr t))))
    fun z : V → Fin n → X =>
      prodEqInl (hE B) (fun i => F fun v => z v i) fun i => G fun v => z v i)).trans ?_
  have e : ((2 : ℝ) ^ (valuationLtIsAlgebraic φ univ + A)) ^ n =
      (2 ^ valuationLtIsAlgebraic φ univ) ^ n * ((2 ^ A) ^ (j : ℕ) * (2 ^ A) ^ (n - j)) := by
    rw [Real.rpow_add two_pos, mul_pow, ← pow_add, Nat.add_sub_cancel' (by omega)]
  rw [h.mul', h.mul', h.pow, h.pow, h.matrixEqCard_8, e]
  refine mul_le_mul ?_ (mul_le_mul (pow_le_pow_left₀ (h.valueNonneg_3 _) hF _)
    (pow_le_pow_left₀ (h.valueNonneg_3 _) hG _) (pow_nonneg (h.valueNonneg_3 _) _) (by positivity))
    (mul_nonneg (pow_nonneg (h.valueNonneg_3 _) _) (pow_nonneg (h.valueNonneg_3 _) _)) (by positivity)
  rw [← Real.rpow_mul_natCast two_pos.le, mul_comm, Real.rpow_natCast_mul two_pos.le]
  refine Real.rpow_le_rpow (by positivity) ?_ (h.valueNonneg_202 _)
  exact_mod_cast (show Fintype.card (Sub n j) ≤ 2 ^ n by
    rw [Fintype.card_finset_len, Fintype.card_fin]; exact Nat.choose_le_two_pow _ _)

def q4Impl {A B C D : Type} (a b c e : V) (F : A → B → C → D → K) (z : V → A × B × C × D) : K :=
  F (z a).1 (z b).2.1 (z c).2.2.1 (z e).2.2.2
lemma submoduleAddSubmonoid.matrixBound_83 {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (h : submoduleAddSubmonoid φ)
    {r : ℝ} (hr : (Fintype.card A : ℝ) ≤ 2 ^ r) (a b c e p : V) (F : A → B → C → D → K) :
    φ (matrixInProof_26 (q4Impl a b c e F)) ≤ 2 ^ (r * d φ a p) * φ (matrixInProof_26 (q4Impl b c e p fun y z w x => F x y z w)) :=
  (h.move hr a p fun t (y : V → B × C × D) => F t (y b).1 (y c).2.1 (y e).2.2).trans
    (mul_le_mul_of_nonneg_left (h.intermediateFieldGt (fun _ z => (z.2.1, z.2.2.1, z.2.2.2, z.1)) fun _ => rfl)
      (by positivity))
lemma submoduleAddSubmonoid.matrixLePow_9 (h : submoduleAddSubmonoid φ) {l m r : ℝ} (hl : (Fintype.card X : ℝ) ≤ 2 ^ l)
    (hm : (Fintype.card Y : ℝ) ≤ 2 ^ m) (hr : (Fintype.card ι : ℝ) ≤ 2 ^ r) (a b c e q : V)
    (α β : X × Y → ι → K) : φ (matrixInProof_26 (q4Impl a b c e fun x y z w => ∑ i, α (x, y) i * β (z, w) i)) ≤
      2 ^ (l * d φ a b + m * d φ b b + l * d φ c q + m * d φ e q + r * d φ b q) := by
  refine ((h.matrixBound_83 hl a b c e b _).trans (mul_le_mul_of_nonneg_left
    ((h.matrixBound_83 hm b c e b b _).trans
    (mul_le_mul_of_nonneg_left ((h.matrixBound_83 hl c e b b q _).trans (mul_le_mul_of_nonneg_left
    ((h.matrixBound_83 hm e b b q q _).trans (mul_le_mul_of_nonneg_left (h.uNeFinrank hr b q
    (fun (z : X × Y × X × Y) i => α (z.1, z.2.1) i) fun z i => β (z.2.2.1, z.2.2.2) i)
    (by positivity))) (by positivity))) (by positivity))) (by positivity))).trans_eq ?_
  simp only [← Real.rpow_add two_pos, add_assoc]

theorem addLeMax_2 (m v : ℕ) (hvImpl : v ≤ m) : ∃ l : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    [Inhabited V] (φ : DerivationConstLinOrdCases K V → ℝ), submoduleAddSubmonoid φ → ∀ a b c e b' e',
    l * d φ a c + m * d φ b e ≤ (d φ a b + d φ a c + d φ a e + d φ a b' + d φ a e') +
      max (l * (d φ a b + d φ b b' + d φ b' c) + m * d φ b' e + (v + 1) * d φ b b')
        (l * (d φ a e + d φ e e' + d φ e' c) + m * d φ b e' - v * d φ e e') := by
  obtain ⟨i, hi⟩ : ∃ i, 2 ^ (m - v) = i + 1 := ⟨_, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ m = n + 1 := ⟨_, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  obtain ⟨Y, _, _, _, hY⟩ : ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (_ : Inhabited Y),
    Fintype.card Y = n + 1 := ⟨Fin (n + 1), inferInstance, inferInstance, inferInstance, by simp⟩
  have ident : ∀ (x : Sym Y (i + 1)) y z w, (adjoinEqTop (x = z) * adjoinEqTop (y = w) : K) =
      (∑ t, adjoinEqTop (y ::ₛ x = t) * (Multiset.count y t : K) * adjoinEqTop (t = w ::ₛ z)) +
        ∑ t, -adjoinEqTop (x = w ::ₛ t) * (adjoinEqTop (y ::ₛ t = z) * (Multiset.count y z : K)) := by
    intro x y z w
    rw [sum_eq_single (y ::ₛ x) (fun t _ ht => by simp [adjoinEqTop, Ne.symm ht]) (by simp)]
    by_cases hx : ∃ t, x = w ::ₛ t
    · obtain ⟨t0, rfl⟩ := hx
      rw [sum_eq_single t0 (fun t _ ht => by simp [adjoinEqTop, Sym.cons_inj_right, Ne.symm ht]) (by simp),
        Sym.cons_swap y w t0]
      rcases eq_or_ne y w with rfl | hyw <;> by_cases hz : y ::ₛ t0 = z <;>
        simp [adjoinEqTop, Sym.cons_inj_right, Sym.coe_cons, Multiset.count_cons, hz, *] <;> ring
    · rw [sum_eq_zero fun t _ => by rw [adjoinEqTop, if_neg fun h => hx ⟨t, h⟩, neg_zero, zero_mul]]
      rcases eq_or_ne y w with rfl | hyw
      · simp [adjoinEqTop, Sym.cons_inj_right, Sym.coe_cons,
          show Multiset.count y x = 0 from
            Multiset.count_eq_zero_of_notMem fun hy => hx ⟨_, (Sym.cons_erase hy).symm⟩]
      · simp [adjoinEqTop, hyw, show ¬ y ::ₛ x = w ::ₛ z from fun h =>
          (Sym.mem_cons.1 (h ▸ Sym.mem_cons_self w z : w ∈ y ::ₛ x)).elim (fun h' => hyw h'.symm)
            fun h' => hx ⟨_, (Sym.cons_erase h').symm⟩]
  have ratio (j : ℕ) :
      (n + j + 1) * Fintype.card (Sym Y j) = Fintype.card (Sym Y (j + 1)) * (j + 1) := by
    rw [Sym.card_sym_eq_choose, Sym.card_sym_eq_choose, hY, show n + 1 + j - 1 = n + j by omega,
      show n + 1 + (j + 1) - 1 = n + j + 1 by omega]
    exact Nat.add_one_mul_choose_eq _ _
  have e0 : 2 ^ v * (i + 1) = n + 1 := by rw [← hi, ← pow_add, ← hn]; congr 1; omega
  have up : Fintype.card (Sym Y (i + 1 + 1)) ≤ Fintype.card (Sym Y (i + 1)) * 2 ^ (v + 1) := by
    have : i + 1 ≤ n + 1 := by nlinarith [Nat.one_le_two_pow (n := v)]
    refine Nat.le_of_mul_le_mul_right (c := i + 1 + 1) ?_ (by omega)
    nlinarith [ratio (i + 1), Nat.mul_le_mul_left (Fintype.card (Sym Y (i + 1)))
      (show n + (i + 1) + 1 ≤ 2 ^ (v + 1) * (i + 1 + 1) by rw [pow_succ]; nlinarith)]
  have down : Fintype.card (Sym Y i) * 2 ^ v ≤ Fintype.card (Sym Y (i + 1)) := by
    refine Nat.le_of_mul_le_mul_right (c := i + 1) ?_ (by omega)
    nlinarith [ratio i, congrArg (Fintype.card (Sym Y i) * ·) e0,
      Nat.zero_le (Fintype.card (Sym Y i) * i)]
  obtain ⟨l, hX⟩ : ∃ l : ℝ, (Fintype.card (Sym Y (i + 1)) : ℝ) = 2 ^ l :=
    ⟨Real.log (Fintype.card (Sym Y (i + 1))) / Real.log 2, by rw [Real.rpow_def_of_pos two_pos,
      mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.exp_log (by simp [Fintype.card_pos])]⟩
  have hSubgroupZModEqSubmodule : (Fintype.card Y : ℝ) = 2 ^ (m : ℝ) := by
    rw [hY, Real.rpow_natCast]; exact_mod_cast hn.symm
  refine ⟨l, fun V _ _ _ φ h a b c e b' e' => ?_⟩
  obtain ⟨ψ, hψ, hd⟩ := h.pull ![a, b, c, e, b', e']
  have fin := indAllInProof (((Real.rpow_add two_pos _ _).trans_le ((mul_le_mul
    (hψ.powLeMatrix_11 hX.ge 0 2 2) (hψ.powLeMatrix_11 hSubgroupZModEqSubmodule.ge 1 3 3) (by positivity) (hψ.valueNonneg_3 _)).trans_eq
    (hψ.mul' _ _).symm)).trans ((hψ.intermediateFieldGt
      (T := q4Impl (0 : Fin 6) 1 2 3 fun (x : Sym Y (i + 1)) (y : Y) z w =>
      (adjoinEqTop (x = z) * adjoinEqTop (y = w) : K)) (fun _ p => (p.1, p.2, p.1, p.2))
      fun _ => by simp [kroneckerMapEqTrace, aevalIdentity, q4Impl]).trans (le_of_eq_of_le (congrArg (fun T => ψ (matrixInProof_26 T))
      (funext fun _ => ident _ _ _ _)) (hψ.matrixLeUniv_2 _ _ ((hψ.matrixLePow_9 (r := l + (v + 1)) hX.le hSubgroupZModEqSubmodule.le (by
        rw [Real.rpow_add two_pos, ← hX, show (2 : ℝ) ^ ((v : ℝ) + 1) = 2 ^ (v + 1) by norm_cast]
        exact_mod_cast up) 0 1 2 3 4 (fun p t => adjoinEqTop (p.2 ::ₛ p.1 = t) * (Multiset.count p.2 t : K))
        fun p t => adjoinEqTop (t = p.2 ::ₛ p.1)).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_left _ _)))
      (((hψ.intermediateFieldGt (S := q4Impl (0 : Fin 6) 1 2 3 fun (x : Sym Y (i + 1)) y z w =>
          ∑ t, -adjoinEqTop (x = w ::ₛ t) * (adjoinEqTop (y ::ₛ t = z) * (Multiset.count y z : K)))
        (fun _ p => (p.1, p.2.2.2, p.2.2.1, p.2.1)) fun _ => rfl).trans
        (hψ.matrixLePow_9 (r := l - v) hX.le hSubgroupZModEqSubmodule.le (by
          rw [Real.rpow_sub two_pos, ← hX, Real.rpow_natCast, le_div_iff₀ (by positivity)]
          exact_mod_cast down) 0 3 2 1 5 (fun p t => -adjoinEqTop (p.1 = p.2 ::ₛ t))
          fun p t => adjoinEqTop (p.2 ::ₛ t = p.1) * (Multiset.count p.2 p.1 : K))).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_right _ _)))))))
  rw [show (univ : Finset (Fin 6)) = {5, 4, 3, 2, 0, 1} by decide, hψ.valueEqZero_35, hψ.valueEqZero_35,
    orCommEq (φ := ψ) 2 4, orCommEq (φ := ψ) 3 4, orCommEq (φ := ψ) 2 5] at fin
  have key : l * d ψ 0 2 + m * d ψ 1 3 ≤ (d ψ 0 1 + d ψ 0 2 + d ψ 0 3 + d ψ 0 4 + d ψ 0 5) +
      max (l * (d ψ 0 1 + d ψ 1 4 + d ψ 4 2) + m * d ψ 4 3 + (v + 1) * d ψ 1 4)
        (l * (d ψ 0 3 + d ψ 3 5 + d ψ 5 2) + m * d ψ 1 5 - v * d ψ 3 5) := by
    refine fin.trans (add_le_add ?_ (le_of_eq (by congr 1 <;> ring)))
    linarith [hψ.insertLeAdd (Q := {4, 3, 2, 0, 1}) (a := 0) (by simp) 5,
      hψ.insertLeAdd (Q := {3, 2, 0, 1}) (a := 0) (by simp) 4,
      hψ.insertLeAdd (Q := {2, 0, 1}) (a := 0) (by simp) 3,
      hψ.insertLeAdd (Q := {0, 1}) (a := 0) (by simp) 2, insertMulIdentityEq (φ := ψ) 0 1]
  simpa [hd] using key

end MulUnusedSectionVarsTheory

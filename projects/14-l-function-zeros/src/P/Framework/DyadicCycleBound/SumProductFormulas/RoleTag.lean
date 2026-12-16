module
public import P.Framework.DyadicCycleBound.SumProductFormulas.EncardLeB
public import P.Framework.DyadicCycleBound.SumProductFormulas.RangeIdentity

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.SignTypeExtendApplyTheory
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
noncomputable section

def mulEqSubmonoid (a b : F) : SignType := if a = 1 then (if b = 1 then -1 else 1) else 0
def encodeBound_2 (s : SignType) : Fin 2 → F := ![if s = 0 then 0 else 1, if s = -1 then 1 else 0]

lemma encodeBoundEqS (s : SignType) : mulEqSubmonoid (encodeBound_2 s 0) (encodeBound_2 s 1) = s := by
  cases s <;> simp [mulEqSubmonoid, encodeBound_2]

section roleInProof_2
variable {J submoduleInProof_49 Q N : Type}

structure RoleSubmoduleInlRoleData (role : Q × N → J ⊕ submoduleInProof_49) : Prop where
  subInProof : ∀ j, ∃ p, role p = .inl j
  matrixEqAeval : ∀ q t, ∃ n, role (q, n) = .inr t

lemma existsRoleSubmodule [Fintype J] [Fintype submoduleInProof_49] [Fintype Q] [Fintype N] [Nonempty submoduleInProof_49] {n : ℕ}
    (h1 : card J ≤ card Q * n) (h2 : card submoduleInProof_49 + n ≤ card N) : ∃ role : Q × N → J ⊕ submoduleInProof_49, RoleSubmoduleInlRoleData role := by
  obtain ⟨a⟩ : Nonempty (J ↪ Q × Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_prod] using h1)
  obtain ⟨b⟩ : Nonempty (submoduleInProof_49 ⊕ Fin n ↪ N) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_sum] using h2)
  obtain ⟨t₀⟩ := ‹Nonempty submoduleInProof_49›
  refine ⟨fun p => Function.extend b
    (Sum.elim Sum.inr fun r => Function.extend a Sum.inl (fun _ => .inr t₀) (p.1, r)) (fun _ => .inr t₀) p.2,
    fun j => ⟨((a j).1, b (.inr (a j).2)), ?_⟩, fun q t => ⟨b (.inl t), ?_⟩⟩ <;>
  simp [b.injective.extend_apply, a.injective.extend_apply]

variable {submoduleSubmonoidEnd Kv : Type} {role : Q × N → J ⊕ (submoduleSubmonoidEnd → F)}

def submoduleInProof_110 (role : Q × N → J ⊕ (submoduleSubmonoidEnd → F)) (tb : (submoduleSubmonoidEnd → F) → Kv → F) (tag : J → submoduleSubmonoidEnd → F) (val : J → Kv → F)
    (p : Q × N × (submoduleSubmonoidEnd ⊕ Kv)) : F :=
  (role (p.1, p.2.1)).elim (fun j => Sum.elim (tag j) (val j) p.2.2) fun t => Sum.elim t (tb t) p.2.2

lemma deductionEqTag [Fintype J] [Fintype Q] (h : RoleSubmoduleInlRoleData role) (tb : (submoduleSubmonoidEnd → F) → Kv → F) (tag : J → submoduleSubmonoidEnd → F)
    (val : J → Kv → F) : ∏ q, DeductionImpl (fun p => submoduleInProof_110 role tb tag val (q, p)) = ∏ j, adjoinEqTop (val j = tb (tag j)) := by
  simp only [DeductionImpl, prodIdentity]
  refine propextExactsEq ⟨fun hc j => ?_, fun hvImpl q n n' ht k => ?_⟩
  · obtain ⟨⟨q, n⟩, hn⟩ := h.subInProof j
    obtain ⟨n', hn'⟩ := h.matrixEqAeval q (tag j)
    exact funext (by simpa [submoduleInProof_110, hn, hn'] using hc q n n' (fun k => by simp [submoduleInProof_110, hn, hn']))
  · have key : ∀ m, (fun k => submoduleInProof_110 role tb tag val (q, m, .inr k)) =
        tb fun k => submoduleInProof_110 role tb tag val (q, m, .inl k) := by
      intro m
      cases hr : role (q, m) <;> simp [submoduleInProof_110, hr, hvImpl]
    simpa using congrFun (key n) k ▸ congrFun (key n') k ▸ congrArg (tb · k) (funext ht)

lemma submoduleGt_102 {ι : Type} [Nonempty ι] (tb : (submoduleSubmonoidEnd → F) → Kv → F) {tag : (ι → F) → J → submoduleSubmonoidEnd → F}
    {val : (ι → F) → J → Kv → F} (h1 : ∀ j k, CompCondition (tag · j k)) (h2 : ∀ j k, CompCondition (val · j k)) (p : Q × N × (submoduleSubmonoidEnd ⊕ Kv)) :
    CompCondition fun x => submoduleInProof_110 role tb (tag x) (val x) p := by
  obtain ⟨q, n, k⟩ := p
  simp only [submoduleInProof_110]
  rcases role (q, n) with j | t <;> rcases k with k | k
  · exact h1 j k
  · exact h2 j k
  · exact CompCondition.const _
  · exact CompCondition.const _
end roleInProof_2

section inlGt
variable {J submoduleInProof_38 submoduleSubmonoidEnd : Type} [Fintype J] {i d : ℕ}

abbrev roleInProof (J : Type) (i d : ℕ) := Unit ⊕ J × (snocLast i d ⊕ Fin 2)

def submoduleInProof_112 (u : snocLast i d ⊕ Fin 2 → F) : submoduleInProof_3 := submoduleInProof_37 (fun a => u (.inl a)) * (mulEqSubmonoid (u (.inr 0)) (u (.inr 1)) : submoduleInProof_3)

def inlGt (y : (J × submoduleInProof_38) ⊕ roleInProof J i d → F) : submoduleInProof_3 :=
  adjoinEqTop (y (.inr (.inl ())) = 0) * ∏ j, submoduleInProof_112 fun a => y (.inr (.inr (j, a)))

lemma submoduleGtInlGt [V : Val] (hV : ∀ j ≤ i, V.SrcCompatAevalIffTgtData j (powEqHasAntidiagonal d)) :
    submoduleInProof_14 (1 + card J * ((i + 1) * 1 + 1)) (inlGt (J := J) (submoduleInProof_38 := submoduleInProof_38) (i := i) (d := d)) := by
  have : Nonempty ((J × submoduleInProof_38) ⊕ roleInProof J i d) := ⟨.inr (.inl ())⟩
  have hw : ∀ j : J, submoduleInProof_14 ((i + 1) * 1 + 1) fun y : (J × submoduleInProof_38) ⊕ roleInProof J i d → F =>
      submoduleInProof_112 fun a => y (.inr (.inr (j, a))) := by
    intro j
    have h1 := submoduleGtProd (J := Fin (i + 1)) (s := 1) fun j' : Fin (i + 1) =>
      submoduleInProof_14.matrixEqAeval (ι := (J × submoduleInProof_38) ⊕ roleInProof J i d) (hV j' (Nat.lt_succ_iff.mp j'.isLt))
        (g := fun x t => x (.inr (.inr (j, .inl (j', t))))) fun t => CompCondition.existsArithmeticAbelianHeights _
    have h2 := submoduleInProof_14.val (CompCondition.existsArithmeticAbelianHeights (ι := (J × submoduleInProof_38) ⊕ roleInProof J i d) (.inr (.inr (j, .inr 0))))
      (CompCondition.existsArithmeticAbelianHeights (.inr (.inr (j, .inr 1)))) (CompCondition.existsArithmeticAbelianHeights (.inr (.inr (j, .inr 1)))) fun a b _ => (mulEqSubmonoid a b : submoduleInProof_3)
    rw [Fintype.card_fin] at h1
    exact (submoduleInProof_14.mul h1 h2).mono le_rfl fun y => rfl
  have h0 := submoduleInProof_14.ackMembership (CompCondition.existsArithmeticAbelianHeights (ι := (J × submoduleInProof_38) ⊕ roleInProof J i d) (.inr (.inl ()))) (CompCondition.existsArithmeticAbelianHeights (.inr (.inl ())))
    (CompCondition.existsArithmeticAbelianHeights (.inr (.inl ()))) fun a _ _ => a = 0
  exact (submoduleInProof_14.mul h0 (submoduleGtProd hw)).mono le_rfl fun y => rfl

lemma inlGtLeCard {D : ℕ} (hD : 2 ^ d ≤ D) (y : (J × submoduleInProof_38) ⊕ roleInProof J i d → F) :
    idealEqLog D (inlGt y) ≤ 2 ^ (card J * (i + 1)) := by
  rw [← zero_add (card J * (i + 1))]
  exact PrimeCharPCondition_11.mulLePow_9 (PrimeCharPCondition_11.powBoundInProof_213 (SignTypeExactsCondition.adjoinEqTop _))
    (PrimeCharPCondition_11.prodLeCard_3 fun j => PrimeCharPCondition_11.mulLePow_22 (submoduleLePow_7 hD _) (SignTypeExactsCondition.coe _))

lemma inlGt_8 (y : (J × submoduleInProof_38) ⊕ roleInProof J i d → F) : CoeffSupportCondition 0 (i + 1) (inlGt y) := by
  exact (SignTypeExactsCondition.adjoinEqTop _).epImpl.mul (CoeffSupportCondition.inlMemInr fun j _ => (submoduleInProof_257 _).mul (SignTypeExactsCondition.coe _).epImpl)

def subInProof_69 (e : submoduleInProof_38 ⊕ snocLast i d ↪ submoduleSubmonoidEnd) (y : (J × submoduleInProof_38) ⊕ roleInProof J i d → F) (j : J) : submoduleSubmonoidEnd → F :=
  Function.extend e (Sum.elim (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) 0

def mvPolynomialEqAeval_3 (e : submoduleInProof_38 ⊕ snocLast i d ↪ submoduleSubmonoidEnd) (β : (submoduleInProof_38 → F) → (snocLast i d → F) → SignType) (t : submoduleSubmonoidEnd → F) : Fin 2 → F :=
  encodeBound_2 (β (fun k => t (e (.inl k))) fun a => t (e (.inr a)))

omit [Fintype J] in
lemma injectiveExtendApply (e : submoduleInProof_38 ⊕ snocLast i d ↪ submoduleSubmonoidEnd) (j : J) (k : submoduleSubmonoidEnd) : CompCondition (subInProof_69 e · j k) := by
  by_cases hk : ∃ w, e w = k
  · obtain ⟨w, rfl⟩ := hk
    simp only [subInProof_69, e.injective.extend_apply]
    rcases w with w | a
    · exact CompCondition.existsArithmeticAbelianHeights (Sum.inl (j, w))
    · exact CompCondition.existsArithmeticAbelianHeights (ι := (J × submoduleInProof_38) ⊕ roleInProof J i d) (Sum.inr (Sum.inr (j, Sum.inl a)))
  · have : Nonempty ((J × submoduleInProof_38) ⊕ roleInProof J i d) := ⟨.inr (.inl ())⟩
    simp only [subInProof_69, Function.extend_apply' _ _ _ hk, Pi.zero_apply]
    exact CompCondition.const 0

omit [Fintype J] in
lemma encodeBoundIdentity_2 (e : submoduleInProof_38 ⊕ snocLast i d ↪ submoduleSubmonoidEnd) (β : (submoduleInProof_38 → F) → (snocLast i d → F) → SignType)
    (y : (J × submoduleInProof_38) ⊕ roleInProof J i d → F) (j : J) :
    mvPolynomialEqAeval_3 e β (subInProof_69 e y j) = encodeBound_2 (β (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) := by
  simp [mvPolynomialEqAeval_3, subInProof_69, e.injective.extend_apply]

lemma submoduleIdentity_184 (β : (snocLast i d → F) → SignType) :
    ∑ u : snocLast i d ⊕ Fin 2 → F, submoduleInProof_112 u * adjoinEqTop ((fun k => u (.inr k)) = encodeBound_2 (β fun a => u (.inl a))) =
      ∑ φ, submoduleInProof_37 φ * (β φ : submoduleInProof_3) := by
  rw [inlEqSum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  simp only [submoduleInProof_112, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_congr rfl fun v _ => mul_comm _ _, sumIdentity_4, encodeBoundEqS]

variable {Q N : Type} [Fintype Q] {role : Q × N → J ⊕ (submoduleSubmonoidEnd → F)}

def rangeBiUnion (role : Q × N → J ⊕ (submoduleSubmonoidEnd → F)) (e : submoduleInProof_38 ⊕ snocLast i d ↪ submoduleSubmonoidEnd) (β : (submoduleInProof_38 → F) → (snocLast i d → F) → SignType)
    (y : (J × submoduleInProof_38) ⊕ roleInProof J i d → F) : Q × N × (submoduleSubmonoidEnd ⊕ Fin 2) → F :=
  submoduleInProof_110 role (mvPolynomialEqAeval_3 e β) (subInProof_69 e y) fun j k => y (.inr (.inr (j, .inr k)))

lemma inlGtEqSubmodule (h : RoleSubmoduleInlRoleData role) (e : submoduleInProof_38 ⊕ snocLast i d ↪ submoduleSubmonoidEnd) (β : (submoduleInProof_38 → F) → (snocLast i d → F) → SignType) (x : J × submoduleInProof_38 → F) :
    ∑ u : roleInProof J i d → F, inlGt (Sum.elim x u) * ∏ q, DeductionImpl (fun p => rangeBiUnion role e β (Sum.elim x u) (q, p)) =
      ∏ j, ∑ φ, submoduleInProof_37 φ * (β (fun k => x (j, k)) φ : submoduleInProof_3) := by
  have hc : ∀ y : (J × submoduleInProof_38) ⊕ roleInProof J i d → F, ∏ q, DeductionImpl (fun p => rangeBiUnion role e β y (q, p)) =
      ∏ j, adjoinEqTop ((fun k => y (.inr (.inr (j, .inr k)))) =
        encodeBound_2 (β (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a))))) := by
    intro y
    simp only [rangeBiUnion]
    rw [deductionEqTag h]
    simp only [encodeBoundIdentity_2]
  let G : J → (snocLast i d ⊕ Fin 2 → F) → submoduleInProof_3 := fun j v =>
    submoduleInProof_112 v * adjoinEqTop ((fun k => v (.inr k)) = encodeBound_2 (β (fun k => x (j, k)) fun a => v (.inl a)))
  have key : ∑ w : J × (snocLast i d ⊕ Fin 2) → F, ∏ j, G j (fun a => w (j, a)) =
      ∏ j, ∑ φ, submoduleInProof_37 φ * (β (fun k => x (j, k)) φ : submoduleInProof_3) := by
    rw [sumIdentity_10 (f := fun w => ∏ j, G j (w j)), sumIdentity_8]
    exact Finset.prod_congr rfl fun j _ => submoduleIdentity_184 _
  have hs : ∑ s : Unit → F, (adjoinEqTop (s () = 0) : submoduleInProof_3) = 1 := by
    rw [sumIdentity_19 (Q := fun s : Unit → F => s () = 0) (p := True) (fun _ _ => trivial) fun _ => ⟨fun _ => 0, rfl, fun s hs => funext fun _ => hs⟩,
      oneIdentity_4]
  rw [inlEqSum (U := Unit) (U' := J × (snocLast i d ⊕ Fin 2)), ← key]
  calc _ = ∑ s : Unit → F, (adjoinEqTop (s () = 0) : submoduleInProof_3) *
        ∑ w : J × (snocLast i d ⊕ Fin 2) → F, ∏ j, G j (fun a => w (j, a)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [hc]
        simp only [inlGt, G, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib, mul_assoc]
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
end inlGt

lemma logBound {k n W : ℕ} (hk : 3 ≤ k) (h : 2 * n ≤ W * 2 ^ (2 * k)) :
    n ≤ W * 2 ^ (2 * k - 1) ∧ 2 ^ (k - 2) + 2 ^ (2 * k - 1) ≤ 2 ^ (2 * k) := by
  have e : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by rw [← pow_succ']; congr 1; omega
  have hp : 2 ^ (k - 2) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [e] at h ⊢
  generalize 2 ^ (2 * k - 1) = P at h hp ⊢
  rw [mul_left_comm] at h
  generalize W * P = R at h ⊢
  constructor <;> omega

theorem pre [V : Val] {frameInProof : Frame} {T i c h D₁ m d k W : ℕ} {J submoduleInProof_38 : Type} [Fintype J] [Fintype submoduleInProof_38]
    {E : (submoduleInProof_38 → F) → submoduleInProof_3} (hE : ∀ x, idealEqLog D₁ (E x) ≤ 2 ^ m ∧ CoeffSupportCondition 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d)
    (h2 : 2 ^ d ≤ frameInProof.D) (hV : ∀ j ≤ i, V.SrcCompatAevalIffTgtData j (powEqHasAntidiagonal d)) (h3 : card submoduleInProof_38 + (i + 1) * (d + 1) + 3 ≤ k)
    (h4 : 2 * card J ≤ W * 2 ^ (2 * k)) (hF : frameInProof.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + frameInProof.s ≤ h) :
    submoduleInProof_22 frameInProof i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (submoduleInProof_98 (T := T) (J := J) E)
      (submoduleInProof_148 (Q := Fin W) (J := Fin (2 ^ (2 * k))) (submoduleSubmonoidEnd := Fin (k - 2)) (Kv := Fin 2)) := by
  choose β hβ using fun x => existsSignTypeSubmodule h0 (hE x).1 (hE x).2 h1
  have hk : 3 ≤ k := by omega
  have hik : i + 1 ≤ (i + 1) * (d + 1) := Nat.le_mul_of_pos_right _ d.succ_pos
  obtain ⟨e⟩ : Nonempty (submoduleInProof_38 ⊕ snocLast i d ↪ Fin (k - 2)) := Function.Embedding.nonempty_of_card_le
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
  obtain ⟨hr1, hr2Impl⟩ := logBound hk h4
  obtain ⟨role, hTwoIdentity⟩ := existsRoleSubmodule (J := J) (Q := Fin W) (N := Fin (2 ^ (2 * k))) (submoduleInProof_49 := Fin (k - 2) → F)
    (n := 2 ^ (2 * k - 1)) (by simpa using hr1) (by simpa [Fintype.card_fun, ZMod.card] using hr2Impl)
  have : Nonempty ((J × submoduleInProof_38) ⊕ roleInProof J i d) := ⟨.inr (.inl ())⟩
  have hS : card (roleInProof J i d) ≤ card J * k + 1 := by
    simp only [roleInProof, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul (le_refl (card J)) (show (i + 1) * (d + 1) + 2 ≤ k by omega)
    omega
  have hL : ∀ y : zMod T → (J × submoduleInProof_38) ⊕ roleInProof J i d → F,
      idealEqLog frameInProof.D (∏ g, inlGt (y g)) ≤ 2 ^ (card J * k * 2 ^ T) ∧ CoeffSupportCondition 0 (i + 1) (∏ g, inlGt (y g)) := fun y =>
    ⟨PrimeCharPCondition_11.powBoundInProof_145 (PrimeCharPCondition_11.prodLeCard_3 fun g => inlGtLeCard h2 (y g)) (by
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      rw [mul_comm]
      exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) le_rfl), CoeffSupportCondition.inlMemInr fun g _ => inlGt_8 _⟩
  have hvImpl : ∀ z : zMod T → J × submoduleInProof_38 → F, ∑ u : zMod T → roleInProof J i d → F, (∏ g, inlGt (Sum.elim (z g) (u g))) *
      submoduleInProof_148 (T := T) (fun g => rangeBiUnion role e β (Sum.elim (z g) (u g))) =
      ∏ g, ∏ j, ∑ φ, submoduleInProof_37 φ * (β (fun k => z g (j, k)) φ : submoduleInProof_3) := by
    intro z
    simp only [submoduleInProof_148, ← Finset.prod_mul_distrib]
    rw [sumIdentity_8 (fun g (u : roleInProof J i d → F) =>
      inlGt (Sum.elim (z g) u) * ∏ q, DeductionImpl fun p => rangeBiUnion role e β (Sum.elim (z g) u) (q, p))]
    exact Finset.prod_congr rfl fun g _ => inlGtEqSubmodule hTwoIdentity e β (z g)
  refine ⟨roleInProof J i d, inferInstance, fun y => ∏ g, inlGt (y g), fun y => rangeBiUnion role e β y, hS,
    (StarCastGtCondition.detLog (I := Unit) (T := T) (submoduleGtInlGt (J := J) (submoduleInProof_38 := submoduleInProof_38) hV)).mono ?_ le_rfl fun _ _ => rfl, hL,
    fun p => submoduleGt_102 (role := role) (tag := fun y => subInProof_69 e y) (val := fun y j k => y (.inr (.inr (j, .inr k))))
      (mvPolynomialEqAeval_3 e β) (fun j k => injectiveExtendApply e j k) (fun j k => CompCondition.existsArithmeticAbelianHeights _) p, fun h' => ?_⟩
  · have := Nat.mul_le_mul (le_refl (card J)) (show (i + 1) * 1 + 1 ≤ k by omega)
    show 1 + card J * ((i + 1) * 1 + 1) ≤ 10 * (card J * k + 1)
    omega
  refine SubmoduleSpanCondition_3.aevalEqEval (m := 2 * (card J * k + 1) * 2 ^ T) hF (fun z _ _ => ?_) (fun z _ _ => ?_) (fun z _ _ => ?_) hc
  · beta_reduce
    rw [hvImpl z]
    exact MatrixFinsuppCondition.inlMemInr fun g _ => MatrixFinsuppCondition.inlMemInr fun j _ => hβ _
  · exact CoeffSupportCondition.mprInProof fun u _ => (CoeffSupportCondition.inlMemInr fun g _ => inlGt_8 _).mul
      (SignTypeExactsCondition.inlMemInr fun g => SignTypeExactsCondition.inlMemInr fun q => SignTypeExactsCondition.adjoinEqTop _).epImpl
  · refine PrimeCharPCondition_11.powBoundInProof_145 (PrimeCharPCondition_11.sumLePow_5 (a := (card J * k + 1) * 2 ^ T) ?_ fun u =>
      PrimeCharPCondition_11.mulLePow_22 (hL _).1 (SignTypeExactsCondition.inlMemInr fun g => SignTypeExactsCondition.inlMemInr fun q => SignTypeExactsCondition.adjoinEqTop _))
      (by generalize Fintype.card J * k = X; generalize 2 ^ T = P; nlinarith)
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hS le_rfl)

end
end ArithmeticProofFramework.DyadicCycleBound.SignTypeExtendApplyTheory

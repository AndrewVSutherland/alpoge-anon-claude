module
public import P.Framework.DyadicCycleBound.SortingByKeys.CondExacts
public import P.Framework.DyadicCycleBound.SortingByKeys.Extend

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.MinInfDistCondition
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aevalEqZero_2

variable {submoduleSubmonoidEnd Kv : Type} {η : ℕ}

abbrev ValuationSubringValuationCondition (η : ℕ) := zMod η × zMod η
abbrev submoduleInProof_25 (η : ℕ) := zMod η × F × zMod η
lemma cardEqPow_17 : card (ValuationSubringValuationCondition η) = 2 ^ (2 * η) := by
  simp [two_mul, pow_add]
lemma cardEqPow_13 : card (submoduleInProof_25 η) = 2 * 2 ^ (2 * η) := by
  simp [two_mul, pow_add]; ring
def evalEqUniv (c : ValuationSubringValuationCondition η → Bool ⊕ submoduleSubmonoidEnd → F) (m : ValuationSubringValuationCondition η → zMod η) (i : ValuationSubringValuationCondition η) : submoduleInProof_25 η := (i.1, inlSubDep c i, m i)
def valuationBound_20 (c : ValuationSubringValuationCondition η → Bool ⊕ submoduleSubmonoidEnd → F) (m : ValuationSubringValuationCondition η → zMod η) : submoduleInProof_25 η → Option (Bool × Fin η) → F :=
  valuationStrictBound (ClosedAppSubAppData c) (evalEqUniv c m) fun i => elimInProof_40 (condExacts i.2 (lead c Prod.fst i))

lemma rowInjective {c : ValuationSubringValuationCondition η → Bool ⊕ submoduleSubmonoidEnd → F} {m : ValuationSubringValuationCondition η → zMod η} (h : NameSpanChartKindData c Prod.fst m) (i j : ValuationSubringValuationCondition η) (a : ClosedAppSubAppData c i)
    (b : ClosedAppSubAppData c j) (e : evalEqUniv c m i = evalEqUniv c m j) : i = j := by
  simp only [evalEqUniv, Prod.mk.injEq] at e
  exact h i j a b e.1 e.2.1 e.2.2

lemma elimIdentity_7 {V : Type} [Zero V] {c : ValuationSubringValuationCondition η → Bool ⊕ submoduleSubmonoidEnd → F} {m : ValuationSubringValuationCondition η → zMod η} (h : rangeRenaming c)
    (hm : ∀ i, ClosedAppSubAppData c i → m (subDep c i) = m i) (hn : NameSpanChartKindData c Prod.fst m) (v : ValuationSubringValuationCondition η → V) (u : submoduleInProof_25 η → V) :
    ((∀ s, valuationBound_20 c m s none ≠ 1 → u s = 0) ∧
      (∀ μ : zMod η, InlIdentityInlCondition (fun n : zMod η ⊕ F × zMod η =>
          Sum.elim (fun _ => 0) (fun n => valuationBound_20 c m (n.2, n.1, μ) none) n = 1)
        (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (fun _ => 0) fun n t => valuationBound_20 c m (n.2, n.1, μ) (some (true, t)))
        (Sum.elim (fun _ => 0) fun n => u (n.2, n.1, μ))) ∧
      ∀ a : zMod η, InlIdentityInlCondition (fun n => Sum.elim (fun n => c (a, n) (.inl true)) (fun n => valuationBound_20 c m (a, n) none) n = 1)
        (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => valuationBound_20 c m (a, n) (some (false, t)))
        (Sum.elim (fun n => v (a, n)) fun n => u (a, n))) ↔
    u = valuationStrictBound (ClosedAppSubAppData c) (evalEqUniv c m) v ∧ ∀ i, ClosedAppSubAppData c i → v i = v (subDep c i) := by
  have hν : ∀ i j, ClosedAppSubAppData c i → ClosedAppSubAppData c j → evalEqUniv c m i = evalEqUniv c m j → i = j := rowInjective hn
  have hToBlocksEqSym : ∀ s, valuationBound_20 c m s none = 1 ↔ ∃ i, ClosedAppSubAppData c i ∧ evalEqUniv c m i = s := fun s =>
    iffUnfold (ac := ClosedAppSubAppData c) (ν := evalEqUniv c m) (v := fun i => elimInProof_40 (condExacts i.2 (lead c Prod.fst i))) (r := none)
      (fun _ => rfl) s
  have hat : ∀ i, ClosedAppSubAppData c i → valuationBound_20 c m (evalEqUniv c m i) = elimInProof_40 (condExacts i.2 (lead c Prod.fst i)) := fun i a => diteEqLeftDiteEqRightEq hν a
  have hB := subDepIdentity (c := c) (G := zMod η) (X := zMod η) (matrixInProof_2 := zMod η) (V := V) h m Prod.fst Prod.fst
    (ta := fun _ _ => (0 : zMod η))
    (fb := fun g n => valuationBound_20 c m (n.2, n.1, g) none) (tb := fun g n t => valuationBound_20 c m (n.2, n.1, g) (some (true, t)))
    (va := fun _ _ => (0 : V)) (vb := fun g n => u (n.2, n.1, g))
    (fun g n => by
      rw [hToBlocksEqSym]
      constructor
      · rintro ⟨i, a, e⟩
        simp only [evalEqUniv, Prod.ext_iff] at e
        exact ⟨i, a, e.2.2, Prod.ext e.2.1 e.1⟩
      · rintro ⟨i, a, rfl, rfl⟩
        exact ⟨i, a, rfl⟩)
    hm (fun i a => by funext t; show valuationBound_20 c m (evalEqUniv c m i) _ = _; rw [hat i a]; rfl)
    (fun i j a b h1 h2 h3 => hn i j a b h3 h2 h1)
  have hA := cardFactorialIdentity (ac := ClosedAppSubAppData c) (G := zMod η) (A := zMod η) (B := F × zMod η) (T := zMod η) (V := V)
    Prod.fst Prod.snd (fun i => (inlSubDep c i, m i))
    (fa := fun g n => c (g, n) (.inl true)) (fb := fun g n => valuationBound_20 c m (g, n) none) (ta := fun _ => id)
    (tb := fun g n t => valuationBound_20 c m (g, n) (some (false, t))) (va := fun g n => v (g, n)) (vb := fun g n => u (g, n))
    (fun g n => ⟨fun a => ⟨(g, n), a, rfl, rfl⟩, by rintro ⟨i, a, rfl, rfl⟩; exact a⟩)
    (fun g n => by
      rw [hToBlocksEqSym]
      constructor
      · rintro ⟨i, a, e⟩
        simp only [evalEqUniv, Prod.ext_iff] at e
        exact ⟨i, a, e.1, Prod.ext e.2.1 e.2.2⟩
      · rintro ⟨i, a, rfl, rfl⟩
        exact ⟨i, a, rfl⟩)
    (fun i a => by funext t; show valuationBound_20 c m (evalEqUniv c m i) _ = _; rw [hat i a]; rfl)
    (fun i j _ _ h1 h2 => Prod.ext h1 h2)
  rw [valueEqZero_74 hν]
  constructor
  · rintro ⟨h0, hc, hg⟩
    have hC := hA.1 hg
    have hM := hB.1 hc
    refine ⟨⟨fun i a => (hC i a).symm, fun s hs => h0 s fun e => hs ((hToBlocksEqSym s).1 e)⟩, fun i a => ?_⟩
    calc v i = u (evalEqUniv c m i) := hC i a
      _ = u (evalEqUniv c m (subDep c i)) := hM i a
      _ = v (subDep c i) := (hC _ (subDep_4 h a)).symm
  · rintro ⟨⟨hu, h0⟩, hmt⟩
    refine ⟨fun s hs => h0 s fun e => hs ((hToBlocksEqSym s).2 e), hB.2 fun i a => ?_, hA.2 fun i a => (hu i a).symm⟩
    calc u (evalEqUniv c m i) = v i := hu i a
      _ = v (subDep c i) := hmt i a
      _ = u (evalEqUniv c m (subDep c i)) := (hu _ (subDep_4 h a)).symm

variable [Fintype submoduleSubmonoidEnd] [Fintype Kv]

lemma submoduleGtValuationBound_2 (hc : CardColCondition) (submoduleSubmonoidEnd : Type) [Fintype submoduleSubmonoidEnd] (η : ℕ) : ∃ col : (ValuationSubringValuationCondition η → Bool ⊕ submoduleSubmonoidEnd → F) → ValuationSubringValuationCondition η → zMod η,
    (∀ c, rangeRenaming c → (∀ i, ClosedAppSubAppData c i → col c (subDep c i) = col c i) ∧ NameSpanChartKindData c Prod.fst (col c)) ∧
    ∀ (ι : Type) (c : (ι → F) → ValuationSubringValuationCondition η → Bool ⊕ submoduleSubmonoidEnd → F) (o : (ι → F) → submoduleInProof_25 η → Option (Bool × Fin η) → F),
      (∀ j t, CompCondition (c · j t)) → (∀ s t, CompCondition (o · s t)) →
      submoduleInProof_14 (3 * 10 ^ 14 * 2 ^ (2 * η) * (card submoduleSubmonoidEnd + η + 1) ^ 5) fun x => adjoinEqTop (o x = valuationBound_20 (c x) (col (c x)) ∧ rangeRenaming (c x)) := by
  obtain ⟨col, hDistEqHcover, hcompleteInProof⟩ := existsColSubmodule hc (ValuationSubringValuationCondition η) submoduleSubmonoidEnd (Fin η) (σ := 2 * η) (η := η) cardEqPow_17.le (by omega)
  refine ⟨fun c => col c Prod.fst, fun c hvImpl => ?_, fun ι c o hc ho => ?_⟩
  · exact ⟨(hcompleteInProof c _ hvImpl).1, (hcompleteInProof c _ hvImpl).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2⟩
  have : Nonempty ι := by obtain ⟨i, -⟩ := hc (0, 0) (.inl true); exact ⟨i⟩
  have hvImpl : ∀ i, CompCondition fun y : ι ⊕ Bool × ValuationSubringValuationCondition η × Fin η → F => y i := fun i => ⟨i, id, fun _ => rfl⟩
  have hk : ∀ a : F, CompCondition fun _ : ι ⊕ Bool × ValuationSubringValuationCondition η × Fin η → F => a :=
    fun a => ⟨.inl (Classical.arbitrary ι), fun _ => a, fun _ => rfl⟩
  have hl : ∀ {f : (ι → F) → F}, CompCondition f → CompCondition fun y : ι ⊕ Bool × ValuationSubringValuationCondition η × Fin η → F => f fun i => y (.inl i) := by
    rintro f ⟨i, φ, h⟩; exact ⟨.inl i, φ, fun y => h _⟩
  have hM : 3 * 2 ^ (2 * η) ≤ 2 ^ (2 * η + 2) := by rw [pow_add]; omega
  have h1 := hDistEqHcover (ι ⊕ Bool × ValuationSubringValuationCondition η × Fin η) (fun y => c fun i => y (.inl i)) (fun _ j => j.1)
    (fun y j t => y (.inr (false, j, t)))
    (fun j t => hl (hc j t)) (fun _ _ => hk _) (fun _ _ => hvImpl _)
  have h2 := submoduleGtLab (ι := ι ⊕ Bool × ValuationSubringValuationCondition η × Fin η) (c := fun y => c fun i => y (.inl i)) (lab := fun _ j t => j.1 t)
    (w := fun y j t => y (.inr (true, j, t)))
    (fun j t => hl (hc j t)) (fun _ _ => hk _) (fun _ _ => hvImpl _) (M := 3 * 2 ^ (2 * η)) (k := 2 * η + 2)
    (b := 9 * (card submoduleSubmonoidEnd + η + 1)) (by rw [cardEqPow_17]; omega) hM (by simp; omega)
  have h3 := submoduleGtAct_2 (ι := ι ⊕ Bool × ValuationSubringValuationCondition η × Fin η) (act := fun y i => c (fun i => y (.inl i)) i (.inl true))
    (ν := fun y i => (i.1, c (fun i => y (.inl i)) i (.inl false), fun t => y (.inr (false, i, t))))
    (val := fun y i r => condExacts i.2 (fun t => y (.inr (true, i, t))) r) elimInjective (out := fun y => o fun i => y (.inl i))
    (fun i => hl (hc i _))
    (fun i t => elimInjectiveGt (g := fun _ => i.1) (m := fun y t => y (.inr (false, i, t))) (fun _ => hk _) (hl (hc i _))
      (fun _ => hvImpl _) t)
    (fun i r => condExactsGt (fun _ => hk _) (fun _ => hvImpl _) r) (fun s t => hl (ho s t)) (M := 3 * 2 ^ (2 * η))
    (k := 2 * η + 2) (b := 9 * (card submoduleSubmonoidEnd + η + 1)) (by rw [cardEqPow_17, cardEqPow_13]; omega) hM (by simp; omega)
  have := submoduleGt_6 (submoduleGt_3 (submoduleGt_3 h1 h2) h3)
    (fun x q => cond q.1 (lead (c x) Prod.fst q.2.1 q.2.2) (col (c x) Prod.fst q.2.1 q.2.2))
    (q := fun x => o x = valuationBound_20 (c x) (col (c x) Prod.fst) ∧ rangeRenaming (c x)) fun x b => by
      constructor
      · rintro ⟨⟨e1, e2⟩, e3Impl⟩
        obtain ⟨hw, hvImpl⟩ := reprIdentity_2.1 e2
        obtain rfl : b = fun q => cond q.1 (lead (c x) Prod.fst q.2.1 q.2.2) (col (c x) Prod.fst q.2.1 q.2.2) := by
          funext q
          obtain ⟨_ | _, j, t⟩ := q
          · exact congrFun (congrFun e1 j) t
          · exact congrFun (congrFun hw j) t
        have hn := (hcompleteInProof (c x) _ hvImpl).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2
        exact ⟨rfl, (actIffOut injectiveElimInjective fun i j a b e => rowInjective hn i j a b e).1 e3Impl, hvImpl⟩
      · rintro ⟨rfl, e, hvImpl⟩
        have hn := (hcompleteInProof (c x) _ hvImpl).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2
        exact ⟨⟨rfl, reprIdentity_2.2 ⟨rfl, hvImpl⟩⟩, (actIffOut injectiveElimInjective fun i j a b e => rowInjective hn i j a b e).2 e⟩
  refine submoduleInProof_27 this ?_
  rw [Fintype.card_prod, Fintype.card_prod, cardEqPow_17, Fintype.card_bool, Fintype.card_fin]
  generalize 2 ^ (2 * η) = N
  generalize card submoduleSubmonoidEnd = a
  have e1 : (a + η + 2 * η + 1) ^ 5 ≤ 243 * (a + η + 1) ^ 5 := by
    calc _ ≤ (3 * (a + η + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
  have e2 : (a + η + 1) ^ 3 ≤ (a + η + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e3Impl : η ≤ (a + η + 1) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  nlinarith [Nat.mul_le_mul_left N e1, Nat.mul_le_mul_left N e2, Nat.mul_le_mul_left N e3Impl]

abbrev roleInProof (η : ℕ) (Kv : Type) := submoduleInProof_25 η × (Option (Bool × Fin η) ⊕ Kv)

def isAlgebraicIntermediateField_3 (x : ValuationSubringValuationCondition η × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) ⊕ roleInProof η Kv → F) (p : Bool × zMod η) :
    (zMod η ⊕ F × zMod η) × ((Bool ⊕ Fin η) ⊕ Kv) → F :=
  cond p.1
    (elimCond (Sum.elim (fun _ => 0) fun n => x (.inr ((n.2, n.1, p.2), .inl none))) (Sum.elim (fun _ => 0) Prod.fst)
      (Sum.elim (fun _ => 0) fun n t => x (.inr ((n.2, n.1, p.2), .inl (some (true, t)))))
      (Sum.elim (fun _ => 0) fun n k => x (.inr ((n.2, n.1, p.2), .inr k))))
    (elimCond (Sum.elim (fun n => x (.inl ((p.2, n), .inl (.inl true)))) fun n => x (.inr ((p.2, n), .inl none)))
      (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => x (.inr ((p.2, n), .inl (some (false, t)))))
      (Sum.elim (fun n k => x (.inl ((p.2, n), .inr k))) fun n k => x (.inr ((p.2, n), .inr k))))

lemma inrInlGt_3 (p n) : CompCondition fun x : ValuationSubringValuationCondition η × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) ⊕ roleInProof η Kv → F => isAlgebraicIntermediateField_3 x p n := by
  have hvImpl : ∀ i, CompCondition fun x : ValuationSubringValuationCondition η × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) ⊕ roleInProof η Kv → F => x i := fun i => ⟨i, id, fun _ => rfl⟩
  have hc : ∀ a : F, CompCondition fun _ : ValuationSubringValuationCondition η × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) ⊕ roleInProof η Kv → F => a :=
    fun a => ⟨.inl ((0, 0), .inl (.inl true)), fun _ => a, fun _ => rfl⟩
  obtain ⟨_ | _, μ⟩ := p <;> refine elimCondGt ?_ ?_ ?_ ?_ n <;> rintro (_ | _) <;> (try intro) <;>
    first | exact hc _ | exact hvImpl _

lemma submoduleEqElim (hc : CardColCondition) (submoduleSubmonoidEnd Kv : Type) [Fintype submoduleSubmonoidEnd] [Fintype Kv] (η : ℕ) :
    ∃ L : (ValuationSubringValuationCondition η × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) ⊕ roleInProof η Kv → F) → submoduleInProof_3,
      submoduleInProof_14 (3 * 10 ^ 14 * 2 ^ (2 * η) * (card submoduleSubmonoidEnd + η + 1) ^ 5 + 2 * 2 ^ (2 * η) * card Kv) L ∧ (∀ x, SignTypeExactsCondition (L x)) ∧
      ∀ x, PrImpl x = ∑ a, L (Sum.elim x a) * ∏ p, PrImpl (isAlgebraicIntermediateField_3 (Sum.elim x a) p) := by
  obtain ⟨col, hcompleteInProof, hDistEqHcover⟩ := submoduleGtValuationBound_2 hc submoduleSubmonoidEnd η
  have hvImpl : ∀ i, CompCondition fun y : ValuationSubringValuationCondition η × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) ⊕ roleInProof η Kv → F => y i := fun i => ⟨i, id, fun _ => rfl⟩
  refine ⟨fun y => adjoinEqTop ((fun s o => y (.inr (s, .inl o))) = valuationBound_20 (fun j k => y (.inl (j, .inl k)))
      (col fun j k => y (.inl (j, .inl k))) ∧ rangeRenaming fun j k => y (.inl (j, .inl k))) *
    adjoinEqTop (∀ q : submoduleInProof_25 η × Kv, y (.inr (q.1, .inl none)) ≠ 1 → y (.inr (q.1, .inr q.2)) = 0), ?_,
    fun _ => (SignTypeExactsCondition.adjoinEqTop _).mul (SignTypeExactsCondition.adjoinEqTop _), fun x => ?_⟩
  ·
    refine submoduleInProof_14.mono (submoduleInProof_14.mul (hDistEqHcover _ (fun y j k => y (.inl (j, .inl k))) (fun y s o => y (.inr (s, .inl o)))
      (fun _ _ => hvImpl _) (fun _ _ => hvImpl _)) (submoduleGt fun q : submoduleInProof_25 η × Kv => submoduleGt_2 (hvImpl (.inr (q.1, .inl none)))
        (hvImpl (.inr (q.1, .inr q.2))) (hvImpl (.inr (q.1, .inl none))) fun a b _ => a ≠ 1 → b = 0)) ?_ fun _ => rfl
    rw [Fintype.card_prod, cardEqPow_13]
    ring_nf
    rfl
  set c : ValuationSubringValuationCondition η → Bool ⊕ submoduleSubmonoidEnd → F := fun j k => x (j, .inl k)
  set v : ValuationSubringValuationCondition η → Kv → F := fun i k => x (i, .inr k)
  rw [rangeRenamingIdentity_2]
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, isAlgebraicIntermediateField_3, Bool.cond_true, Bool.cond_false, elimCondIdentity, prodIdentity,
    mulIdentity_11, Sum.elim_inl, Sum.elim_inr]
  refine (submoduleSubmoduleGt_5.sumEqCountP (fun q => Sum.elim (valuationBound_20 c (col c) q.1) (valuationStrictBound (ClosedAppSubAppData c) (evalEqUniv c (col c)) v q.1) q.2)
    fun a => ?_).symm
  constructor
  · rintro ⟨⟨⟨hca, hValuationPolynomial⟩, h0⟩, hP⟩
    have hCoeffDistinct : ∀ s o, a (s, .inl o) = valuationBound_20 c (col c) s o := fun s o => congrFun (congrFun hca s) o
    obtain ⟨hm, hn⟩ := hcompleteInProof c hValuationPolynomial
    simp only [hCoeffDistinct] at hP h0
    obtain ⟨hu, hmt⟩ := (elimIdentity_7 hValuationPolynomial hm hn v fun s k => a (s, .inr k)).1
      ⟨fun s hs => funext fun k => h0 (s, k) hs, hP.1, hP.2⟩
    refine ⟨funext fun q => ?_, hValuationPolynomial, hmt⟩
    obtain ⟨s, o | k⟩ := q
    · exact hCoeffDistinct s o
    · exact congrFun (congrFun hu s) k
  · rintro ⟨rfl, hValuationPolynomial, hmt⟩
    obtain ⟨hm, hn⟩ := hcompleteInProof c hValuationPolynomial
    obtain ⟨h0, hP⟩ := (elimIdentity_7 hValuationPolynomial hm hn v (valuationStrictBound (ClosedAppSubAppData c) (evalEqUniv c (col c)) v)).2 ⟨rfl, hmt⟩
    exact ⟨⟨⟨rfl, hValuationPolynomial⟩, fun q hq => congrFun (h0 q.1 hq) q.2⟩, hP⟩

theorem cardSubmodule_4 (hc : CardColCondition) (T η : ℕ) (Q J submoduleSubmonoidEnd Kv : Type) [Fintype Q] [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv]
    (hJImpl : card J ≤ 2 ^ (2 * η)) :
    SubmoduleCardCondition_4 (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card submoduleSubmonoidEnd + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card submoduleSubmonoidEnd + η + 1)) (submoduleInProof_87 (T := T) (Q := Q) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
      (submoduleInProof_87 (Q := Q × Bool × zMod η) (J := Fin 3 × zMod η) (submoduleSubmonoidEnd := Fin η) (Kv := Kv)) := by
  rcases isEmpty_or_nonempty Q with hQ | hQ
  ·
    let r : (Q × J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F) → (Q × Bool × zMod η) × (Fin 3 × zMod η) × ((Bool ⊕ Fin η) ⊕ Kv) → F :=
      fun _ k => isEmptyElim k.1.1
    have e : submoduleInProof_87 (T := T) (Q := Q) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv) = fun x =>
        submoduleInProof_87 (T := T) (Q := Q × Bool × zMod η) (J := Fin 3 × zMod η) (submoduleSubmonoidEnd := Fin η) (Kv := Kv) fun h => r (x h) := by
      funext x; simp [submoduleInProof_87]
    rw [e]
    exact (SubmoduleCardCondition_4.comp r fun k => isEmptyElim k.1.1).mono (Nat.zero_le _) le_rfl (Nat.zero_le _)
  obtain ⟨L, hL, hsg, hLe⟩ := submoduleEqElim hc submoduleSubmonoidEnd Kv η
  have h1 := embeddingNonemptyOfCardLe_2 (T := T) (Q := Q) (Kv := Kv) (J := J) (J' := ValuationSubringValuationCondition η) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (powLtPowIffRight := submoduleSubmonoidEnd) (hJImpl.trans cardEqPow_17.ge)
    le_rfl
  have h2 := prodGt_20 (T := T) (Q := Q) (f := PrImpl (J := ValuationSubringValuationCondition η) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv)) (g := PrImpl) (r := isAlgebraicIntermediateField_3) hL hsg
    (fun p n => inrInlGt_3 p n) hLe
  have h3 := embeddingNonemptyOfCardLe_2 (T := T) (Q := Q × Bool × zMod η) (Kv := Kv) (J := zMod η ⊕ F × zMod η) (J' := Fin 3 × zMod η)
    (submoduleSubmonoidEnd := Fin η) (powLtPowIffRight := Fin η) (by simp; omega) le_rfl
  refine ((h1.trans h2).trans h3).mono ?_ le_rfl ?_
  all_goals
    have hCardIdentity_146 : card (roleInProof η Kv) = 2 * 2 ^ (2 * η) * (2 * η + 1 + card Kv) := by
      rw [Fintype.card_prod, cardEqPow_13]; simp
    have hP : 1 ≤ card Q * 2 ^ (2 * η) := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [hCardIdentity_146] at *
    generalize 2 ^ (2 * η) = N at *
    generalize card Q = q at *
  · have hK : 1 ≤ (card submoduleSubmonoidEnd + η + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul hP hK]
  · nlinarith

end
end ArithmeticProofFramework.DyadicCycleBound.MinInfDistCondition

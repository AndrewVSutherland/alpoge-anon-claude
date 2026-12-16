module
public import P.Framework.DyadicCycleBound.SortingByKeys.StarIdentity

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

variable {T η : ℕ} {submoduleSubmonoidEnd Kv : Type}

abbrev zModInl_3 (η : ℕ) (Kv : Type) := (Bool × Bool × F × zMod η) × (Option (Bool × Fin η) ⊕ Kv)
abbrev inlInProof_40 (η : ℕ) (submoduleSubmonoidEnd Kv : Type) := zMod η × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) ⊕ zModInl_3 η Kv
abbrev inlInProof_36 (η : ℕ) (submoduleSubmonoidEnd : Type) := zMod η × (Bool ⊕ submoduleSubmonoidEnd) ⊕ Bool × (F × zMod η) × Option (Bool × Fin η)
def inlInProof_45 : inlInProof_36 η submoduleSubmonoidEnd → inlInProof_40 η submoduleSubmonoidEnd Kv :=
  Sum.map (fun p => (p.1, .inl p.2)) fun p => ((p.1, false, p.2.1), .inl p.2.2)

def elimInl_10 (x : inlInProof_40 η submoduleSubmonoidEnd Kv → F) : Fin 3 → ((F × zMod η) ⊕ F × zMod η) × ((Bool ⊕ Option (Fin η)) ⊕ Kv) → F :=
  ![elimCond (Sum.elim (fun n => if n.1 = 0 then x (.inl (n.2, .inl (.inl true))) else 0)
            fun n => x (.inr ((false, false, n), .inl none))) (Sum.elim (fun _ => 0) fun _ => 1)
      (Sum.elim encodeBound_2 fun n => encodeBound_2 (0, fun t => x (.inr ((false, false, n), .inl (some (false, t))))))
      (Sum.elim (fun n k => x (.inl (n.2, .inr k))) fun n k => x (.inr ((false, false, n), .inr k))),
    elimCond (Sum.elim (fun n => x (.inr ((false, true, n), .inl none))) fun n => x (.inr ((true, false, n), .inl none)))
      (Sum.elim (fun _ => 0) fun _ => 1)
      (Sum.elim encodeBound_2 fun n => encodeBound_2 (n.1, fun t => x (.inr ((true, false, n), .inl (some (false, t))))))
      (Sum.elim (fun n k => x (.inr ((false, true, n), .inr k))) fun n k => x (.inr ((true, false, n), .inr k))),
    elimCond (Sum.elim (fun _ => 0) fun n => x (.inr ((true, true, n), .inl none))) (Sum.elim (fun _ => 0) Prod.fst)
      (Sum.elim encodeBound_2 fun n => encodeBound_2 (0, fun t => x (.inr ((true, true, n), .inl (some (true, t))))))
      (Sum.elim (fun _ => 0) fun n k => x (.inr ((true, true, n), .inr k)))]

private lemma compConditionGt {ι : Type} {c : Prop} [Decidable c] {f g : (ι → F) → F} (hf : CompCondition f) (hg : CompCondition g) :
    CompCondition fun x => if c then f x else g x := by
  by_cases h : c <;> simpa [h]

lemma elimInlGt (q p) : CompCondition fun x : inlInProof_40 η submoduleSubmonoidEnd Kv → F => elimInl_10 x q p := by
  have : Nonempty (inlInProof_40 η submoduleSubmonoidEnd Kv) := ⟨.inl (0, .inl (.inl true))⟩
  fin_cases q <;> refine elimCondGt (fun n => ?_) (fun n => ?_) (fun n k => ?_) (fun n k => ?_) p <;>
    rcases n with n | n <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
    first
    | exact CompCondition.existsArithmeticAbelianHeights _
    | exact CompCondition.const _
    | exact compConditionGt (CompCondition.existsArithmeticAbelianHeights _) (CompCondition.const _)
    | (cases k <;> first | exact CompCondition.existsArithmeticAbelianHeights _ | exact CompCondition.const _)

variable [Fintype submoduleSubmonoidEnd] [Fintype Kv]

def InrInlCondition_3 (G : MatrixMvPolynomialMatrixZeroLocus T η) (y : zMod T × inlInProof_40 η submoduleSubmonoidEnd Kv → F) : Prop := ∀ (s : Bool) (n : F × zMod η),
  (∀ k, y (0, .inr ((s, false, n), .inl none)) ≠ 1 → y (0, .inr ((s, false, n), .inr k)) = 0) ∧
    ∀ r, y (0, .inr ((s, true, n), r)) = y (G.mvPolynomialPolynomial_2 s n.2, .inr ((s, false, n), r))

lemma submoduleCard_15 (G : MatrixMvPolynomialMatrixZeroLocus T η) :
    submoduleInProof_14 (4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) fun y : zMod T × inlInProof_40 η submoduleSubmonoidEnd Kv → F => adjoinEqTop (InrInlCondition_3 G y) := by
  have h (j : Bool × F × zMod η) := submoduleGt_3
    (submoduleGt fun k : Kv => submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (ι := zMod T × inlInProof_40 η submoduleSubmonoidEnd Kv) (0, .inr ((j.1, false, j.2), .inl none)))
      (CompCondition.existsArithmeticAbelianHeights (0, .inr ((j.1, false, j.2), .inr k))) (CompCondition.existsArithmeticAbelianHeights (0, .inr ((j.1, false, j.2), .inl none)))
      fun a b _ => a ≠ 1 → b = 0)
    (submoduleGt fun r : Option (Bool × Fin η) ⊕ Kv =>
      submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (ι := zMod T × inlInProof_40 η submoduleSubmonoidEnd Kv) (0, .inr ((j.1, true, j.2), r)))
        (CompCondition.existsArithmeticAbelianHeights (G.mvPolynomialPolynomial_2 j.1 j.2.2, .inr ((j.1, false, j.2), r))) (CompCondition.existsArithmeticAbelianHeights (0, .inr ((j.1, true, j.2), r)))
        fun a b _ => a = b)
  refine (submoduleGt h).mono (le_of_eq ?_) fun y => ?_
  · simp [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, ZMod.card]
    ring
  · simp only [InrInlCondition_3, Prod.forall]

lemma inlGtElimInl (G : MatrixMvPolynomialMatrixZeroLocus T η) (m : (encodeBoundElim_2 T η → Bool ⊕ submoduleSubmonoidEnd → F) → Bool → encodeBoundElim_2 T η → zMod η) (ok : ∀ c, rangeRenaming c → G.SubringLamCondition c (m c))
    (x : zMod T → zMod η × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F) : submoduleInProof_93 x = ∑ u : zMod T → zModInl_3 η Kv → F,
      (adjoinEqTop ((fun s (p : encodeBoundElim T η) t => u p.1 ((s, false, p.2), .inl t)) =
          G.valuationBound_20 (fun j t => x j.1 (j.2, .inl t)) (m fun j t => x j.1 (j.2, .inl t)) ∧
          rangeRenaming fun (j : encodeBoundElim_2 T η) t => x j.1 (j.2, .inl t)) *
        ∏ g, adjoinEqTop (InrInlCondition_3 G fun p => Sum.elim (x (g + p.1)) (u (g + p.1)) p.2)) *
      submoduleInProof_87 fun g p => elimInl_10 (Sum.elim (x g) (u g)) p.1 p.2 := by
  rw [submoduleInProof_93, rangeRenamingIdentity_2]
  simp only [submoduleInProof_87, Fin.prod_univ_three, elimInl_10, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, elimCondIdentity, prodIdentity, ← submoduleEqMul, Sum.elim_inl, Sum.elim_inr]
  let c : encodeBoundElim_2 T η → Bool ⊕ submoduleSubmonoidEnd → F := fun j t => x j.1 (j.2, .inl t)
  let v : encodeBoundElim_2 T η → Kv → F := fun i k => x i.1 (i.2, .inr k)
  let full : Bool → encodeBoundElim T η → Option (Bool × Fin η) ⊕ Kv → F := fun s p =>
    Sum.elim (G.valuationBound_20 c (m c) s p) (valuationStrictBound (ClosedAppSubAppData c) (G.evalEqUniv c (m c) s) v p)
  let u₀ : zMod T → zModInl_3 η Kv → F := fun g q =>
    cond q.1.2.1 (G.charTwo q.1.1 (full q.1.1) g q.1.2.2) (full q.1.1 (g, q.1.2.2)) q.2
  refine (submoduleSubmoduleGt_5.sumEqCountP u₀ fun u => ?_).symm
  constructor
  · rintro ⟨⟨⟨hZModIdentity_73, hValuationPolynomial⟩, hw⟩, hp⟩
    have hc : ∀ s g n t, u g ((s, false, n), .inl t) = G.valuationBound_20 c (m c) s (g, n) t := fun s g n t =>
      congrFun (congrFun (congrFun hZModIdentity_73 s) (g, n)) t
    have hr : ∀ s g n r, u g ((s, true, n), r) = u (g + G.mvPolynomialPolynomial_2 s n.2) ((s, false, n), r) := fun s g n r => by
      simpa only [add_zero, Sum.elim_inr] using (hw g s n).2 r
    have h0 : ∀ s g n k, G.valuationBound_20 c (m c) s (g, n) none ≠ 1 → u g ((s, false, n), .inr k) = 0 := fun s g n k h => by
      have := (hw g s n).1 k
      simp only [add_zero, Sum.elim_inr, hc] at this
      exact this h
    have key := (MatrixMvPolynomialMatrixZeroLocus.elimIdentity_19 hValuationPolynomial (ok c hValuationPolynomial) v fun s p k => u p.1 ((s, false, p.2), .inr k)).1
      ⟨fun s p h => funext fun k => h0 s p.1 p.2 k h, fun g => ?_, fun g => ?_, fun g => ?_⟩
    rotate_left
    · have := (hp g).1.1
      simp only [hc] at this
      exact this
    · have := (hp g).1.2
      simp only [hr, hc] at this
      exact this
    · have := (hp g).2
      simp only [hr, hc] at this
      exact this
    refine ⟨funext fun g => funext fun q => ?_, hValuationPolynomial, key.2⟩
    obtain ⟨⟨s, b, n⟩, r⟩ := q
    have e : ∀ g, u g ((s, false, n), r) = full s (g, n) r := fun g => by
      rcases r with t | k
      · exact hc s g n t
      · exact congrFun (congrFun (key.1 s) (g, n)) k
    cases b
    · exact e g
    · rw [hr]
      exact e _
  · rintro ⟨rfl, hValuationPolynomial, hmt⟩
    obtain ⟨h0, h1, h2, h3⟩ :=
      (MatrixMvPolynomialMatrixZeroLocus.elimIdentity_19 hValuationPolynomial (ok c hValuationPolynomial) v fun s => valuationStrictBound (ClosedAppSubAppData c) (G.evalEqUniv c (m c) s) v).2 ⟨fun _ => rfl, hmt⟩
    refine ⟨⟨⟨rfl, hValuationPolynomial⟩, fun g s n => ⟨fun k h => ?_, fun r => ?_⟩⟩, fun g => ⟨⟨h1 g, h2 g⟩, h3 g⟩⟩
    · simp only [add_zero, Sum.elim_inr] at h ⊢
      exact congrFun (h0 s (g, n) h) k
    · simp only [add_zero, Sum.elim_inr]
      rfl

lemma cardInProof_92 (hc : CardColCondition) (submoduleSubmonoidEnd Kv : Type) [Fintype submoduleSubmonoidEnd] [Fintype Kv] (hT : 10 ^ 8 ≤ T) (h1 : T / 2 + 1 ≤ η)
    (h2 : η ≤ T) {x : ℕ} (h3 : 10 ^ 16 * 2 ^ η * (card submoduleSubmonoidEnd + T) ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    SubmoduleCardCondition_4 (x * T ^ 4 + 4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) (x * T ^ 2) (8 * 2 ^ η * (2 * η + 1 + card Kv))
      (submoduleInProof_93 (T := T) (J := zMod η) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
      (submoduleInProof_87 (Q := Fin 3) (J := (F × zMod η) ⊕ F × zMod η) (submoduleSubmonoidEnd := Option (Fin η)) (Kv := Kv)) := by
  obtain ⟨G⟩ := decideEqDecideInjEq h1
  obtain ⟨m, hm, hpc⟩ := G.submoduleGtValuationBound hc submoduleSubmonoidEnd (by omega) h2
  have hy : card submoduleSubmonoidEnd + T ≤ (card submoduleSubmonoidEnd + T) ^ 5 := Nat.le_self_pow (by norm_num) _
  have hK : card (inlInProof_36 η submoduleSubmonoidEnd) < x := calc
    card (inlInProof_36 η submoduleSubmonoidEnd) = 2 ^ η * (2 + card submoduleSubmonoidEnd + 4 * (2 * η + 1)) := by
      simp [inlInProof_36, Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_option]
      ring
    _ ≤ 2 ^ η * (15 * (card submoduleSubmonoidEnd + T)) := Nat.mul_le_mul_left _ (by omega)
    _ < 2 ^ η * (10 ^ 16 * (card submoduleSubmonoidEnd + T) ^ 5) :=
      mul_lt_mul_of_pos_left (lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left _ hy)) (by positivity)
    _ = 10 ^ 16 * 2 ^ η * (card submoduleSubmonoidEnd + T) ^ 5 := by ring
    _ ≤ x := h3
  have hle : 10 ^ 16 * (2 ^ T * 2 ^ η) * (card submoduleSubmonoidEnd + T) ^ 5 ≤ x * 2 ^ T := by
    rw [show 10 ^ 16 * (2 ^ T * 2 ^ η) * (card submoduleSubmonoidEnd + T) ^ 5 = 2 ^ T * (10 ^ 16 * 2 ^ η * (card submoduleSubmonoidEnd + T) ^ 5) by ring,
      mul_comm x]
    exact Nat.mul_le_mul_left _ h3
  have hZModIdentity_73 := hpc (zMod T × inlInProof_36 η submoduleSubmonoidEnd) (fun z j t => z (j.1, .inl (j.2, t)))
    (fun z s p t => z (p.1, .inr (s, p.2, t))) (fun _ _ => CompCondition.existsArithmeticAbelianHeights _) (fun _ _ _ => CompCondition.existsArithmeticAbelianHeights _)
  refine ⟨zModInl_3 η Kv, inferInstance, fun y : zMod T → inlInProof_40 η submoduleSubmonoidEnd Kv → F =>
      adjoinEqTop ((fun s (p : encodeBoundElim T η) t => y p.1 (.inr ((s, false, p.2), .inl t))) =
              G.valuationBound_20 (fun j t => y j.1 (.inl (j.2, .inl t))) (m fun j t => y j.1 (.inl (j.2, .inl t))) ∧
        rangeRenaming fun (j : encodeBoundElim_2 T η) t => y j.1 (.inl (j.2, .inl t))) * ∏ g, adjoinEqTop (InrInlCondition_3 G fun p => y (g + p.1) p.2),
    fun y p => elimInl_10 y p.1 p.2, le_of_eq ?_, ?_, fun y => (SignTypeExactsCondition.adjoinEqTop _).mul (SignTypeExactsCondition.inlMemInr fun _ => SignTypeExactsCondition.adjoinEqTop _),
    fun _ => elimInlGt _ _, fun y => inlGtElimInl G m hm y⟩
  · simp [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_option]
    ring
  · exact ((StarCastGtCondition.subInProof_9 hT (fun _ => submoduleInProof_27 hZModIdentity_73 hle) hK h4).supportEqAlgebraMap inlInProof_45).mul (StarCastGtCondition.subringLinearMap (prodGt_3 (submoduleCard_15 G)))

theorem cardInProof_54 (hc : CardColCondition) (T N : ℕ) (J submoduleSubmonoidEnd Kv : Type) [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (hJImpl : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card submoduleSubmonoidEnd + T) ^ 8 ≤ 2 ^ T) :
    SubmoduleCardCondition_4 (100 * N * (card Kv + (card submoduleSubmonoidEnd + T) ^ 12)) (N * (card submoduleSubmonoidEnd + T) ^ 10) (100 * N * (card Kv + card submoduleSubmonoidEnd + T))
      (submoduleInProof_93 (T := T) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
      (submoduleInProof_87 (Q := Fin 3) (J := Fin (16 * N)) (submoduleSubmonoidEnd := Fin T) (Kv := Kv)) := by
  have hN : 1 ≤ N := le_trans Nat.one_le_two_pow h1
  have hAlgebraMapEqMapPow : 4 ≤ (card submoduleSubmonoidEnd + T) ^ 8 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  have hA1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hA2 : 2 ^ (Nat.log 2 N + 1) ≤ 2 * N := by
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    omega
  have hOneBound_22 : T / 2 + 1 ≤ Nat.log 2 N + 1 := by
    have := Nat.le_log_of_pow_le (by norm_num) h1
    omega
  have hLe_52 : Nat.log 2 N + 1 < T := by
    have h4 : N * 4 ≤ 2 ^ T := le_trans (Nat.mul_le_mul_left _ hAlgebraMapEqMapPow) h2
    have e : 2 ^ T = 2 ^ (T - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    have := Nat.log_lt_of_lt_pow (b := 2) (by omega : N ≠ 0) (show N < 2 ^ (T - 1) by omega)
    omega
  generalize Nat.log 2 N + 1 = η at hA1 hA2 hOneBound_22 hLe_52
  set y := card submoduleSubmonoidEnd + T with hy
  have submoduleMatrix_214 : T ≤ y := by omega
  have hx3 : 10 ^ 16 * 2 ^ η * y ^ 5 ≤ N * y ^ 8 := calc
    10 ^ 16 * 2 ^ η * y ^ 5 ≤ 10 ^ 16 * (2 * N) * y ^ 5 := by gcongr
    _ = N * (2 * 10 ^ 16) * y ^ 5 := by ring
    _ ≤ N * y ^ 3 * y ^ 5 := by
      gcongr
      exact le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ^ 8 ≤ y) 3)
    _ = N * y ^ 8 := by ring
  refine SubmoduleCardCondition_4.mono (((embeddingNonemptyOfCardLe_4 ?_).trans (cardInProof_92 hc submoduleSubmonoidEnd Kv hT hOneBound_22 hLe_52.le hx3 h2)).trans (embeddingNonemptyOfCardLe_2 ?_ ?_)) ?_ ?_ ?_
  · simp [ZMod.card]
    omega
  · simp [ZMod.card]
    omega
  · simp
    omega
  · have e1 : N * y ^ 8 * T ^ 4 ≤ N * y ^ 12 := calc
      N * y ^ 8 * T ^ 4 ≤ N * y ^ 8 * y ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left submoduleMatrix_214 4)
      _ = N * y ^ 12 := by ring
    have e2 : 4 * 2 ^ η * (2 * card Kv + 2 * η + 1) ≤ 4 * (2 * N) * (2 * card Kv + 2 * T + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hA2) (by omega)
    have e3Impl : N * T ≤ N * y ^ 12 := Nat.mul_le_mul_left _ (le_trans submoduleMatrix_214 (Nat.le_self_pow (by norm_num) _))
    have e4 : N ≤ N * y ^ 12 := Nat.le_mul_of_pos_right _ (by positivity)
    nlinarith
  · simp only [zero_add, add_zero]
    calc N * y ^ 8 * T ^ 2 ≤ N * y ^ 8 * y ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left submoduleMatrix_214 2)
      _ = N * y ^ 10 := by ring
  · have e5 : 8 * 2 ^ η * (2 * η + 1 + card Kv) ≤ 8 * (2 * N) * (2 * T + 1 + card Kv) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hA2) (by omega)
    have e6 : N ≤ N * T := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith

end
end ArithmeticProofFramework.DyadicCycleBound.MinInfDistCondition

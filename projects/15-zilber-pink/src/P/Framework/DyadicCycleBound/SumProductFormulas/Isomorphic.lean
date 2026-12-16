module

public import P.Framework.DyadicCycleBound.SumProductFormulas.ProductSubmodules2

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.ParDisjointSpanSpanData
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section
attribute [local instance] Val.aevalEqZero_2

variable {R X ValuationSubringValuationCondition V : Type} [Fintype X] [Fintype ValuationSubringValuationCondition] [Fintype V] {J γ : ℕ}

lemma canonicalHeightsIff_2 {S : ValuationSubringValuationCondition → Prop} {n : ℕ} (h : distBound_5 S ≤ n) (j : ValuationSubringValuationCondition) :
    S j ↔ ∃ s : Fin n, canonicalHeights_9 S s = some j := by
  exact ⟨fun hj => ⟨⟨_, (cardLtCardEquivFinLt hj).trans_le h⟩, canonicalHeightsIff.2 ⟨hj, rfl⟩⟩, fun ⟨_, e⟩ => (canonicalHeightsIff.1 e).1⟩

lemma iIdentity {S : ValuationSubringValuationCondition → Prop} {i i' : ℕ} {j : ValuationSubringValuationCondition} (h : canonicalHeights_9 S i = some j)
    (h' : canonicalHeights_9 S i' = some j) : i = i' := by
  exact (canonicalHeightsIff.1 h).2.symm.trans (canonicalHeightsIff.1 h').2

def MatrixPosCardBitsData (γ : ℕ) (ac : Bool → ValuationSubringValuationCondition → Prop) (j : ℕ) : Prop := ∀ b, distBound_5 (ac b) ≤ 2 ^ j * cond b 1 γ
def MvPolynomialSubringCondition (γ : ℕ) (ac : X → Bool → ValuationSubringValuationCondition → Prop) (j : ℕ) (v : X) : Prop :=
  MatrixPosCardBitsData γ (ac v) j ∧ (j = 0 ∨ ¬ MatrixPosCardBitsData γ (ac v) (j - 1))
def equivFinInProof_2 (γ : ℕ) (ac : X → Bool → ValuationSubringValuationCondition → Prop) (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)]
    (p : Σ j, Pl j) :
    Option X := canonicalHeights_9 (MvPolynomialSubringCondition γ ac p.1) (Fintype.equivFin _ p.2)

lemma MatrixPosCardBitsData.mono {ac : Bool → ValuationSubringValuationCondition → Prop} {i j : ℕ} (H : MatrixPosCardBitsData γ ac i) (h : i ≤ j) : MatrixPosCardBitsData γ ac j := by
  exact fun b => (H b).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos h))

variable {ac : X → Bool → ValuationSubringValuationCondition → Prop} {Pl : Fin (J + 1) → Type} [∀ j, Fintype (Pl j)]

lemma MvPolynomialSubringCondition.isomorphicImpl {i j : ℕ} {v : X} (hi : MvPolynomialSubringCondition γ ac i v) (hj : MvPolynomialSubringCondition γ ac j v) : i = j := by
  by_contra hNeInProof
  rcases Nat.lt_or_gt_of_ne hNeInProof with l | l
  · exact hj.2.resolve_left (by omega) (hi.1.mono (by omega))
  · exact hi.2.resolve_left (by omega) (hj.1.mono (by omega))

lemma existsCardLeUnivLeMulOfPosRight (hγ : 1 ≤ γ) (h1 : card ValuationSubringValuationCondition ≤ 2 ^ J) (v : X) : ∃ j : Fin (J + 1), MvPolynomialSubringCondition γ ac j v := by
  have hJImpl : MatrixPosCardBitsData γ (ac v) J := fun b =>
    (card_le_univ _).trans (h1.trans (Nat.le_mul_of_pos_right _ (by cases b <;> simp; omega)))
  refine ⟨⟨Nat.find ⟨J, hJImpl⟩, Nat.lt_succ_of_le (Nat.find_min' _ hJImpl)⟩, Nat.find_spec ⟨J, hJImpl⟩, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find ⟨J, hJImpl⟩) with h | h
  exacts [.inl h, .inr (Nat.find_min _ (Nat.sub_lt h one_pos))]

lemma MvPolynomialSubringCondition.logBound {j : ℕ} {v : X} (h : MvPolynomialSubringCondition γ ac j v) :
    2 ^ j * γ ≤ 2 * (γ * (1 + distBound_5 (ac v true)) + distBound_5 (ac v false)) := by
  obtain ⟨h1, h | h⟩ := h
  · subst h; simp; nlinarith
  cases j with
  | zero => exact absurd h1 h
  | succ k =>
    simp only [MatrixPosCardBitsData, not_forall, not_le, Nat.add_sub_cancel] at h
    obtain ⟨_ | _, h⟩ := h <;> simp [pow_succ] at h ⊢ <;> nlinarith

lemma distBoundBound_3 (j : ℕ) :
    distBound_5 (MvPolynomialSubringCondition γ ac j) * (2 ^ j * γ) ≤ 2 * ∑ v, (γ * (1 + distBound_5 (ac v true)) + distBound_5 (ac v false)) := by
  unfold distBound_5
  rw [card_eq_sum_ones, sum_mul, mul_sum]
  simp only [one_mul]
  exact (sum_le_sum fun v hvImpl => MvPolynomialSubringCondition.logBound (by simpa using hvImpl)).trans
    (sum_le_sum_of_subset (filter_subset _ _))

lemma distBoundLeCond {p : Σ j, Pl j} {v : X} (h : equivFinInProof_2 γ ac Pl p = some v) (b : Bool) :
    distBound_5 (ac v b) ≤ 2 ^ p.1.1 * cond b 1 γ := by
  exact (canonicalHeightsIff.1 h).1.1 b

lemma equivFinIdentity_2 (hγ : 1 ≤ γ) (h1 : card ValuationSubringValuationCondition ≤ 2 ^ J)
    (h3 : ∀ j, 2 * ∑ v, (γ * (1 + distBound_5 (ac v true)) + distBound_5 (ac v false)) ≤ card (Pl j) * (2 ^ j.1 * γ))
    (v : X) :
    ∃! p, equivFinInProof_2 γ ac Pl p = some v := by
  obtain ⟨j, hj⟩ := existsCardLeUnivLeMulOfPosRight (ac := ac) hγ h1 v
  have hc := Nat.le_of_mul_le_mul_right ((distBoundBound_3 j).trans (h3 j))
    (Nat.mul_pos (Nat.two_pow_pos _) hγ)
  refine ⟨⟨j, (Fintype.equivFin _).symm ⟨_, (cardLtCardEquivFinLt hj).trans_le hc⟩⟩, canonicalHeightsIff.2 ⟨hj, by simp⟩, ?_⟩
  rintro ⟨j', x⟩ h
  obtain rfl := Fin.ext (MvPolynomialSubringCondition.isomorphicImpl (canonicalHeightsIff.1 h).1 hj)
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
  exact (Fintype.equivFin _).injective (Fin.ext (by simpa using (canonicalHeightsIff.1 h).2.symm))

set_option maxHeartbeats 2000000 in
lemma submoduleGtEquivFin {N q σ : ℕ} [Fact (2 ≤ q)] (ac : (R → F) → X → Bool → ValuationSubringValuationCondition → Prop)
    (polynomialMvPolynomial_3 : (R → F) → X → ValuationSubringValuationCondition → V → F)
    (ha : ∀ v b j, submoduleInProof_4 q fun κ (_ : Unit) => adjoinEqTop (ac κ v b j))
    (hvImpl : ∀ v j k, submoduleInProof_4 q fun κ (_ : Unit) => polynomialMvPolynomial_3 κ v j k)
    (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)] (hγ : 1 ≤ γ) (h1 : card ValuationSubringValuationCondition ≤ 2 ^ J)
    (h2 : ∀ j, card (Pl j) ≤ N)
    (h4 : card X ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q) (h6Impl : card V ≤ q) (h7 : σ ≤ q) (h8Impl : 10 ^ 5 ≤ q)
    (h9Impl : 2 * N ≤ 2 ^ σ) (h10Impl : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    submoduleInProof_4 (N * q ^ 100) fun κ (y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V) =>
      (equivFinInProof_2 γ (ac κ) Pl y.1).elim 0 fun v =>
        (canonicalHeights_9 (ac κ v y.2.1) y.2.2.1).elim 0 (polynomialMvPolynomial_3 κ v) y.2.2.2 := by
  have hPowEqOnePow : 100000 ≤ q := by simpa using h8Impl
  have hn : 2 ^ J ≤ 2 ^ J * γ := Nat.le_mul_of_pos_right _ hγ
  have hJImpl : J < 2 ^ J := Nat.lt_two_pow_self
  have hmodImpl : ∀ m, m ≤ J → ∀ b,
      (Fin.ofNat (2 ^ J * γ + 1) (2 ^ m * cond b 1 γ) : ℕ) = 2 ^ m * cond b 1 γ := fun m h b =>
    Nat.mod_eq_of_lt (by
      have := Nat.mul_le_mul (subInProof_7 h) (show cond b 1 γ ≤ γ by cases b <;> simp [hγ]); omega)
  have submonoidInProof := submoduleInProof_4.submoduleCard_2 (s := q) (g := fun κ (t : X × ValuationSubringValuationCondition × (Bool ⊕ Option V)) =>
      t.2.2.elim (fun b => adjoinEqTop (ac κ t.1 b t.2.1)) fun (o : Option V) =>
        o.elim 1 (polynomialMvPolynomial_3 κ t.1 t.2.1)) fun
    | (v, j, .inl b) => ha v b j
    | (_, _, .inr none) => (submoduleInProof_4.submoduleGt_11 (ι := R) (κ := Empty) nofun fun _ => 1).le (by simp; omega)
        fun _ => rfl
    | (v, j, .inr (some k)) => hvImpl v j k
  have MvPolynomialIdealCondition := submoduleInProof_4.submoduleCard_2 fun t : (X × Fin (J + 1)) ⊕ (X × Bool) × Fin (2 ^ J * γ + 1) × Option V =>
    submoduleInProof_4.submoduleGt_11 (t.elim (fun vj e => ((vj.1, e.1),
      Fin.ofNat (2 ^ J * γ + 1) (2 ^ cond e.2 vj.2.1 (vj.2.1 - 1) * cond e.1 1 γ), none))
      fun p _ => p)
      (t.elim (fun vj y => adjoinEqTop ((∀ b, y (b, true) = 0) ∧ (vj.2.1 = 0 ∨ ¬ ∀ b, y (b, false) = 0)))
        fun _ y => y (true, true))
  have AddValuationCondition := submoduleInProof_4.submoduleCard_2 fun y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V =>
    submoduleInProof_4.submoduleGt_11 (fun _ : Unit => (y.1.1, (Fintype.equivFin _ y.1.2).castLE (h2 _), y.2)) fun z => z ()
  refine ((((submonoidInProof.comp (submoduleInProof_4.productSubmodules fun vb : X × Bool => submoduleInProof_4.submoduleGtAct (V := Option V) (σ := σ)
    (n := 2 ^ J * γ + 1) (by omega) (fun j => (vb.1, j, .inl vb.2)) fun j o =>
    (vb.1, j, .inr o))).comp
    MvPolynomialIdealCondition).comp (submoduleInProof_4.productSubmodules fun j : Fin (J + 1) => submoduleInProof_4.submoduleGtAct (V := Bool × Fin (2 ^ J * γ + 1) × V) (σ := σ)
    (n := N) (by omega) (fun v => .inl (v, j)) fun v t => .inr ((v, t.1), t.2.1, some t.2.2))).comp
    AddValuationCondition).le ?_ ?_
  · have hJq : J + 1 ≤ q := by omega
    have hs : ∑ j, card (Pl j) ≤ N * q ^ 1 :=
      (sum_le_sum fun j _ => h2 j).trans (by simp; nlinarith)
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_sigma, Fintype.card_unit, Nat.reducePow, Nat.reduceMul] at hs ⊢
    generalize ∑ j, card (Pl j) = P at hs ⊢
    have hCardBound_14 : card ValuationSubringValuationCondition ≤ q := by omega
    generalize 2 ^ J * γ = g at h5 ⊢
    have one : 1 ≤ q ^ 1 := aLePow_6 (by omega)
    have q2Impl : 2 ≤ q ^ 1 := aLePow_6 (by omega)
    have hPowIdentity_151 : g + 1 ≤ q ^ 1 := aLePow_6 h5
    have idealSpanIdentity_8 : J + 1 ≤ q ^ 1 := aLePow_6 hJq
    have q5 : 100000 ≤ q ^ 1 := aLePow_6 hPowEqOnePow
    have hCond := addLePow_4 (aLePow_6 h6Impl) one
    have lamInProof_6 := addLePow_4 (aLePow_6 h7) one
    have hCastMatrixIdentity_5 := castMatrix_2 q2Impl (castMatrix_2 hPowIdentity_151 (aLePow_6 h6Impl))
    have hCastMatrixIdentity_4 := castMatrix_2 (aLePow_6 hCardBound_14) (addLePow_4 q2Impl hCond)
    have nN : N ≤ N * q ^ 0 := aLePow_7 le_rfl
    have toExtInProof : card X ≤ N * q ^ 0 := aLePow_7 h4
    have hToExtIdentity_4 := mulLePow_27 toExtInProof q2Impl
    have B1Impl := mulLePow_27 toExtInProof idealSpanIdentity_8
    have B2Impl := mulLePow_27 hToExtIdentity_4 (castMatrix_2 hPowIdentity_151 hCond)
    exact aLePow_10 (addLePow_33 (mulLePow_8 (mulLePow_27 nN hCastMatrixIdentity_5) idealSpanIdentity_8) (addLePow_33 (addLePow_33 (addLePow_33 B1Impl B2Impl) (addLePow_33 (addLePow_33 B2Impl (addLePow_33 (addLePow_33 (mulLePow_27 toExtInProof hCastMatrixIdentity_4)
      (addLePow_33 (mulLePow_27 (mulLePow_27 toExtInProof hCastMatrixIdentity_4) (aLePow_6 le_rfl)) (mulLePow_27 hToExtIdentity_4 (castMatrix_2 (castMatrix_2 (castMatrix_2 q5 (addLePow_4 (aLePow_6 hCardBound_14) hPowIdentity_151))
      (addLePow_4 (addLePow_4 hCond (aLePow_6 h7)) one)) (powBoundInProof_497 2 lamInProof_6))))) (mulLePow_27 (addLePow_33 B1Impl B2Impl) (aLePow_6 (by omega)))))
      (mulLePow_8 (mulLePow_27 (mulLePow_27 (mulLePow_8 (addLePow_33 toExtInProof nN) q5) (addLePow_4 (addLePow_4 hCastMatrixIdentity_5 (aLePow_6 h7)) one)) (powBoundInProof_497 2 lamInProof_6)) idealSpanIdentity_8)))
      (mulLePow_27 (mulLePow_27 hs hCastMatrixIdentity_5) (aLePow_6 (by omega))))) (by omega)
  intro κ; funext y; obtain ⟨⟨j, x⟩, b, i, k⟩ := y
  have e1 : ∀ {α β : Type} (o : Option α) (f : α → β → F) (w : β),
      (o.elim 0 f) w = o.elim 0 (f · w) := fun o _ _ => by cases o <;> rfl
  have e2 : ∀ {α : Type} (o : Option α), (o.elim 0 fun _ => (1 : F)) = 0 ↔ o = none := fun o => by
    cases o <;> simp
  have hj : j.1 ≤ J ∧ j.1 - 1 ≤ J := by omega
  simp only [equivFinInProof_2, canonicalHeightsIdentity_3, pIdentity_11, Sum.elim_inl, Sum.elim_inr, Fin.coe_castLE, e1,
    Option.elim_none, Option.elim_some, e2, canonicalHeightsIffDistBound, hmodImpl _ hj.1, hmodImpl _ hj.2,
    cond_true, cond_false]
  rfl
end
end ArithmeticProofFramework.DyadicCycleBound.ParDisjointSpanSpanData

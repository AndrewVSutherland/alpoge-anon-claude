import P.MilnorWoodMethod.RootMonodromy.BirationalData

noncomputable section

open Filter Topology

namespace Arithmetic.MilnorWood.RootMonodromy
open Arithmetic.MilnorWood.Order Arithmetic.MilnorWood.TranspositionSystems

variable {k d : ℕ}

private lemma colIdentity_26 {R : LamCountableCondition d} {u : ValuationCondition k d} {L : ℕ} {a : ℕ → ℝ} {col col' : Fin d → ℕ}
    (ha : StrictMono a) (h : LawsCondition R u L a col) (h' : LawsCondition R u L a col') : col = col' := by
  have key : ∀ {c c' : Fin d → ℕ}, LawsCondition R u L a c → LawsCondition R u L a c' → ∀ i, ¬c i < c' i := by
    intro c c' hc hc' i hlt
    have h1 := (hc.2 i).2.2
    have h2 := (hc'.2 i).2.1
    have h3 := ha.monotone (Nat.succ_le_of_lt hlt)
    linarith
  funext i
  exact le_antisymm (not_lt.1 (key h' h i)) (not_lt.1 (key h h' i))

private lemma closedInProof_38 {V : Type} [DecidableEq V] [Fintype V] {ε : Fin (d + 2) → Sym2 V} (hw : ForAllDataGenCondition)
    (v : V) : ClosedImpl ε ∅ v := by
  refine ⟨1, one_pos, ?_⟩
  rw [show cardLeAdd (∅ : Finset (Fin (d + 2))) = 1 by simp [cardLeAdd, matrixNeNatAbs], one_pow]
  exact (hw d V ε v).2.2.1

private lemma closedUniv_3 {V : Type} [DecidableEq V] [Fintype V] {ε : Fin (d + 2) → Sym2 V}
    (hw : ForAllDataGenCondition) (hε : IsDiagUnivCondition ε) {v : V} (hvImpl : ClosedImpl ε .univ v) (x : V) : ClosedImpl ε .univ x := by
  obtain ⟨n, hn, h1⟩ := hvImpl
  obtain ⟨m, rfl⟩ := hε.2 v x
  have W := hw d V ε v
  refine ⟨n, hn, ?_⟩
  set c := cardLeAdd (Finset.univ : Finset (Fin (d + 2)))
  have hVIdentity : subalgebraMatrixInl ε v (c ^ n) = v := by
    rw [← (W.2.2.2.2 (c ^ n)).2.1, h1, W.2.1]
  have ha := ((W.2.2.2.2 (c ^ m)).1 (c ^ n)).2
  have hb := ((W.2.2.2.2 (c ^ n)).1 (c ^ m)).2
  rw [h1, hVIdentity, one_mul] at hb
  rw [(Commute.pow_pow_self c m n).eq, hb] at ha
  exact mul_left_cancel (ha.symm.trans (mul_one _).symm)

private lemma cardQuotPos {V : Type} [DecidableEq V] [Fintype V] [Nonempty V] (ε : Fin d → Sym2 V)
    (S : Finset (Fin d)) : 0 < cardQuotInProof_2 ε S := by
  have : Finite (Quot fun v w => subalgebraMatrixInl ε v (cardLeAdd S) = w) := Finite.of_surjective _ Quot.mk_surjective
  have : Nonempty (Quot fun v w => subalgebraMatrixInl ε v (cardLeAdd S) = w) := ⟨Quot.mk _ (Classical.arbitrary V)⟩
  exact Nat.card_pos

private lemma notClosedUniv (orderFilter : CarryLiftFlatNormalFormData) (Q : SchemeBranchSmoothCurveIntegralData k (d + 2)) (w : ValuationCondition k (d + 2)) (v : Fin k) :
    ¬ClosedImpl (Q.ε w) .univ v := by
  intro hvImpl
  have hEdgesIdentity_2 := (Q.edges w).1
  have hallImpl := closedUniv_3 orderFilter.cardEqPos hEdgesIdentity_2 hvImpl
  have hf := (orderFilter.arithmeticCondition_12 d (Fin k) (Q.ε w) .univ hEdgesIdentity_2.1).2 hallImpl
  have : Nonempty (Fin k) := ⟨⟨0, Q.pos⟩⟩
  have hpos := cardQuotPos (Q.ε w) .univ
  have hk := Q.genusImpl
  simp only [Finset.card_univ, Fintype.card_fin] at hf
  omega

theorem orderFilterSeparated : ArithmeticCondition_582 := by
  intro orderFilter nestedInProof_6 separated k d Q u L a β v hu hCutEqMin hcusp
  let B : ℂ → ℕ → Prop := fun s t => ∃ (w : ValuationCondition k (d + 2)) (col : Fin (d + 2) → ℕ), w.1 = u s ∧
    LawsCondition Q.R w L a col ∧ (∀ j, col j ≠ t → ∀ x, ClosedImpl (Q.ε w) {i | col i = col j} x) ∧
    ({i | col i = t} : Finset (Fin (d + 2))).card + cardQuotInProof_2 (Q.ε w) {i | col i = t} = d + 3 ∧
    ∀ x, ∀ g ∈ intermediateFieldGt {i | col i = t}, ∃ n : ℕ, subalgebraMatrixInl (Q.ε w) x g = subalgebraMatrixInl (Q.ε w) x (cardLeAdd {i | col i = t} ^ n)
  by_contra hUnivGtGood
  rw [Filter.not_eventually] at hUnivGtGood
  have h1 : ∃ᶠ s in 𝓝 (0 : ℂ), ∃ t < L, B s t := by
    refine hUnivGtGood.mono fun s hs => ?_
    push Not at hs
    obtain ⟨w, col, hw, hcol, hoff⟩ := hs
    rcases orderFilter.fix d (Fin k) (Q.ε w) col v (Q.edges w).1 hcol.1 (notClosedUniv orderFilter Q w v) with
      ⟨n, t, h⟩ | ⟨i, hclImpl, hcard, hsub⟩
    · exact absurd h (hoff n t)
    · exact ⟨col i, (hcol.2 i).1, w, col, hw, hcol, hclImpl, hcard, hsub⟩
  have h2 : ∃ t < L, ∃ᶠ s in 𝓝 (0 : ℂ), B s t := by
    by_contra hno
    have hallImpl : ∀ t ∈ {t | t < L}, ∀ᶠ s in 𝓝 (0 : ℂ), ¬B s t :=
      fun t ht => Filter.not_frequently.1 fun hf => hno ⟨t, ht, hf⟩
    obtain ⟨s, ⟨t, ht, hB⟩, hs⟩ := (h1.and_eventually ((Set.finite_lt_nat L).eventually_all.2 hallImpl)).exists
    exact hs t ht hB
  obtain ⟨t, eNNRealOfReal_9, evalIdentity_510⟩ := h2
  obtain ⟨hnorm, O, hO, hHnormNested⟩ := nestedInProof_6 k d Q (u 0) L a β hCutEqMin
  obtain ⟨s, ⟨w, col, hw, hcol, hclImpl, hcard, -⟩, hSMemO⟩ := (evalIdentity_510.and_eventually (hu hO)).exists
  obtain ⟨col', hConeEqBy, hfacts⟩ := hHnormNested w (by rw [hw]; exact hSMemO)
  obtain rfl := colIdentity_26 hCutEqMin.1 hcol hConeEqBy
  refine hcusp ⟨β t, cardQuotInProof_2 (Q.ε w) {i | col i = t}, fun β' hβ' => ?_, (hfacts t eNNRealOfReal_9).2.1, ?_,
    fun b hb => separated k d Q u L a β t b hu hCutEqMin eNNRealOfReal_9 hb
      (evalIdentity_510.mono fun s ⟨w, col, hw, hcol, _, _, hsub⟩ => ⟨w, col, hw, hcol, hsub⟩)⟩
  · by_cases hβ : ∃ t' < L, β' = β t'
    · obtain ⟨t', ht', rfl⟩ := hβ
      have httImpl : t' ≠ t := fun h => hβ' (h ▸ rfl)
      refine ((hfacts t' ht').2.2).2 fun x => ?_
      by_cases hj : ∃ j, col j = t'
      · obtain ⟨j, rfl⟩ := hj
        exact hclImpl j httImpl x
      · push Not at hj
        rw [show ({i | col i = t'} : Finset (Fin (d + 2))) = ∅ from
          Finset.filter_eq_empty_iff.2 fun j _ => hj j]
        exact closedInProof_38 orderFilter.cardEqPos x
    · push Not at hβ
      exact hnorm β' hβ
  · rw [← (hfacts t eNNRealOfReal_9).1]
    omega

end Arithmetic.MilnorWood.RootMonodromy

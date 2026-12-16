import P.BombieriLangHeights.SearchProcedures.AlgOfSize

noncomputable section

namespace Arithmetic.SearchHeights

open MvPolynomial NumberField Module Height AbcStatement V.SchemeSetting V.EffectiveForm

namespace GetDCondition

theorem aevalMvPolynomial (hL : SearchProcedureMvPolynomialCondition) {R : Type} [CommRing R] (p : SearchProcedure) (z : ℕ → R) :
    p.val z = aeval z (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) p) :=
  (hL p p).2.2.2.2.2.1 R z

theorem finrankBound_15 {F : Type} [Field F] [NumberField F] {N M : ℕ} (y : Fin N → F)
    (y' : Fin (M + 1) → F) (h0 : y' 0 = 1) (h : ∀ k, y k = 0 ∨ ∃ j, y k = y' j) :
    logHeight (Fin.cons 1 y : Fin (N + 1) → F) ≤ logHeight y' := by
  have h1 : ∀ k, ∃ o : Fin (M + 1) ⊕ Fin 1, y k = Sum.elim y' (0 : Fin 1 → F) o := fun k =>
    (h k).elim (fun e => ⟨.inr 0, by simp [e]⟩) fun ⟨j, e⟩ => ⟨.inl j, by simp [e]⟩
  choose φ hφ using h1
  have e : (Fin.cons 1 y : Fin (N + 1) → F) =
      Sum.elim y' (0 : Fin 1 → F) ∘ (Fin.cons (Sum.inl 0) φ : Fin (N + 1) → Fin (M + 1) ⊕ Fin 1) := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp [h0]
    · simp [hφ]
  rw [e]
  exact (logHeight_comp_le _ _).trans (logHeight_sumElim_zero_eq y').le

end GetDCondition

open GetDCondition in
theorem cardPrimrecCard : GetDCondition := by
  intro hL hB hC hLF hbal
  refine ⟨cardInProof, primrecCard.to_comp, fun G hG N T c η x s hT hg hvImpl hbelow hs => ?_⟩
  have heightLeFinrank : cardInProof (T, c) ≤ s := hs
  simp only [cardInProof] at heightLeFinrank
  have hlen := valuePos_39 hvImpl
  by_cases hD : c.1.val (comapEqValuation T x) = 0
  · exact Or.inl (mvPolynomialHv hC hB hvImpl (by omega) hD)
  by_cases hR : SubringMulVecCondition (G s + s) T x
  · exact Or.inl hR
  right
  obtain ⟨⟨δ, hδ⟩, -⟩ := hbal (detIdentity_2 c N T η) T.length (arithmeticSchemeSetting hvImpl hT) (isTranscendenceBasisInProof_15 hvImpl hT hL hg)
  choose T' hT' using aevalEqPolynomial_5 hvImpl hT δ hg
  intro F _ _ i y hy
  let matrixInProof_49 : ℕ → ℂ := logGtRec (1 / c.1.val (comapEqValuation T η)) (comapEqValuation (List.range N) η)
  let wittVector_4 : ℕ → F := logGtRec (1 / c.1.val (comapEqValuation T (arithmeticSearchHeights y))) (arithmeticSearchHeights y)
  have htrImpl := aevalIdentity_254 hvImpl hT hbelow hD i hy
  let y' : Fin ((evalEqZero hvImpl δ).M + 1) → F := fun j => (c.2.1.getD j []).val wittVector_4
  have hcoord : ∀ j, aeval matrixInProof_49 (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD j [])) = c.coordImpl N T η j := fun j =>
    (aevalMvPolynomial hL _ matrixInProof_49).symm
  have hy' : ∀ j : Fin ((evalEqZero hvImpl δ).M + 1), aeval wittVector_4 (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD j [])) = y' j := fun j =>
    (aevalMvPolynomial hL _ wittVector_4).symm
  have hX : ∀ k < N, aeval matrixInProof_49 (X (k + 1) : MvPolynomial ℕ ℤ) = η k := fun k hk => by
    simp [matrixInProof_49, rangeIdentity_15, hk]
  have indepInProof_44 : ∀ k (hk : k < N), aeval wittVector_4 (X (k + 1) : MvPolynomial ℕ ℤ) = y ⟨k, hk⟩ := fun k hk => by
    simp [wittVector_4, arithmeticSearchHeights, hk]
  have hQs : ∀ b : Fin ((evalEqZero hvImpl δ).M + 1), size (c.2.2.1.getD b []) ≤ s := fun b =>
    (getDLeSum _ [] size rfl b).trans (by omega)
  have formHeightImpl : ∀ k : ℕ, size (c.2.2.2.2.1.getD k ([], [])).1 + size (c.2.2.2.2.1.getD k ([], [])).2 ≤
      (c.2.2.2.2.1.map fun u => size u.1 + size u.2).sum := fun k =>
    getDLeSum _ ([], []) (fun u => size u.1 + size u.2) rfl k
  have logHeightInProof_8 := hG s (evalEqZero hvImpl δ) T' c.2.2.2.1 (fun k => detIdentity_14 c N T η k)
    (by show c.2.1.length - 1 + 1 ≤ s; omega)
    (by convert algebraicIndependent_11 hvImpl hT hg using 1; funext l; exact hT' l)
    (fun b => algOfSize_50 hvImpl hT δ T' hT' hL hC hB b (hQs b))
    (fun _ => boundedDegreeMvPolynomial_2 hB s)
    (by show c.2.2.2.1 + (T.length + 1) ≤ s; omega)
    (fun k => quotOfSizeDetIdentity hvImpl hT δ hδ T' hT' hC hB hg k (by have := formHeightImpl k; omega)
      (by have := formHeightImpl k; omega))
    ⟨0, rfl⟩
    (fun k => detIdentity_53 hvImpl hT δ hδ hL hLF k.2)
    (by simpa [Fin.val_succ] using algebraicIndependentGtDetIdentity hvImpl hT hL hg)
    F y' ?_
  · rcases logHeightInProof_8 with hE | hH
    · refine absurd ?_ hR
      have hu : ∀ l, i ((y' ∘ T') l) = x (T.get l) := by
        intro l
        have hl : T.get l < N := hT _ (List.get_mem _ _)
        have e := htrImpl (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD (T' l) [])) (X (T.get l + 1))
          (by rw [hcoord, hX _ hl]; exact congrArg Subtype.val (hT' l))
        rw [hy', indepInProof_44 _ hl] at e
        show i (y' (T' l)) = _
        rw [e, hy]
      obtain ⟨H, hH0, hb, h0⟩ := mapZero i (y' ∘ T') hu hE
      exact ⟨H, hH0, boundedDegree hB (by omega) hb, h0⟩
    · have h0 : y' 0 = 1 := by
        have e := htrImpl (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD 0 [])) 1
          (by rw [hcoord, map_one]; exact hvImpl.2.1)
        rw [map_one] at e
        rw [← hy' 0]
        simp only [Fin.val_zero]
        exact e
      have hk : ∀ k, y k = 0 ∨ ∃ j, y k = y' j := by
        intro k
        rcases hvImpl.2.2.2.2.1 k k.2 with h | ⟨j, hj, h⟩
        · left
          have e := htrImpl (X (k + 1)) 0 (by rw [hX _ k.2, map_zero]; exact h)
          rw [map_zero, indepInProof_44 _ k.2] at e
          exact e
        · right
          have hj' : j < (evalEqZero hvImpl δ).M + 1 := by show j < c.2.1.length - 1 + 1; omega
          refine ⟨⟨j, hj'⟩, ?_⟩
          have e := htrImpl (X (k + 1)) (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD j []))
            (by rw [hX _ k.2, hcoord]; exact h)
          rw [indepInProof_44 _ k.2] at e
          exact e.trans (hy' ⟨j, hj'⟩)
      have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
      have h3 := (div_le_iff₀ hd).1 hH
      calc logHeight (Fin.cons 1 y : Fin (N + 1) → F) ≤ logHeight y' := finrankBound_15 y y' h0 hk
        _ ≤ G (s + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F := h3
        _ = _ := by push_cast; ring
  · intro f hf
    have h1 : aeval matrixInProof_49 (aeval (fun j : Fin ((evalEqZero hvImpl δ).M + 1) =>
        SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD j [])) f) = 0 := by
      rw [aevalIdentity_52]
      simp only [hcoord]
      have h4 := congrArg (supIdentity c N T η) hf
      rw [map_zero, aevalEqEval_3] at h4
      exact h4
    have h2 := transfer hvImpl hT hbelow hD i hy _ h1
    rw [aevalIdentity_52] at h2
    convert h2 using 3
    funext j
    exact (hy' j).symm

end Arithmetic.SearchHeights


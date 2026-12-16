import P.MilnorWoodMethod.RootMonodromy.BirationalData

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace Arithmetic.MilnorWood.RootMonodromy.ToLexLeToLexHppTheory

open Arithmetic.MilnorWood.Order Arithmetic.MilnorWood.TranspositionSystems Complex

private lemma existsEvalEvalProd_2 {d : ℕ} {u v : Fin d → ℂ}
    (h : ∏ i, (X - C (u i)) = ∏ i, (X - C (v i))) (p : Fin d) : ∃ i, u p = v i := by
  have h1 : (∏ i, (X - C (v i))).eval (u p) = 0 := by
    rw [← h, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp)
  rw [eval_prod, Finset.prod_eq_zero_iff] at h1
  obtain ⟨i, -, hi⟩ := h1
  exact ⟨i, by simpa [sub_eq_zero] using hi⟩

private lemma lexToLexLeToLexLe {d : ℕ} (R : LamCountableCondition d) (b : SubmoduleColIdentityCondition d) {p q : Fin d} (h : p ≤ q) :
    (R.y b p).re ≤ (R.y b q).re :=
  (Prod.Lex.toLex_le_toLex'.1 ((R.sorted b).monotone h)).1

private lemma pairwiseEqFilter {d : ℕ} : ∀ (L : List (Fin d)) (p : Fin d), L.Pairwise (· < ·) →
    p ∈ L → L.filter (fun q => decide (q ≤ p)) = L.filter (fun q => decide (q < p)) ++ [p]
  | [], p, _, hp => by simp at hp
  | a :: L, p, hL, hp => by
    rw [List.pairwise_cons] at hL
    rcases lt_trichotomy a p with h | h | h
    · have hp' : p ∈ L := by
        rcases List.mem_cons.1 hp with h' | h'
        · exact absurd h' (ne_of_gt h)
        · exact h'
      simp [h.le, h, pairwiseEqFilter L p hL.2 hp']
    · subst h
      have h1 : L.filter (fun q => decide (q ≤ a)) = [] :=
        List.filter_eq_nil_iff.2 fun q hq => by simpa using hL.1 q hq
      have h2 : L.filter (fun q => decide (q < a)) = [] :=
        List.filter_eq_nil_iff.2 fun q hq => by simpa using (hL.1 q hq).le
      simp [h1, h2]
    · exfalso
      rcases List.mem_cons.1 hp with h' | h'
      · exact (ne_of_gt h) h'.symm
      · exact lt_asymm (hL.1 p h') h

private lemma univIdentity_86 {d : ℕ} (p : Fin d) :
    cardLeAdd (Finset.univ.filter (· ≤ p)) = cardLeAdd (Finset.univ.filter (· < p)) * gen p := by
  unfold cardLeAdd matrixNeNatAbs
  have e1 : (List.finRange d).filter (fun q => decide (q ∈ Finset.univ.filter (· ≤ p))) =
      (List.finRange d).filter (fun q => decide (q ≤ p)) := by
    apply List.filter_congr; intro q _; simp
  have e2 : (List.finRange d).filter (fun q => decide (q ∈ Finset.univ.filter (· < p))) =
      (List.finRange d).filter (fun q => decide (q < p)) := by
    apply List.filter_congr; intro q _; simp
  rw [e1, e2, pairwiseEqFilter _ p (List.pairwise_lt_finRange d) (List.mem_finRange p)]
  simp

theorem gEqOne_3 (hC : PrimeSubfieldCondition) {d : ℕ} (R : LamCountableCondition d) (x : ℝ → SubmoduleColIdentityCondition d)
    (Z : ℝ → Fin d → ℂ) (c : Fin d → ℂ) (ρ : Fin d → ℝ) (g : MulAut (Order.DualNumberInProof d)) (hx : Continuous x)
    (hZImpl : ∀ θ, orderEqLeadingCoeff (x θ).1 = ∏ i, (X - C (Z θ i))) (hρ : ∀ θ i, ‖Z θ i - c i‖ ≤ ρ i)
    (hsep : ∀ i j, i ≠ j → (c i).re + ρ i < (c j).re - ρ j ∨ (c j).re + ρ j < (c i).re - ρ i)
    (hg : OpensDifferentiableAtToMulData R.K x g) : g = 1 := by
  have hinImpl : ∀ θ p, ∃ i, R.y (x θ) p = Z θ i := fun θ p =>
    existsEvalEvalProd_2 ((R.prod (x θ)).symm.trans (hZImpl θ)) p
  have hDistGtToNNReal : ∀ θ k, (c k).re - ρ k ≤ (Z θ k).re ∧ (Z θ k).re ≤ (c k).re + ρ k := by
    intro θ k
    have h1 := (abs_re_le_norm (Z θ k - c k)).trans (hρ θ k)
    rw [sub_re] at h1
    constructor <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
  have kInProof : ∀ k, 0 ≤ ρ k := fun k => (norm_nonneg _).trans (hρ 0 k)
  choose τ hτ using hinImpl 0
  have hInjectiveIdentity_6 : Function.Injective τ := fun p q h =>
    (R.sorted (x 0)).injective (by simp only [hτ, h])
  have hInjectiveIffSurjectiveIdentity_3 := Finite.injective_iff_surjective.1 hInjectiveIdentity_6
  have hbig : ∃ a : ℝ, ∀ θ q, (R.y (x θ) q).re ≠ a := by
    refine ⟨1 + ∑ k, (|(c k).re| + |ρ k|), fun θ q hq => ?_⟩
    obtain ⟨k, hk⟩ := hinImpl θ q
    have h1 := (hDistGtToNNReal θ k).2
    have h2 : |(c k).re| + |ρ k| ≤ ∑ k, (|(c k).re| + |ρ k|) :=
      Finset.single_le_sum (f := fun k => |(c k).re| + |ρ k|) (fun k _ => by positivity)
        (Finset.mem_univ k)
    rw [hk] at hq
    linarith [le_abs_self (c k).re, le_abs_self (ρ k)]
  have hfix : ∀ p : Fin d, g (cardLeAdd (Finset.univ.filter (· ≤ p))) =
      cardLeAdd (Finset.univ.filter (· ≤ p)) := by
    intro p
    by_cases hp : (p : ℕ) + 1 < d
    · set p' : Fin d := ⟨p + 1, hp⟩ with algebraMapScaleRoots
      have hpp' : p < p' := Fin.lt_def.2 (by simp [p'])
      have hNeInProof : τ p ≠ τ p' := hInjectiveIdentity_6.ne (ne_of_lt hpp')
      have hle := lexToLexLeToLexLe R (x 0) hpp'.le
      have primrecGtUnpair := hDistGtToNNReal 0 (τ p)
      have wittVector := hDistGtToNNReal 0 (τ p')
      rw [← hτ] at primrecGtUnpair wittVector
      have hAddEqBy_217 : (c (τ p)).re + ρ (τ p) < (c (τ p')).re - ρ (τ p') := by
        rcases hsep _ _ hNeInProof with h | h
        · exact h
        · exfalso; linarith
      set a := ((c (τ p)).re + ρ (τ p) + ((c (τ p')).re - ρ (τ p'))) / 2 with ha
      have hPowIdentity_9 : ∀ θ q, (R.y (x θ) q).re ≠ a := by
        intro θ q hq
        obtain ⟨k, hk⟩ := hinImpl θ q
        rw [hk] at hq
        have hk1Impl := hDistGtToNNReal θ k
        obtain ⟨q', rfl⟩ := hInjectiveIffSurjectiveIdentity_3 k
        have hHpp_2 : τ q' ≠ τ p := by
          intro h; rw [h] at hk1Impl hq; linarith
        have hHpp : τ q' ≠ τ p' := by
          intro h; rw [h] at hk1Impl hq; linarith
        have h1 : (c (τ p)).re + ρ (τ p) < (c (τ q')).re - ρ (τ q') := by
          rcases hsep _ _ hHpp_2 with h | h
          · exfalso; linarith [kInProof (τ p)]
          · exact h
        have h2 : (c (τ q')).re + ρ (τ q') < (c (τ p')).re - ρ (τ p') := by
          rcases hsep _ _ hHpp with h | h
          · exact h
          · exfalso; linarith [kInProof (τ p')]
        have u1 := hDistGtToNNReal 0 (τ q')
        rw [← hτ] at u1
        have hq1Impl : p < q' := by
          by_contra hh; have := lexToLexLeToLexLe R (x 0) (not_lt.1 hh); linarith
        have hq2Impl : q' < p' := by
          by_contra hh; have := lexToLexLeToLexLe R (x 0) (not_lt.1 hh); linarith
        rw [Fin.lt_def] at hq1Impl hq2Impl
        simp only [p'] at hq2Impl
        omega
      have hsetImpl : (Finset.univ.filter fun i => (R.y (x 0) i).re < a) =
          Finset.univ.filter (· ≤ p) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hq
          by_contra hh
          have h3 : p' ≤ q := Fin.le_def.2 (by have := Fin.lt_def.1 (not_le.1 hh); simp only [p']; omega)
          have := lexToLexLeToLexLe R (x 0) h3
          linarith
        · intro hq
          have := lexToLexLeToLexLe R (x 0) hq
          linarith
      have h := (hC d R x a g hx hPowIdentity_9 hg).2
      rw [hsetImpl] at h
      exact h
    · have hu : Finset.univ.filter (· ≤ p) = Finset.univ := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [Fin.le_def]; omega
      obtain ⟨a, ha⟩ := hbig
      rw [hu]
      exact (hC d R x a g hx ha hg).1
  have hgen : ∀ p : Fin d, g (gen p) = gen p := by
    intro p
    have hlt : g (cardLeAdd (Finset.univ.filter (· < p))) = cardLeAdd (Finset.univ.filter (· < p)) := by
      by_cases h0 : (p : ℕ) = 0
      · have he : Finset.univ.filter (· < p) = (∅ : Finset (Fin d)) := by
          ext q; simp [Fin.lt_def, h0]
        have h1 : cardLeAdd (∅ : Finset (Fin d)) = 1 := by simp [cardLeAdd, matrixNeNatAbs]
        rw [he, h1, map_one]
      · have he : Finset.univ.filter (· < p) =
            Finset.univ.filter (· ≤ (⟨p - 1, by omega⟩ : Fin d)) := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.lt_def, Fin.le_def]; omega
        rw [he]
        exact hfix _
    have h := hfix p
    rw [univIdentity_86, map_mul, hlt] at h
    exact mul_left_cancel h
  have hm : g.toMonoidHom = (1 : MulAut (Order.DualNumberInProof d)).toMonoidHom :=
    PresentedGroup.ext fun i => by simpa [gen] using hgen i
  ext z
  exact DFunLike.congr_fun hm z

end Arithmetic.MilnorWood.RootMonodromy.ToLexLeToLexHppTheory

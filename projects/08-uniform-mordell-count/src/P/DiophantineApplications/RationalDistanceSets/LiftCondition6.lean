module

public import P.DiophantineApplications.RationalDistanceSets.LiftCondition3
public import P.DiophantineApplications.RationalDistanceSets.MulHeightEqExp
public import Mathlib.Combinatorics.Nullstellensatz

@[expose] public section

noncomputable section

namespace Corollaries.RationalDistanceSets

open NumberField Module Real AbcStatement Corollaries.CharZeroTrdegCondition Corollaries.IsSquareCosphericalTheory

private lemma mvPolynomialNeZero_55 {K : Type} [Field K] {k n : ℕ}
    (G : MvPolynomial (Fin k) K) (hG : G ≠ 0) (hdegImpl : G.totalDegree ≤ n) (s : Finset K)
    (hs : n + 1 ≤ s.card) : ∃ x : Fin k → K, (∀ i, x i ∈ s) ∧ MvPolynomial.eval x G ≠ 0 := by
  by_contra! h
  refine hG (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset G (fun _ ↦ s) (fun i ↦ ?_) h)
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le ((G.degreeOf_le_totalDegree i).trans hdegImpl)) hs

private lemma cardDistinct_7 {K : Type} {M n : ℕ} (e : Fin M → K) (T : Set K)
    (hT : ((n + M : ℕ) : ℕ∞) < T.encard) :
    ∃ s : Finset K, n + 1 ≤ s.card ∧ ∀ x ∈ s, x ∈ T ∧ ∀ a, x ≠ e a := by
  classical
  obtain ⟨U, hUT, hU⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hT)
  obtain ⟨u, rfl⟩ := (Set.finite_of_encard_eq_coe (k := n + M + 1) hU).exists_finset_coe
  rw [Set.encard_coe_eq_coe_finsetCard] at hU
  have hu : u.card = n + M + 1 := by exact_mod_cast hU
  have hsub : (u.filter fun x ↦ ¬ ∀ a, x ≠ e a) ⊆ Finset.univ.image e := by
    intro x hx
    obtain ⟨-, hx⟩ := Finset.mem_filter.1 hx
    push Not at hx
    obtain ⟨a, rfl⟩ := hx
    exact Finset.mem_image_of_mem e (Finset.mem_univ a)
  have hNeInProof := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_fin M).le)
  refine ⟨u.filter fun x ↦ ∀ a, x ≠ e a, ?_, fun x hx ↦ ?_⟩
  · have := Finset.card_filter_add_card_filter_not (s := u) fun x ↦ ∀ a, x ≠ e a
    omega
  · obtain ⟨hxu, hxe⟩ := Finset.mem_filter.1 hx
    exact ⟨hUT hxu, hxe⟩

theorem liftCondition_184 : LiftCondition_185 := by
  intro locInProof_62 hBMemW M d t n C hF K _ _ e e' T hd he heImpl hT
  obtain ⟨G, hG0Impl, hRenameIdentity, hDiscr_6⟩ := hF K hd e he
  obtain ⟨s, hs, hsTImpl⟩ := cardDistinct_7 e T hT
  obtain ⟨x, hxs, hEvalNeZero⟩ := mvPolynomialNeZero_55 G hG0Impl hRenameIdentity s hs
  have hxe : ∀ i a, x i ≠ e a := fun i ↦ (hsTImpl _ (hxs i)).2
  obtain ⟨hcountImpl, hnInProof⟩ := locInProof_62 K M _ e e' x he heImpl hxe
  have hmainImpl := hDiscr_6 x hxe hEvalNeZero
  have hb := hBMemW K M e he
  have hb' := hBMemW K M e' heImpl
  rw [Finset.sum_sub_distrib] at hcountImpl
  have hJImpl : 0 ≤ encardInProof e := Finset.sum_nonneg fun a _ ↦ valueNonneg_2 (e a)
  have hJ' : 0 ≤ encardInProof e' := Finset.sum_nonneg fun a _ ↦ valueNonneg_2 (e' a)
  have hD : 0 ≤ log |(discr K : ℝ)| := by
    refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hd1Impl : (1 : ℝ) ≤ d := by
    rw [← hd]
    exact_mod_cast finrank_pos
  have hDd : log |(discr K : ℝ)| / d ≤ log |(discr K : ℝ)| := div_le_self hD hd1Impl
  set ε : ℝ := 1 / ((t : ℝ) + 1) with hε
  have ht0Impl : (0 : ℝ) < t + 1 := by positivity
  have hε0 : 0 ≤ ε := by positivity
  have hSubMemPow : ε ≤ 1 := by
    rw [hε, div_le_one ht0Impl]
    linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  set X := encardInProof e + encardInProof e' + log |(discr K : ℝ)| with hX
  set B : ℝ := 4 * M ^ 2 + C with hB
  have hsum : ∑ i, (integralIdentityCoeffIdentity e e' (x i) - ε * ht (x i)) ≤ (4 * M + 3) * X + B := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hεp := mul_le_mul_of_nonneg_left hnInProof hε0
    have hAddEqFieldSimp : ε * encardInProof e ≤ encardInProof e := mul_le_of_le_one_left hJImpl hSubMemPow
    have algebraMapInProof_159 : 0 ≤ (M : ℝ) * log |(discr K : ℝ)| := mul_nonneg (Nat.cast_nonneg M) hD
    linarith
  have hk : (1 : ℝ) ≤ ((4 * M + 3) * (t + 1) : ℕ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have hk0Impl : (0 : ℝ) < ((4 * M + 3) * (t + 1) : ℕ) := zero_lt_one.trans_le hk
  have spanUniv_33 : ∑ _i : Fin ((4 * M + 3) * (t + 1)),
      ((4 * M + 3) * X + B) / ((4 * M + 3) * (t + 1) : ℕ) = (4 * M + 3) * X + B := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hk0Impl.ne']
  have hNeInProof : (Finset.univ : Finset (Fin ((4 * M + 3) * (t + 1)))).Nonempty :=
    Finset.univ_nonempty_iff.2 ⟨⟨0, by positivity⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le hNeInProof (hsum.trans_eq spanUniv_33.symm)
  refine ⟨x i, (hsTImpl _ (hxs i)).1, hxe i, ?_⟩
  have hPowEqPowLeOfLeOne : ε * ((4 * M + 3) * (t + 1) : ℕ) = 4 * M + 3 := by
    rw [hε]
    push_cast
    field_simp
  have topInProof_63 : B ≤ B * ((4 * M + 3) * (t + 1) : ℕ) := le_mul_of_one_le_right (by positivity) hk
  have hq : ((4 * M + 3) * X + B) / ((4 * M + 3) * (t + 1) : ℕ) ≤ ε * X + B := by
    rw [div_le_iff₀ hk0Impl]
    have hexpImpl : (ε * X + B) * ((4 * M + 3) * (t + 1) : ℕ) =
        ε * ((4 * M + 3) * (t + 1) : ℕ) * X + B * ((4 * M + 3) * (t + 1) : ℕ) := by ring
    rw [hexpImpl, hPowEqPowLeOfLeOne]
    linarith
  push_cast
  linarith

end Corollaries.RationalDistanceSets

module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.ApplyNonnegDecideEqFalse
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_4
open NumberField Height Module Arithmetic.V.EffectiveForm

variable {G : ℕ → ℕ}

theorem powBoundInProof_6 (hG : ValuationCondition G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  (iterateSuccPos G hG).2.2.2.1 i j b b' hij hb

theorem powBoundInProof_38 {G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b := by
  have h1 := (iterateSuccPos G hJImpl.1).2.2.2.2.2.2.2.2.1 1 (by norm_num) b
  rw [pow_one] at h1
  have h2 : jump G b ≤ G' b := by simpa using hJImpl.2 b
  exact ((powBoundInProof_6 hJImpl.1 hi le_rfl).trans h1).trans h2

theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {m m' : ℕ} (h : AlgOfSize m y x)
    (hm : m ≤ m') : AlgOfSize m' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hm, hb.2.trans (Nat.pow_le_pow_right two_pos hm)⟩, he⟩

private theorem instConjActToConjAct (hG : ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b ∧ 2 ^ x ≤ G^[i + 1] b := by
  obtain ⟨h1, h2, h3, h4, -⟩ := (iterateSuccPos G hG).2.2.2.2.1 i b x y hx hy
  exact ⟨h1, h2, h3, h4⟩

private theorem lift (hG : ValuationCondition G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (powBoundInProof_6 hG hij le_rfl)

private theorem small (hG : ValuationCondition G) {b x : ℕ} (hx : x ≤ b ∨ x ≤ 10 ^ 9) : x ≤ G^[3] b := by
  rcases hx with hx | hx
  · exact hx.trans (powBoundInProof_6 hG (i := 0) (by norm_num) le_rfl)
  · have := (iterateSuccPos G hG).2.2.2.2.2.1 b
    omega

theorem cardBound_95 (hG : ValuationCondition G) {g r n P : ℕ} (hr : r + 1 ≤ g) (hn : n ≤ g) (hP : P ≤ G^[3] g) :
    (r + 1) * 2 ^ (r + 1) * (r + 2) ^ n * (P + 1) ≤ G^[20] g := by
  have a1 : r + 1 ≤ G^[3] g := small hG (Or.inl hr)
  have one : 1 ≤ G^[3] g := small hG (Or.inr (by norm_num))
  have a2 : r + 2 ≤ G^[4] g := (instConjActToConjAct hG a1 one).1
  have a3 : 2 ^ (r + 1) ≤ G^[4] g := (instConjActToConjAct hG a1 one).2.2.2
  have a4Impl : n ≤ G^[4] g := lift hG (small hG (Or.inl hn)) (by norm_num)
  have ackBound_2 : P + 1 ≤ G^[4] g := (instConjActToConjAct hG hP one).1
  have b1Impl : (r + 2) ^ n ≤ G^[5] g := (instConjActToConjAct hG a2 a4Impl).2.2.1
  have b2Impl : (r + 1) * 2 ^ (r + 1) ≤ G^[5] g := (instConjActToConjAct hG (lift hG a1 (by norm_num)) a3).2.1
  have b3Impl : (r + 1) * 2 ^ (r + 1) * (r + 2) ^ n ≤ G^[6] g := (instConjActToConjAct hG b2Impl b1Impl).2.1
  have b4Impl : (r + 1) * 2 ^ (r + 1) * (r + 2) ^ n * (P + 1) ≤ G^[7] g :=
    (instConjActToConjAct hG b3Impl (lift hG ackBound_2 (by norm_num))).2.1
  exact lift hG b4Impl (by norm_num)

theorem mulBoundInProof_26 (hG : ValuationCondition G) {g n : ℕ} (hn : n ≤ g) : 4 * (n * g) ≤ G^[5] g := by
  have a : n * g ≤ G^[4] g := (instConjActToConjAct hG (small hG (Or.inl hn)) (small hG (Or.inl le_rfl))).2.1
  exact (instConjActToConjAct hG (lift hG (small hG (Or.inr (by norm_num))) (by norm_num)) a).2.1

theorem addLePow_91 (hG : ValuationCondition G) {g n d : ℕ} (hn : n ≤ g) :
    2 * (d * (n * (g + 1 + g))) ≤ G^[8] (g + d) := by
  have hg : g ≤ G^[3] (g + d) := small hG (Or.inl (by omega))
  have hd : d ≤ G^[3] (g + d) := small hG (Or.inl (by omega))
  have hn' : n ≤ G^[3] (g + d) := small hG (Or.inl (by omega))
  have one : 1 ≤ G^[3] (g + d) := small hG (Or.inr (by norm_num))
  have two : 2 ≤ G^[3] (g + d) := small hG (Or.inr (by norm_num))
  have c1 : g + 1 ≤ G^[4] (g + d) := (instConjActToConjAct hG hg one).1
  have c2 : g + 1 + g ≤ G^[5] (g + d) := (instConjActToConjAct hG c1 (lift hG hg (by norm_num))).1
  have c3Impl : n * (g + 1 + g) ≤ G^[6] (g + d) := (instConjActToConjAct hG (lift hG hn' (by norm_num)) c2).2.1
  have ofNatCond : d * (n * (g + 1 + g)) ≤ G^[7] (g + d) := (instConjActToConjAct hG (lift hG hd (by norm_num)) c3Impl).2.1
  exact (instConjActToConjAct hG (lift hG two (by norm_num)) ofNatCond).2.1

theorem logEqPosLog_3 {F γ : Type} [Field F] [Fintype γ] (w : AbsoluteValue F ℝ) (c : γ → F) :
    Real.log (maxInProof_55 w c) = ∑ j, Real.posLog (w (c j)) := by
  unfold maxInProof_55
  rw [Real.log_prod fun j _ => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne']
  exact Finset.sum_congr rfl fun j _ => (Real.posLog_eq_log_max_one (apply_nonneg w _)).symm

theorem infinitePlaceEqLogHeight {F γ : Type} [Field F] [NumberField F] [Fintype γ] (c : γ → F) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (maxInProof_55 v.1 c) +
      ∑ᶠ w : FinitePlace F, Real.log (maxInProof_55 w.1 c) = ∑ j, logHeight₁ (c j) := by
  simp_rw [logEqPosLog_3, Finset.mul_sum]
  have hfin : ∀ j ∈ (Finset.univ : Finset γ),
      (Function.support fun w : FinitePlace F => Real.posLog (w.1 (c j))).Finite := by
    intro j _
    by_cases hc : c j = 0
    · refine Set.finite_empty.subset fun w hw => hw ?_
      simp [hc]
    · refine (FinitePlace.hasFiniteMulSupport hc).subset fun w hw h1 => hw ?_
      have h1Impl : w (c j) = 1 := h1
      simp [FinitePlace.coe_apply] at h1Impl ⊢
      simp [h1Impl]
  rw [finsum_sum_comm _ _ hfin, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [NumberField.logHeight₁_eq]
  rfl

end Corollaries.LogCotangent.GCondition_4

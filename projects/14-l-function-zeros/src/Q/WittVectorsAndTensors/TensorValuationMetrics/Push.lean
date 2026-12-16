module
public import Q.WittVectorsAndTensors.TensorValuationMetrics.ValueEqZero

@[expose] public section

namespace MulUnusedSectionVarsTheory
open Finset
set_option linter.unusedSectionVars false

variable {K V W X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype W]
  [DecidableEq W] [Inhabited W] [Fintype X] [Fintype Y] {φ : DerivationConstLinOrdCases K V → ℝ}

def up (f : V → W) (T : (V → X) → K) (z : W → X) : K := T fun v => z (f v)

lemma submoduleAddSubmonoid.ext' (h : submoduleAddSubmonoid φ) (f : V → W) (σ : W → V) (hσ : ∀ v, σ (f v) = v) (B : DerivationConstLinOrdCases K W → ℝ)
    (B1Impl : B 1 = 1) (matrixInProof_20 : ∀ S T, B (S * T) = B S * B T)
    (BbImpl : ∀ (T : DerivationConstLinOrdCases K V) S, MeasureSubgroupEquivCondition (up f T.f) S.f → φ T ≤ B S) :
    ∃ φ' : DerivationConstLinOrdCases K W → ℝ, submoduleAddSubmonoid φ' ∧ (∀ S, 0 < B S → φ' S ≤ B S) ∧
      ∀ T : DerivationConstLinOrdCases K V, φ T ≤ φ' (matrixInProof_26 (up f T.f)) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : DerivationConstLinOrdCases K W → ℝ, ∀ U, ψ U = sSup {r | ∃ (T : DerivationConstLinOrdCases K V) (S : DerivationConstLinOrdCases K W),
      0 < B S ∧ MeasureSubgroupEquivCondition (up f T.f) (U * S).f ∧ r = φ T / B S} := ⟨_, fun _ => rfl⟩
  have memSupportIffCoeffSum : ∀ U S : DerivationConstLinOrdCases K W, (U * S).f = kroneckerMapEqTrace U.f S.f := fun _ _ => rfl
  have of : ∀ z, (1 : DerivationConstLinOrdCases K W).f z = 1 := fun _ => rfl
  have constantZeroImpl : 0 < B 1 := B1Impl ▸ one_pos
  have e0 : ∀ U : DerivationConstLinOrdCases K W, MeasureSubgroupEquivCondition (up f (matrixInProof_26 (0 : (V → Empty) → K)).f) (U * 1).f :=
    fun _ => ⟨0, fun x => (x default).elim⟩
  have hi : ∀ U (T : DerivationConstLinOrdCases K V) S, 0 < B S → MeasureSubgroupEquivCondition (up f T.f) (U * S).f → φ T / B S ≤ ψ U := by
    intro U T S hS hT
    rw [hψ]
    refine le_csSup ⟨B U, ?_⟩ ⟨T, S, hS, hT, rfl⟩
    rintro _ ⟨T, S, hS, hT, rfl⟩
    rw [div_le_iff₀ hS, ← matrixInProof_20]
    exact BbImpl T _ hT
  have lo : ∀ U c, (∀ (T : DerivationConstLinOrdCases K V) S, 0 < B S → MeasureSubgroupEquivCondition (up f T.f) (U * S).f → φ T / B S ≤ c) →
      ψ U ≤ c := by
    intro U c H
    rw [hψ]
    exact csSup_le ⟨_, _, 1, constantZeroImpl, e0 U, rfl⟩ fun _ ⟨T, S, hS, hT, e⟩ => e ▸ H T S hS hT
  have nn : ∀ U, 0 ≤ ψ U := fun U => (div_nonneg (h.valueNonneg_3 _) constantZeroImpl.le).trans (hi U _ 1 constantZeroImpl (e0 U))
  have z0 : ∀ T : DerivationConstLinOrdCases K V, (∀ x, T.f x = 0) → φ T = 0 := by
    rintro ⟨X, F⟩ hF
    obtain rfl : F = 0 := funext hF
    exact h.zero X
  have hG : ProjectiveVarietiesCondition_2 ψ := by
    refine ⟨fun U U' hU => lo _ _ fun T S hS hT =>
        hi _ T S hS (hT.trans (MeasureSubgroupEquivCondition.mul hU (MeasureSubgroupEquivCondition.reflImpl S.f))),
      fun X _ F G => lo _ _ fun T S hS hT => ?_,
      fun X _ => le_antisymm (lo _ _ fun T S hS hT => ?_) (nn _)⟩
    · obtain ⟨A, hA⟩ := hT
      rcases isEmpty_or_nonempty T.X with hX | ⟨⟨x0⟩⟩
      · rw [z0 T fun x => isEmptyElim (x default), zero_div]
        exact add_nonneg (nn _) (nn _)
      let c := fun F' (x : V → T.X) =>
        ∑ y, (∏ w, A w (if f (σ w) = w then x (σ w) else x0) (y w)) * kroneckerMapEqTrace F' S.f y
      have cr : ∀ F', MeasureSubgroupEquivCondition (up f (matrixInProof_26 (c F')).f) (matrixInProof_26 F' * S).f := fun F' =>
        ⟨fun w t => A w (if f (σ w) = w then t else x0), fun z => by
          simp only [up, c]
          exact sum_congr rfl fun y _ => congrArg (· * _) (prod_congr rfl fun w _ => by
            split_ifs with hw <;> simp [hw])⟩
      have eT : T.f = c F + c G := funext fun x => by
        have := hA fun w => if f (σ w) = w then x (σ w) else x0
        simp [up, hσ, c, memSupportIffCoeffSum, kroneckerMapEqTrace, add_mul, mul_add, sum_add_distrib] at this ⊢
        exact this
      have := div_le_div_of_nonneg_right (h.add T.X (c F) (c G)) hS.le
      rw [← eT, add_div] at this
      exact this.trans (add_le_add (hi _ _ S hS (cr F)) (hi _ _ S hS (cr G)))
    · obtain ⟨A, hA⟩ := hT
      rw [z0 T fun x => by simpa [up, hσ, memSupportIffCoeffSum, matrixInProof_26, kroneckerMapEqTrace] using hA fun w => x (σ w), zero_div]
  obtain ⟨φ', hφ', hR⟩ := hG.aevalIdentity_2 (le_antisymm
      (lo 1 1 fun T S hS hT => by
        rw [div_le_iff₀ hS, one_mul]; simpa [matrixInProof_20, B1Impl] using BbImpl T _ hT)
      (by simpa [h.one, B1Impl] using
        hi 1 1 1 constantZeroImpl (MeasureSubgroupEquivCondition.sub' (fun _ _ => ((), ())) fun _ => (mul_one _).symm)))
    {r | (∃ S, 0 < B S ∧ r = (1, S, B S, 1)) ∨ ∃ T : DerivationConstLinOrdCases K V, r = (φ T, 1, 1, matrixInProof_26 (up f T.f))} (by
      rintro _ (⟨S, hS, rfl⟩ | ⟨T, rfl⟩) U <;> dsimp only <;> rw [one_mul (ψ _)]
      · refine lo _ _ fun T S' hS' hT => ?_
        have := hi (1 * U) T (S' * S) (matrixInProof_20 S' S ▸ mul_pos hS' hS)
          (hT.trans (MeasureSubgroupEquivCondition.sub' (fun _ p => (((), p.1.2), p.2, p.1.1)) fun x => by
            simp only [memSupportIffCoeffSum, of, kroneckerMapEqTrace]; ring))
        rwa [matrixInProof_20, ← div_div, div_le_iff₀' hS] at this
      · rcases (h.valueNonneg_3 T).eq_or_lt with h0 | h0
        · simp [← h0, nn]
        rw [← le_div_iff₀' h0]
        refine lo _ _ fun T' S hS hT => ?_
        rw [le_div_iff₀' h0, mul_div_assoc', ← h.mul]
        exact hi _ (T * T') S hS ((MeasureSubgroupEquivCondition.mul (MeasureSubgroupEquivCondition.reflImpl (up f T.f)) hT).trans
          (MeasureSubgroupEquivCondition.sub' (fun _ p => ((p.1, p.2.1.2), p.2.2)) fun x => by
            simp only [memSupportIffCoeffSum, of, matrixInProof_26, kroneckerMapEqTrace]; ring)))
  exact ⟨φ', hφ', fun S hS => by simpa [hφ'.one] using hR _ (.inl ⟨S, hS, rfl⟩),
    fun T => by simpa [hφ'.one] using hR _ (.inr ⟨T, rfl⟩)⟩

def push (σ : W → V) (T : (W → X) → K) (z : V → W → X) : K := T fun w => z (σ w) w

lemma MeasureSubgroupEquivCondition.push (σ : W → V) {S : (W → X) → K} {T : (W → Y) → K} (h : MeasureSubgroupEquivCondition S T) :
    MeasureSubgroupEquivCondition (push σ S) (push σ T) := by
  classical
  obtain ⟨A, hA⟩ := h
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y0Impl⟩⟩
  · exact ⟨0, fun z => by simp [MulUnusedSectionVarsTheory.push, hA]⟩
  refine ⟨fun v ξ t => ∏ w, if σ w = v then A w (ξ w) (t w) else adjoinEqTop (t w = y0Impl), fun z => ?_⟩
  rw [MulUnusedSectionVarsTheory.push, hA]
  refine Fintype.sum_of_injective (fun y v w => if σ w = v then y w else y0Impl)
    (fun y y' e => funext fun w => by simpa using congr_fun (congr_fun e (σ w)) w) _ _
    (fun η hη => ?_) fun y => ?_
  · obtain ⟨v, w, hvImpl, hw⟩ : ∃ v w, σ w ≠ v ∧ η v w ≠ y0Impl := by
      by_contra! hc
      exact hη ⟨fun w => η (σ w) w, by ext v w; by_cases hvImpl : σ w = v <;> simp_all⟩
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ v)
      (prod_eq_zero (mem_univ w) (by simp [hvImpl, hw]))) _
  · beta_reduce
    rw [prod_comm]
    congr 1
    · refine prod_congr rfl fun w _ =>
        ((Fintype.prod_eq_single (σ w) fun v hvImpl => ?_).trans (by simp)).symm
      simp [Ne.symm hvImpl]
    · simp [MulUnusedSectionVarsTheory.push]

theorem submoduleAddSubmonoid.normLeBoundedContinuousFunction (h : submoduleAddSubmonoid φ) (f : V → W) {n : ℕ} (hn : 0 < n) (σ : ℕ → W → V)
    (hσ : ∀ ω v, σ ω (f v) = v) : ∃ φ' : DerivationConstLinOrdCases K W → ℝ, submoduleAddSubmonoid φ' ∧
      (∀ T : DerivationConstLinOrdCases K V, φ T ≤ φ' (matrixInProof_26 fun z : W → T.X => T.f fun v => z (f v))) ∧
      (∀ u v, d φ' (f u) (f v) = d φ u v) ∧
      ∀ a b, n * d φ' a b ≤ ∑ ω ∈ range n, d φ (σ ω a) (σ ω b) := by
  obtain ⟨B, hB⟩ : ∃ B : DerivationConstLinOrdCases K W → ℝ, ∀ S, B S =
      (∏ ω ∈ range n, φ (matrixInProof_26 (push (σ ω) S.f))) ^ (n : ℝ)⁻¹ := ⟨_, fun _ => rfl⟩
  have p1 : ∀ s : W → V, φ (matrixInProof_26 (push s (1 : DerivationConstLinOrdCases K W).f)) = 1 := fun s =>
    le_antisymm (h.logHeightLeFinrank_4 default fun _ => 1) (h.logBound_2 _ (fun _ _ => ()) one_ne_zero)
  obtain ⟨φ', hφ', hle, hT⟩ := h.ext' f (σ 0) (hσ 0) B (by simp [hB, p1])
    (fun S T => by
      rw [hB, hB, hB, ← Real.mul_rpow (prod_nonneg fun _ _ => h.valueNonneg_3 _)
        (prod_nonneg fun _ _ => h.valueNonneg_3 _), ← prod_mul_distrib]
      refine congrArg (· ^ _) (prod_congr rfl fun ω _ => ?_)
      rw [← h.mul']
      exact le_antisymm (h.intermediateFieldGt (fun _ z => (fun w => (z w).1, fun w => (z w).2)) fun _ => rfl)
        (h.intermediateFieldGt (fun _ z w => (z.1 w, z.2 w)) fun _ => rfl))
    fun T S hT => by
      rw [hB, Real.le_rpow_inv_iff_of_pos (h.valueNonneg_3 _) (prod_nonneg fun _ _ => h.valueNonneg_3 _)
        (Nat.cast_pos.2 hn), Real.rpow_natCast]
      simpa using prod_le_prod₀ (s := range n) (fun _ _ => h.valueNonneg_3 T) fun ω _ =>
          (h.intermediateFieldGt (fun _ t _ => t) fun x => by
            simp [push, up, hσ]).trans (h.finrankBound (MeasureSubgroupEquivCondition.push (σ ω) hT))
  refine ⟨φ', hφ', hT, (and_iff_right_of_imp fun submoduleInProof_8 u v => le_antisymm ?_ ?_).2 fun a b => ?_⟩
  · simpa [hσ, hn] using submoduleInProof_8 (f u) (f v)
  · exact indAllInProof ((h.matrixEqPow_5 u v v).symm.trans_le
      ((hT _).trans_eq (hφ'.matrixEqPow_5 (f u) (f v) (f v))))
  have pos : 0 < B (matrixInProof_26 (aevalIdentity K Bool a b b)) := hB _ ▸ Real.rpow_pos_of_pos (prod_pos fun ω _ =>
    one_pos.trans_le (h.logBound_2 _ default (by simp [push, aevalIdentity]))) _
  have := ((hle _ pos).trans_eq (hB _)).trans
    (Real.rpow_le_rpow (prod_nonneg fun _ _ => h.valueNonneg_3 _)
      (prod_le_prod₀ (fun _ _ => h.valueNonneg_3 _) fun ω _ =>
        (congrArg (φ ∘ matrixInProof_26) (by ext z; simp only [push, aevalIdentity, and_self, sumEqCountP])).trans_le
          (h.uNeFinrank (X := Bool) (r := 1) (by simp) (σ ω a) (σ ω b)
            (fun (y : W → Bool) i => adjoinEqTop (y a = i)) fun y i => adjoinEqTop (i = y b))) (by positivity))
  simp only [one_mul, hφ'.matrixEqPow_5, ← Real.rpow_sum_of_pos two_pos,
    ← Real.rpow_mul two_pos.le] at this
  rw [← le_div_iff₀' (Nat.cast_pos.2 hn), div_eq_mul_inv]
  exact indAllInProof this

lemma submoduleAddSubmonoid.rangeEqAdd_4 (h : submoduleAddSubmonoid φ) {k k' n : ℕ} (h1 : k ≤ k') (h2 : k' ≤ n) (a b x : V) :
    ∑ ω ∈ range n, d φ (if ω < k then a else x) (if ω < k' then b else x) =
      k * d φ a b + (k' - k) * d φ x b := by
  have e : ∀ ω, d φ (if ω < k then a else x) (if ω < k' then b else x) =
      (if ω < k then d φ a b else 0) + (if k ≤ ω ∧ ω < k' then d φ x b else 0) := fun ω => by
    split_ifs <;> simp_all [h.valueEqZero_35] <;> omega
  simp only [e, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  rw [show (range n).filter (· < k) = range k by ext; simp; omega,
    show (range n).filter (fun ω => k ≤ ω ∧ ω < k') = Ico k k' by ext; simp; omega]
  simp [Nat.cast_sub h1]

end MulUnusedSectionVarsTheory

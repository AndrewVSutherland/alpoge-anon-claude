module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.AevalEqRange
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.Rational

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SumFiberwiseProdNeZeroIffTheory
variable {V M P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M] {T : M → (∀ v, X v) → ℚ} {S : Finset V} {m₀ : M}

omit [∀ v, Fintype (X v)] in
theorem sumEqSingleIteEqRightNotMem {u₀ : V} (minimalPeriodInProof : u₀ ∈ S) (z : ∀ v, X v × M) : rationalInProof_2 S m₀ T z =
    if (∀ u ∈ S, (z u).2 = (z u₀).2) ∧ (∀ u ∉ S, (z u).2 = m₀) then T (z u₀).2 fun v => (z v).1
    else 0 := by
  rw [rationalInProof_2, Finset.sum_eq_single (z u₀).2 (fun m _ hm => if_neg fun h => hm (h.1 u₀ minimalPeriodInProof).symm)
    (by simp)]

omit [∀ v, Fintype (X v)] in
theorem valueNeZero_118 (hS : S.Nonempty) (hT : T m₀ ≠ 0) : rationalInProof_2 S m₀ T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun v => (x v, m₀), by
    rw [sumEqSingleIteEqRightNotMem hS.choose_spec]; simpa using hx⟩

omit [Fintype V] in
theorem nonemptyIffNeEmptyNe (F : TensorValuation P) (y : V → P) (hg : 0 < F.g fun v : S => y v) :
    S.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  rw [TensorValuation.g, F.const _ _ fun u => by simpa using u.2] at hg
  simp at hg

def slice (T : M → (∀ v, X v) → ℚ) (w : M → ∀ v, X v → ℝ) (c : V → ℝ) {n : ℕ} (ω : Fin n → M)
    (x : ∀ v, Fin n → X v) : ℚ :=
  open Classical in
  if ∀ v, ∑ i, w (ω i) v (x v i) = c v then ∏ i, T (ω i) fun v => x v i else 0

omit [Fintype M] in
theorem existsEquivFinOfCardEqCardSubtype {n : ℕ} (ω : Fin n → M) {τ : M → ℕ} (h : ∀ m, #{i | ω i = m} = τ m) :
    ∃ e : (Σ m, Fin (τ m)) ≃ Fin n, ∀ p, ω (e p) = p.1 := by
  let f : ∀ m, Fin (τ m) ≃ {i // ω i = m} := fun m =>
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype, h])).symm
  exact ⟨(Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv ω), fun p => (f p.1 p.2).2⟩

theorem integralGtSlice (w : M → ∀ v, X v → ℝ) {n : ℕ} (ω : Fin n → M) {τ : M → ℕ}
    (h : ∀ m, #{i | ω i = m} = τ m) (σ : M → ∀ v, X v → ℕ) :
    IsRationalTensorRestriction (integralInProof fun m => zMemRange (fun _ a => a) (T m) (τ m) (σ m))
      (slice T w (fun v => ∑ m, ∑ l, w m v l * σ m v l) ω) := by
  obtain ⟨e, he⟩ := existsEquivFinOfCardEqCardSubtype ω h
  refine prodBooleOneMul (fun v z => ∀ m, IteNeRightIffCondition (z m) (σ m v))
    (fun v z i => z (e.symm i).1 (e.symm i).2)
    (fun x hx => ?_) fun x hx v m => (valueNeZero_40 (prod_ne_zero_iff.1 hx m (mem_univ _))).1 v
  have hω : ∀ i, ω i = (e.symm i).1 := fun i => by rw [← he, e.apply_symm_apply]
  have key : ∀ v, ∑ i, w (ω i) v (x v (e.symm i).1 (e.symm i).2) = ∑ m, ∑ l, w m v l * σ m v l :=
    fun v => by
      simp only [hω]
      exact (e.symm.sum_comp fun p => w p.1 v (x v p.1 p.2)).trans
        ((Fintype.sum_sigma _).trans (sum_congr rfl fun m _ => (hx v m).supportEqHeight (w m v)))
  simp only [slice]
  rw [if_pos key]
  simp only [hω, integralInProof]
  refine Eq.trans ?_ (e.symm.prod_comp fun p : Σ m, Fin (τ m) => T p.1 fun v => x v p.1 p.2).symm
  rw [Fintype.prod_sigma]
  exact prod_congr rfl fun m _ => by rw [unfoldGt, if_pos fun v => hx v m]; rfl

theorem sliceLeSSup (φ : GNonnegMonoGNonnegData V) (hS : S.Nonempty) (hT : T m₀ ≠ 0) (wt : ∀ v, X v × M → ℝ)
    (c : V → ℝ) {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] (word : W → Fin n → M)
    (injectiveWord : Function.Injective word) (dimInProof_29 : W)
    (h0 : slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word dimInProof_29) ≠ 0) :
    φ.val (rationalInProof_2 S dimInProof_29 fun ω =>
        slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word ω)) + ∑ v, c v ≤
      n * φ.sSupInProof_2 (rationalInProof_2 S m₀ T) wt := by
  obtain ⟨u₀, minimalPeriodInProof⟩ := hS
  have supp : ∀ z : ∀ v, (Fin n → X v) × W,
      rationalInProof_2 S dimInProof_29 (fun ω => slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word ω)) z
        ≠ 0 →
      ∀ v, (v ∉ S → (z v).2 = dimInProof_29) ∧
        ∑ i, wt v ((z v).1 i, if v ∈ S then word (z v).2 i else m₀) = c v := by
    intro z hz
    rw [sumEqSingleIteEqRightNotMem minimalPeriodInProof] at hz
    split_ifs at hz with hc
    · simp only [slice] at hz
      split_ifs at hz with hs
      · refine fun v => ⟨hc.2 v, ?_⟩
        rw [← hs v]
        by_cases hvImpl : v ∈ S <;> simp [hvImpl, hc.1 v]
      · exact absurd rfl hz
    · exact absurd rfl hz
  refine φ.addLeSSup_2 (valueNeZero_118 ⟨u₀, minimalPeriodInProof⟩ hT) wt (valueNeZero_118 (m₀ := dimInProof_29)
    (T := fun ω => slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word ω))
    ⟨u₀, minimalPeriodInProof⟩ h0)
    (fun v a => (v ∉ S → a.2 = dimInProof_29) ∧ ∑ i, wt v (a.1 i, if v ∈ S then word a.2 i else m₀) = c v)
    (fun v a i => (a.1 i, if v ∈ S then word a.2 i else m₀)) (fun z hp => ?_) supp
    fun z hz => le_of_eq (sum_congr rfl fun v _ => (supp z hz v).2.symm)
  simp only [tensorPower, sumEqSingleIteEqRightNotMem minimalPeriodInProof, slice]
  by_cases hagImpl : ∀ u ∈ S, (z u).2 = (z u₀).2
  · rw [if_pos ⟨hagImpl, fun v hvImpl => (hp v).1 hvImpl⟩, if_pos fun v => ?_]
    · refine prod_congr rfl fun i _ => ?_
      rw [if_pos ⟨fun u hu => by simp [hu, minimalPeriodInProof, hagImpl u hu], fun u hu => by simp [hu]⟩]
      simp [minimalPeriodInProof]
    · rw [← (hp v).2]
      by_cases hvImpl : v ∈ S <;> simp [hvImpl, hagImpl v]
  · rw [if_neg fun h => hagImpl h.1]
    push_neg at hagImpl
    obtain ⟨u, hu, hNeInProof⟩ := hagImpl
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (injectiveWord.ne hNeInProof)
    exact (prod_eq_zero (mem_univ i) (if_neg fun h => hi (by simpa [hu, minimalPeriodInProof] using h.1 u hu))).symm

theorem eNNRealLeSum_2 (E : M → ℝ) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ dimInProof_29 : Fin n → M,
      #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | dimInProof_29 i = m}} * ∏ i, E (dimInProof_29 i) ≤ B) :
    (∑ m, E m) ^ n ≤ (n + 1) ^ Fintype.card M * B := by
  let t : (Fin n → M) → M → Fin (n + 1) := fun ω m =>
    ⟨#{i | ω i = m}, Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (card_fin n))⟩
  have hp : ∀ ω : Fin n → M, ∏ i, E (ω i) = ∏ m, E m ^ #{i | ω i = m} := fun ω => by
    rw [← prod_fiberwise univ ω]
    exact prod_congr rfl fun m _ => prod_eq_pow_card fun i hi => by rw [(mem_filter.1 hi).2]
  rw [Fintype.sum_pow, ← sum_fiberwise univ t]
  calc _ ≤ ∑ sumLeSum : M → Fin (n + 1), B := sum_le_sum fun τ _ => ?_
    _ = _ := by simp
  by_cases hNeInProof : (univ.filter fun ω => t ω = τ).Nonempty
  · obtain ⟨dimInProof_29, hSubalgebraIdentity_6⟩ := hNeInProof
    have hf : (univ.filter fun ω => t ω = τ) =
        univ.filter fun ω : Fin n → M => ∀ m, #{i | ω i = m} = #{i | dimInProof_29 i = m} := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, ← (mem_filter.1 hSubalgebraIdentity_6).2, t, funext_iff, Fin.ext_iff]
    have hc : ∀ ω ∈ ({ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | dimInProof_29 i = m}} : Finset _),
        ∏ i, E (ω i) = ∏ i, E (dimInProof_29 i) := fun ω hω => by
      rw [hp, hp dimInProof_29]
      exact prod_congr rfl fun m _ => by rw [(mem_filter.1 hω).2 m]
    rw [hf, sum_congr rfl hc, sum_const, nsmul_eq_mul]
    exact h dimInProof_29
  · rw [not_nonempty_iff_eq_empty.1 hNeInProof, sum_empty]
    exact hB

variable (F : TensorValuation P)

theorem polynomialGNonnegIdentity_2 (y : V → P) (hS : S.Nonempty) (hT : ∀ m, T m ≠ 0) (wt : ∀ v, X v × M → ℝ) {n : ℕ}
    (dimInProof_29 : Fin n → M) :
    ∑ i, (polynomialGNonneg F y).sSupInProof_2 (T (dimInProof_29 i)) (fun v a => wt v (a, if v ∈ S then dimInProof_29 i else m₀)) +
      (F.g fun v : S => y v) * Real.log #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | dimInProof_29 i = m}} ≤
      n * (polynomialGNonneg F y).sSupInProof_2 (rationalInProof_2 S m₀ T) wt +
        F.g y * (∑ v, (Fintype.card (X v) : ℝ)) * Fintype.card M * Real.log (n + 1) := by
  choose σ algebraMapInProof_146 hσ using fun m => (polynomialGNonneg F y).coeffDistinct (fun _ a => a)
    (fun v a => wt v (a, if v ∈ S then m else m₀)) (hT m) #{i | dimInProof_29 i = m}
  let W := {ω : Fin n → M // ∀ m, #{i | ω i = m} = #{i | dimInProof_29 i = m}}
  let c : V → ℝ := fun v => ∑ m, ∑ l, wt v (l, if v ∈ S then m else m₀) * σ m v l
  have hR := fun ω : W =>
    integralGtSlice (T := T) (fun m v a => wt v (a, if v ∈ S then m else m₀)) ω.1 ω.2 σ
  have hU : ∀ ω : W, slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c ω.1 ≠ 0 :=
    fun ω hω => by
    simp only [c] at hω
    choose x hx using fun m => Function.ne_iff.1 (algebraMapInProof_146 m)
    obtain ⟨A, hA⟩ := hR ω
    exact prod_ne_zero_iff.2 (fun m _ => hx m) ((hA fun v m => x m v).trans (by simp [hω, applyTensorMaps]))
  have hchain := F.differentialEqAevalAeval _ y S hS (fun ω => ⟨hU ω, F.finrankBound (hR ω) y⟩) ⟨dimInProof_29, fun _ => rfl⟩
  have hvalImpl := sliceLeSSup (polynomialGNonneg F y) hS (hT m₀) wt c Subtype.val Subtype.val_injective
    ⟨dimInProof_29, fun _ => rfl⟩ (hU _)
  have hc : ∑ v, c v = ∑ m, gNonneg (fun v a => wt v (a, if v ∈ S then m else m₀)) (σ m) := sum_comm
  have hsum := sum_le_sum fun m (_ : m ∈ univ) => (hσ m).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.log_le_log (y := n + 1)
      (by positivity) (by gcongr; exact_mod_cast (card_filter_le _ _).trans_eq (card_fin n))) (by
        positivity))
      (F.valueNonneg_17 y)))
  rw [F.integralInProof _ algebraMapInProof_146] at hchain
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hsum
  unfold rationalInProof_2 at hvalImpl ⊢
  rw [sumIdentity_120 (fun m => (polynomialGNonneg F y).sSupInProof_2 (T m) fun v a => wt v (a, if v ∈ S then m else m₀)) dimInProof_29,
    Fintype.card_subtype] at *
  simp only [polynomialGNonnegEqPolynomial, polynomialGNonnegIdentity, mul_comm (Nat.cast _)] at *
  linarith

theorem logLeSSup (y : V → P) (hT : ∀ m, T m ≠ 0) (hg : 0 < F.g fun v : S => y v)
    (wt : ∀ v, X v × M → ℝ) :
    (F.g fun v : S => y v) * Real.log (∑ m, Real.exp
      ((polynomialGNonneg F y).sSupInProof_2 (T m) (fun v a => wt v (a, if v ∈ S then m else m₀)) /
        F.g fun v : S => y v)) ≤
      (polynomialGNonneg F y).sSupInProof_2 (rationalInProof_2 S m₀ T) wt := by
  have hS := nonemptyIffNeEmptyNe F y hg
  set g := F.g fun v : S => y v
  set C := F.g y * (∑ v, (Fintype.card (X v) : ℝ)) * Fintype.card M
  refine aLeB_5 (C := C + g * Fintype.card M) fun n => ?_
  have : Nonempty M := ⟨m₀⟩
  have key := eNNRealLeSum_2 (fun m => Real.exp ((polynomialGNonneg F y).sSupInProof_2 (T m)
    (fun v a => wt v (a, if v ∈ S then m else m₀)) / g)) n (Real.exp_pos _).le
    (B := Real.exp ((n * (polynomialGNonneg F y).sSupInProof_2 (rationalInProof_2 S m₀ T) wt + C * Real.log (n + 1)) / g))
    fun dimInProof_29 => by
      have hc := polynomialGNonnegIdentity_2 (m₀ := m₀) F y hS hT wt dimInProof_29
      have hpos : (0 : ℝ) < #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | dimInProof_29 i = m}} := by
        exact_mod_cast card_pos.2 ⟨dimInProof_29, mem_filter.2 ⟨mem_univ _, fun _ => rfl⟩⟩
      rw [← Real.exp_sum, ← Real.exp_log hpos, ← Real.exp_add, Real.exp_le_exp, ← sum_div,
        le_div_iff₀ hg,
        add_mul, div_mul_cancel₀ _ hg.ne']
      linarith
  have h1 := Real.log_le_log (by positivity) key
  rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow,
    Real.log_exp] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hg.le
  rw [mul_add, mul_div_cancel₀ _ hg.ne'] at h2
  nlinarith

end ArithmeticProofFramework.FlatRealization.SumFiberwiseProdNeZeroIffTheory

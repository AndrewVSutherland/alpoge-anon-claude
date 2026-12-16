module

public import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.UltrafilterFlat
public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.NegMulLog
import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.ScalarColumnImage
import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.LogCard

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.NegMulLogDivAtTopTheory
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ}

theorem filterInProof_16 : ∀ᶠ p in filterInProof_2, (2 : ℝ) ≤ p.1 ∧ #I ≤ p.2 := by
  rw [filterInProof_2, eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 2] with L hL
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  exact ⟨by exact_mod_cast hL, hj⟩

theorem tendstoGtFilter : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) filterInProof_2 atTop :=
  (tendsto_natCast_atTop_atTop.comp tendsto_fst).mono_left curry_le_prod

theorem filterBound_3 : (ultrafilterInProof : Filter (ℕ × ℕ)) ≤ filterInProof_2 := Ultrafilter.of_le _

theorem tendstoGt_12 (K : ℝ) :
    Tendsto (fun p : ℕ × ℕ => K / (p.1 : ℝ)) ultrafilterInProof (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendstoGtFilter.mono_left filterBound_3)

omit [Fintype ρ] [Fintype κ] in
theorem isAdmissibleInProof_8 {s : FilteredColumnSystem BinaryIndex ρ κ} {Q : PartitionPath BinaryIndex → Prop} (hs : s.IsAdmissible Q) (β : κ → ℝ) :
    (s.withShifts β).IsAdmissible Q := hs

theorem integralInProof_9 {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (c : ∀ v, X v → Λ v) {T : (∀ v, X v) → ℚ} (hT : Integral T) (n : ℕ)
    (τ : ∀ v, Λ v → ℕ) : Integral (zMemRange c T n τ) := fun z => by
  choose f hf using fun i => hT fun v => z v i
  unfold zMemRange; split_ifs
  exacts [⟨∏ i, f i, by simp [tensorPower, hf]⟩, ⟨0, by simp⟩]

omit [DecidableEq ρ] in
theorem cardSSupEqZero [IsEmpty ρ] (φ : GNonnegMonoGNonnegData (MoveCarrier E)) (s : FilteredColumnSystem BinaryIndex ρ κ) (j : ℕ)
    (L : ℝ) : cardSSup φ s I j L = 0 := by
  simp [cardSSup]

theorem isEmptyOrNonemptyMulLeMulOfNonnegLe {φ ψ : GNonnegMonoGNonnegData (MoveCarrier E)} {s : FilteredColumnSystem BinaryIndex ρ κ} {Q : PartitionPath BinaryIndex → Prop}
    (hs : s.IsAdmissible Q) {j : ℕ} (hj : #I ≤ j) (L : ℝ)
    (h : ∀ {X : MoveCarrier E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T →
      T ≠ 0 → φ.val T ≤ ψ.val T) : cardSSup φ s I j L ≤ cardSSup ψ s I j L := by
  classical
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp [cardSSup]
  unfold cardSSup
  gcongr
  exact φ.sSupBound_7 ψ (valueNeZero_125 hs hj) _ fun n τ hp =>
    h _ (integralInProof_9 _ (integralInProof_8 s j) n τ) hp

omit [DecidableEq ρ] in
theorem sumSumTypeSumSubDistrib (s : FilteredColumnSystem BinaryIndex ρ κ) (j : ℕ) (τ : MoveCarrier E → κ ⊕ ρ → ℕ) :
    gNonneg (Λ := fun _ => κ ⊕ ρ) (inlInProof_20 s I E j) τ =
      ∑ i, inlInr_17 τ i * s.β i - ∑ i, inlInr_17 τ i * ioiLogUniv (s.x i) I j := by
  simp [gNonneg, inlInProof_20, Fintype.sum_sum_type, mul_sub, sum_sub_distrib, mul_comm]

def logCard_8 (φ : GNonnegMonoGNonnegData (MoveCarrier E)) (s : FilteredColumnSystem BinaryIndex ρ κ) (I : Finset BinaryIndex) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : MoveCarrier E → κ ⊕ ρ → ℕ) : ℝ :=
  (φ.val (moveCarrier s I E j n τ) - ∑ i, inlInr_17 τ i * ioiLogUniv (s.x i) I j) / n -
    L * (Real.log (Fintype.card ρ) + submoduleRatFunc I j)

theorem cardBound_85 (φ : GNonnegMonoGNonnegData (MoveCarrier E)) (s : FilteredColumnSystem BinaryIndex ρ κ) {j n : ℕ} (L : ℝ)
    {τ : MoveCarrier E → κ ⊕ ρ → ℕ} (hn : 0 < n) (h : moveCarrier s I E j n τ ≠ 0) (β : κ → ℝ) :
    Fintype.card ρ * (logCard_8 φ s I j L n τ + ∑ i, inlInr_17 τ i / n * β i) ≤
      cardSSup φ (s.withShifts β) I j L := by
  replace h : moveCarrier (s.withShifts β) I E j n τ ≠ 0 := h
  show (Fintype.card ρ : ℝ) * (logCard_8 φ (s.withShifts β) I j L n τ +
    ∑ i, (inlInr_17 τ i : ℝ) / n * (s.withShifts β).β i) ≤ _
  generalize s.withShifts β = t at h ⊢
  have key := φ.addLeSSup _ (inlInProof_20 t I E j) _ n τ h
  rw [sumSumTypeSumSubDistrib] at key
  unfold cardSSup logCard_8
  rw [inlIdentity_17]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simp only [div_mul_eq_mul_div, ← sum_div]
  rw [sub_add_eq_add_sub, sub_le_sub_iff_right, ← add_div,
    div_le_iff₀' (by exact_mod_cast hn)]
  linarith

structure PosTopCardEventuallyCurryIffData (φ : GNonnegMonoGNonnegData (MoveCarrier E)) (s : FilteredColumnSystem BinaryIndex ρ κ) (I : Finset BinaryIndex) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : MoveCarrier E → κ ⊕ ρ → ℕ) : Prop where
  pos : 0 < n
  ne : moveCarrier s I E j n τ ≠ 0
  top : cardSSup φ s I j L ≤
    Fintype.card ρ * (logCard_8 φ s I j L n τ + ∑ i, inlInr_17 τ i / n * s.β i + 1 / L)

theorem logBound_82 [Nonempty ρ] (φ : GNonnegMonoGNonnegData (MoveCarrier E)) {s : FilteredColumnSystem BinaryIndex ρ κ}
    {Q : PartitionPath BinaryIndex → Prop} (hs : s.IsAdmissible Q) {j : ℕ} (hj : #I ≤ j) {L : ℝ} (hL : 0 < L) (C : ℝ) :
    ∃ n τ, PosTopCardEventuallyCurryIffData φ s I j L n τ ∧ C * Real.log (n + 1) ≤ n / L := by
  classical
  obtain ⟨n, -, hn, -, hl⟩ := IntegralFlatTheory.logStrictBound
    (max C (φ.G * ∑ _v : MoveCarrier E, (Fintype.card (κ ⊕ ρ) : ℝ))) (one_div_pos.2 hL) one_pos 0
  obtain ⟨τ, hNeInProof, ht⟩ := φ.coeffDistinct (fun _ a => a.1) (inlInProof_20 s I E j) (valueNeZero_125 hs hj) n
  rw [sumSumTypeSumSubDistrib] at ht
  have hAlgebraMapNeZero : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by simp)
  have hm := hl n le_rfl
  refine ⟨n, τ, ⟨hn, hNeInProof, ?_⟩, ?_⟩
  · unfold cardSSup logCard_8
    rw [inlIdentity_17]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    simp only [div_mul_eq_mul_div, ← sum_div]
    rw [sub_add_eq_add_sub, sub_add_eq_add_sub, sub_le_sub_iff_right, ← add_div,
      ← sub_le_iff_le_add, le_div_iff₀' (by exact_mod_cast hn)]
    linarith [(mul_le_mul_of_nonneg_right (le_max_right _ _) hAlgebraMapNeZero).trans hm]
  · rw [div_eq_mul_one_div]
    linarith [(mul_le_mul_of_nonneg_right (le_max_left _ _) hAlgebraMapNeZero).trans hm]

structure MatrixSuppRowEventuallyCurryIffData (v : Matrix ρ κ ℤ) (τ : MoveCarrier E → κ ⊕ ρ → ℕ) (π : ρ → κ → ℕ) : Prop where
  supp : ∀ r i, v r i = 0 → π r i = 0
  row : ∀ r, ∑ i, π r i = inlInr_15 τ r
  col : ∀ i, ∑ r, π r i = inlInr_17 τ i

theorem existsNeIffZeroApply {s : FilteredColumnSystem BinaryIndex ρ κ} {j n : ℕ} {τ : MoveCarrier E → κ ⊕ ρ → ℕ}
    (h : moveCarrier s I E j n τ ≠ 0) : ∃ π, MatrixSuppRowEventuallyCurryIffData s.v τ π := by
  obtain ⟨r, i, -, ho⟩ := TypeCardLeCardOfSurjOnTheory.existsCMFieldProperties h
  exact ⟨TypeCardLeCardOfSurjOnTheory.valuationLtOne_7 r i, fun a c h0 =>
    TypeCardLeCardOfSurjOnTheory.bDistinct.2 fun k ha hc => ho.ne k (by rw [ha, hc, h0]),
    fun a => (TypeCardLeCardOfSurjOnTheory.sumIdentity_81 r i a).trans (congrFun ho.row a),
    fun c => (TypeCardLeCardOfSurjOnTheory.sumIdentity_82 r i c).trans (congrFun ho.scalarColumnImage c)⟩

def algebraMapIdentity_17 (π : ρ → κ → ℕ) (n : ℕ) : ρ → κ → ℝ := fun r i => π r i / n

section algebraMapIdentity_17
variable {s : FilteredColumnSystem BinaryIndex ρ κ} {j n : ℕ} {τ : MoveCarrier E → κ ⊕ ρ → ℕ} {π : ρ → κ → ℕ}

omit [DecidableEq ρ] in
theorem MatrixSuppRowEventuallyCurryIffData.sumIdentity_364 (h : MatrixSuppRowEventuallyCurryIffData s.v τ π) (r : ρ) :
    ∑ i, algebraMapIdentity_17 π n r i = inlInr_15 τ r / n := by
  simp only [algebraMapIdentity_17, ← sum_div, ← Nat.cast_sum, h.row]

omit [DecidableEq ρ] in
theorem MatrixSuppRowEventuallyCurryIffData.sumIdentity_165 (h : MatrixSuppRowEventuallyCurryIffData s.v τ π) (i : κ) :
    ∑ r, algebraMapIdentity_17 π n r i = inlInr_17 τ i / n := by
  simp only [algebraMapIdentity_17, ← sum_div, ← Nat.cast_sum, h.col]

omit [DecidableEq ρ] in
theorem MatrixSuppRowEventuallyCurryIffData.negMulLogIdentity (h : MatrixSuppRowEventuallyCurryIffData s.v τ π) :
    negMulLogInProof (algebraMapIdentity_17 π n) = ∑ r, Real.negMulLog (inlInr_15 τ r / n) := by
  simp only [negMulLogInProof, h.sumIdentity_364]

theorem MatrixSuppRowEventuallyCurryIffData.unfoldSupp (h : MatrixSuppRowEventuallyCurryIffData s.v τ π) (hn : 0 < n)
    (h0 : moveCarrier s I E j n τ ≠ 0) : MatrixSuppTotalNegMulLogData s.v (algebraMapIdentity_17 π n) where
  nonneg r i := by unfold algebraMapIdentity_17; positivity
  supp r i hvImpl := by simp [algebraMapIdentity_17, h.supp r i hvImpl]
  total := by
    classical
    simp only [h.sumIdentity_364, ← sum_div, ← Nat.cast_sum, (inlInrIdentity_3 h0).2]
    exact div_self (Nat.cast_pos.2 hn).ne'
end algebraMapIdentity_17

end ArithmeticProofFramework.FlatRealization.NegMulLogDivAtTopTheory

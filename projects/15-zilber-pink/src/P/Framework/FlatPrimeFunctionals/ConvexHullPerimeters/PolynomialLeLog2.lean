module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.MulActionElimCondition

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
open Flat (Vleft)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

private def valuationBound_32 (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) (s : ℝ) : ℝ :=
  ⨆ e, if s ≤ ξ e then logInProof_26 T (.inr e) else 0

theorem logNonneg_9 (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ logInProof_26 T v :=
  Real.log_natCast_nonneg _

private theorem valuationBoundNonneg (s : ℝ) : 0 ≤ valuationBound_32 T ξ s :=
  Real.iSup_nonneg fun _ => ite_nonneg (logNonneg_9 _ _) le_rfl

private theorem antitoneValuationBound : Antitone (valuationBound_32 T ξ) := fun s s' h =>
  ciSup_mono (Set.finite_range _).bddAbove fun e => by
    split_ifs with h1 h2
    exacts [le_rfl, absurd (h.trans h1) h2, logNonneg_9 _ _, le_rfl]

private theorem logLeValuationBound {s : ℝ} {e : E} (h : s ≤ ξ e) : logInProof_26 T (.inr e) ≤ valuationBound_32 T ξ s :=
  le_ciSup_of_le (Set.finite_range _).bddAbove e (if_pos h).ge

private theorem intervalIntegrableValuationBound (a b : ℝ) : IntervalIntegrable (valuationBound_32 T ξ) MeasureTheory.volume a b :=
  antitoneValuationBound.intervalIntegrable

private theorem valuationBoundBound_10 {m : ℝ} {e : E} (h : m ≤ ξ e) :
    (∫ s in (0 : ℝ)..m, valuationBound_32 T ξ s) + (ξ e - m) * logInProof_26 T (.inr e) ≤
      ∫ s in (0 : ℝ)..ξ e, valuationBound_32 T ξ s := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrableValuationBound 0 m) (intervalIntegrableValuationBound m (ξ e))]
  gcongr
  simpa using intervalIntegral.integral_mono_on h intervalIntegrable_const (intervalIntegrableValuationBound m _)
    fun s hs => logLeValuationBound (T := T) hs.2

private theorem valuationBoundLeIoiLog (hξ : ∀ e, ξ e ≤ Y) {m : ℝ} (h0 : 0 ≤ m) (hm : m ≤ Y) :
    (∫ s in (0 : ℝ)..m, valuationBound_32 T ξ s) / 2 ≤ ioiLog T ξ := by
  have hY : ∫ s in Set.Ioi (0 : ℝ), valuationBound_32 T ξ s = ∫ s in (0 : ℝ)..Y, valuationBound_32 T ξ s := by
    rw [intervalIntegral.integral_of_le (h0.trans hm)]
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Set.Ioc_subset_Ioi_self fun s hs => ?_
    have hs' : Y < s := lt_of_not_ge fun h => hs.2 ⟨hs.1, h⟩
    exact (congrArg iSup (funext fun e => if_neg (not_le.2 ((hξ e).trans_lt hs')))).trans
      Real.iSup_const_zero
  show _ ≤ (∫ s in Set.Ioi (0 : ℝ), valuationBound_32 T ξ s) / 2
  rw [hY, ← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrableValuationBound 0 m) (intervalIntegrableValuationBound m Y)]
  linarith [intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hm fun s _ =>
    valuationBoundNonneg (T := T) (ξ := ξ) s]

theorem vleftEqPow_2 {L : ℝ} (hL : 0 ≤ L) (m : ℝ) :
    Vleft ![0, !₂[0, L], !₂[m, 0]] = (L + |m| + √(L ^ 2 + m ^ 2)) / 2 := by
  rw [vleftEqDist_2]
  simp [EuclideanSpace.dist_eq, EuclideanSpace.norm_eq, Real.sqrt_sq hL, Real.sqrt_sq_eq_abs,
    add_comm]
  ring

private theorem convexHullMembership {L m m' : ℝ} (h0 : 0 ≤ m) (h : m ≤ m') :
    (!₂[m, 0] : EuclideanPlane) ∈ convexHull ℝ (Set.range ![0, !₂[0, L], (!₂[m', 0] : EuclideanPlane)]) := by
  convert (convex_convexHull ℝ _).smul_mem_of_zero_mem
    (subset_convexHull ℝ (Set.range ![0, !₂[0, L], (!₂[m', 0] : EuclideanPlane)]) ⟨0, rfl⟩)
    (subset_convexHull ℝ _ ⟨2, rfl⟩) (t := m / m')
    ⟨div_nonneg h0 (h0.trans h), div_le_one_of_le₀ h (h0.trans h)⟩ using 1
  ext i; fin_cases i <;>
    simp [div_mul_cancel_of_imp fun h' : m' = 0 => le_antisymm (h.trans h'.le) h0]

private def setoidElimCondition (T : (∀ v, X v) → ℚ) (D : Finset E) : Bool ⊕ E → Setoid (ElimCondition T)
  | .inl false => setoidInProof T (.inl false)
  | .inl true => ⊥
  | .inr e => if e ∈ D then setoidInProof T (.inr e) else ⊤

private theorem evalIdentityLeLog_2 (G : Flat) {L : ℝ} (hL : 0 ≤ L) :
    polynomialElimPos G (evalIdentity_2 T) (inlInr_23 ξ L) (setoidElimCondition T ∅) ≤ logInProof_26 T (.inl false) * L := by
  set y := inlInr_23 ξ L
  let κ : Bool ⊕ E → Setoid (ElimCondition T) := fun p => if p = .inl true then ⊥ else ⊤
  have ht := integralIdentityBound_2 G (evalIdentity_2 T) y (S := {.inl true}) (κ := κ) (σ := setoidInProof T (.inl false))
    (singleton_nonempty _) (fun u hu => by simp [mem_singleton.1 hu, κ]) {.inl false}
  have hvImpl : integralIdentity y ({.inl false} ∪ {.inl true}) ≤ L := by
    refine (integralIdentityLeVleft (y' := ![0, !₂[0, L], !₂[0, 0]]) fun p hp => ?_).trans
      (by rw [vleftEqPow_2 hL]; simp [Real.sqrt_sq hL])
    simp only [mem_union, mem_singleton] at hp
    rcases hp with rfl | rfl
    exacts [subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨1, rfl⟩]
  rw [show integralIdentity y {.inl true} = 0 by simp [integralIdentity, valueEqZero_55], sub_zero, ← logEqSubmoduleCard] at ht
  refine (inrLe G _ y fun p => ?_).trans (ht.trans ?_)
  · rcases p with (_ | _) | e <;> simp [setoidInProof_8, setoidElimCondition, κ]
  · linarith [valueNonpos_9 G (evalIdentity_2 T) y (κ := κ) (.inl true) fun p hp => if_neg hp,
      mul_le_mul_of_nonneg_right hvImpl (logNonneg_9 T (.inl false))]

private theorem evalIdentityBound_4 (h : EquivPermRangeChainData T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L)
    (D : Finset E) (e : E)
    {u : Bool ⊕ E} {m : ℝ} (hu : inlInr_23 ξ L u = !₂[m, 0]) (h0 : 0 ≤ m) (hm : m ≤ ξ e)
    (hInrBound : setoidElimCondition T D u ≤ setoidInProof T (.inr e)) :
    polynomialElimPos G (evalIdentity_2 T) (inlInr_23 ξ L) (setoidElimCondition T (insert e D)) ≤
      polynomialElimPos G (evalIdentity_2 T) (inlInr_23 ξ L) (setoidElimCondition T D) +
      ((ξ e - m) + (√(L ^ 2 + ξ e ^ 2) - √(L ^ 2 + m ^ 2))) / 2 * logInProof_26 T (.inr e) := by
  set y := inlInr_23 ξ L
  set S : Finset (Bool ⊕ E) := {.inl false, .inl true, u}
  have ht := integralIdentityBound_2 G (evalIdentity_2 T) y (S := S) (κ := setoidElimCondition T D) (σ := setoidInProof T (.inr e))
    (insert_nonempty _ _) (fun v hvImpl => by
      simp only [S, mem_insert, mem_singleton] at hvImpl
      rcases hvImpl with rfl | rfl | rfl
      exacts [setoidBound_5 h e, bot_le, hInrBound]) {.inr e}
  have h1 : Vleft ![0, !₂[0, L], !₂[m, 0]] ≤ integralIdentity y S := vleftLeIntegralIdentity fun i => by
    fin_cases i
    exacts [⟨.inl false, by simp [S], rfl⟩, ⟨.inl true, by simp [S], rfl⟩, ⟨u, by simp [S], hu⟩]
  have h2 : integralIdentity y ({.inr e} ∪ S) ≤ Vleft ![0, !₂[0, L], !₂[ξ e, 0]] := integralIdentityLeVleft fun p hp => by
    simp only [S, mem_union, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [subset_convexHull ℝ _ ⟨2, rfl⟩, subset_convexHull ℝ _ ⟨0, rfl⟩,
      subset_convexHull ℝ _ ⟨1, rfl⟩, hu ▸ convexHullMembership h0 hm]
  rw [vleftEqPow_2 hL, abs_of_nonneg h0] at h1
  rw [vleftEqPow_2 hL, abs_of_nonneg (h0.trans hm)] at h2
  rw [← logEqSubmoduleCard] at ht
  refine (inrLe G _ y fun p => ?_).trans (ht.trans ?_)
  · rcases p with (_ | _) | e' <;> simp [setoidInProof_8, setoidElimCondition] <;> split_ifs <;> simp_all
  · nlinarith [logNonneg_9 T (.inr e)]

private theorem mLeSetoid (h : EquivPermRangeChainData T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L)
    (D : Finset E) :
    ∃ (u : Bool ⊕ E) (m : ℝ), inlInr_23 ξ L u = !₂[m, 0] ∧ 0 ≤ m ∧ m ≤ Y ∧
      (∀ e, (∀ e' ∈ D, ξ e' ≤ ξ e) → m ≤ ξ e ∧ setoidElimCondition T D u ≤ setoidInProof T (.inr e)) ∧
      polynomialElimPos G (evalIdentity_2 T) (inlInr_23 ξ L) (setoidElimCondition T D) ≤
        logInProof_26 T (.inl false) * (L + √(L ^ 2 + m ^ 2)) / 2 +
          (∫ s in (0 : ℝ)..m, valuationBound_32 T ξ s) / 2 := by
  induction D using Finset.induction_on_max_value ξ with
  | empty =>
    refine ⟨.inl false, 0, ?_, le_rfl, h.valueNonneg_42, fun e _ => ⟨(h.range e).1, setoidBound_5 h e⟩, ?_⟩
    · ext i; fin_cases i <;> simp [inlInr_23]
    · have := evalIdentityLeLog_2 (T := T) (ξ := ξ) G hL
      rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq hL,
        intervalIntegral.integral_same]
      linarith
  | insert a s _ hmax ih =>
    obtain ⟨u, m, hu, h0, -, hallImpl, hs⟩ := ih
    obtain ⟨charZeroSubEqZero, hk⟩ := hallImpl a hmax
    refine ⟨.inr a, ξ a, rfl, (h.range a).1, (h.range a).2,
      fun e he => ⟨he a (mem_insert_self a s), ?_⟩, ?_⟩
    · simpa [setoidElimCondition] using setoidBound_4 h (he a (mem_insert_self a s))
    · have hinsImpl := evalIdentityBound_4 h G hL s a hu h0 charZeroSubEqZero hk
      have hint := valuationBoundBound_10 (T := T) charZeroSubEqZero
      have hla : logInProof_26 T (.inr a) ≤ logInProof_26 T (.inl false) := by
        rw [logEqSubmoduleCard, logEqSubmoduleCard]; exact submoduleCardBound (setoidBound_5 h a)
      have hsq : √(L ^ 2 + m ^ 2) ≤ √(L ^ 2 + ξ a ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      linarith [mul_le_mul_of_nonneg_left hla (sub_nonneg.2 hsq)]

theorem polynomialLeLog_4 (h : EquivPermRangeChainData T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 < L) :
    G.val (labelledTensor T (inlInr_23 ξ L)) ≤
      L * logInProof_26 T (.inl false) + ioiLog T ξ + logInProof_26 T (.inl false) * Y ^ 2 / (4 * L) := by
  obtain ⟨u, m, -, h0, hm, -, hs⟩ := mLeSetoid h G hL.le univ
  have hq : √(L ^ 2 + m ^ 2) ≤ L + Y ^ 2 / (2 * L) :=
    (powBoundInProof_105 hL).2.trans (by gcongr <;> assumption)
  have e : logInProof_26 T (.inl false) * Y ^ 2 / (4 * L) =
      logInProof_26 T (.inl false) * (Y ^ 2 / (2 * L)) / 2 := by field_simp; ring
  rw [polynomialEqEvalIdentity, e]
  refine (inrLe G _ _ fun p => ?_).trans (hs.trans ?_)
  · rcases p with (_ | _) | e <;> simp [setoidElimCondition]
  · nlinarith [mul_le_mul_of_nonneg_left hq (logNonneg_9 T (.inl false)),
      valuationBoundLeIoiLog (T := T) (fun e => (h.range e).2) h0 hm]

end ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory

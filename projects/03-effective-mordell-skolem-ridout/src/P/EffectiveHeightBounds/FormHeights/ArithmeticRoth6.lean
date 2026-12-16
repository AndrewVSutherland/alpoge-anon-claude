module
public import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth8
public import P.EffectiveHeightBounds.FormHeights.UnfoldEqSumBound

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

variable {F : Type} [Field F] [NumberField F]

theorem finitePlaceFiniteNorm_3 {m : ℕ} (y : Fin m → F) :
    (fun v : FinitePlace F => finiteNorm v (Fin.cons 1 y : Fin (m + 1) → F)).HasFiniteMulSupport := by
  have h : (fun v : FinitePlace F => finiteNorm v (Fin.cons 1 y : Fin (m + 1) → F)) =
      fun v => ⨆ i : Fin (m + 1), max (v ((Fin.cons 1 y : Fin (m + 1) → F) i)) 1 := by
    funext v
    apply le_antisymm
    · exact ciSup_mono (Finite.bddAbove_range _) fun i => le_max_left _ _
    · exact ciSup_le fun i => max_le (Finite.le_ciSup_of_le i le_rfl) (finiteNormCons v y)
  rw [h]
  refine Function.HasFiniteMulSupport.iSup fun i => ?_
  rcases eq_or_ne ((Fin.cons 1 y : Fin (m + 1) → F) i) 0 with h0 | h0
  · simp only [h0, map_zero]
    have : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
    simp only [this]
    exact Function.hasFiniteMulSupport_one
  · exact (FinitePlace.hasFiniteMulSupport h0).max Function.hasFiniteMulSupport_one

theorem formHeightBound_2 {m k : ℕ} (l : Fin m → F) (α : Fin k → F)
    (hI : ∀ w : InfinitePlace F,
      infiniteNorm w (Fin.cons 1 l : Fin (m + 1) → F) ≤ infiniteNorm w (Fin.cons 1 α : Fin (k + 1) → F))
    (hF : ∀ v : FinitePlace F,
      finiteNorm v (Fin.cons 1 l : Fin (m + 1) → F) ≤ finiteNorm v (Fin.cons 1 α : Fin (k + 1) → F)) :
    formHeight l ≤ formHeight α := by
  have hR : relativeLogHeight (Fin.cons 1 l : Fin (m + 1) → F) ≤ relativeLogHeight (Fin.cons 1 α : Fin (k + 1) → F) := by
    unfold relativeLogHeight
    refine mul_le_mul ?_ ?_ ?_ ?_
    · exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (zero_le_one.trans (infiniteNormCons w l)) _)
        (fun w _ => pow_le_pow_left₀ (zero_le_one.trans (infiniteNormCons w l)) (hI w) _)
    · exact finprod_le_finprod₀ (finitePlaceFiniteNorm_3 l)
        (fun v => zero_le_one.trans (finiteNormCons v l))
        (finitePlaceFiniteNorm_3 α) hF
    · exact finprod_nonneg fun v => zero_le_one.trans (finiteNormCons v l)
    · exact Finset.prod_nonneg fun w _ => pow_nonneg (zero_le_one.trans (infiniteNormCons w α)) _
  unfold formHeight affineHeight
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (zero_lt_one.trans_le (relativeLogHeightCons l)) hR) (Nat.cast_nonneg _)

theorem consConsSingle (f : F → ℝ) (h1 : f 1 = 1) (hm : f (-1) ≤ 1) (h0 : f 0 ≤ 1)
    {n : ℕ} (α : Fin n → F) (i : Fin n) :
    ⨆ k : Fin (n + 1 + 1), f ((Fin.cons 1 (consSingle α i.succ) : Fin (n + 1 + 1) → F) k) ≤
      ⨆ k : Fin (n + 1), f ((Fin.cons 1 α : Fin (n + 1) → F) k) := by
  classical
  have hb := (Set.finite_range fun k : Fin (n + 1) => f ((Fin.cons 1 α : Fin (n + 1) → F) k)).bddAbove
  have honeImpl : 1 ≤ ⨆ k : Fin (n + 1), f ((Fin.cons 1 α : Fin (n + 1) → F) k) :=
    le_ciSup_of_le hb 0 (by simp [h1])
  refine ciSup_le fun k => ?_
  refine Fin.cases ?_ (fun k' => ?_) k
  · simpa [h1] using honeImpl
  · refine Fin.cases ?_ (fun j => ?_) k'
    · exact le_ciSup_of_le hb i.succ (by simp [consSingle])
    · by_cases hj : j = i
      · subst hj
        simpa [consSingle] using hm.trans honeImpl
      · simpa [consSingle, Pi.single_apply, hj] using h0.trans honeImpl

theorem oneBound_374 {G : Type*} [FunLike G F ℝ] [MonoidWithZeroHomClass G F ℝ]
    [NonnegHomClass G F ℝ] (g : G) : g (-1) ≤ 1 := by
  have h : g (-1) * g (-1) = 1 := by rw [← map_mul, neg_one_mul, neg_neg, map_one]
  nlinarith [apply_nonneg g (-1 : F)]

theorem formHeightBound_8 {n : ℕ} (α : Fin n → F) (i : Fin n) :
    formHeight (consSingle α i.succ) ≤ formHeight α := by
  refine formHeightBound_2 _ _ (fun w => ?_) (fun v => ?_)
  · exact consConsSingle (fun y => w y) (by simp) (oneBound_374 w) (by simp) α i
  · exact consConsSingle (fun y => v y) (by simp) (oneBound_374 v) (by simp) α i

theorem listHeightLeFormHeight {n : ℕ} (α : Fin n → F) : listHeight (consSingle α) ≤ formHeight α := by
  unfold listHeight
  refine ciSup_le fun r => ?_
  refine Fin.cases ?_ (fun i => ?_) r
  · have h0 : consSingle α 0 = Pi.single 0 1 := by simp [consSingle]
    rw [h0, formHeightEqHeight]
    exact formHeightNonneg α
  · exact formHeightBound_8 α i

theorem consSingleBound {n : ℕ} (α : Fin n → F) : listHeightLog_2 (consSingle α) ≤ formHeightLog α := by
  unfold listHeightLog_2 formHeightLog
  linarith [listHeightLeFormHeight α]

theorem linearIndependentGtConsSingle {n : ℕ} (α : Fin n → F) :
    LinearIndependent F (fun i => consSingle α (id i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have key : ∀ k, ∑ r, c r * consSingle α r k = 0 := by
    intro k
    have hk := congrFun hc k
    rw [Finset.sum_apply] at hk
    simpa only [id, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hk
  have hs : ∀ j : Fin n, c j.succ = 0 := by
    intro j
    have h := key j.succ
    rw [Fin.sum_univ_succ] at h
    simpa [consSingle, Pi.single_apply] using h
  have h0 : c 0 = 0 := by
    have h := key 0
    rw [Fin.sum_univ_succ] at h
    simpa [consSingle, hs] using h
  intro r
  exact Fin.cases h0 hs r

theorem ofRealHomIdentity_2 (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (q : ℤ) :
    ∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (consSingle α 0 j) * (consRound σ α q j : ℂ) =
      (q : ℂ) := by
  rw [Fin.sum_univ_succ]
  simp [consSingle, consRound]

theorem ofRealHomEqRound (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (q : ℤ) (i : Fin n) :
    ∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (consSingle α i.succ j) * (consRound σ α q j : ℂ) =
      (((q : ℝ) * σ (α i) - round ((q : ℝ) * σ (α i)) : ℝ) : ℂ) := by
  classical
  rw [Fin.sum_univ_succ]
  have hs : ∑ j : Fin n, (Complex.ofRealHom.comp σ) (consSingle α i.succ j.succ) *
      (consRound σ α q j.succ : ℂ) = -(round ((q : ℝ) * σ (α i)) : ℂ) := by
    rw [Finset.sum_eq_single i]
    · simp [consSingle, consRound]
    · intro j _ hj
      simp [consSingle, Pi.single_apply, hj]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [hs]
  push_cast [consSingle, consRound, Fin.cons_zero, Fin.cons_succ, RingHom.comp_apply, Complex.ofRealHom_eq_coe]
  ring

theorem ofRealHomEqRound_2 (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (q : ℤ) :
    ∏ i : Fin (n + 1), ‖∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (consSingle α (id i) j) *
        (consRound σ α q j : ℂ)‖ = |(q : ℝ)| * ∏ i, roundInProof (q * σ (α i)) := by
  rw [Fin.prod_univ_succ]
  simp only [id]
  rw [ofRealHomIdentity_2, Complex.norm_intCast]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ofRealHomEqRound, Complex.norm_real, Real.norm_eq_abs, roundInProof]

theorem arithmeticRoth_89 : NumberFieldLinearIndependent_3 := fun _ _ _ _ α σ q =>
  ⟨linearIndependentGtConsSingle α, consSingleBound α, ofRealHomEqRound_2 σ α q⟩

end Arithmetic.Roth.Subspace

module
public import P.EffectiveHeightBounds.FormHeights.NumberFieldLinearIndependent
public import P.EffectiveHeightBounds.FormHeights.UnfoldLogNonneg

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

variable {F : Type} [Field F] [NumberField F]

theorem infiniteNormCons (w : InfinitePlace F) {m : ℕ} (l : Fin m → F) :
    1 ≤ infiniteNorm w (Fin.cons 1 l : Fin (m + 1) → F) := by
  unfold infiniteNorm
  refine le_ciSup_of_le (Set.finite_range _).bddAbove 0 ?_
  simp

theorem finiteNormCons (v : FinitePlace F) {m : ℕ} (l : Fin m → F) :
    1 ≤ finiteNorm v (Fin.cons 1 l : Fin (m + 1) → F) := by
  unfold finiteNorm
  refine le_ciSup_of_le (Set.finite_range _).bddAbove 0 ?_
  simp

theorem relativeLogHeightCons {m : ℕ} (l : Fin m → F) : 1 ≤ relativeLogHeight (Fin.cons 1 l : Fin (m + 1) → F) := by
  unfold relativeLogHeight
  have h1 : 1 ≤ ∏ w : InfinitePlace F, infiniteNorm w (Fin.cons 1 l : Fin (m + 1) → F) ^ w.mult :=
    Finset.one_le_prod₀ fun w _ => one_le_pow₀ (infiniteNormCons w l)
  have h2 : 1 ≤ ∏ᶠ v : FinitePlace F, finiteNorm v (Fin.cons 1 l : Fin (m + 1) → F) :=
    finprod_induction (fun y : ℝ => 1 ≤ y) le_rfl
      (fun _ _ hx hy => one_le_mul_of_one_le_of_one_le hx hy) (fun v => finiteNormCons v l)
  exact one_le_mul_of_one_le_of_one_le h1 h2

theorem oneIdentity_238 (w : InfinitePlace F) {m : ℕ} (j : Fin m) :
    infiniteNorm w (Fin.cons 1 (Pi.single j 1) : Fin (m + 1) → F) = 1 := by
  refine le_antisymm ?_ (infiniteNormCons w _)
  unfold infiniteNorm
  refine ciSup_le fun i => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · by_cases h : k = j
    · subst h; simp
    · simp [Pi.single_apply, h]

theorem oneIdentity_323 (v : FinitePlace F) {m : ℕ} (j : Fin m) :
    finiteNorm v (Fin.cons 1 (Pi.single j 1) : Fin (m + 1) → F) = 1 := by
  refine le_antisymm ?_ (finiteNormCons v _)
  unfold finiteNorm
  refine ciSup_le fun i => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · by_cases h : k = j
    · subst h; simp
    · simp [Pi.single_apply, h]

theorem formHeightEqHeight {m : ℕ} (j : Fin m) : formHeight (Pi.single j 1 : Fin m → F) = 0 := by
  unfold formHeight affineHeight relativeLogHeight
  simp [oneIdentity_238, oneIdentity_323]

theorem listHeightEqFormHeight {n : ℕ} (α : Fin n → F) : listHeight (consSingle_2 α) = formHeight α := by
  unfold listHeight
  refine le_antisymm (ciSup_le fun r => ?_)
    (le_ciSup_of_le (Set.finite_range _).bddAbove 0 (by simp [consSingle_2]))
  refine Fin.cases ?_ (fun j => ?_) r
  · simp [consSingle_2]
  · simp only [consSingle_2, Fin.cons_succ]
    rw [formHeightEqHeight]
    exact formHeightNonneg α

theorem unfoldEqInProof_33 {n : ℕ} (α : Fin n → F) : listHeightLog_2 (consSingle_2 α) = formHeightLog α := by
  unfold listHeightLog_2 formHeightLog
  rw [listHeightEqFormHeight]

theorem consSingleIdentity {n : ℕ} (α : Fin n → F) (i₀ : Fin n) :
    consSingle_2 α (succInProof_6 i₀ i₀) = α := by
  simp [consSingle_2, succInProof_6]

theorem singleIdentity_145 {n : ℕ} (α : Fin n → F) {i₀ i : Fin n} (h : i ≠ i₀) :
    consSingle_2 α (succInProof_6 i₀ i) = Pi.single i 1 := by
  simp [consSingle_2, succInProof_6, h]

theorem linearIndependentGt_16 {n : ℕ} (α : Fin n → F) (i₀ : Fin n) (h : α i₀ ≠ 0) :
    LinearIndependent F (fun i => consSingle_2 α (succInProof_6 i₀ i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have key : ∀ k, ∑ i, c i * consSingle_2 α (succInProof_6 i₀ i) k = 0 := by
    intro k
    have hk := congrFun hc k
    rw [Finset.sum_apply] at hk
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hk
  have hc0 : c i₀ = 0 := by
    have h1 := key i₀
    have hs : ∑ i, c i * consSingle_2 α (succInProof_6 i₀ i) i₀ = c i₀ * α i₀ := by
      rw [Finset.sum_eq_single i₀, consSingleIdentity]
      · intro i _ hi
        rw [singleIdentity_145 α hi, Pi.single_apply, if_neg (Ne.symm hi), mul_zero]
      · intro hn; exact absurd (Finset.mem_univ i₀) hn
    rw [hs] at h1
    exact (mul_eq_zero.mp h1).resolve_right h
  intro i
  by_cases hi : i = i₀
  · rw [hi]; exact hc0
  · have h1 := key i
    have hs : ∑ k, c k * consSingle_2 α (succInProof_6 i₀ k) i = c i := by
      rw [Finset.sum_eq_single i, singleIdentity_145 α hi, Pi.single_apply, if_pos rfl,
        mul_one]
      · intro k _ hk
        by_cases hk0Impl : k = i₀
        · rw [hk0Impl, hc0, zero_mul]
        · rw [singleIdentity_145 α hk0Impl, Pi.single_apply, if_neg (Ne.symm hk), mul_zero]
      · intro hn; exact absurd (Finset.mem_univ i) hn
    rw [hs] at h1
    exact h1

theorem mulIdentity_1341 (σ : F →+* ℂ) {n : ℕ} (i : Fin n) (x : Fin n → ℤ) :
    ∑ j, σ ((Pi.single i 1 : Fin n → F) j) * (x j : ℂ) = x i := by
  classical
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_apply, if_neg hj, map_zero, zero_mul]
  · intro hn; exact absurd (Finset.mem_univ i) hn

theorem unfoldLeCiSupLe_2 {n : ℕ} (x : Fin n → ℤ) (i : Fin n) : |(x i : ℝ)| ≤ arithmeticRoth_4 x := by
  unfold arithmeticRoth_4
  exact le_ciSup (Set.finite_range fun k => |(x k : ℝ)|).bddAbove i

theorem sumBound_213 {n : ℕ} (α : Fin n → F) (i₀ : Fin n) (σ : F →+* ℂ) (x : Fin n → ℤ) :
    ∏ i : Fin n, ‖∑ j : Fin n, σ (consSingle_2 α (succInProof_6 i₀ i) j) * (x j : ℂ)‖ ≤
      ‖∑ j, σ (α j) * (x j : ℂ)‖ * arithmeticRoth_4 x ^ (n - 1) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  simp only [consSingleIdentity]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i ∈ Finset.univ.erase i₀, ‖∑ j : Fin n, σ (consSingle_2 α (succInProof_6 i₀ i) j) * (x j : ℂ)‖
      ≤ ∏ _i ∈ Finset.univ.erase i₀, arithmeticRoth_4 x := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i hi => ?_)
        rw [singleIdentity_145 α (Finset.ne_of_mem_erase hi), mulIdentity_1341,
          Complex.norm_intCast]
        exact unfoldLeCiSupLe_2 x i
    _ = arithmeticRoth_4 x ^ (n - 1) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin]

theorem unfoldEqSumBound : NumberFieldLinearIndependent_6 := fun _ _ _ _ α i₀ h =>
  ⟨linearIndependentGt_16 α i₀ h, unfoldEqInProof_33 α, fun σ x => sumBound_213 α i₀ σ x⟩

end Arithmetic.Roth.Subspace

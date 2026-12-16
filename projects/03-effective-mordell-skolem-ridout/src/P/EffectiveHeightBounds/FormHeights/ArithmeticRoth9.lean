module
public import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth5

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

private theorem mIdentity_57 {ι : Type} [Finite ι] {g : ι → ℝ} {M : ℝ} (hle : ∀ i, g i ≤ M)
    (i₀ : ι) (h : g i₀ = M) : ⨆ i, g i = M := by
  haveI : Nonempty ι := ⟨i₀⟩
  refine le_antisymm (ciSup_le hle) ?_
  rw [← h]
  exact Finite.le_ciSup_of_le i₀ le_rfl

variable {K : Type} [Field K]

private theorem maxIdentity_114 (f : K → ℝ) (k : ℕ) (α : K) (h1 : f 1 = 1)
    (hp : ∀ j : ℕ, f (α ^ j) = f α ^ j) (h0 : 0 ≤ f α) :
    ⨆ i : Fin (k + 1 + 1), f ((Fin.cons 1 (arithmeticRoth_66 k α) : Fin (k + 1 + 1) → K) i) = max (f α) 1 ^ k := by
  have hM : 1 ≤ max (f α) 1 := le_max_right _ _
  have hle : ∀ i : Fin (k + 1 + 1), f ((Fin.cons 1 (arithmeticRoth_66 k α) : Fin (k + 1 + 1) → K) i) ≤ max (f α) 1 ^ k := by
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, h1]
      exact one_le_pow₀ hM
    | succ j =>
      rw [Fin.cons_succ]
      show f (α ^ (j : ℕ)) ≤ _
      rw [hp]
      calc f α ^ (j : ℕ) ≤ max (f α) 1 ^ (j : ℕ) := pow_le_pow_left₀ h0 (le_max_left _ _) _
        _ ≤ max (f α) 1 ^ k := pow_le_pow_right₀ hM (Nat.lt_succ_iff.mp j.isLt)
  rcases le_total (f α) 1 with hα | hα
  · refine mIdentity_57 hle 0 ?_
    rw [Fin.cons_zero, h1, max_eq_right hα, one_pow]
  · refine mIdentity_57 hle (Fin.last k).succ ?_
    rw [Fin.cons_succ]
    show f (α ^ ((Fin.last k : Fin (k + 1)) : ℕ)) = _
    rw [Fin.val_last, hp, max_eq_left hα]

private theorem maxIdentity_225 (f : K → ℝ) (α : K) (h1 : f 1 = 1) :
    ⨆ i : Fin (1 + 1), f ((Fin.cons 1 ![α] : Fin (1 + 1) → K) i) = max (f α) 1 := by
  have hle : ∀ i : Fin (1 + 1), f ((Fin.cons 1 ![α] : Fin (1 + 1) → K) i) ≤ max (f α) 1 := by
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, h1]
      exact le_max_right _ _
    | succ j =>
      rw [Fin.cons_succ, Subsingleton.elim j 0]
      exact le_max_left _ _
  rcases le_total (f α) 1 with hα | hα
  · refine mIdentity_57 hle 0 ?_
    rw [Fin.cons_zero, h1, max_eq_right hα]
  · refine mIdentity_57 hle (0 : Fin 1).succ ?_
    rw [Fin.cons_succ, max_eq_left hα]
    rfl

private theorem nonarchAbsValMax [NumberField K] (α : K) :
    (fun v : FinitePlace K => max (v α) 1).HasFiniteMulSupport := by
  rcases eq_or_ne α 0 with h0 | h0
  · simp only [h0, map_zero, max_eq_right (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Function.hasFiniteMulSupport_one
  · exact (FinitePlace.hasFiniteMulSupport h0).max Function.hasFiniteMulSupport_one

theorem relativeLogHeightCons_7 [NumberField K] (k : ℕ) (α : K) :
    relativeLogHeight (Fin.cons 1 (arithmeticRoth_66 k α) : Fin (k + 1 + 1) → K) = relativeLogHeight (Fin.cons 1 ![α] : Fin (1 + 1) → K) ^ k := by
  have hI : ∀ w : InfinitePlace K,
      infiniteNorm w (Fin.cons 1 (arithmeticRoth_66 k α) : Fin (k + 1 + 1) → K) = max (w α) 1 ^ k := fun w =>
    maxIdentity_114 w k α (map_one w) (map_pow w α) (apply_nonneg w α)
  have hI1 : ∀ w : InfinitePlace K, infiniteNorm w (Fin.cons 1 ![α] : Fin (1 + 1) → K) = max (w α) 1 := fun w =>
    maxIdentity_225 w α (map_one w)
  have hF : ∀ v : FinitePlace K,
      finiteNorm v (Fin.cons 1 (arithmeticRoth_66 k α) : Fin (k + 1 + 1) → K) = max (v α) 1 ^ k := fun v =>
    maxIdentity_114 v k α (map_one v) (map_pow v α) (apply_nonneg v α)
  have hF1Impl : ∀ v : FinitePlace K, finiteNorm v (Fin.cons 1 ![α] : Fin (1 + 1) → K) = max (v α) 1 := fun v =>
    maxIdentity_225 v α (map_one v)
  unfold relativeLogHeight
  simp only [hI, hI1, hF, hF1Impl]
  rw [mul_pow, finprod_pow (nonarchAbsValMax α), ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun w _ => ?_
  ring

theorem formHeightIdentity_5 [NumberField K] (k : ℕ) (α : K) : formHeight (arithmeticRoth_66 k α) = k * formHeight ![α] := by
  unfold formHeight affineHeight
  rw [relativeLogHeightCons_7, Real.log_pow]
  ring

theorem arithmeticRoth_95 : NumberFieldFormHeightCondition_11 := fun _ _ _ k α => (formHeightIdentity_5 k α).le

end Arithmetic.Roth.Subspace

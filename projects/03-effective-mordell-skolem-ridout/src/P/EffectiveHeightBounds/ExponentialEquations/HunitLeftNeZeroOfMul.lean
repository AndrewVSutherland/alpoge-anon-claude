module
public import P.EffectiveHeightBounds.ExponentialEquations.DisjointConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem affineHeightEqHeight {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    affineHeight x = Height.logHeight x / (Module.finrank ℚ K : ℝ) := by
  rw [affineHeight, relativeLogHeight, Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rfl

private theorem formHeightHeight {n : ℕ} (l : Fin n → K) :
    formHeight l = Height.logHeight (Fin.cons 1 l : Fin (n + 1) → K) / (Module.finrank ℚ K : ℝ) :=
  affineHeightEqHeight _ fun h => one_ne_zero (congrFun h 0)

private theorem formHeightNonneg {n : ℕ} (l : Fin n → K) : 0 ≤ formHeight l := by
  rw [formHeightHeight]
  exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

private theorem formHeightEqHeight (t : K) :
    formHeight ![t] = Height.logHeight₁ t / (Module.finrank ℚ K : ℝ) := by
  have h : (Fin.cons 1 ![t] : Fin 2 → K) = ![1, t] := rfl
  rw [formHeightHeight, h, Height.logHeight_swap, ← Height.logHeight₁_eq_logHeight]

private theorem formHeightBound_5 {m : ℕ} (x : Fin m → K) (i : Fin m) :
    formHeight ![x i] ≤ formHeight x := by
  rw [formHeightHeight, formHeightHeight]
  have h : (Fin.cons 1 ![x i] : Fin 2 → K) =
      (Fin.cons 1 x : Fin (m + 1) → K) ∘ ![0, i.succ] := by
    funext p
    fin_cases p <;> rfl
  rw [h]
  gcongr
  exact Height.logHeight_comp_le _ _

private theorem formHeightBound_3 {m : ℕ} (t : Fin m → K) : formHeight t ≤ ∑ i, formHeight ![t i] := by
  simp only [formHeightHeight]
  rw [← Finset.sum_div]
  gcongr
  let y : Fin m → Fin 2 → K := fun i => ![1, t i]
  have hy : ∀ i, y i ≠ 0 := fun i h => one_ne_zero (congrFun h 0)
  have key := Height.logHeight_fun_prod_eq hy
  let g : Fin (m + 1) → Fin m → Fin 2 :=
    Fin.cons (fun _ => 0) fun i k => if k = i then 1 else 0
  have hcomp : (Fin.cons 1 t : Fin (m + 1) → K) =
      (fun I : Fin m → Fin 2 => ∏ a, y a (I a)) ∘ g := by
    funext p
    refine Fin.cases ?_ (fun i => ?_) p
    · simp [g, y]
    · simp only [Function.comp_apply, g, Fin.cons_succ]
      rw [Finset.prod_eq_single i (fun k _ hk => by simp [y, hk]) (by simp)]
      simp [y]
  have hsum : ∑ i, Height.logHeight (Fin.cons 1 ![t i] : Fin 2 → K) =
      ∑ a, Height.logHeight (y a) := rfl
  rw [hsum, ← key, hcomp]
  exact Height.logHeight_comp_le _ _

private theorem logNonneg : 0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast h

private theorem logNonneg_31 (T : Finset (FinitePlace K)) : 0 ≤ Real.log (idealAbsNorm T) := by
  unfold idealAbsNorm
  rw [← Nat.cast_prod]
  exact Real.log_natCast_nonneg _

theorem hunitLeftNeZeroOfMul (A : ℕ → ℕ → ℕ) : ComputableConditionCondition_4 A := by
  intro hA K _ _ d hd T r a x I j₀ hMulLeAdd hx₀ hunit hminImpl j hj
  obtain ⟨-, hNeInProof, hsum, hsub⟩ := hminImpl
  have ha₀ : a j₀ ≠ 0 := left_ne_zero_of_mul (hNeInProof j₀ hMulLeAdd)
  have hL1Impl : 0 ≤ Real.log |(discr K : ℝ)| := logNonneg
  have hL2 : 0 ≤ Real.log (idealAbsNorm T) := logNonneg_31 T
  have hS : 0 ≤ ∑ j' ∈ I, formHeight ![a j' / a j₀] :=
    Finset.sum_nonneg fun _ _ => formHeightNonneg _
  have hA0Impl : (0 : ℝ) ≤ (A (I.card - 1) d : ℝ) := Nat.cast_nonneg _
  by_cases hjj : j = j₀
  · subst hjj
    rw [hx₀, formHeightEqHeight, Height.logHeight₁_one, zero_div]
    exact mul_nonneg hA0Impl (by linarith)
  have hjm : j ∈ I.erase j₀ := Finset.mem_erase.2 ⟨hjj, hj⟩
  set m := I.card - 1
  have hcmImpl : (I.erase j₀).card = m := Finset.card_erase_of_mem hMulLeAdd
  let e : Fin m ≃ ↥(I.erase j₀) := ((I.erase j₀).equivFinOfCardEq hcmImpl).symm
  have hreImpl : ∀ {M : Type} [AddCommMonoid M] (g : Fin r → M),
      ∑ i, g (e i) = ∑ j ∈ I.erase j₀, g j := fun g => by
    rw [← Finset.sum_coe_sort (I.erase j₀)]
    exact e.sum_comp (fun j => g j)
  let a' : Fin m → K := fun i => -(a (e i) / a j₀)
  let x' : Fin m → K := fun i => x (e i)
  have hPowerSeriesDistinct : ∀ i, FinitePlaceCondition T (x' i) :=
    fun i => hunit _ (Finset.mem_of_mem_erase (e i).2)
  have hUnivEqMul : ∑ j ∈ I.erase j₀, a j * x j = -a j₀ := by
    have h := Finset.add_sum_erase I (fun j => a j * x j) hMulLeAdd
    rw [hsum, hx₀, mul_one] at h
    linear_combination h
  have heq : ∑ i, a' i * x' i = 1 := by
    calc ∑ i, a' i * x' i = ∑ j ∈ I.erase j₀, -(a j / a j₀) * x j :=
          hreImpl fun j => -(a j / a j₀) * x j
      _ = -(∑ j ∈ I.erase j₀, a j * x j) / a j₀ := by
          rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 1 := by rw [hUnivEqMul, neg_neg, div_self ha₀]
  have hValuationLeOne : ∀ J : Finset (Fin m), J.Nonempty → ∑ i ∈ J, a' i * x' i ≠ 0 := by
    intro J hJImpl
    let f : Fin m ↪ Fin r := e.toEmbedding.trans (Function.Embedding.subtype _)
    have hsub1Impl : J.map f ⊆ I.erase j₀ := by
      intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hy
      exact (e i).2
    have hne' := hsub _ (hsub1Impl.trans_ssubset (Finset.erase_ssubset hMulLeAdd)) (hJImpl.map)
    rw [Finset.sum_map] at hne'
    have h : ∑ i ∈ J, a' i * x' i = -(∑ i ∈ J, a (f i) * x (f i)) / a j₀ := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by simp only [a', x', f]; simp; ring
    rw [h]
    exact div_ne_zero (neg_ne_zero.2 hne') ha₀
  have hB := hA m d K hd T a' x' hPowerSeriesDistinct heq hValuationLeOne
  have ha' : formHeight a' ≤ ∑ j' ∈ I, formHeight ![a j' / a j₀] := by
    calc formHeight a' ≤ ∑ i, formHeight ![a' i] := formHeightBound_3 a'
      _ = ∑ i, formHeight ![a (e i) / a j₀] := Finset.sum_congr rfl fun i _ => by
          simp only [a', formHeightEqHeight, Height.logHeight₁_neg]
      _ = ∑ j ∈ I.erase j₀, formHeight ![a j / a j₀] := hreImpl fun j => formHeight ![a j / a j₀]
      _ ≤ ∑ j' ∈ I, formHeight ![a j' / a j₀] :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ => formHeightNonneg _
  have hxj : x' (e.symm ⟨j, hjm⟩) = x j := by simp [x']
  calc formHeight ![x j] ≤ formHeight x' := hxj ▸ formHeightBound_5 x' (e.symm ⟨j, hjm⟩)
    _ ≤ (A m d : ℝ) * (1 + formHeight a' + Real.log |(discr K : ℝ)| + Real.log (idealAbsNorm T)) := hB
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hA0Impl

end Arithmetic.Roth.Subspace

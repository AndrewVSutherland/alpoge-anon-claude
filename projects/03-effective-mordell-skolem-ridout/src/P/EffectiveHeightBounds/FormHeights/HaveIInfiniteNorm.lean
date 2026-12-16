module
public import P.EffectiveHeightBounds.FormHeights.RangeSupAlgebraMap
public import P.EffectiveHeightBounds.KappaConstants.InfinitePlaceLeFinrank

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

variable {K : Type} [Field K] [NumberField K]

theorem linearIndependentGt_9 (m : ℕ) (k : Fin (m + 1)) :
    LinearIndependent K fun i => succInProof (K := K) m (k.succAbove i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨G, hEBound_2, hMvPolynomialEqZero⟩ : ∃ G : Fin (m + 1) → K, G k = 0 ∧ ∀ i, G (k.succAbove i) = g i :=
    ⟨Fin.insertNth k 0 g, Fin.insertNth_apply_same _ _ _, Fin.insertNth_apply_succAbove _ _ _⟩
  have hsum : ∑ r, G r • succInProof (K := K) m r = 0 := by
    rw [Fin.sum_univ_succAbove _ k, hEBound_2, zero_smul, zero_add]
    simpa only [hMvPolynomialEqZero] using hg
  have hcoord : ∀ j : Fin m, G 0 + G j.succ = 0 := by
    intro j
    have h := congrFun hsum j
    simpa [Finset.sum_apply, succInProof, Fin.sum_univ_succ, Fin.succ_ne_zero, Fin.succ_inj] using h
  have h0 : G 0 = 0 := by
    by_cases hk : k = 0
    · exact hk ▸ hEBound_2
    · obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr hk
      have := hcoord s
      rw [hEBound_2, add_zero] at this
      exact this
  have hG : ∀ r, G r = 0 := by
    intro r
    refine Fin.cases h0 (fun j => ?_) r
    have := hcoord j
    rw [h0, zero_add] at this
    exact this
  intro i
  rw [← hMvPolynomialEqZero i]
  exact hG _

theorem sumIdentity_314 {m : ℕ} (y : Fin m → K) : succInProof m 0 ⬝ᵥ y = ∑ l, y l := by
  simp [dotProduct, succInProof]

theorem succIdentity_14 {m : ℕ} (y : Fin m → K) (j : Fin m) :
    succInProof m j.succ ⬝ᵥ y = y j := by
  simp [dotProduct, succInProof, Fin.succ_ne_zero, Fin.succ_inj]

theorem succAboveEqSucc {m : ℕ} (F : Fin (m + 1) → ℝ) (p : Fin (m + 1)) :
    ∑ i : Fin m, F (p.succAbove i) = ∑ j : Fin m, F j.succ + (F 0 - F p) := by
  have h1 := Fin.sum_univ_succAbove F p
  have h2 := Fin.sum_univ_succ F
  linarith

theorem infinitePlaceEqLog_2 {m : ℕ} (y : Fin m → K) (hy : ∀ l, y l ≠ 0)
    (T : Finset (FinitePlace K)) (hT : ∀ v : FinitePlace K, (∃ l l', v (y l) ≠ v (y l')) → v ∈ T)
    (hm : 0 < m) :
    (∑ w : InfinitePlace K, ∑ j : Fin m, (w.mult : ℝ) * Real.log (infiniteNorm w y / w (y j))) +
      ∑ v ∈ T, ∑ j : Fin m, Real.log (finiteNorm v y / v (y j)) = m * Real.log (relativeLogHeight y) := by
  classical
  let U : Finset (FinitePlace K) := T ∪ Finset.univ.biUnion fun l =>
    (show (Function.mulSupport fun v : FinitePlace K => v (y l)).Finite from
      FinitePlace.hasFiniteMulSupport (hy l)).toFinset
  have hTU : T ⊆ U := Finset.subset_union_left
  have hU : ∀ l, ∀ v, v ∉ U → v (y l) = 1 := by
    intro l v hvImpl
    by_contra h
    exact hvImpl (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, by simpa using h⟩))
  have hy0 : y ≠ 0 := fun h => hy ⟨0, hm⟩ (congrFun h _)
  have hI : ∀ w : InfinitePlace K, 0 < infiniteNorm w y := fun w =>
    (InfinitePlace.pos_iff.mpr (hy ⟨0, hm⟩)).trans_le
      (le_ciSup (Finite.bddAbove_range (fun i => w (y i))) ⟨0, hm⟩)
  have hF : ∀ v : FinitePlace K, 0 < finiteNorm v y := fun v =>
    (FinitePlace.pos_iff.mpr (hy ⟨0, hm⟩)).trans_le
      (le_ciSup (Finite.bddAbove_range (fun i => v (y i))) ⟨0, hm⟩)
  have honeImpl : ∀ v, v ∉ U → finiteNorm v y = 1 := fun v hvImpl =>
    finiteNormEqOne hy0 v fun i _ => hU i v hvImpl
  have hoff : ∀ v, v ∉ T → ∀ j, finiteNorm v y = v (y j) := by
    intro v hvImpl j
    have heq : ∀ l, v (y l) = v (y j) := fun l => by
      by_contra h
      exact hvImpl (hT v ⟨l, j, h⟩)
    haveI : Nonempty (Fin m) := ⟨j⟩
    unfold finiteNorm
    simp only [heq]
    exact ciSup_const
  have hsplit : ∀ f : FinitePlace K → ℝ, ∑ v ∈ U, f v = ∑ v ∈ U \ T, f v + ∑ v ∈ T, f v :=
    fun f => (Finset.sum_sdiff hTU).symm
  have hR := logEqInfinitePlace_2 y U hI hF honeImpl
  have hj : ∀ j, (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w y / w (y j))) +
      ∑ v ∈ T, Real.log (finiteNorm v y / v (y j)) = Real.log (relativeLogHeight y) := by
    intro j
    have hP := infinitePlaceEqZero_5 (hy j) U (fun v hvImpl => hU j v hvImpl)
    have hLogIdentity_395 : ∑ v ∈ U \ T, Real.log (finiteNorm v y) = ∑ v ∈ U \ T, Real.log (v (y j)) :=
      Finset.sum_congr rfl fun v hvImpl => by rw [hoff v (Finset.mem_sdiff.mp hvImpl).2 j]
    have e1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w y / w (y j)) =
        ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w y) -
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (y j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by
        rw [Real.log_div (hI w).ne' (InfinitePlace.pos_iff.mpr (hy j)).ne', mul_sub]
    have e2 : ∑ v ∈ T, Real.log (finiteNorm v y / v (y j)) =
        ∑ v ∈ T, Real.log (finiteNorm v y) - ∑ v ∈ T, Real.log (v (y j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ =>
        Real.log_div (hF v).ne' (FinitePlace.pos_iff.mpr (hy j)).ne'
    rw [hsplit] at hP
    rw [hR, hsplit, hLogIdentity_395, e1, e2]
    linarith
  have c1 : (∑ w : InfinitePlace K, ∑ j : Fin m, (w.mult : ℝ) * Real.log (infiniteNorm w y / w (y j))) =
      ∑ j : Fin m, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w y / w (y j)) :=
    Finset.sum_comm
  have c2 : (∑ v ∈ T, ∑ j : Fin m, Real.log (finiteNorm v y / v (y j))) =
      ∑ j : Fin m, ∑ v ∈ T, Real.log (finiteNorm v y / v (y j)) :=
    Finset.sum_comm
  rw [c1, c2, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => hj j]
  simp

theorem haveIInfiniteNorm : NumberFieldFinitePlaceCondition_32 := by
  intro K _ _ m hm y hy hu T hT w
  classical
  have hm0 : 0 < m := by omega
  haveI : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  obtain ⟨l₀, hl₀⟩ : ∃ l, w (y l) = infiniteNorm w y := exists_eq_ciSup_of_finite
  refine ⟨fun w' => (if w' = w then l₀.succ else 0 : Fin (m + 1)).succAbove,
    fun _ => (0 : Fin (m + 1)).succAbove,
    ⟨fun w' => linearIndependentGt_9 m _,
      fun _ _ => linearIndependentGt_9 m 0⟩, ?_⟩
  have hinf : ∀ w' : InfinitePlace K, ∑ i : Fin m, (w'.mult : ℝ) * Real.log (infiniteNorm w' y /
      w' (succInProof m ((if w' = w then l₀.succ else 0 : Fin (m + 1)).succAbove i) ⬝ᵥ y)) =
      ∑ j : Fin m, (w'.mult : ℝ) * Real.log (infiniteNorm w' y / w' (y j)) +
        if w' = w then (w.mult : ℝ) * Real.log (infiniteNorm w y / w (∑ l, y l)) else 0 := by
    intro w'
    have h := succAboveEqSucc
      (fun r => (w'.mult : ℝ) * Real.log (infiniteNorm w' y / w' (succInProof m r ⬝ᵥ y)))
      (if w' = w then l₀.succ else 0)
    rw [h]
    simp only [succIdentity_14, sumIdentity_314]
    by_cases hw : w' = w
    · rw [if_pos hw, if_pos hw, hw, succIdentity_14, ← hl₀,
        div_self ((InfinitePlace.pos_iff (w := w)).mpr (hy l₀)).ne', Real.log_one, mul_zero, sub_zero]
    · rw [if_neg hw, if_neg hw, sumIdentity_314, sub_self]
  have hfin : ∀ v : FinitePlace K, ∑ i : Fin m,
      Real.log (finiteNorm v y / v (succInProof m ((0 : Fin (m + 1)).succAbove i) ⬝ᵥ y)) =
      ∑ j : Fin m, Real.log (finiteNorm v y / v (y j)) := by
    intro v
    simp only [Fin.succAbove_zero_apply, succIdentity_14]
  have key := infinitePlaceEqLog_2 y hy T hT hm0
  unfold infinitePlaceMult_4 affineHeight
  simp only [hinf, hfin]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ w), add_right_comm, key]
  apply le_of_eq
  ring

end Arithmetic.Roth.Subspace

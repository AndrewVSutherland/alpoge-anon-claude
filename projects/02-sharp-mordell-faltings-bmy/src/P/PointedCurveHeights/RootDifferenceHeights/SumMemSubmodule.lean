import P.PointedCurveHeights.RootDifferenceHeights.FinitePlaceDiscr

noncomputable section

namespace Arithmetic.MilnorWood.CurvesImpl

open NumberField Height Module Polynomial
open CoversAndRothBounds
open Arithmetic.MilnorWood.CoversAndRothBounds

namespace oneBoundSubset

variable {E : Type} [Field E] [NumberField E] {d : ℕ} {α : Fin d → E}

def supportLeLog (α : Fin d → E) : Set (FinitePlace E) :=
  ⋃ p : Fin d × Fin d, {w | p.1 ≠ p.2 ∧ w (α p.1 - α p.2) ≠ 1}

lemma heightOneSpectrumDistinct_4 (hα : Function.Injective α) : (supportLeLog α).Finite := by
  refine Set.finite_iUnion fun p => ?_
  by_cases h : p.1 = p.2
  · simp [h]
  · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr (hα.ne h))) ?_
    intro w hw
    exact Function.mem_mulSupport.mpr hw.2

lemma subEqOne_17 {w : FinitePlace E} (hw : w ∉ supportLeLog α) {a b : Fin d} (hab : a ≠ b) :
    w (α a - α b) = 1 := by
  by_contra h
  exact hw (Set.mem_iUnion.mpr ⟨(a, b), hab, h⟩)

lemma subLeOne_4 {w : FinitePlace E} (hw : w ∉ supportLeLog α) (a b : Fin d) :
    w (α a - α b) ≤ 1 := by
  by_cases h : a = b
  · simp [h]
  · exact (subEqOne_17 hw h).le

def factorialBound (α : Fin d → E) (w : FinitePlace E) : ℝ := ⨆ p : Fin d × Fin d, w (α p.1 - α p.2)

def sumMemSubmodule_2 (α : Fin d → E) (w : FinitePlace E) (i : Fin d) : ℝ :=
  ⨆ p : {j // j ≠ i} × {j // j ≠ i}, w (α p.1.1 - α p.2.1)

lemma algebraMapEqMatrixDependent (hd : 3 ≤ d) (i : Fin d) :
    ∃ j k : Fin d, j ≠ k ∧ j ≠ i ∧ k ≠ i := by
  have : 1 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp this
  exact ⟨j, k, hjk, Finset.ne_of_mem_erase hj, Finset.ne_of_mem_erase hk⟩

lemma subLeFactorialBound (α : Fin d → E) (w : FinitePlace E) (a b : Fin d) : w (α a - α b) ≤ factorialBound α w :=
  le_ciSup (f := fun p : Fin d × Fin d => w (α p.1 - α p.2)) (Finite.bddAbove_range _) (a, b)

lemma subBound_63 (α : Fin d → E) (w : FinitePlace E) {i j k : Fin d} (hj : j ≠ i) (hk : k ≠ i) :
    w (α j - α k) ≤ sumMemSubmodule_2 α w i :=
  le_ciSup (f := fun p : {j // j ≠ i} × {j // j ≠ i} => w (α p.1.1 - α p.2.1))
    (Finite.bddAbove_range _) (⟨j, hj⟩, ⟨k, hk⟩)

lemma factorialBoundBound_2 (hd : 3 ≤ d) (w : FinitePlace E) (i : Fin d) : sumMemSubmodule_2 α w i ≤ factorialBound α w := by
  obtain ⟨j, k, -, hj, hk⟩ := algebraMapEqMatrixDependent hd i
  have : Nonempty ({j // j ≠ i} × {j // j ≠ i}) := ⟨(⟨j, hj⟩, ⟨k, hk⟩)⟩
  exact ciSup_le fun p => subLeFactorialBound α w _ _

lemma valuePos_198 (hd : 3 ≤ d) (hα : Function.Injective α) (w : FinitePlace E) (i : Fin d) :
    0 < sumMemSubmodule_2 α w i := by
  obtain ⟨j, k, hjk, hj, hk⟩ := algebraMapEqMatrixDependent hd i
  exact (FinitePlace.pos_iff.mpr (sub_ne_zero.mpr (hα.ne hjk))).trans_le (subBound_63 α w hj hk)

lemma factorialBoundPos (hd : 3 ≤ d) (hα : Function.Injective α) (w : FinitePlace E) : 0 < factorialBound α w :=
  (valuePos_198 hd hα w ⟨0, by omega⟩).trans_le (factorialBoundBound_2 hd w _)

lemma existsExistsMinImageUniv_2 (hd : 3 ≤ d) (α : Fin d → E) (w : FinitePlace E) :
    ∃ i, ⨅ j, sumMemSubmodule_2 α w j = sumMemSubmodule_2 α w i := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (sumMemSubmodule_2 α w) Finset.univ_nonempty
  exact ⟨i, le_antisymm (ciInf_le (Finite.bddBelow_range _) i)
    (le_ciInf fun j => hi j (Finset.mem_univ _))⟩

lemma factorialBoundIdentity_6 (hd : 3 ≤ d) (α : Fin d → E) (w : FinitePlace E) :
    ∃ i, openImmersionRestriction α w = factorialBound α w / sumMemSubmodule_2 α w i := by
  obtain ⟨i, hi⟩ := existsExistsMinImageUniv_2 hd α w
  exact ⟨i, by rw [openImmersionRestriction, ← hi]; rfl⟩

lemma oneBound_459 (hd : 3 ≤ d) (hα : Function.Injective α) (w : FinitePlace E) :
    1 ≤ openImmersionRestriction α w := by
  obtain ⟨i, hi⟩ := factorialBoundIdentity_6 hd α w
  rw [hi]
  exact (one_le_div (valuePos_198 hd hα w i)).mpr (factorialBoundBound_2 hd w i)

lemma factorialBoundEqOne (hd : 3 ≤ d) {w : FinitePlace E} (hw : w ∉ supportLeLog α) : factorialBound α w = 1 := by
  have h01Impl : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have : Nonempty (Fin d × Fin d) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  refine le_antisymm (ciSup_le fun p => subLeOne_4 hw _ _) ?_
  exact (subEqOne_17 hw h01Impl).symm.le.trans (subLeFactorialBound α w _ _)

lemma oneIdentity_328 (hd : 3 ≤ d) {w : FinitePlace E} (hw : w ∉ supportLeLog α) (i : Fin d) :
    sumMemSubmodule_2 α w i = 1 := by
  obtain ⟨j, k, hjk, hj, hk⟩ := algebraMapEqMatrixDependent hd i
  have : Nonempty ({j // j ≠ i} × {j // j ≠ i}) := ⟨(⟨j, hj⟩, ⟨k, hk⟩)⟩
  refine le_antisymm (ciSup_le fun p => subLeOne_4 hw _ _) ?_
  exact (subEqOne_17 hw hjk).symm.le.trans (subBound_63 α w hj hk)

lemma oneIdentity_260 (hd : 3 ≤ d) {w : FinitePlace E} (hw : w ∉ supportLeLog α) :
    openImmersionRestriction α w = 1 := by
  obtain ⟨i, hi⟩ := factorialBoundIdentity_6 hd α w
  rw [hi, factorialBoundEqOne hd hw, oneIdentity_328 hd hw, div_one]

lemma finitePlaceBound_3 (hd : 3 ≤ d) (hα : Function.Injective α) {a b : Fin d} (hab : a ≠ b) :
    ∑ᶠ w : FinitePlace E, Real.log (factorialBound α w / w (α a - α b)) ≤ diffHeight α := by
  have hy0 : α a - α b ≠ 0 := sub_ne_zero.mpr (hα.ne hab)
  have hx : (fun p : Fin d × Fin d => α p.1 - α p.2) ≠ 0 := fun h => hy0 (congrFun h (a, b))
  have hwy : ∀ w : FinitePlace E, 0 < w (α a - α b) := fun w => FinitePlace.pos_iff.mpr hy0
  have hq : ∀ w : FinitePlace E, 0 < factorialBound α w / w (α a - α b) :=
    fun w => div_pos (factorialBoundPos hd hα w) (hwy w)
  have hpos : 0 < ∏ᶠ w : FinitePlace E, factorialBound α w / w (α a - α b) :=
    finprod_induction (fun x : ℝ => 0 < x) one_pos (fun _ _ => mul_pos) hq
  have hM : (fun w : FinitePlace E => factorialBound α w).HasFiniteMulSupport := by
    refine Set.Finite.subset (heightOneSpectrumDistinct_4 hα) fun w hw => ?_
    by_contra h
    exact (Function.mem_mulSupport.mp hw) (factorialBoundEqOne hd h)
  have hY : (fun w : FinitePlace E => w (α a - α b)).HasFiniteMulSupport :=
    FinitePlace.hasFiniteMulSupport hy0
  rw [← Real.log_finprod hq, diffHeight, Height.logHeight_eq_log_mulHeight]
  refine Real.log_le_log hpos ?_
  rw [finprod_div_distrib hM hY, NumberField.mulHeight_eq hx]
  have hpf := NumberField.prod_abs_eq_one hy0
  have hB' : 0 ≤ ∏ᶠ w : FinitePlace E, w (α a - α b) := finprod_nonneg fun w => (hwy w).le
  have hMulNonneg_3 : (∏ᶠ w : FinitePlace E, w (α a - α b)) ≠ 0 := by
    intro h; rw [h, mul_zero] at hpf; exact zero_ne_one hpf
  have hB : 0 ≤ ∏ᶠ w : FinitePlace E, factorialBound α w :=
    finprod_nonneg fun w => (factorialBoundPos hd hα w).le
  have hA : (∏ v : InfinitePlace E, v (α a - α b) ^ v.mult) ≤
      ∏ v : InfinitePlace E, (⨆ p : Fin d × Fin d, v (α p.1 - α p.2)) ^ v.mult :=
    Finset.prod_le_prod₀ (fun v _ => pow_nonneg (apply_nonneg _ _) _) fun v _ =>
      pow_le_pow_left₀ (apply_nonneg _ _)
        (le_ciSup (f := fun p : Fin d × Fin d => v (α p.1 - α p.2)) (Finite.bddAbove_range _)
          (a, b)) _
  calc (∏ᶠ w : FinitePlace E, factorialBound α w) / ∏ᶠ w : FinitePlace E, w (α a - α b)
      = (∏ v : InfinitePlace E, v (α a - α b) ^ v.mult) *
          ∏ᶠ w : FinitePlace E, factorialBound α w := by
        rw [div_eq_iff hMulNonneg_3]
        linear_combination (-(∏ᶠ w : FinitePlace E, factorialBound α w)) * hpf
    _ ≤ _ := mul_le_mul_of_nonneg_right hA hB

lemma rangeEqIdeal (hd : 3 ≤ d) (hα : Function.Injective α) :
    (d - 2 : ℝ) * stepBoundInProof_2 α ≤ d * diffHeight α := by
  classical
  set S : Finset (Fin d × Fin d) := (Finset.univ : Finset (Fin d)).offDiag with hS
  set g : FinitePlace E → Fin d × Fin d → ℝ :=
    fun w p => Real.log (factorialBound α w / w (α p.1 - α p.2)) with hg
  have hg0 : ∀ w, w ∉ supportLeLog α → ∀ p, g w p = 0 := by
    intro w hw p
    simp only [hg, factorialBoundEqOne hd hw]
    by_cases h : p.1 = p.2
    · simp [h]
    · simp [subEqOne_17 hw h]
  have hgs : ∀ p ∈ S, (fun w => g w p).HasFiniteSupport := by
    intro p _
    refine Set.Finite.subset (heightOneSpectrumDistinct_4 hα) fun w hw => ?_
    by_contra h
    exact (Function.mem_support.mp hw) (hg0 w h p)
  have h1 : ∑ p ∈ S, ∑ᶠ w, g w p ≤ ∑ p ∈ S, diffHeight α :=
    Finset.sum_le_sum fun p hp => finitePlaceBound_3 hd hα (Finset.mem_offDiag.mp hp).2.2
  rw [← finsum_sum_comm S (fun w p => g w p) hgs, Finset.sum_const, nsmul_eq_mul] at h1
  have hRootsIdentity : (S.card : ℝ) = d * ((d : ℝ) - 1) := by
    rw [hS, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    ring
  have h2 : ∀ w, ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.log (openImmersionRestriction α w) ≤
      ∑ p ∈ S, g w p := by
    intro w
    obtain ⟨i, hi⟩ := factorialBoundIdentity_6 hd α w
    set T : Finset (Fin d × Fin d) := (Finset.univ.erase i).offDiag with hT
    have hTS : T ⊆ S := Finset.offDiag_mono (Finset.erase_subset _ _)
    have hc : (Finset.univ.erase i).card = d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hTcard : (T.card : ℝ) = ((d : ℝ) - 1) * ((d : ℝ) - 2) := by
      rw [hT, Finset.offDiag_card, hc, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ d)]
      push_cast
      ring
    have hle : ∀ p ∈ T, Real.log (openImmersionRestriction α w) ≤ g w p := by
      intro p hp
      obtain ⟨hp1, hp2, coprimeInProof_18⟩ := Finset.mem_offDiag.mp hp
      have hy := FinitePlace.pos_iff (w := w).mpr (sub_ne_zero.mpr (hα.ne coprimeInProof_18))
      rw [hi]
      refine Real.log_le_log (div_pos (factorialBoundPos hd hα w) (valuePos_198 hd hα w i)) ?_
      exact div_le_div_of_nonneg_left (factorialBoundPos hd hα w).le hy
        (subBound_63 α w (Finset.ne_of_mem_erase hp1) (Finset.ne_of_mem_erase hp2))
    have hnn : ∀ p ∈ S, p ∉ T → 0 ≤ g w p := by
      intro p hp _
      have hy := FinitePlace.pos_iff (w := w).mpr
        (sub_ne_zero.mpr (hα.ne (Finset.mem_offDiag.mp hp).2.2))
      exact Real.log_nonneg ((one_le_div hy).mpr (subLeFactorialBound α w _ _))
    calc ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.log (openImmersionRestriction α w)
        = T.card • Real.log (openImmersionRestriction α w) := by rw [nsmul_eq_mul, hTcard]
      _ ≤ ∑ p ∈ T, g w p := Finset.card_nsmul_le_sum T _ _ hle
      _ ≤ ∑ p ∈ S, g w p := Finset.sum_le_sum_of_subset_of_nonneg hTS hnn
  have hL : (fun w => ((d : ℝ) - 1) * ((d : ℝ) - 2) *
      Real.log (openImmersionRestriction α w)).HasFiniteSupport := by
    refine Set.Finite.subset (heightOneSpectrumDistinct_4 hα) fun w hw => ?_
    by_contra h
    exact (Function.mem_support.mp hw) (by rw [oneIdentity_260 hd h, Real.log_one, mul_zero])
  have hR : (fun w => ∑ p ∈ S, g w p).HasFiniteSupport := by
    refine Set.Finite.subset (heightOneSpectrumDistinct_4 hα) fun w hw => ?_
    by_contra h
    exact (Function.mem_support.mp hw) (Finset.sum_eq_zero fun p _ => hg0 w h p)
  have h3 := finsum_le_finsum hL hR h2
  rw [← mul_finsum] at h3
  have hd1Impl : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h4 : ((d : ℝ) - 1) * ((d - 2 : ℝ) * stepBoundInProof_2 α) ≤
      ((d : ℝ) - 1) * (d * diffHeight α) := by
    have := h3.trans h1
    rw [hRootsIdentity] at this
    unfold stepBoundInProof_2
    linarith
  exact le_of_mul_le_mul_left h4 hd1Impl

end oneBoundSubset

theorem oneBoundSubset : NumberFieldInjectiveCondition_2 := by
  intro E _ _ d α hd hα
  refine ⟨fun v => oneBoundSubset.oneBound_459 hd hα v,
    Set.Finite.subset (oneBoundSubset.heightOneSpectrumDistinct_4 hα) fun w hw => ?_,
    oneBoundSubset.rangeEqIdeal hd hα⟩
  by_contra h
  exact hw (oneBoundSubset.oneIdentity_260 hd h)

end Arithmetic.MilnorWood.CurvesImpl

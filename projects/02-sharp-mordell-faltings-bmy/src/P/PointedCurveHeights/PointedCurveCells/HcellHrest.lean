import P.PointedCurveHeights.PointedCurveCells.CellsTrunc

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.PointedCurveCells

variable {R : Type} [CommRing R] {g : ℕ}

private lemma hahnSeriesEqCoeff_7 (k : ℕ) (y : R⸨X⸩) (n : ℤ) :
    (HahnSeries.single (-(k : ℤ)) (1 : R) * y).coeff n = y.coeff (n + k) := by
  have h := HahnSeries.coeff_single_mul_add (r := (1 : R)) (x := y) (a := n + k) (b := -(k : ℤ))
  rwa [show n + k + -(k : ℤ) = n by ring, one_mul] at h

private lemma coeffEqZero_63 {C : MvPolynomialPolynomialConstBallData R g} (hT : C.AnalyticAtSubringCondition) {l : ℕ}
    (hl : l < 2 * g) {n : ℤ} (hn : n < -((2 * g : ℕ) : ℤ)) : (C.f l).coeff n = 0 := by
  have hsum := (hT.low l hl).1
  have hchain := (hT.chain (2 * g) ⟨le_rfl, by omega⟩).1
  have hsplit : (C.f l).coeff n = (C.f (2 * g + 1) + C.f l).coeff n - (C.f (2 * g + 1)).coeff n := by
    rw [HahnSeries.coeff_add]; ring
  rw [hsplit]
  rcases lt_or_eq_of_le (show n ≤ -((2 * g + 1 : ℕ) : ℤ) by push_cast at hn ⊢; omega) with h | h
  · rw [hsum.2 n h, hchain.2 n h, sub_zero]
  · rw [h, hsum.1, hchain.1, sub_self]

private lemma coeffIdentity_381 {C : MvPolynomialPolynomialConstBallData R g} (hT : C.AnalyticAtSubringCondition) (j : ℕ) (n : ℤ) :
    (C.f (2 * g) * C.f j).coeff n = (C.f j).coeff (n + (2 * g : ℕ)) := by
  rw [hT.base.2.2]; exact hahnSeriesEqCoeff_7 _ _ _

private lemma coeffCondition_75 {C : MvPolynomialPolynomialConstBallData R g} (hg : 0 < g) (hT : C.AnalyticAtSubringCondition) :
    ∀ j, 2 * g ≤ j → CoeffCondition_2 j (C.f j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  by_cases hMulLeAdd : j = 2 * g
  · subst hMulLeAdd
    rw [hT.base.2.2]
    refine ⟨by simp, fun n hn => ?_⟩
    rw [HahnSeries.coeff_single]
    split_ifs with h
    · exact absurd h hn.ne
    · rfl
  by_cases hj₁ : j ≤ 4 * g + 1
  · have h := (hT.chain (j - 1) ⟨by omega, by omega⟩).1
    rwa [show j - 1 + 1 = j by omega] at h
  have hAevalIdentity_16 : ∀ l ∈ Finset.range j, ∀ n : ℤ, n ≤ -(j : ℤ) → (C.f l).coeff n = 0 := by
    intro l hl n hn
    rw [Finset.mem_range] at hl
    by_cases hl₂ : l < 2 * g
    · exact coeffEqZero_63 hT hl₂ (by push_cast; omega)
    · exact (ih l hl (by omega)).2 n (by omega)
  have hprev := ih (j - 2 * g) (by omega) (by omega)
  have hcast : ((j - 2 * g : ℕ) : ℤ) = (j : ℤ) - ((2 * g : ℕ) : ℤ) := by push_cast [Nat.cast_sub (show 2 * g ≤ j by omega)]; ring
  rw [hT.high j (by omega)]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum, Finset.sum_eq_zero, sub_zero, coeffIdentity_381 hT,
      show -(j : ℤ) + ((2 * g : ℕ) : ℤ) = -((j - 2 * g : ℕ) : ℤ) by rw [hcast]; ring, hprev.1]
    intro l hl
    rw [HahnSeries.coeff_smul, hAevalIdentity_16 l hl _ le_rfl, smul_zero]
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum, Finset.sum_eq_zero, sub_zero, coeffIdentity_381 hT,
      hprev.2 _ (by rw [hcast]; omega)]
    intro l hl
    rw [HahnSeries.coeff_smul, hAevalIdentity_16 l hl n hn.le, smul_zero]

private lemma mvPolynomialEqZero_12 {C : MvPolynomialPolynomialConstBallData R g} (hg : 0 < g) (hT : C.AnalyticAtSubringCondition) {l : ℕ} {n : ℤ}
    (hl : n < -(l : ℤ)) (h2 : n < -((2 * g : ℕ) : ℤ)) : (C.f l).coeff n = 0 := by
  by_cases hl₂ : l < 2 * g
  · exact coeffEqZero_63 hT hl₂ h2
  · exact (coeffCondition_75 hg hT l (by omega)).2 n hl

private lemma coeffIdentity_322 {C : MvPolynomialPolynomialConstBallData R g} (hg : 0 < g) (hT : C.AnalyticAtSubringCondition)
    (he : ∀ j ≤ 4 * g + 1, ∀ i ≤ 4 * g + 1, j ∉ C.cardLeDistBound → i ∉ C.cardLeDistBound →
      (C.f j).coeff (-(i : ℤ)) = if i = j then 1 else 0) :
    ∀ j ∉ C.cardLeDistBound, ∀ i ∉ C.cardLeDistBound, (C.f j).coeff (-(i : ℤ)) = if i = j then 1 else 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj i hi
  by_cases hj₁ : j ≤ 4 * g + 1
  · by_cases hi₁ : i ≤ 4 * g + 1
    · exact he j hj₁ i hi₁ hj hi
    · rw [ite_eq_right (by omega), mvPolynomialEqZero_12 hg hT (by omega) (by push_cast; omega)]
  have hmonImpl := coeffCondition_75 hg hT j (by omega)
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [ite_eq_right hij.ne, hT.high j (by omega), HahnSeries.coeff_sub, HahnSeries.coeff_sum,
      Finset.sum_eq_single i, HahnSeries.coeff_smul, ih i hij hi i hi, ite_eq_left rfl, smul_eq_mul, mul_one,
      sub_self]
    · intro l hl hli
      by_cases hlg : l ∈ C.cardLeDistBound
      · simp [hT.base.2.1 l hlg]
      · rw [HahnSeries.coeff_smul, ih l (Finset.mem_range.mp hl) hlg i hi, ite_eq_right (Ne.symm hli), smul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr hij) h
  · rw [ite_eq_left rfl, hmonImpl.1]
  · rw [ite_eq_right hij.ne', hmonImpl.2 _ (by omega)]

private lemma monoMemSubmodule {C : MvPolynomialPolynomialConstBallData R g} (hg : 0 < g) (hT : C.AnalyticAtSubringCondition)
    (hrestImpl : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, C.sumMemSubmodule_2 i j = 0) :
    ∀ i j, C.f i * C.f j ∈ Submodule.span R (Set.range C.f) := by
  let V := Submodule.span R (Set.range C.f)
  have hf : ∀ l, C.f l ∈ V := fun l => Submodule.subset_span ⟨l, rfl⟩
  have finsuppSingle_53 : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, C.f i * C.f j ∈ V := by
    intro i hi j hj
    have h := hrestImpl i hi j hj
    rw [MvPolynomialPolynomialConstBallData.sumMemSubmodule_2, sub_eq_zero] at h
    rw [h]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hf l)
  have htwo : ∀ v ∈ V, C.f (2 * g) * v ∈ V := by
    intro v hvImpl
    induction hvImpl using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨j, rfl⟩ := hy
      by_cases hj : j ≤ 4 * g + 1
      · exact finsuppSingle_53 _ (by omega) j hj
      · have h := hT.high (j + 2 * g) (by omega)
        rw [Nat.add_sub_cancel] at h
        rw [← eq_sub_iff_add_eq.mp h]
        exact add_mem (hf _) (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hf l))
    | zero => rw [mul_zero]; exact V.zero_mem
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul a y _ hy =>
      rw [← HahnSeries.C_mul_eq_smul, mul_left_comm, HahnSeries.C_mul_eq_smul]
      exact V.smul_mem a hy
  have fIdentity : ∀ x, (∀ j ≤ 4 * g + 1, x * C.f j ∈ V) → ∀ j, x * C.f j ∈ V := by
    intro x hx j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    by_cases hj : j ≤ 4 * g + 1
    · exact hx j hj
    rw [hT.high j (by omega), mul_sub, Finset.mul_sum, mul_left_comm x]
    refine sub_mem (htwo _ (ih _ (by omega))) (Submodule.sum_mem _ fun l hl => ?_)
    rw [← HahnSeries.C_mul_eq_smul, mul_left_comm, HahnSeries.C_mul_eq_smul]
    exact Submodule.smul_mem _ _ (ih l (Finset.mem_range.mp hl))
  have hlowImpl : ∀ i ≤ 4 * g + 1, ∀ j, C.f i * C.f j ∈ V := fun i hi => fIdentity _ (finsuppSingle_53 i hi)
  intro i
  exact fIdentity _ fun j hj => by rw [mul_comm]; exact hlowImpl j hj i

theorem hcellHrest : CoeffIsAdmissibleCondition := by
  intro R _ g C hg hcell hT he hrestImpl
  exact { card := hcell.1, range := hcell.2, one := hT.base.1, zero := hT.base.2.1,
          mvPolynomialEqCoeff := coeffIdentity_322 hg hT he, mul := monoMemSubmodule hg hT hrestImpl }

end Arithmetic.MilnorWood.GenusImpl.PointedCurveCells

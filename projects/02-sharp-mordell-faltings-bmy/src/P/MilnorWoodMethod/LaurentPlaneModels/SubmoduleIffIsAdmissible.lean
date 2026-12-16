import P.MilnorWoodMethod.LaurentPlaneModels.Isomorphic

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {g : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {C : MvPolynomialPolynomialConstBallData R g}

theorem monoMemSubmodule (hC : C.IsAdmissibleImpl) {x z : R⸨X⸩} (hx : x ∈ Submodule.span R (range C.f))
    (hz : z ∈ Submodule.span R (range C.f)) : x * z ∈ Submodule.span R (range C.f) := by
  induction hx, hz using Submodule.span_induction₂ with
  | mem_mem x z hx hz =>
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hz
    exact hC.mul i j
  | zero_left => rw [zero_mul]; exact Submodule.zero_mem _
  | zero_right => rw [mul_zero]; exact Submodule.zero_mem _
  | add_left x x' z _ _ _ h h' => rw [add_mul]; exact Submodule.add_mem _ h h'
  | add_right x z z' _ _ _ h h' => rw [mul_add]; exact Submodule.add_mem _ h h'
  | smul_left r x z _ _ h => rw [mulIdentity_302]; exact Submodule.smul_mem _ _ h
  | smul_right r x z _ _ h => rw [mulIdentity_579]; exact Submodule.smul_mem _ _ h

theorem submoduleIff_30 (hC : C.IsAdmissibleImpl) (y : R⸨X⸩) : y ∈ C.ring ↔ y ∈ Submodule.span R (range C.f) := by
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · induction hy using Algebra.adjoin_induction with
    | mem x hx => exact Submodule.subset_span hx
    | algebraMap r =>
      rw [← mul_one (algebraMap R _ r), algebraMapIdentity_72, ← hC.one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    | add x z _ _ hx hz => exact Submodule.add_mem _ hx hz
    | mul x z _ _ hx hz => exact monoMemSubmodule hC hx hz
  · induction hy using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | zero => exact C.ring.zero_mem
    | add x z _ _ hx hz => exact C.ring.add_mem hx hz
    | smul r x _ hx => exact cardEqPow r hx

theorem yEqRange_5 (hC : C.IsAdmissibleImpl) {y : R⸨X⸩} (hy : y ∈ Submodule.span R (range C.f)) :
    ∀ᶠ N in atTop, y = ∑ j ∈ Finset.range N, y.coeff (-(j : ℤ)) • C.f j := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    by_cases hi : i ∈ C.cardLeDistBound
    · simp [hC.zero i hi]
    · filter_upwards [eventually_gt_atTop i] with N hN
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hN), hC.mvPolynomialEqCoeff i hi i hi, ite_eq_left rfl, one_smul]
      intro j _ hNeInProof
      by_cases hj : j ∈ C.cardLeDistBound
      · rw [hC.zero j hj, smul_zero]
      · rw [hC.mvPolynomialEqCoeff i hi j hj, ite_eq_right hNeInProof, zero_smul]
  | zero => simp
  | add x z _ _ hx hz =>
    filter_upwards [hx, hz] with N hx hz
    simp only [HahnSeries.coeff_add, add_smul, Finset.sum_add_distrib, ← hx, ← hz]
  | smul r x _ hx =>
    filter_upwards [hx] with N hx
    simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, ← hx]

theorem yEqRange_3 (hC : C.IsAdmissibleImpl) {y : R⸨X⸩} (hy : y ∈ C.ring) {m : ℕ} (hm : AbsoluteValueMvPolynomialCondition m y) :
    y = ∑ j ∈ Finset.range (m + 1), y.coeff (-(j : ℤ)) • C.f j := by
  obtain ⟨N, h, hN⟩ := ((yEqRange_5 hC ((submoduleIff_30 hC y).1 hy)).and
    (eventually_ge_atTop (m + 1))).exists
  refine h.trans (Finset.sum_subset (Finset.range_mono hN) fun j _ hj => ?_).symm
  rw [hm _ (by have := Finset.mem_range.not.1 hj; omega), zero_smul]

theorem coeffEqZero_14 (hC : C.IsAdmissibleImpl) (j : ℕ) (n : ℤ) (hj : n < -(j : ℤ)) (hg : n ≤ -(2 * g : ℕ)) :
    (C.f j).coeff n = 0 := by
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
  obtain rfl : n = -(i : ℤ) := by omega
  by_cases h : j ∈ C.cardLeDistBound
  · rw [hC.zero j h, HahnSeries.coeff_zero]
  · rw [hC.mvPolynomialEqCoeff j h i fun h' => by have := (hC.range i h').2; omega, ite_eq_right (by omega)]

theorem coeffConditionIffShift (hC : C.IsAdmissibleImpl) {k : ℕ} (hk : 2 * g ≤ k) (y : R⸨X⸩) :
    (y ∈ C.ring ∧ CoeffCondition_2 k y) ↔ ∃ a, y = shift C k a := by
  have hf : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  refine ⟨fun ⟨hy, hm⟩ => ⟨fun j => y.coeff (-(j : ℕ)), ?_⟩, ?_⟩
  · refine (yEqRange_3 hC hy hm.arithmeticInProof_124).trans ?_
    rw [Finset.sum_range_succ, hm.1, one_smul, add_comm, Finset.sum_range]
    rfl
  · rintro ⟨a, rfl⟩
    have hk' : k ∉ C.cardLeDistBound := fun h => by have := (hC.range k h).2; omega
    refine ⟨C.ring.add_mem (hf k) (C.ring.sum_mem fun j _ => cardEqPow _ (hf j)), CoeffCondition_2.coeffCondition_15
      ⟨by rw [hC.mvPolynomialEqCoeff k hk' k hk', ite_eq_left rfl], fun n hn => coeffEqZero_14 hC k n hn (by omega)⟩
      (AbsoluteValueMvPolynomialCondition.mprInProof fun j _ => AbsoluteValueMvPolynomialCondition.smul _ fun n hn => coeffEqZero_14 hC j n ?_ (by omega))⟩
    have := j.2
    omega

theorem algebraMapMemSubmodule (ρ : R →+* R') {y : R⸨X⸩} (hy : y ∈ Submodule.span R (range C.f)) :
    tagInProof ρ y ∈ Submodule.span R' (range (C.map ρ).f) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [map_add]; exact Submodule.add_mem _ hx hz
  | smul r x _ hx => rw [tagIdentity_5]; exact Submodule.smul_mem _ _ hx

theorem isAdmissibleInProof_2 (hC : C.IsAdmissibleImpl) (ρ : R →+* R') : (C.map ρ).IsAdmissibleImpl where
  card := hC.card
  range := hC.range
  one := (congrArg (tagInProof ρ) hC.one).trans (map_one _)
  zero j hj := (congrArg (tagInProof ρ) (hC.zero j hj)).trans (map_zero _)
  mvPolynomialEqCoeff j hj i hi := by
    refine (HahnSeries.map_coeff (C.f j) ρ _).trans ?_
    rw [hC.mvPolynomialEqCoeff j hj i hi, apply_ite ρ, map_one, map_zero]
  mul i j := (map_mul (tagInProof ρ) (C.f i) (C.f j)) ▸ algebraMapMemSubmodule ρ (hC.mul i j)

theorem submoduleIffIsAdmissible : CardInjectiveSupportMonomialPrimes := by
  intro g R _ C hC
  exact ⟨submoduleIff_30 hC, fun _ hy _ hm => yEqRange_3 hC hy hm, coeffEqZero_14 hC,
    fun _ hk => coeffConditionIffShift hC hk, fun _ _ ρ => ⟨isAdmissibleInProof_2 hC ρ, fun y hy =>
      (submoduleIff_30 (isAdmissibleInProof_2 hC ρ) _).2 (algebraMapMemSubmodule ρ ((submoduleIff_30 hC y).1 hy))⟩⟩

end Arithmetic.MilnorWood.PointedCurveAlgebra

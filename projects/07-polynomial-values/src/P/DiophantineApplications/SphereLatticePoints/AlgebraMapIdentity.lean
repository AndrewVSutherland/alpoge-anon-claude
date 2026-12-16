module
public import P.DiophantineApplications.SphereLatticePoints.EtaleCoordinates

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory
open UnitAddTorus MeasureTheory ComplexConjugate Finset

namespace MFourierCondition

theorem mFourierIdentity_4 (m n : Fin 2 → ℤ) :
    ∫ t, mFourier m t * conj (mFourier n t) = if n = m then (1 : ℂ) else 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin 2))) n m
  rw [ContinuousMap.inner_toLp] at h
  have hvImpl : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
  convert h using 4
  funext i
  show AddCircle.measureSpace 1 = ⟨AddCircle.haarAddCircle⟩
  rw [hvImpl]
  rfl

def algebraMapIdentity_17 (x : Fin 4 → ℤ) : Fin 2 → ℤ := ![∑ i, x i, ∑ i, x i ^ 3]

theorem sumIff_13 (x : Fin 4 → ℤ) (s c : ℤ) : algebraMapIdentity_17 x = ![s, c] ↔ ∑ i, x i = s ∧ ∑ i, x i ^ 3 = c := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem mFourierIdentity_6 {ι : Type*} (s : Finset ι) (w : ι → Fin 2 → ℤ) (t : UnitAddTorus (Fin 2)) :
    ∏ i ∈ s, mFourier (w i) t = mFourier (∑ i ∈ s, w i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mFourier_zero]
  | insert j s hj ih => rw [prod_insert hj, sum_insert hj, mFourier_add, ih]

theorem mFourierEqPiFinset (I : Finset ℤ) (a : ℤ → ℂ) (t : UnitAddTorus (Fin 2)) :
    mFourierInProof I a t ^ 4 = ∑ x ∈ Fintype.piFinset (fun _ : Fin 4 => I),
      (∏ i, a (x i)) * mFourier (algebraMapIdentity_17 x) t := by
  rw [mFourierInProof, ← Fin.prod_const, prod_univ_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib, mFourierIdentity_6]
  congr 2

theorem measureEqIoc (I : Finset ℤ) (a : ℤ → ℂ) :
    ((∫ t, ‖mFourierInProof I a t‖ ^ 8 : ℝ) : ℂ) = ∑ x ∈ Fintype.piFinset (fun _ : Fin 4 => I),
      ∑ y ∈ Fintype.piFinset (fun _ : Fin 4 => I),
        (∏ i, a (x i)) * conj (∏ i, a (y i)) * (if algebraMapIdentity_17 y = algebraMapIdentity_17 x then 1 else 0) := by
  rw [← integral_complex_ofReal]
  have h : ∀ t, ((‖mFourierInProof I a t‖ ^ 8 : ℝ) : ℂ) = ∑ x ∈ Fintype.piFinset (fun _ : Fin 4 => I),
      ∑ y ∈ Fintype.piFinset (fun _ : Fin 4 => I),
        (∏ i, a (x i)) * conj (∏ i, a (y i)) * (mFourier (algebraMapIdentity_17 x) t * conj (mFourier (algebraMapIdentity_17 y) t)) := by
    intro t
    rw [show ‖mFourierInProof I a t‖ ^ 8 = ‖mFourierInProof I a t ^ 4‖ ^ 2 by rw [norm_pow, ← pow_mul]]
    rw [Complex.ofReal_pow, ← Complex.mul_conj', mFourierEqPiFinset, map_sum, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [map_mul]
    ring
  simp_rw [h]
  have hc : ∀ m n : Fin 2 → ℤ, Integrable (fun t => mFourier m t * conj (mFourier n t)) := by
    intro m n
    exact (by fun_prop : Continuous fun t => mFourier m t * conj (mFourier n t)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (hc _ _).const_mul _]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => (hc _ _).const_mul _]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, mFourierIdentity_4]

end MFourierCondition

open MFourierCondition in
theorem mFourierCondition : MFourierCondition := by
  intro I a R hR
  set S := Fintype.piFinset fun _ : Fin 4 => I with hS
  set c : (Fin 4 → ℤ) → ℂ := fun x => ∏ i, a (x i) with hc
  have hcountImpl : ∀ x, ((S.filter fun y => algebraMapIdentity_17 y = algebraMapIdentity_17 x).card : ℝ) ≤ R := by
    intro x
    have h : S.filter (fun y => algebraMapIdentity_17 y = algebraMapIdentity_17 x) =
        S.filter (fun y => ∑ i, y i = ∑ i, x i ∧ ∑ i, y i ^ 3 = ∑ i, x i ^ 3) :=
      filter_congr fun y _ => sumIff_13 y _ _
    rw [h]
    exact hR _ _
  have hENNRealGt : ∑ x ∈ S, ‖c x‖ ^ 2 = arithmeticInProof_128 I a ^ 4 := by
    simp only [hc, norm_prod, ← prod_pow]
    rw [hS, ← prod_univ_sum (t := fun _ : Fin 4 => I) (f := fun _ n => ‖a n‖ ^ 2), Fin.prod_const,
      arithmeticInProof_128]
  have hle : ∫ t, ‖mFourierInProof I a t‖ ^ 8 ≤
      ∑ x ∈ S, ∑ y ∈ S, if algebraMapIdentity_17 y = algebraMapIdentity_17 x then ‖c x‖ * ‖c y‖ else 0 := by
    have h1 := congrArg norm (measureEqIoc I a)
    rw [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun t => by positivity)] at h1
    rw [h1]
    refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => (norm_sum_le _ _).trans
      (le_of_eq (sum_congr rfl fun y _ => ?_)))
    split_ifs <;> simp [hc]
  have h2 : 2 * ∑ x ∈ S, ∑ y ∈ S, (if algebraMapIdentity_17 y = algebraMapIdentity_17 x then ‖c x‖ * ‖c y‖ else 0) ≤
      ∑ x ∈ S, ∑ y ∈ S, (if algebraMapIdentity_17 y = algebraMapIdentity_17 x then ‖c x‖ ^ 2 else 0) +
        ∑ x ∈ S, ∑ y ∈ S, (if algebraMapIdentity_17 x = algebraMapIdentity_17 y then ‖c y‖ ^ 2 else 0) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    by_cases h : algebraMapIdentity_17 y = algebraMapIdentity_17 x
    · simp only [h, ↓reduceIte]
      nlinarith [sq_nonneg (‖c x‖ - ‖c y‖)]
    · simp [h, Ne.symm h]
  have hA : ∑ x ∈ S, ∑ y ∈ S, (if algebraMapIdentity_17 y = algebraMapIdentity_17 x then ‖c x‖ ^ 2 else 0) ≤ R * arithmeticInProof_128 I a ^ 4 := by
    rw [← hENNRealGt, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hcountImpl x) (by positivity)
  have hB : ∑ x ∈ S, ∑ y ∈ S, (if algebraMapIdentity_17 x = algebraMapIdentity_17 y then ‖c y‖ ^ 2 else 0) =
      ∑ x ∈ S, ∑ y ∈ S, (if algebraMapIdentity_17 y = algebraMapIdentity_17 x then ‖c x‖ ^ 2 else 0) := sum_comm
  linarith

end Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory

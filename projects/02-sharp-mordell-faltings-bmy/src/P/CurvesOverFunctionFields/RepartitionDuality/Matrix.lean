import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.RepartitionDuality.XEqRange

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

namespace HahnSeriesLaurentSeriesTheory.IteEqLeftIffSumRangeAddTheory

open HahnSeriesLaurentSeriesTheory.CoeffMulSingleSingleZpowTheory

variable {k F : Type} [Field k] [Field F] [Algebra k F] (P : PlaceImpl k F)

noncomputable def toFunCoeff_2 (φ : F →ₐ[k] LaurentSeries k) (i : ℤ) : F →ₗ[k] k where
  toFun x := (φ x).coeff i
  map_add' x y := by rw [map_add, HahnSeries.coeff_add]
  map_smul' c x := by
    rw [coeffIdentity_74, RingHom.id_apply, smul_eq_mul]

noncomputable def matrixInProof_168 (φ : F →ₐ[k] LaurentSeries k) (z : F) (n : ℕ) : F →ₗ[k] F :=
  LinearMap.id - ∑ j ∈ Finset.range n, (toFunCoeff_2 φ (-((j : ℤ) + 1))).smulRight (z ^ (-((j : ℤ) + 1)))

private theorem matrixEqRange_11 (φ : F →ₐ[k] LaurentSeries k) (z : F) (n : ℕ)
    (x : F) : matrixInProof_168 φ z n x =
      x - ∑ j ∈ Finset.range n, (φ x).coeff (-((j : ℤ) + 1)) • z ^ (-((j : ℤ) + 1)) := by
  simp [matrixInProof_168, toFunCoeff_2, LinearMap.sum_apply]

private theorem matrixEqCoeff (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (n : ℕ) (x : F) (i : ℤ) :
    (φ (matrixInProof_168 φ z n x)).coeff i = (φ x).coeff i -
      ∑ j ∈ Finset.range n, if i = -((j : ℤ) + 1) then (φ x).coeff (-((j : ℤ) + 1)) else 0 := by
  rw [matrixEqRange_11, map_sub, HahnSeries.coeff_sub, map_sum, HahnSeries.coeff_sum]
  simp only [coeffIdentity_74, coeffIdentity_158 φ hz, mul_ite, mul_one, mul_zero]

private theorem matrixEqCoeff_11 (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (n : ℕ) (x : F) {i : ℤ} (hi : 0 ≤ i) :
    (φ (matrixInProof_168 φ z n x)).coeff i = (φ x).coeff i := by
  rw [matrixEqCoeff φ hz, Finset.sum_eq_zero (fun j _ => ite_eq_right_iff.2 (fun _ => by omega)), sub_zero]

theorem matrixMembership_27 (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (n : ℕ) {x : F} (hx : ∀ i < -(n : ℤ), (φ x).coeff i = 0) : matrixInProof_168 φ z n x ∈ P.R := by
  rw [hR]
  intro i hi
  rw [matrixEqCoeff φ hz]
  by_cases hinImpl : i < -(n : ℤ)
  · rw [hx i hinImpl, Finset.sum_eq_zero (fun j hj => ite_eq_right_iff.2 (fun _ => by simp at hj; omega)), sub_zero]
  · have hmem : (-i - 1).toNat ∈ Finset.range n := Finset.mem_range.2 (by omega)
    rw [Finset.sum_eq_single_of_mem _ hmem (fun b _ hb => ite_eq_right_iff.2 (fun _ => by omega)), ite_eq_left_iff.2 (fun h => absurd (by omega) h)]
    have : -(((-i - 1).toNat : ℤ) + 1) = i := by omega
    rw [this, sub_self]

theorem matrixEqX_6 (φ : F →ₐ[k] LaurentSeries k) (z : F)
    (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (n : ℕ) {x : F} (hx : x ∈ P.R) : matrixInProof_168 φ z n x = x := by
  rw [matrixEqRange_11, Finset.sum_eq_zero (fun j _ => by rw [(hR x).1 hx _ (by omega), zero_smul]),
    sub_zero]

private theorem matrixEqCoeff_12 (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (n : ℕ) (a y : F) (i : ℤ) :
    (φ (a * matrixInProof_168 φ z n y)).coeff i = (φ (a * y)).coeff i -
      ∑ j ∈ Finset.range n, (φ y).coeff (-((j : ℤ) + 1)) * (φ a).coeff (i + ((j : ℤ) + 1)) := by
  rw [matrixEqRange_11, mul_sub, Finset.mul_sum, map_sub, HahnSeries.coeff_sub, map_sum,
    HahnSeries.coeff_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, coeffIdentity_74, coeffIdentity_101 φ hz, sub_neg_eq_add]

private theorem rangeIdentity_215 (H : ℕ → k) (n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (n - i), H (i + j + 1) =
      ∑ t ∈ Finset.range n, ((t : k) + 1) * H (t + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ∀ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i), H (i + j + 1) =
        ∑ j ∈ Finset.range (n - i), H (i + j + 1) + H (n + 1) := by
      intro i hi
      have hi' : i ≤ n := by simp at hi; omega
      rw [show n + 1 - i = (n - i) + 1 by omega, Finset.sum_range_succ,
        show i + (n - i) + 1 = n + 1 by omega]
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib,
      Finset.sum_range_succ (fun i => ∑ j ∈ Finset.range (n - i), H (i + j + 1)), Nat.sub_self,
      Finset.sum_range_zero, add_zero, ih, Finset.sum_const, Finset.card_range,
      Finset.sum_range_succ, nsmul_eq_mul]
    push_cast
    ring

private theorem rangeIdentity_278 (H : ℕ → k) (n : ℕ) (hH : ∀ t, n < t → H t = 0) :
    ∑ i ∈ Finset.range (2 * n), ∑ j ∈ Finset.range n, H (i + j + 1) =
      ∑ t ∈ Finset.range n, ((t : k) + 1) * H (t + 1) := by
  rw [two_mul, Finset.sum_range_add, ← rangeIdentity_215 H n]
  rw [Finset.sum_eq_zero (s := Finset.range n) (f := fun x => ∑ j ∈ Finset.range n, H (n + x + j + 1))
    (fun x _ => Finset.sum_eq_zero fun j _ => hH _ (by omega)), add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  conv_lhs => rw [show n = (n - i) + i by omega]
  rw [Finset.sum_range_add]
  have h0 : ∑ x ∈ Finset.range i, H (i + (n - i + x) + 1) = 0 :=
    Finset.sum_eq_zero fun j _ => hH _ (by omega)
  rw [h0, add_zero]

theorem rangeIdentity_138 (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (n : ℕ) {f g : F} (hf : z ^ n * f ∈ P.R) (hg : z ^ n * g ∈ P.R) :
    ∑ i ∈ Finset.range (2 * n), (φ ((matrixInProof_168 φ z n ∘ₗ LinearMap.mulLeft k f ∘ₗ
      matrixInProof_168 φ z n ∘ₗ LinearMap.mulLeft k g - matrixInProof_168 φ z n ∘ₗ LinearMap.mulLeft k g ∘ₗ
      matrixInProof_168 φ z n ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i =
    ∑ t ∈ Finset.range n, ((t : k) + 1) * ((φ f).coeff (-((t : ℤ) + 1)) * (φ g).coeff ((t : ℤ) + 1) -
      (φ g).coeff (-((t : ℤ) + 1)) * (φ f).coeff ((t : ℤ) + 1)) := by
  have hvan : ∀ {h : F}, z ^ n * h ∈ P.R → ∀ m : ℤ, m < -(n : ℤ) → (φ h).coeff m = 0 := by
    intro h hh m hm
    have := (hR _).1 hh (m + n) (by omega)
    rwa [coeffIdentity_57 φ hz, add_sub_cancel_right] at this
  set H : ℕ → k := fun t => (φ f).coeff (-(t : ℤ)) * (φ g).coeff (t : ℤ) -
    (φ g).coeff (-(t : ℤ)) * (φ f).coeff (t : ℤ) with hPInProof_3
  have hH : ∀ t, n < t → H t = 0 := by
    intro t ht
    simp only [hPInProof_3, hvan hf (-(t : ℤ)) (by omega), hvan hg (-(t : ℤ)) (by omega), zero_mul, sub_zero]
  have htermImpl : ∀ i : ℕ, (φ ((matrixInProof_168 φ z n ∘ₗ LinearMap.mulLeft k f ∘ₗ
      matrixInProof_168 φ z n ∘ₗ LinearMap.mulLeft k g - matrixInProof_168 φ z n ∘ₗ LinearMap.mulLeft k g ∘ₗ
      matrixInProof_168 φ z n ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i =
      ∑ j ∈ Finset.range n, H (i + j + 1) := by
    intro i
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, map_sub,
      HahnSeries.coeff_sub]
    rw [matrixEqCoeff_11 φ hz _ _ (by omega), matrixEqCoeff_11 φ hz _ _ (by omega),
      matrixEqCoeff_12 φ hz, matrixEqCoeff_12 φ hz,
      show f * (g * z ^ i) = g * (f * z ^ i) by ring, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hPInProof_3, ← zpow_natCast, coeffIdentity_101 φ hz]
    push_cast
    rw [show -((j : ℤ) + 1) - i = -((i : ℤ) + j + 1) by ring,
      show (i : ℤ) + ((j : ℤ) + 1) = (i : ℤ) + j + 1 by ring]
  rw [Finset.sum_congr rfl fun i _ => htermImpl i, rangeIdentity_278 H n hH]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [hPInProof_3]
  push_cast
  ring

end HahnSeriesLaurentSeriesTheory.IteEqLeftIffSumRangeAddTheory

end Arithmetic.FunctionFieldCurves

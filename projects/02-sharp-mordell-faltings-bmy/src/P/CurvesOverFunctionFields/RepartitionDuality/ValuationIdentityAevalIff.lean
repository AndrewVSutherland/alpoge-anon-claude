import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.RepartitionDuality.XEqRange
import P.CurvesOverFunctionFields.RepartitionDuality.RatFuncEqOne
import P.CurvesOverFunctionFields.RepartitionDuality.RangeIdentity
import P.CurvesOverFunctionFields.RepartitionDuality.Matrix
import P.CurvesOverFunctionFields.RepartitionDuality.CoeffEqRange

namespace Arithmetic.FunctionFieldCurves

open scoped Classical





open HahnSeriesLaurentSeriesTheory.CoeffMulSingleSingleZpowTheory HahnSeriesLaurentSeriesTheory.CoeRestrictApplyBasisFunReprTheory HahnSeriesLaurentSeriesTheory.IteEqLeftIffSumRangeAddTheory
  HahnSeriesLaurentSeriesTheory.LeibnizZpowCoeffSingleOfNeTheory HahnSeriesLaurentSeriesTheory.IsPWOIsWFTheory

variable {k F : Type} [Field k] [Field F] [Algebra k F] (P : PlaceImpl k F)

private theorem coeffEqZero_124 (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    {n : ℕ} {h : F} (hh : z ^ n * h ∈ P.R) (j : ℕ) {l : ℤ} (hl : l < -(n : ℤ) + j) :
    (φ (h * z ^ j)).coeff l = 0 := by
  rw [mul_comm, coeffIdentity_57 φ hz]
  have := (hR _).1 hh (l - j + n) (by omega)
  rwa [coeffIdentity_57 φ hz, show l - j + n - n = l - j by ring] at this

private theorem rangeIdentity_209 (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (hLogLeR_2 : z ∈ P.R) (π : F →ₗ[k] F) (hMem_36 : ∀ v, π v ∈ P.R) (hπ : ∀ v ∈ P.R, π v = v)
    (n : ℕ) {f g : F} (hf : z ^ n * f ∈ P.R) (hg : z ^ n * g ∈ P.R) :
    ∑ i ∈ Finset.range (2 * n), (φ ((π ∘ₗ LinearMap.mulLeft k f ∘ₗ π ∘ₗ LinearMap.mulLeft k g -
      π ∘ₗ LinearMap.mulLeft k g ∘ₗ π ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i =
    ∑ i ∈ Finset.range (2 * n), (φ ((matrixInProof_168 φ z n ∘ₗ LinearMap.mulLeft k f ∘ₗ
      matrixInProof_168 φ z n ∘ₗ LinearMap.mulLeft k g - matrixInProof_168 φ z n ∘ₗ LinearMap.mulLeft k g ∘ₗ
      matrixInProof_168 φ z n ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i := by
  set T := matrixInProof_168 φ z n
  have hznImpl : ∀ m : ℕ, z ^ m ∈ P.R := fun m => pow_mem hLogLeR_2 m
  have hB : ∀ h, z ^ n * h ∈ P.R → ∀ j : ℕ, (T ∘ₗ LinearMap.mulLeft k h) (z ^ j) ∈ P.R :=
    fun h hh j => matrixMembership_27 P φ hz hR n fun i hi =>
      coeffEqZero_124 P φ hz hR hh j (by omega)
  have hE : ∀ h, z ^ n * h ∈ P.R → ∀ j : ℕ,
      (π ∘ₗ LinearMap.mulLeft k h - T ∘ₗ LinearMap.mulLeft k h) (z ^ j) ∈ P.R :=
    fun h hh j => sub_mem (hMem_36 _) (hB h hh j)
  have hE0 : ∀ h, z ^ n * h ∈ P.R → ∀ r ∈ P.R,
      (π ∘ₗ LinearMap.mulLeft k h - T ∘ₗ LinearMap.mulLeft k h) (z ^ n * r) = 0 := by
    intro h hh r hr
    have hx : h * (z ^ n * r) ∈ P.R := by
      rw [← mul_assoc, mul_comm h]
      exact mul_mem hh hr
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [hπ _ hx, matrixEqX_6 P φ z hR n hx, sub_self]
  have hE2Impl : ∀ h, z ^ n * h ∈ P.R → ∀ r ∈ P.R, ∀ i : ℕ, i < n →
      (φ ((π ∘ₗ LinearMap.mulLeft k h - T ∘ₗ LinearMap.mulLeft k h) (z ^ (2 * n) * r))).coeff i
        = 0 := by
    intro h hh r hr i _
    rw [show z ^ (2 * n) * r = z ^ n * (z ^ n * r) by ring, hE0 h hh _ (mul_mem (hznImpl n) hr),
      map_zero, HahnSeries.coeff_zero]
  have hB2 : ∀ h, z ^ n * h ∈ P.R → ∀ r ∈ P.R, ∀ i : ℕ, i < n →
      (φ ((T ∘ₗ LinearMap.mulLeft k h) (z ^ (2 * n) * r))).coeff i = 0 := by
    intro h hh r hr i hi
    have hx : h * (z ^ (2 * n) * r) = z ^ n * ((z ^ n * h) * r) := by ring
    have hy : (z ^ n * h) * r ∈ P.R := mul_mem hh hr
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [hx, matrixEqX_6 P φ z hR n (mul_mem (hznImpl n) hy), coeffIdentity_57 φ hz]
    exact (hR _).1 hy _ (by omega)
  have h1 := rangeIdentity_128 P φ hz hR (T ∘ₗ LinearMap.mulLeft k f)
    (π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g) n (2 * n) (by omega)
    (hB f hf) (hE g hg) (hE0 g hg) (hB2 f hf)
  have h2 := rangeIdentity_128 P φ hz hR (T ∘ₗ LinearMap.mulLeft k g)
    (π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f) n (2 * n) (by omega)
    (hB g hg) (hE f hf) (hE0 f hf) (hB2 g hg)
  have h3 := rangeIdentity_128 P φ hz hR
    (π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f)
    (π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g) n (2 * n) (by omega)
    (hE f hf) (hE g hg) (hE0 g hg) (hE2Impl f hf)
  have hptImpl : ∀ i : ℕ,
      (φ ((π ∘ₗ LinearMap.mulLeft k f ∘ₗ π ∘ₗ LinearMap.mulLeft k g -
        π ∘ₗ LinearMap.mulLeft k g ∘ₗ π ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i =
      (φ ((T ∘ₗ LinearMap.mulLeft k f ∘ₗ T ∘ₗ LinearMap.mulLeft k g -
        T ∘ₗ LinearMap.mulLeft k g ∘ₗ T ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i +
      ((φ ((T ∘ₗ LinearMap.mulLeft k f) ((π ∘ₗ LinearMap.mulLeft k g -
          T ∘ₗ LinearMap.mulLeft k g) (z ^ i)))).coeff i -
        (φ ((π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g)
          ((T ∘ₗ LinearMap.mulLeft k f) (z ^ i)))).coeff i) -
      ((φ ((T ∘ₗ LinearMap.mulLeft k g) ((π ∘ₗ LinearMap.mulLeft k f -
          T ∘ₗ LinearMap.mulLeft k f) (z ^ i)))).coeff i -
        (φ ((π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f)
          ((T ∘ₗ LinearMap.mulLeft k g) (z ^ i)))).coeff i) +
      ((φ ((π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f)
          ((π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g) (z ^ i)))).coeff i -
        (φ ((π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g)
          ((π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f) (z ^ i)))).coeff i) := by
    intro i
    simp only [← HahnSeries.coeff_sub, ← HahnSeries.coeff_add, ← map_sub, ← map_add]
    congr 2
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    abel
  rw [Finset.sum_congr rfl fun i _ => hptImpl i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2, h3]
  abel

theorem valuationIdentityAevalIff_2 : DerivationConditionPlaceCondition := by
  intro hT hH hO hU hD hOne hM hA hC naturalInProof_41 hV hP k F _ _ _ _ Φ P f g π hMem_36 hπ
  have hz1Impl : P.valuationIdentity P.aevalIff_4 = 1 := P.evalIdentity_6 hP
  obtain ⟨φ, hφ, expInProof_152⟩ := hH k F P P.aevalIff_4 hz1Impl
  have hR := ringHomIffBind P hO naturalInProof_41 hz1Impl φ hφ
  obtain ⟨δ, hOneIdentity_20, algebraMapInProof_163, hδ⟩ := ratFuncEqOne P hD hz1Impl φ hφ Φ
  have hLogLeR_2 : P.aevalIff_4 ∈ P.R := (naturalInProof_41 k F P _).2 (Or.inr (by rw [hz1Impl]; norm_num))
  have hpowImpl : ∀ (x : F) (m : ℕ), (-(P.valuationIdentity x)).toNat ≤ m → P.aevalIff_4 ^ m * x ∈ P.R := by
    intro x m hm
    rw [naturalInProof_41 k F P]
    have h1 : P.oneLeFinrank (m : ℤ) (P.aevalIff_4 ^ m) :=
      Or.inr (by rw [P.orderIdentity_3 hM (P.aevalIffNeZero hP), hz1Impl]; simp)
    exact P.leTransInProof (by omega) (P.algebraMapInProof_3 hM h1 (Or.inr le_rfl : P.oneLeFinrank (P.valuationIdentity x) x))
  set n := (-(P.valuationIdentity f)).toNat ⊔ (-(P.valuationIdentity g)).toNat
  have hf : P.aevalIff_4 ^ n * f ∈ P.R := hpowImpl f n le_sup_left
  have hg : P.aevalIff_4 ^ n * g ∈ P.R := hpowImpl g n le_sup_right
  have hkerImpl : ∀ r ∈ P.R, (π ∘ₗ LinearMap.mulLeft k f ∘ₗ π ∘ₗ LinearMap.mulLeft k g -
      π ∘ₗ LinearMap.mulLeft k g ∘ₗ π ∘ₗ LinearMap.mulLeft k f) (P.aevalIff_4 ^ (2 * n) * r) = 0 := by
    intro r hr
    have hgr : g * (P.aevalIff_4 ^ (2 * n) * r) ∈ P.R := by
      rw [show g * (P.aevalIff_4 ^ (2 * n) * r) = (P.aevalIff_4 ^ n * g) * (P.aevalIff_4 ^ n * r) by ring]
      exact mul_mem hg (mul_mem (pow_mem hLogLeR_2 n) hr)
    have hfr : f * (P.aevalIff_4 ^ (2 * n) * r) ∈ P.R := by
      rw [show f * (P.aevalIff_4 ^ (2 * n) * r) = (P.aevalIff_4 ^ n * f) * (P.aevalIff_4 ^ n * r) by ring]
      exact mul_mem hf (mul_mem (pow_mem hLogLeR_2 n) hr)
    have hAevalIffEqBy_3 : f * (g * (P.aevalIff_4 ^ (2 * n) * r)) ∈ P.R := by
      rw [show f * (g * (P.aevalIff_4 ^ (2 * n) * r)) =
        (P.aevalIff_4 ^ n * f) * (P.aevalIff_4 ^ n * g) * r by ring]
      exact mul_mem (mul_mem hf hg) hr
    have hAevalIffEqBy_2 : g * (f * (P.aevalIff_4 ^ (2 * n) * r)) ∈ P.R := by
      rw [show g * (f * (P.aevalIff_4 ^ (2 * n) * r)) = f * (g * (P.aevalIff_4 ^ (2 * n) * r)) by ring]
      exact hAevalIffEqBy_3
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [hπ _ hgr, hπ _ hAevalIffEqBy_3, hπ _ hfr, hπ _ hAevalIffEqBy_2, mul_left_comm, sub_self]
  obtain ⟨hfin, htrImpl⟩ := rangeIdentity_124 P hT φ expInProof_152 hR _ (2 * n)
    (fun v => sub_mem (hMem_36 _) (hMem_36 _)) hkerImpl
  refine ⟨hfin, ?_⟩
  have hres : Φ.finrankBound P (f * Φ.D g) = (φ (f * δ g)).coeff (-1) := by
    unfold Frame.finrankBound
    rw [coeffIdentity_140 P φ hφ, mul_div_assoc, hδ]
  unfold arithmeticInProof_187
  rw [htrImpl, hres, coeffEqRange_8 P φ expInProof_152 hR δ hOneIdentity_20 algebraMapInProof_163 n hf hg,
    ← rangeIdentity_138 P φ expInProof_152 hR n hf hg]
  exact rangeIdentity_209 P φ expInProof_152 hR hLogLeR_2 π hMem_36 hπ n hf hg

end Arithmetic.FunctionFieldCurves

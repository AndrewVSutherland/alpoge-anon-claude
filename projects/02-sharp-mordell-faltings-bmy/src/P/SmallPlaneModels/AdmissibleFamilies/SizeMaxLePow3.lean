module
public import P.SmallPlaneModels.SectionLatticeNorms.SizeSizeZero
public import P.SmallPlaneModels.ChartEquations.SizeLeJump
public import P.SmallPlaneModels.ChartEquations.Polynomial

@[expose] public section

noncomputable section

open NumberField Polynomial
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {F : Type} [Field F] [NumberField F] {J : ℝ} {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ}
include hG

theorem sizeMaxLePow_4 {p : F[X]} {r : ℕ} (hr : r ≤ G^[i] b) (hp : (sizeMax F J).starRingEndEqPadicAlgCl.size p ≤ G^[i] b) :
    (sizeMax F J).starRingEndEqPadicAlgCl.size (natDegreeLeadingCoeff r p) ≤ G^[i + 8] b := by
  unfold natDegreeLeadingCoeff
  have hc : (sizeMax F J).size p.leadingCoeff⁻¹ ≤ G^[i + 1] b := by
    rw [sizeMaxIdentity]
    exact (sizeMax F J).aevalIdentityLeMax hG hp _
  have h1 : (sizeMax F J).starRingEndEqPadicAlgCl.size (p * C p.leadingCoeff⁻¹) ≤ G^[i + 2] b :=
    (sizeMax F J).starRingEndEqPadicAlgCl.mulLeMax hG (hG.up hp (by omega)) ((sizeMax F J).sizeLePow_2 hG hc)
  have h2 : (sizeMax F J).starRingEndEqPadicAlgCl.size ((X : F[X]) ^ (r - p.natDegree)) ≤ G^[i + 2] b :=
    (sizeMax F J).starRingEndEqPadicAlgCl.derivIdealSheafIterate_pow_le hG ((sizeMax F J).sizeLePow_4 hG)
      (hG.up ((Nat.sub_le _ _).trans hr) (by omega))
  exact hG.up ((sizeMax F J).starRingEndEqPadicAlgCl.mulLeMax hG h2 h1) (by omega)

theorem sizeMaxLePow_2 {p q D : F[X]} (hD : D ≠ 0) (h : q * D = p)
    (hp : (sizeMax F J).starRingEndEqPadicAlgCl.size p ≤ G^[i] b) (hD' : (sizeMax F J).starRingEndEqPadicAlgCl.size D ≤ G^[i] b) :
    (sizeMax F J).starRingEndEqPadicAlgCl.size q ≤ G^[i + 16] b := by
  have hmonImpl := monic_mul_leadingCoeff_inv hD
  have hq : q = (p * C D.leadingCoeff⁻¹) /ₘ (D * C D.leadingCoeff⁻¹) := by
    rw [← h, mul_assoc, mul_comm q, mul_divByMonic_cancel_left q hmonImpl]
  have hc : (sizeMax F J).size D.leadingCoeff⁻¹ ≤ G^[i + 1] b := by
    rw [sizeMaxIdentity]
    exact (sizeMax F J).aevalIdentityLeMax hG hD' _
  have h1 : (sizeMax F J).starRingEndEqPadicAlgCl.size (p * C D.leadingCoeff⁻¹) ≤ G^[i + 2] b :=
    (sizeMax F J).starRingEndEqPadicAlgCl.mulLeMax hG (hG.up hp (by omega)) ((sizeMax F J).sizeLePow_2 hG hc)
  have h2 : (sizeMax F J).starRingEndEqPadicAlgCl.size (D * C D.leadingCoeff⁻¹) ≤ G^[i + 2] b :=
    (sizeMax F J).starRingEndEqPadicAlgCl.mulLeMax hG (hG.up hD' (by omega)) ((sizeMax F J).sizeLePow_2 hG hc)
  rw [hq]
  exact hG.up ((sizeMax F J).sizeLePow_29 hG h1 h2) (by omega)

theorem sizeMaxLePow_7 {m n a : F[X]} (hm : m.Monic) (hdegImpl : a.degree < m.degree) (h : m ∣ 1 - a * n)
    (hm' : (sizeMax F J).starRingEndEqPadicAlgCl.size m ≤ G^[i] b) (hn : (sizeMax F J).starRingEndEqPadicAlgCl.size n ≤ G^[i] b) :
    (sizeMax F J).starRingEndEqPadicAlgCl.size a ≤ G^[i + 16] b := by
  by_cases hd : m.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero hm hd, degree_one] at hdegImpl
    have ha : a = 0 := by
      by_contra ha
      exact absurd (zero_le_degree_iff.mpr ha) (not_le.mpr hdegImpl)
    rw [ha]
    exact (sizeMax F J).starRingEndEqPadicAlgCl.sizeLePow hG
  obtain ⟨k, hk⟩ := h
  have hcop : IsCoprime m n := ⟨k, a, by linear_combination -hk⟩
  obtain ⟨u, v, -, hvImpl, huv, -, hvs⟩ := (sizeMax F J).degreeEqResultant hG hm' hn
    ((sizeMax F J).minpolyBound hG hm') ((sizeMax F J).minpolyBound hG hn) le_rfl le_rfl (Or.inl hd)
  have hres : resultant m n m.natDegree n.natDegree ≠ 0 := resultant_ne_zero m n hcop
  set r := resultant m n m.natDegree n.natDegree with hr
  have hrrImpl : C r⁻¹ * C r = 1 := by rw [← C_mul, inv_mul_cancel₀ hres, C_1]
  have hw : m ∣ (a - C r⁻¹ * v) * n :=
    ⟨-k + C r⁻¹ * u, by linear_combination -hk - C r⁻¹ * huv - hrrImpl⟩
  have hDistBound_9 : (a - C r⁻¹ * v).degree < m.degree := by
    refine (degree_sub_le _ _).trans_lt (max_lt hdegImpl ?_)
    rw [degree_C_mul (inv_ne_zero hres), degree_eq_natDegree hm.ne_zero]
    exact hvImpl
  have ha : a = C r⁻¹ * v :=
    sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt (hcop.dvd_of_dvd_mul_right hw) hDistBound_9)
  have hrs : (sizeMax F J).size r⁻¹ ≤ G^[i + 9] b := by
    rw [sizeMaxIdentity]
    exact hG.up ((sizeMax F J).sizeLePow_17 hG hm' hn ((sizeMax F J).minpolyBound hG hm')
      ((sizeMax F J).minpolyBound hG hn)) (by omega)
  rw [ha]
  exact hG.up ((sizeMax F J).starRingEndEqPadicAlgCl.mulLeMax hG ((sizeMax F J).sizeLePow_2 hG hrs) hvs) (by omega)

end Arithmetic.CurveReduction

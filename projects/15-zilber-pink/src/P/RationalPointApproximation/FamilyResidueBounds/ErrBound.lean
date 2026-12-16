module

public import P.RationalPointApproximation.FamilyResidueBounds.OnePointLeMax
public import P.RationalPointApproximation.FamilyResidueBounds.PowBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction BinaryForms

variable {A : ArithmeticGaussianGeometry} (P : Nat.Primes)

theorem errBound_2 {k : ℕ} (hk : 1 ≤ k) (D : BinaryForms.Data A.M k) (supportMonomialData_12 : BinaryForms.Data A.M (k + 1)) (Dv : ZMod P → BinaryForms.Data A.M (k + 1))
    (hgi : ∀ w : Fin k, supportMonomialData_12.g w.castSucc = D.g w) (hzi : ∀ w : Fin k, supportMonomialData_12.z w.castSucc = D.z w)
    (hCastSuccIdentity_2 : ∀ w : Fin k, supportMonomialData_12.R w.castSucc = D.R w)
    (hgvImpl : ∀ v (w : Fin k), (Dv v).g w.castSucc = D.g w) (hzvImpl : ∀ v (w : Fin k), (Dv v).z w.castSucc = D.z w)
    (hValueEqZero_16 : ∀ v (w : Fin k), (Dv v).R w.castSucc = D.R w)
    {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ} (hθ : 0 < θ) (hOneLeExp : θ ≤ 1)
    (infinitePlaceInProof_41 : (hi / lo : ℝ) ≤ ((P : ℕ) : ℝ) * (1 - θ)) {T₀ imageInProof_22 F₁ : A.M.F} (F₂ : ZMod P → A.M.F)
    (u : ZMod P → ℤ) (hu : ∀ v, ((u v : ℤ) : ZMod P) = v) (hT : A.reduceFiltration P T₀ ⊞₂ A.reduceFiltration P imageInProof_22 = 0)
    (hF : ∀ v, A.reduceFiltration P F₁ ⊞₂ A.reduceFiltration P (F₂ v) = A.reduceFiltration P T₀) {R q : ℕ} (hq : 2 * R ≤ q) {y : A.M.F}
    (x : ZMod P → A.M.F) (hy : IsIntegerStepWithin y R) (hx : ∀ v, IsIntegerStepWithin (x v) R)
    (lastInProof_9 : supportMonomialData_12.g (Fin.last k) = toZeroMatrix OnePoint.infty) (lastInProof_7 : supportMonomialData_12.z (Fin.last k) = y)
    (lastInProof_8 : supportMonomialData_12.R (Fin.last k) = R)
    (hgl : ∀ v, (Dv v).g (Fin.last k) = zMod_9 (u v)) (hzlImpl : ∀ v, (Dv v).z (Fin.last k) = x v)
    (lastInProof_6 : ∀ v, (Dv v).R (Fin.last k) = R)
    {δ : ℝ} (distInProof_13 : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ)
    {rangeIoiDivisorsImage_2 D₁ m₁ m₂ err : ℝ} (hErrBound : 0 ≤ err)
    (hz : ∀ w, (k : ℝ) ^ 2 * radius (D.z w) ^ 2 ≤ (k : ℝ) ^ 2 * rangeIoiDivisorsImage_2 + err)
    (hh : (k : ℝ) ^ 2 * rangeIoiDivisorsImage_2 - 2 * k * D₁ - err ≤ radius (D.saturatedFiltration.fiber (0, 1)) ^ 2)
    (hinf : 2 * k * (hi * m₁ + D₁) - err ≤ radius (supportMonomialData_12.saturatedFiltration.fiber (0, 1)) ^ 2 - radius (D.saturatedFiltration.fiber (0, 1)) ^ 2)
    (hvImpl : ∀ v, 2 * k * lo * m₂ - err ≤ radius ((Dv v).saturatedFiltration.fiber (0, 1)) ^ 2 - radius (D.saturatedFiltration.fiber (0, 1)) ^ 2)
    (hb : -(k * hi * (m₁ + m₂)) - err ≤ hi * ∑ w, conePairing (D.z w) imageInProof_22)
    (hynImpl : radius y ^ 2 ≤ err) (hxn : ∀ v, radius (x v) ^ 2 ≤ err) (hδ : δ * radius (D.saturatedFiltration.fiber (0, 1)) ≤ err)
    (v : ZMod P) :
    ValuationLamCondition P D.saturatedFiltration v q ≤ (1 + 1 / θ) * (5 * (1 + (hi / lo : ℝ)) * err) := by
  have hp : ((0 : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have hScIdentity_5 : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hLtOfLtOfLeIdentity_2 : (0 : ℝ) < hi := lt_of_lt_of_le hScIdentity_5 (by exact_mod_cast hlh)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hk2Impl : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  set r := radius (D.saturatedFiltration.fiber (0, 1)) with aevalCoeff_6
  have isIntegralInProof_183 : 0 ≤ rangeIoiDivisorsImage_2 + err / (k : ℝ) ^ 2 := by
    have h0 := hz ⟨0, hk⟩
    have : 0 ≤ (k : ℝ) ^ 2 * rangeIoiDivisorsImage_2 + err := le_trans (by positivity) h0
    have : 0 ≤ ((k : ℝ) ^ 2 * rangeIoiDivisorsImage_2 + err) / (k : ℝ) ^ 2 := div_nonneg this hk2Impl.le
    calc (0 : ℝ) ≤ ((k : ℝ) ^ 2 * rangeIoiDivisorsImage_2 + err) / (k : ℝ) ^ 2 := this
      _ = rangeIoiDivisorsImage_2 + err / (k : ℝ) ^ 2 := by field_simp
  have hζ : ∀ w, radius (D.z w) ≤ Real.sqrt (rangeIoiDivisorsImage_2 + err / (k : ℝ) ^ 2) := by
    intro w
    have h1 : radius (D.z w) ^ 2 ≤ rangeIoiDivisorsImage_2 + err / (k : ℝ) ^ 2 := by
      have h2 := hz w
      calc radius (D.z w) ^ 2 = ((k : ℝ) ^ 2 * radius (D.z w) ^ 2) / (k : ℝ) ^ 2 := by field_simp
        _ ≤ ((k : ℝ) ^ 2 * rangeIoiDivisorsImage_2 + err) / (k : ℝ) ^ 2 := by gcongr
        _ = rangeIoiDivisorsImage_2 + err / (k : ℝ) ^ 2 := by field_simp
    have h3 := Real.abs_le_sqrt h1
    rwa [abs_of_nonneg (RadialMetricAction.valueNonneg _)] at h3
  have torsionPoints := powBoundInProof_101 D hζ hp
  rw [Real.sq_sqrt isIntegralInProof_183] at torsionPoints
  have hMaxEqBy_3 : D.saturatedFiltration.ringHomEqSupport ≤ k * D₁ + err := by
    have : (k : ℝ) ^ 2 * (rangeIoiDivisorsImage_2 + err / (k : ℝ) ^ 2) = (k : ℝ) ^ 2 * rangeIoiDivisorsImage_2 + err := by field_simp
    rw [this] at torsionPoints
    nlinarith [hh]
  have hci := lastBound_2 D supportMonomialData_12 hgi hzi hCastSuccIdentity_2 hp
  rw [lastInProof_9, lastInProof_7, lastInProof_8] at hci
  have h₁ : (k : ℝ) * hi * m₁ - 5 * err / 2 ≤ D.saturatedFiltration.matrixLimUnder (toZeroMatrix OnePoint.infty) y R - D.saturatedFiltration.ringHomEqSupport := by
    nlinarith [hci, hinf, hynImpl, hMaxEqBy_3]
  have h₂ : ∀ w, (k : ℝ) * lo * m₂ - 3 * err / 2 ≤ D.saturatedFiltration.matrixLimUnder (zMod_9 (u w)) (x w) R := by
    intro w
    have hcvImpl := lastBound_2 D (Dv w) (hgvImpl w) (hzvImpl w) (hValueEqZero_16 w) hp
    rw [hgl w, hzlImpl w, lastInProof_6 w] at hcvImpl
    nlinarith [hcvImpl, hvImpl w, hxn w]
  have hb' : -((k : ℝ) * (m₁ + m₂) + err / hi) ≤ ∑ w, conePairing (D.z w) imageInProof_22 := by
    have : -((k : ℝ) * (m₁ + m₂) + err / hi) = (-(k * hi * (m₁ + m₂)) - err) / hi := by
      field_simp
      ring
    rw [this, div_le_iff₀ hLtOfLtOfLeIdentity_2]
    linarith [hb]
  have key := onePointLeMax P D hlo hlh hθ hOneLeExp infinitePlaceInProof_41 F₂ u hu hT hF hq x hy hx distInProof_13 hxd h₁ h₂ hb' le_rfl v
  have hIcoMembership : 0 ≤ 1 + 1 / θ := by positivity
  have hq' : (0 : ℝ) ≤ (hi / lo : ℝ) := by positivity
  have ho : (hi : ℝ) * ((k : ℝ) * (m₁ + m₂) + err / hi) - ((k : ℝ) * hi * m₁ - 5 * err / 2) -
      (hi / lo : ℝ) * ((k : ℝ) * lo * m₂ - 3 * err / 2) + (1 + (hi / lo : ℝ)) * δ * r ≤
      5 * (1 + (hi / lo : ℝ)) * err := by
    have e1 : (hi : ℝ) * ((k : ℝ) * (m₁ + m₂) + err / hi) = k * hi * (m₁ + m₂) + err := by
      field_simp
    have e2 : (hi / lo : ℝ) * ((k : ℝ) * lo * m₂ - 3 * err / 2) = k * hi * m₂ - (hi / lo : ℝ) * (3 * err / 2) := by
      field_simp
    rw [e1, e2]
    have : (1 + (hi / lo : ℝ)) * δ * r ≤ (1 + (hi / lo : ℝ)) * err := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hδ (by positivity)
    nlinarith [this, hq', hErrBound]
  calc ValuationLamCondition P D.saturatedFiltration v q ≤ (1 + 1 / θ) * max _ 0 := key
    _ ≤ (1 + 1 / θ) * (5 * (1 + (hi / lo : ℝ)) * err) := by
      apply mul_le_mul_of_nonneg_left _ hIcoMembership
      exact max_le ho (by positivity)

end ZeroFreeHalfPlane

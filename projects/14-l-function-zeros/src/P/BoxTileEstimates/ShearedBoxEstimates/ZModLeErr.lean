module
public import P.RationalPointApproximation.FamilyResidueBounds.ErrBound

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ArtinLSeries.BoxTileEstimates
open ZeroFreeHalfPlane ArithmeticProofFramework RadialMetricAction BinaryForms

variable {A : ArithmeticGaussianGeometry} (P : Nat.Primes)

theorem zModLeMax {k : ℕ} (D : BinaryForms.Data A.M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi)
    (infinitePlaceInProof_41 : (hi / lo : ℝ) ≤ 19 / 10) {T₀ imageInProof_22 F₁ : A.M.F} (F₂ : Fin 2 → A.M.F)
    (hT : A.reduceFiltration P T₀ ⊞₂ A.reduceFiltration P imageInProof_22 = 0)
    (hF : ∀ v, A.reduceFiltration P F₁ ⊞₂ A.reduceFiltration P (F₂ v) = A.reduceFiltration P T₀) {R q : ℕ} (hq : 2 * R ≤ q) {y : A.M.F}
    (x : Fin 2 → A.M.F) (hy : IsIntegerStepWithin y R) (hx : ∀ v, IsIntegerStepWithin (x v) R) {δ : ℝ} (distInProof_13 : dist y (hi • F₁) ≤ δ)
    (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.saturatedFiltration.matrixLimUnder (toZeroMatrix OnePoint.infty) y R - D.saturatedFiltration.ringHomEqSupport)
    (h₂ : ∀ v : Fin 2, α₂ ≤ D.saturatedFiltration.matrixLimUnder (zMod_9 ((v : ℕ) : ℤ)) (x v) R) (hb : -b ≤ ∑ w, conePairing (D.z w) imageInProof_22)
    (hr : radius (D.saturatedFiltration.fiber (0, 1)) ≤ r) :
    ∑ v : ZMod P, ValuationLamCondition P D.saturatedFiltration v q ≤
      20 * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  classical
  set κ : ℝ := (hi / lo : ℝ) with algebraMapIntermediateField_7
  have hScIdentity_5 : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hValueNonneg_22 : 0 ≤ κ := div_nonneg (NNReal.coe_nonneg hi) hScIdentity_5.le
  have hMulEqFieldSimp_2 : κ * lo = hi := by rw [algebraMapIntermediateField_7]; field_simp
  have hr0 : 0 ≤ r := le_trans (RadialMetricAction.valueNonneg _) hr
  set o' : ℝ := (hi : ℝ) * b - α₁ - κ * α₂ + (1 + κ) * δ * r with ho'
  have key : ∀ v' : Fin 2, ∑ w, ValuationLamCondition P D.saturatedFiltration w q ≤ κ * ValuationLamCondition P D.saturatedFiltration ((((v' : ℕ) : ℤ)) : ZMod P) q + o' := by
    intro v'
    set p : AlgebraicClosureZMod P × AlgebraicClosureZMod P := (submatrixEqMul P ((((v' : ℕ) : ℤ)) : ZMod P), 1) with optionEquivLeftInProof_9
    have hp : p ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    set H := resInProof_2 P D.saturatedFiltration p with hH
    have hp' : ((0 : ℚ), (1 : ℚ)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    have hHn : radius H ≤ r := by
      have hPowEqMatrix := resIdentity_16 P D.saturatedFiltration hp hp'
      have h1 : radius H ^ 2 = radius (D.saturatedFiltration.fiber (0, 1)) ^ 2 := by
        rw [L2Filtration.powEqIntegral, L2Filtration.powEqIntegral, hH, hPowEqMatrix]
      have ha := RadialMetricAction.valueNonneg H
      have hb' := RadialMetricAction.valueNonneg (D.saturatedFiltration.fiber (0, 1))
      nlinarith
    have hI := matrixBound_48 P D.saturatedFiltration hy q hp
    have hIooIdentity := zModLeMatrix P D.saturatedFiltration ((v' : ℕ) : ℤ) (hx v') hq
    have hpos := matrixBound_26 P D hp imageInProof_22
    have hBoxEqBy := RadialMetricAction.matrixBound H (A.reduceFiltration P T₀) (A.reduceFiltration P imageInProof_22)
    rw [hT, RadialMetricAction.matrixEqZero] at hBoxEqBy
    have hMatrixBoundIdentity := RadialMetricAction.matrixBound H (A.reduceFiltration P F₁) (A.reduceFiltration P (F₂ v'))
    rw [hF v'] at hMatrixBoundIdentity
    have hy1 : |conePairing H (A.reduceFiltration P y) - conePairing H (A.reduceFiltration P (hi • F₁))| ≤ radius H * dist (A.reduceFiltration P y) (A.reduceFiltration P (hi • F₁)) :=
      RadialMetricAction.matrixLeDist_2 _ _ _
    have hx1 : |conePairing H (A.reduceFiltration P (x v')) - conePairing H (A.reduceFiltration P (lo • F₂ v'))| ≤
        radius H * dist (A.reduceFiltration P (x v')) (A.reduceFiltration P (lo • F₂ v')) := RadialMetricAction.matrixLeDist_2 _ _ _
    have hdy : dist (A.reduceFiltration P y) (A.reduceFiltration P (hi • F₁)) ≤ δ := le_trans (ArithmeticProofFramework.ResidueGeometry.distBound_3 P _ _) distInProof_13
    have hdx : dist (A.reduceFiltration P (x v')) (A.reduceFiltration P (lo • F₂ v')) ≤ δ :=
      le_trans (ArithmeticProofFramework.ResidueGeometry.distBound_3 P _ _) (hxd v')
    rw [ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.matrixIdentity_2] at hy1
    rw [ArithmeticGaussianGeometry.resIdentity] at hdy
    rw [ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.matrixIdentity_2] at hx1
    rw [ArithmeticGaussianGeometry.resIdentity] at hdx
    have hny : radius H * dist (A.reduceFiltration P y) (hi • A.reduceFiltration P F₁) ≤ r * δ :=
      mul_le_mul hHn hdy dist_nonneg hr0
    have hnx : radius H * dist (A.reduceFiltration P (x v')) (lo • A.reduceFiltration P (F₂ v')) ≤ r * δ :=
      mul_le_mul hHn hdx dist_nonneg hr0
    have hy2 := (abs_le.1 hy1).2
    have hx2 := (abs_le.1 hx1).2
    have hc : (lo : ℝ) * conePairing H (A.reduceFiltration P (F₂ v')) ≥ α₂ - ValuationLamCondition P D.saturatedFiltration ((((v' : ℕ) : ℤ)) : ZMod P) q - r * δ := by
      have := h₂ v'; linarith
    have hc' : (hi : ℝ) * conePairing H (A.reduceFiltration P (F₂ v')) ≥
        κ * (α₂ - ValuationLamCondition P D.saturatedFiltration ((((v' : ℕ) : ℤ)) : ZMod P) q - r * δ) := by
      have := mul_le_mul_of_nonneg_left hc hValueNonneg_22
      rw [← hMulEqFieldSimp_2]; nlinarith [this]
    have hbt : conePairing H (A.reduceFiltration P T₀) ≤ b := by linarith
    have ha : (hi : ℝ) * conePairing H (A.reduceFiltration P F₁) ≤ (hi : ℝ) * (b - conePairing H (A.reduceFiltration P (F₂ v'))) :=
      mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg hi)
    rw [ho']
    nlinarith [h₁, hI, hIooIdentity, hy2, hny, hc', ha]
  have mvPolynomialInProof : ∑ w, ValuationLamCondition P D.saturatedFiltration w q ≤ κ * ValuationLamCondition P D.saturatedFiltration 0 q + o' := by simpa using key 0
  have k1Impl : ∑ w, ValuationLamCondition P D.saturatedFiltration w q ≤ κ * ValuationLamCondition P D.saturatedFiltration 1 q + o' := by simpa using key 1
  have h01Impl : (0 : ZMod P) ≠ 1 := by
    haveI : Fact (1 < (P : ℕ)) := ⟨P.2.one_lt⟩
    exact zero_ne_one
  have hsum2 : ValuationLamCondition P D.saturatedFiltration 0 q + ValuationLamCondition P D.saturatedFiltration 1 q ≤ ∑ w, ValuationLamCondition P D.saturatedFiltration w q := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({0, 1} : Finset (ZMod P)))
      (fun w _ _ => valueNonneg_38 P D.saturatedFiltration w q)
    rwa [Finset.sum_pair h01Impl] at this
  have hm0 := valueNonneg_38 P D.saturatedFiltration 0 q
  have hm1 := valueNonneg_38 P D.saturatedFiltration 1 q
  have hmax : o' ≤ max o' 0 := le_max_left _ _
  rcases le_total (ValuationLamCondition P D.saturatedFiltration 0 q) (ValuationLamCondition P D.saturatedFiltration 1 q) with h | h
  · have := mul_le_mul_of_nonneg_right infinitePlaceInProof_41 hm0
    linarith
  · have := mul_le_mul_of_nonneg_right infinitePlaceInProof_41 hm1
    linarith

theorem zModLeErr {k : ℕ} (hk : 1 ≤ k) (D : BinaryForms.Data A.M k) (supportMonomialData_12 : BinaryForms.Data A.M (k + 1))
    (Dv : Fin 2 → BinaryForms.Data A.M (k + 1))
    (hgi : ∀ w : Fin k, supportMonomialData_12.g w.castSucc = D.g w) (hzi : ∀ w : Fin k, supportMonomialData_12.z w.castSucc = D.z w)
    (hCastSuccIdentity_2 : ∀ w : Fin k, supportMonomialData_12.R w.castSucc = D.R w)
    (hgvImpl : ∀ v (w : Fin k), (Dv v).g w.castSucc = D.g w) (hzvImpl : ∀ v (w : Fin k), (Dv v).z w.castSucc = D.z w)
    (hValueEqZero_16 : ∀ v (w : Fin k), (Dv v).R w.castSucc = D.R w)
    {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) (infinitePlaceInProof_41 : (hi / lo : ℝ) ≤ 19 / 10)
    {T₀ imageInProof_22 F₁ : A.M.F} (F₂ : Fin 2 → A.M.F) (hT : A.reduceFiltration P T₀ ⊞₂ A.reduceFiltration P imageInProof_22 = 0)
    (hF : ∀ v, A.reduceFiltration P F₁ ⊞₂ A.reduceFiltration P (F₂ v) = A.reduceFiltration P T₀) {R q : ℕ} (hq : 2 * R ≤ q) {y : A.M.F}
    (x : Fin 2 → A.M.F) (hy : IsIntegerStepWithin y R) (hx : ∀ v, IsIntegerStepWithin (x v) R)
    (lastInProof_9 : supportMonomialData_12.g (Fin.last k) = toZeroMatrix OnePoint.infty) (lastInProof_7 : supportMonomialData_12.z (Fin.last k) = y)
    (lastInProof_8 : supportMonomialData_12.R (Fin.last k) = R)
    (hgl : ∀ v : Fin 2, (Dv v).g (Fin.last k) = zMod_9 ((v : ℕ) : ℤ)) (hzlImpl : ∀ v, (Dv v).z (Fin.last k) = x v)
    (lastInProof_6 : ∀ v, (Dv v).R (Fin.last k) = R)
    {δ : ℝ} (distInProof_13 : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ)
    {rangeIoiDivisorsImage_2 D₁ m₁ m₂ err : ℝ} (hErrBound : 0 ≤ err)
    (hz : ∀ w, (k : ℝ) ^ 2 * radius (D.z w) ^ 2 ≤ (k : ℝ) ^ 2 * rangeIoiDivisorsImage_2 + err)
    (hh : radius (D.saturatedFiltration.fiber (0, 1)) ^ 2 ≤ (k : ℝ) ^ 2 * rangeIoiDivisorsImage_2 - 2 * k * D₁ + err)
    (hinf : (k : ℝ) ^ 2 * rangeIoiDivisorsImage_2 + 2 * k * hi * m₁ - err ≤ radius (supportMonomialData_12.saturatedFiltration.fiber (0, 1)) ^ 2)
    (hvImpl : ∀ v, (k : ℝ) ^ 2 * rangeIoiDivisorsImage_2 - 2 * k * D₁ + 2 * k * lo * m₂ - err ≤ radius ((Dv v).saturatedFiltration.fiber (0, 1)) ^ 2)
    (hb : -(k * hi * (m₁ + m₂)) - err ≤ hi * ∑ w, conePairing (D.z w) imageInProof_22)
    (hynImpl : radius y ^ 2 ≤ err) (hxn : ∀ v, radius (x v) ^ 2 ≤ err) (hδ : δ * radius (D.saturatedFiltration.fiber (0, 1)) ≤ err) :
    ∑ v : ZMod P, ValuationLamCondition P D.saturatedFiltration v q ≤ 300 * err := by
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
  have hMaxEqBy_3 : D.saturatedFiltration.ringHomEqSupport ≤ ((k : ℝ) ^ 2 * rangeIoiDivisorsImage_2 + err - r ^ 2) / 2 := by
    have : (k : ℝ) ^ 2 * (rangeIoiDivisorsImage_2 + err / (k : ℝ) ^ 2) = (k : ℝ) ^ 2 * rangeIoiDivisorsImage_2 + err := by field_simp
    rw [this] at torsionPoints
    exact torsionPoints
  have hci := lastBound_2 D supportMonomialData_12 hgi hzi hCastSuccIdentity_2 hp
  rw [lastInProof_9, lastInProof_7, lastInProof_8] at hci
  have h₁ : (k : ℝ) * hi * m₁ - 2 * err ≤ D.saturatedFiltration.matrixLimUnder (toZeroMatrix OnePoint.infty) y R - D.saturatedFiltration.ringHomEqSupport := by
    nlinarith [hci, hinf, hynImpl, hMaxEqBy_3]
  have h₂ : ∀ w : Fin 2, (k : ℝ) * lo * m₂ - 2 * err ≤ D.saturatedFiltration.matrixLimUnder (zMod_9 ((w : ℕ) : ℤ)) (x w) R := by
    intro w
    have hcvImpl := lastBound_2 D (Dv w) (hgvImpl w) (hzvImpl w) (hValueEqZero_16 w) hp
    rw [hgl w, hzlImpl w, lastInProof_6 w] at hcvImpl
    nlinarith [hcvImpl, hvImpl w, hxn w, hh]
  have hb' : -((k : ℝ) * (m₁ + m₂) + err / hi) ≤ ∑ w, conePairing (D.z w) imageInProof_22 := by
    have : -((k : ℝ) * (m₁ + m₂) + err / hi) = (-(k * hi * (m₁ + m₂)) - err) / hi := by
      field_simp
      ring
    rw [this, div_le_iff₀ hLtOfLtOfLeIdentity_2]
    linarith [hb]
  have key := zModLeMax P D hlo hlh infinitePlaceInProof_41 F₂ hT hF hq x hy hx distInProof_13 hxd h₁ h₂ hb' le_rfl
  have hq' : (0 : ℝ) ≤ (hi / lo : ℝ) := by positivity
  have ho : (hi : ℝ) * ((k : ℝ) * (m₁ + m₂) + err / hi) - ((k : ℝ) * hi * m₁ - 2 * err) -
      (hi / lo : ℝ) * ((k : ℝ) * lo * m₂ - 2 * err) + (1 + (hi / lo : ℝ)) * δ * r ≤ 15 * err := by
    have e1 : (hi : ℝ) * ((k : ℝ) * (m₁ + m₂) + err / hi) = k * hi * (m₁ + m₂) + err := by
      field_simp
    have e2 : (hi / lo : ℝ) * ((k : ℝ) * lo * m₂ - 2 * err) = k * hi * m₂ - (hi / lo : ℝ) * (2 * err) := by
      field_simp
    rw [e1, e2]
    have : (1 + (hi / lo : ℝ)) * δ * r ≤ (1 + (hi / lo : ℝ)) * err := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hδ (by positivity)
    nlinarith [this, hq', hErrBound, mul_le_mul_of_nonneg_right infinitePlaceInProof_41 hErrBound]
  calc ∑ v : ZMod P, ValuationLamCondition P D.saturatedFiltration v q ≤ 20 * max _ 0 := key
    _ ≤ 20 * (15 * err) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact max_le ho (by positivity)
    _ = 300 * err := by ring

end ArtinLSeries.BoxTileEstimates

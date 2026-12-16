module
public import P.ResidueBoxFamilies.ParameterRegimes.LamSqrtNonneg
public import P.ResidueBoxFamilies.ParameterRegimes.MatrixMatrixIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArtinLSeries.FilterExpCondition.NSideTheory_2.TPowEnvTheory

theorem oneLeMul_13 {κ a : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) (ha2Impl : a ≤ 1 / 2) (h : κ * (1 - a) = 1) :
    1 ≤ κ ∧ κ ≤ 2 ∧ κ - 1 ≤ 2 * a := by
  have h1 : 1 ≤ κ := by nlinarith [mul_nonneg hκ ha]
  have h2 : κ ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_left ha2Impl hκ]
  exact ⟨h1, h2, by nlinarith [mul_le_mul_of_nonneg_right h2 ha]⟩

theorem addLePow_5 {κ X B : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hX : X ≤ B) (hB : 0 ≤ B) : κ * X ≤ 2 * B := by
  nlinarith [mul_le_mul_of_nonneg_left hX h0, mul_le_mul_of_nonneg_right h2 hB]

theorem lenLeAdd_2 {κ D₀ W D' Q₁ len P y Θ : ℝ} (h1 : 1 ≤ κ) (hκ : κ - 1 ≤ 8 * (Θ ^ 9)⁻¹)
    (hΘ : 10 ≤ Θ) (heq : D₀ + W = D') (hD' : D' ≤ 2 * y * Θ ^ 2) (hy : 0 ≤ y)
    (hQ₁ : 0 ≤ Q₁) (hAlgebraMapNeZero : 0 ≤ len) (hP : 0 ≤ P) (hsum' : Q₁ + (len + 2) * P ≤ y / (100 * Θ)) :
    κ * (D₀ + W + Q₁ + len * P) + P ≤ D' + y / Θ := by
  have hFrameIdentity_4 : 0 < Θ := by linarith
  have hQ : 0 ≤ Q₁ + len * P := add_nonneg hQ₁ (mul_nonneg hAlgebraMapNeZero hP)
  have hsum : Q₁ + len * P + P ≤ y / (100 * Θ) := by linarith
  clear hsum'
  generalize len * P = Q₂ at hQ hsum ⊢
  have hz0Impl : 0 ≤ y / Θ := div_nonneg hy hFrameIdentity_4.le
  have hMulEqDivDiv : y / (100 * Θ) = y / Θ / 100 := by rw [div_div, mul_comm]
  rw [hMulEqDivDiv] at hsum
  have hPowEqBy_111 : y / Θ ≤ y * Θ ^ 2 := by
    rw [div_le_iff₀ hFrameIdentity_4]
    have h3 : 1 ≤ Θ ^ 2 * Θ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 hy]
  have hX : D₀ + W + Q₁ + Q₂ = D' + (Q₁ + Q₂) := by rw [← heq]; ring
  rw [hX]
  have hB : D' + (Q₁ + Q₂) ≤ 3 * y * Θ ^ 2 := by nlinarith
  have hk0Impl : 0 ≤ κ - 1 := by linarith
  have hs : (κ - 1) * (D' + (Q₁ + Q₂)) ≤ 8 * (Θ ^ 9)⁻¹ * (3 * y * Θ ^ 2) :=
    (mul_le_mul_of_nonneg_left hB hk0Impl).trans (mul_le_mul_of_nonneg_right hκ (by positivity))
  have zMod_269 : 48 * Θ ≤ Θ ^ 7 := by
    calc 48 * Θ ≤ 10 ^ 6 * Θ := by nlinarith
      _ ≤ Θ ^ 6 * Θ := by gcongr
      _ = Θ ^ 7 := by ring
  have hsmImpl : 8 * (Θ ^ 9)⁻¹ * (3 * y * Θ ^ 2) ≤ y / Θ / 2 := by
    have hc2Impl : (Θ ^ 2)⁻¹ * Θ ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
    have e : 8 * (Θ ^ 9)⁻¹ * (3 * y * Θ ^ 2) = 24 * y * (Θ ^ 7)⁻¹ := by
      rw [show Θ ^ 9 = Θ ^ 7 * Θ ^ 2 by ring, mul_inv]
      linear_combination (24 * y * (Θ ^ 7)⁻¹) * hc2Impl
    have hi : (Θ ^ 7)⁻¹ ≤ (48 * Θ)⁻¹ := inv_anti₀ (by positivity) zMod_269
    rw [e, show y / Θ / 2 = 24 * y * (48 * Θ)⁻¹ by rw [mul_inv]; ring]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  nlinarith

theorem lenLePow_6 {κ ρ sM A N len s2 Θ : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hΘ : 1000 ≤ Θ) (hOneLeSM : 1 ≤ sM)
    (hρ : ρ ≤ Θ) (hA0Impl : 0 ≤ A) (hA : A ≤ 12 / 1000 * Θ ^ 2 * sM) (hN : N ≤ 2 * Θ)
    (hl : len ≤ 2 * Θ) (hs0 : 0 ≤ s2) (hs1 : s2 ≤ 1) :
    κ * (ρ * sM + N * A + len * s2) + s2 ≤ Θ ^ 3 * sM := by
  have hFrameIdentity_4 : 0 ≤ Θ := by linarith
  have hSqrtEqSqrtNonneg_2 : 0 ≤ sM := by linarith
  have a1 : ρ * sM ≤ Θ * sM := mul_le_mul_of_nonneg_right hρ hSqrtEqSqrtNonneg_2
  have a2 : N * A ≤ 2 * Θ * (12 / 1000 * Θ ^ 2 * sM) := mul_le_mul hN hA hA0Impl (by linarith)
  have a3 : len * s2 ≤ 2 * Θ * 1 := mul_le_mul hl hs1 hs0 (by linarith)
  have hB0 : 0 ≤ Θ * sM + 2 * Θ * (12 / 1000 * Θ ^ 2 * sM) + 2 * Θ * 1 := by positivity
  have hκ := addLePow_5 h0 h2 (show ρ * sM + N * A + len * s2 ≤ _ by linarith) hB0
  have b1Impl : 1000 * (Θ * sM) ≤ Θ ^ 3 * sM := by
    have e : Θ ^ 3 * sM = Θ ^ 2 * (Θ * sM) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg hFrameIdentity_4 hSqrtEqSqrtNonneg_2)
  have b2Impl : Θ ≤ Θ * sM := le_mul_of_one_le_right hFrameIdentity_4 hOneLeSM
  nlinarith

theorem lenLeAdd_3 {κ o N len q2Impl s1 r Θ : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hΘ : 1 ≤ Θ) (ho : 0 ≤ o)
    (inlInr : 0 ≤ N) (hN : N ≤ 2 * Θ) (hAlgebraMapNeZero : 0 ≤ len) (hl : len ≤ 2 * Θ) (hq0Impl : 0 ≤ q2Impl)
    (hq : 1000 * Θ * q2Impl ≤ s1) (hr0 : 0 ≤ r) (hr : r ≤ 30 * q2Impl) :
    κ * (o + N * (100 * q2Impl + r) + len * (2 * q2Impl)) + q2Impl ≤ 2 * o + s1 := by
  have a1 : N * (100 * q2Impl + r) ≤ 2 * Θ * (130 * q2Impl) :=
    mul_le_mul hN (by linarith) (by linarith) (by linarith)
  have a2 : len * (2 * q2Impl) ≤ 2 * Θ * (2 * q2Impl) := mul_le_mul_of_nonneg_right hl (by linarith)
  have a3 : 0 ≤ N * (100 * q2Impl + r) := mul_nonneg inlInr (by linarith)
  have a4Impl : 0 ≤ len * (2 * q2Impl) := mul_nonneg hAlgebraMapNeZero (by linarith)
  have hB := addLePow_5 h0 h2 (le_refl (o + N * (100 * q2Impl + r) + len * (2 * q2Impl))) (by linarith)
  have ackBound_2 : 1 * q2Impl ≤ Θ * q2Impl := mul_le_mul_of_nonneg_right hΘ hq0Impl
  nlinarith

theorem addLeQ {κ ε Z₁ Z₂ o₁ q : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hq : 0 ≤ q) (hε : ε ≤ q / 100)
    (hZImpl : Z₁ + Z₂ ≤ q / 100) (ho : o₁ ≤ q / 100) : κ * (ε + Z₁ + Z₂) + o₁ ≤ q := by
  have := addLePow_5 h0 h2 (show ε + Z₁ + Z₂ ≤ q / 50 by linarith) (by linarith)
  linarith

theorem powLeLen_2 {U N len prodEqZero ℓ Θ : ℝ} (hΘ : 1000 ≤ Θ) (inlInr : 0 ≤ N) (hN : N ≤ 2 * Θ)
    (hl : len ≤ 2 * Θ) (hValueNonneg_25 : 0 ≤ ℓ) (hℓ : 1000000 * ℓ ≤ 3 * Θ) (hk : prodEqZero ≤ ℓ) :
    U - Θ ^ 3 ≤ U - (N * (prodEqZero + 50 * ℓ) + len * (10 * ℓ)) - 10 * ℓ := by
  have hFrameIdentity_4 : 0 ≤ Θ := by linarith
  have a1 : N * (prodEqZero + 50 * ℓ) ≤ N * (51 * ℓ) := mul_le_mul_of_nonneg_left (by linarith) inlInr
  have a2 : N * (51 * ℓ) ≤ 2 * Θ * (51 * ℓ) := mul_le_mul_of_nonneg_right hN (by linarith)
  have a3 : len * (10 * ℓ) ≤ 2 * Θ * (10 * ℓ) := mul_le_mul_of_nonneg_right hl (by linarith)
  have a4Impl : Θ * (1000000 * ℓ) ≤ Θ * (3 * Θ) := mul_le_mul_of_nonneg_left hℓ hFrameIdentity_4
  have ackBound_2 : Θ * Θ * 1000 ≤ Θ * Θ * Θ := mul_le_mul_of_nonneg_left hΘ (mul_nonneg hFrameIdentity_4 hFrameIdentity_4)
  have ackBound_3 : Θ * 1 ≤ Θ * Θ := mul_le_mul_of_nonneg_left (by linarith) hFrameIdentity_4
  nlinarith

theorem lenLePow_5 {κ δ N len o s1 o₁ r hENNRealEqBy_5 Θ : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hΘ : 1000 ≤ Θ)
    (hδ : 0 ≤ δ) (ho : 0 ≤ o) (inlInr : 0 ≤ N) (hN : N ≤ 2 * Θ) (hAlgebraMapNeZero : 0 ≤ len) (hl : len ≤ 2 * Θ)
    (hs0 : 0 ≤ s1) (hs : s1 ≤ o₁) (hr0 : 0 ≤ r) (hr : r ≤ 100 * o₁) (hη : 0 ≤ hENNRealEqBy_5) :
    κ * (δ + N * (100 * (o + s1 / 4) + 5 * o₁ + r + Θ ^ 4 * hENNRealEqBy_5) + len * o₁) + o₁ ≤
      2 * δ + Θ ^ 6 * (o + o₁ + hENNRealEqBy_5) := by
  have hFrameIdentity_4 : 0 ≤ Θ := by linarith
  have hOneStrictBound_2 : 1 ≤ Θ := by linarith
  have ho₁ : 0 ≤ o₁ := le_trans hs0 hs
  have hI0 : 0 ≤ 100 * (o + s1 / 4) + 5 * o₁ + r + Θ ^ 4 * hENNRealEqBy_5 := by positivity
  have hI : 100 * (o + s1 / 4) + 5 * o₁ + r + Θ ^ 4 * hENNRealEqBy_5 ≤ 100 * o + 130 * o₁ + Θ ^ 4 * hENNRealEqBy_5 := by
    linarith
  have a1 := mul_le_mul hN hI hI0 (by linarith : (0 : ℝ) ≤ 2 * Θ)
  have a2 : len * o₁ ≤ 2 * Θ * o₁ := mul_le_mul_of_nonneg_right hl ho₁
  have a3 := mul_nonneg inlInr hI0
  have a4Impl : 0 ≤ len * o₁ := mul_nonneg hAlgebraMapNeZero ho₁
  have hB := addLePow_5 h0 h2
    (le_refl (δ + N * (100 * (o + s1 / 4) + 5 * o₁ + r + Θ ^ 4 * hENNRealEqBy_5) + len * o₁)) (by linarith)
  have k5 : (1000 : ℝ) ≤ Θ ^ 5 := by
    calc (1000 : ℝ) ≤ Θ := hΘ
      _ = Θ * 1 ^ 4 := by ring
      _ ≤ Θ * Θ ^ 4 := by gcongr
      _ = Θ ^ 5 := by ring
  have k1Impl : 1000 * Θ ≤ Θ ^ 6 := by
    calc 1000 * Θ ≤ Θ ^ 5 * Θ := mul_le_mul_of_nonneg_right k5 hFrameIdentity_4
      _ = Θ ^ 6 := by ring
  have k2Impl : 4 * Θ ^ 5 ≤ Θ ^ 6 := by
    calc 4 * Θ ^ 5 ≤ Θ * Θ ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = Θ ^ 6 := by ring
  nlinarith [mul_le_mul_of_nonneg_right k1Impl ho, mul_le_mul_of_nonneg_right k1Impl ho₁,
    mul_le_mul_of_nonneg_right k2Impl hη, mul_le_mul_of_nonneg_right hOneStrictBound_2 ho₁]

theorem sqrtBound_69 {Θ : ℝ} (hΘ : 10 ≤ Θ) : Real.sqrt ((Θ + 2) * Real.log 2 + 1) ≤ Θ := by
  have hl2Impl : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have h1 := mul_le_mul_of_nonneg_left hl2Impl.le (by linarith : (0 : ℝ) ≤ Θ + 2)
  calc Real.sqrt ((Θ + 2) * Real.log 2 + 1) ≤ Real.sqrt (Θ ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
    _ = Θ := Real.sqrt_sq (by linarith)

theorem mulLePow_127 {s z ℓ Θ : ℝ} (hs : 0 ≤ s) (hz : z ≤ Θ) (hΘ : 0 ≤ Θ) (hValueNonneg_25 : 0 ≤ ℓ)
    (hℓ : 1000000 * ℓ ≤ 3 * Θ) : 2000 * (s * z) * (2 * ℓ) ≤ 12 / 1000 * Θ ^ 2 * s := by
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hs) hValueNonneg_25
  have h2 := mul_le_mul_of_nonneg_left hℓ (mul_nonneg hs hΘ)
  nlinarith [h1, h2]

end ArtinLSeries.FilterExpCondition.NSideTheory_2.TPowEnvTheory

namespace ArtinLSeries.FilterExpCondition.NSideTheory_2
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory ArtinLSeries.FilterExpCondition

set_option maxHeartbeats 800000 in
theorem sumEqMatrixMatrix (algebraMapInProof matrixInProof_11 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * algebraMapInProof + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (algebraMapInProof + matrixInProof_11 + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : SqrtData (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m) (hN : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s))
    (F : AlgebraMapLenLogEnvData algebraMapInProof c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    (∀ κ : ℝ≥0, (κ : ℝ) * (1 - 2 * L.sum * toNNRealAlgebraMap Θ) = 1 →
    (κ : ℝ) ≤ sc.T ^ 2 ∧ 1 ≤ (κ : ℝ) ∧ sc.e ≤ (sc.T ^ cS)⁻¹ ∧
    (κ * (matrixMatrix_3 h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), elimInrDep_3 η m f s * ((e' s : ℝ) - e s) +
      L.sum * lamSqrt algebraMapInProof sc h η (Fintype.card (Λ × Fin (m + 1))) (matrixValuationSubring algebraMapInProof Θ) (Θ ^ 4) (algebraMapToNNReal h Θ) (Θ ^ (-c₁) / 4)
        (sqrtLog_4 (minSqrt sc G (matrixValuationSubring algebraMapInProof Θ))) (generalTypeAdjoin algebraMapInProof h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3))) + (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) ≤
      matrixMatrix_3 h η m f e' (E + 1 / Θ)) ∧
    (κ * (ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) + L.sum * (2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
      Real.log (sc.T ^ 2)) + L.length * (sc.T ^ 2)⁻¹) + (sc.T ^ 2)⁻¹ ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)) ∧
    (κ * (o + L.sum * (100 * (sc.T ^ 2)⁻¹ + 30 / (generalTypeAdjoin algebraMapInProof h Θ : ℝ)) + L.length * (2 * (sc.T ^ 2)⁻¹)) +
      (sc.T ^ 2)⁻¹ ≤ 2 * o + sc.T⁻¹) ∧
    (κ * (ε + L.sum * ((Θ ^ 4) ^ algebraMapInProof * (Real.sqrt (sqrtLog_4 (minSqrt sc G (matrixValuationSubring algebraMapInProof Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) +
      L.length * o₁ sc) + o₁ sc ≤ Θ ^ (-c₁)) ∧
    (U - Θ ^ 3 ≤ U - (L.sum * (Real.log (matrixValuationSubring algebraMapInProof Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) -
      10 * Real.log sc.T) ∧
    ∀ δ : ℝ, 0 ≤ δ → κ * (δ + L.sum * (100 * (o + sc.T⁻¹ / 4) + 5 * o₁ sc + 100 / (generalTypeAdjoin algebraMapInProof h Θ : ℝ) +
      Θ ^ 4 * Real.sqrt η) + L.length * o₁ sc) + o₁ sc ≤ 2 * δ + Θ ^ 6 * (o + o₁ sc + Real.sqrt η)) := by
  intro κ hκ
  have hc' : 1000000 * (algebraMapInProof + matrixInProof_11 + cS + ⌈c₁⌉₊ + 1) ≤ c := by norm_num at hc; omega
  have hce : 10 ^ 6 * (algebraMapInProof + ⌈c₁⌉₊ + 1) ≤ c := le_trans (Nat.mul_le_mul_left _ (by omega)) hc
  obtain ⟨hK0, hAlgebraMap_14, hAlgebraMap_10, hAlgebraMap_18⟩ := lamSqrtNonneg algebraMapInProof c₁ hc₁ c hce F
  have hLogEqBy_58 : 1000000 ≤ c := by omega
  have hc6Impl : (1000000 : ℝ) ≤ c := by exact_mod_cast hLogEqBy_58
  have hΘ : (10 : ℝ) ^ 9 ≤ Θ := F.leTransLe
  have rowInProof_10 : (1000 : ℝ) ≤ Θ := by linarith
  have hPowEqInvAnti : (10 : ℝ) ≤ Θ := by linarith
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hLogEqLogNonneg_5 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hℓ : 1000000 * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right hc6Impl hLogEqLogNonneg_5) F.hLogLeMul
  have inlInr : (0 : ℝ) ≤ L.sum := Nat.cast_nonneg _
  have hLogBound_64 : (L.sum : ℝ) ≤ 2 * Θ := F.expBound_3
  have hAlgebraMapNeZero : (0 : ℝ) ≤ L.length := Nat.cast_nonneg _
  have hl : (L.length : ℝ) ≤ 2 * Θ := le_trans F.finBound F.expBound_3
  have hh1Impl : (1 : ℝ) ≤ h := (one_le_pow₀ coefficientNormInProof : (1 : ℝ) ≤ sc.T ^ 3).trans (F.T_pow 3 (by omega))
  have hh : (0 : ℝ) ≤ h := by linarith
  have hPowBound_3 : 1000 * Θ ≤ sc.T := by
    calc 1000 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right rowInProof_10 hFrameIdentity_4.le
      _ = Θ ^ 2 := by ring
      _ ≤ sc.T := F.hPowBound_7 2 (by omega)
  have hTT : sc.T ≤ sc.T ^ 2 := by
    calc sc.T = sc.T * 1 := by ring
      _ ≤ sc.T * sc.T := mul_le_mul_of_nonneg_left coefficientNormInProof hT0Impl.le
      _ = sc.T ^ 2 := by ring
  have htT : sc.T ^ 2 ≤ (generalTypeAdjoin algebraMapInProof h Θ : ℝ) := by
    refine le_trans ?_ F.hLe_6
    rw [le_div_iff₀ (by positivity)]
    calc sc.T ^ 2 * Θ ^ (4 * algebraMapInProof + 10) ≤ sc.T ^ 2 * sc.T :=
          mul_le_mul_of_nonneg_left (F.hPowBound_7 _ (by omega)) (by positivity)
      _ = sc.T ^ 3 := by ring
      _ ≤ h := F.T_pow 3 (by omega)
  have hT2Impl : (sc.T ^ 2)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ hT0Impl hTT
  have hPowEqCoefficientNorm_2 : sc.T⁻¹ ≤ o₁ sc := by
    show sc.T⁻¹ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5))
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hθ : ((toNNRealAlgebraMap Θ : ℝ≥0) : ℝ) = (Θ ^ 10)⁻¹ := by
    have h10Impl : Θ ^ (10 : ℝ) = Θ ^ (10 : ℕ) := by exact_mod_cast Real.rpow_natCast Θ 10
    unfold toNNRealAlgebraMap
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg hFrameIdentity_4.le _), Real.rpow_neg hFrameIdentity_4.le, h10Impl]
  have intermediateFieldIndepConditionMap : Θ * (Θ ^ 10)⁻¹ = (Θ ^ 9)⁻¹ := by
    rw [show Θ ^ 10 = Θ * Θ ^ 9 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ hFrameIdentity_4.ne', one_mul]
  have ha0 : 0 ≤ 2 * (L.sum : ℝ) * (toNNRealAlgebraMap Θ : ℝ) := by positivity
  have ha : 2 * (L.sum : ℝ) * (toNNRealAlgebraMap Θ : ℝ) ≤ 4 * (Θ ^ 9)⁻¹ := by
    rw [hθ]
    calc 2 * (L.sum : ℝ) * (Θ ^ 10)⁻¹ ≤ 2 * (2 * Θ) * (Θ ^ 10)⁻¹ := by gcongr
      _ = 4 * (Θ * (Θ ^ 10)⁻¹) := by ring
      _ = 4 * (Θ ^ 9)⁻¹ := by rw [intermediateFieldIndepConditionMap]
  have h9Impl : (Θ ^ 9)⁻¹ ≤ 1 / 100 := by
    have hmarkedImpl : (100 : ℝ) ≤ Θ ^ 9 := by
      calc (100 : ℝ) ≤ 10 ^ 9 := by norm_num
        _ ≤ Θ ^ 9 := by gcongr
    rw [one_div]; exact inv_anti₀ (by norm_num) hmarkedImpl
  obtain ⟨hk1Impl, hk2Impl, hk3⟩ := TPowEnvTheory.oneLeMul_13 (NNReal.coe_nonneg κ) ha0 (by linarith) hκ
  have hKBound_2 : (κ : ℝ) - 1 ≤ 8 * (Θ ^ 9)⁻¹ := by linarith
  have hValueNonneg_22 : (0 : ℝ) ≤ κ := NNReal.coe_nonneg κ
  refine ⟨le_trans hk2Impl (by linarith), hk1Impl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact H.env.addLeLog.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega)))
  ·
    have hOneBound_22 : η ≤ 1 / 100 := by
      refine F.hLe_3.trans ?_
      calc Θ ^ (-(c : ℝ)) ≤ Θ ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 (by linarith)
        _ = Θ⁻¹ := Real.rpow_neg_one Θ
        _ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    have hMBound_6 : (m : ℝ) ≤ Θ := by
      have hMeasurableConstIdentity : (1 : ℝ) ≤ m := by exact_mod_cast hm
      calc (m : ℝ) = m * 1 := by ring
        _ ≤ m * m := mul_le_mul_of_nonneg_left hMeasurableConstIdentity (Nat.cast_nonneg m)
        _ = (m : ℝ) ^ 2 := by ring
        _ ≤ Θ := F.addBound_122
    have hSubringIdentityNeValuation := matrixMatrixIdentity_3 hh F.hValuePos_2 hOneBound_22 H.subInProof H.valuationLeOne_2 H.addLeLog F.realInProof_25 H.hENonneg H.ackBound_10 hOneStrictBound_2 hMBound_6
    have hhT : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
    have hP0 : 0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) :=
      mul_nonneg (by positivity) (Real.log_nonneg (one_le_pow₀ hhT))
    have hEImpl : matrixMatrix_3 h η m f e' (E + 1 / Θ) =
        matrixMatrix_3 h η m f e' E + h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) / Θ := by
      unfold matrixMatrix_3; ring
    rw [hEImpl]
    exact TPowEnvTheory.lenLeAdd_2 hk1Impl hKBound_2 hPowEqInvAnti hSubringIdentityNeValuation.1 (hSubringIdentityNeValuation.2.2.1.trans_eq (by ring)) (by positivity)
      (mul_nonneg inlInr hK0) hAlgebraMapNeZero hP0 hAlgebraMap_14
  ·
    have hM0Impl : (0 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := Nat.cast_nonneg _
    have hOneLeSM : 1 ≤ Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith [F.hMBound_5])
    have hA : 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
        Real.log (sc.T ^ 2) ≤ 12 / 1000 * Θ ^ 2 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
      rw [Real.sqrt_mul hM0Impl, Real.log_pow]
      push_cast
      exact TPowEnvTheory.mulLePow_127 (Real.sqrt_nonneg _) (TPowEnvTheory.sqrtBound_69 hPowEqInvAnti) hFrameIdentity_4.le
        hLogEqLogNonneg_5 hℓ
    have hA0Impl : 0 ≤ 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
        Real.log (sc.T ^ 2) := mul_nonneg (by positivity) (Real.log_nonneg (one_le_pow₀ coefficientNormInProof))
    have hs1 : (sc.T ^ 2)⁻¹ ≤ 1 := by
      simpa using inv_anti₀ one_pos (one_le_pow₀ coefficientNormInProof : (1 : ℝ) ≤ sc.T ^ 2)
    exact TPowEnvTheory.lenLePow_6 hValueNonneg_22 hk2Impl rowInProof_10 hOneLeSM H.hTotalDegreeLeN hA0Impl hA hLogBound_64 hl (by positivity) hs1
  ·
    have hq : 1000 * Θ * (sc.T ^ 2)⁻¹ ≤ sc.T⁻¹ := by
      rw [show (sc.T ^ 2)⁻¹ = sc.T⁻¹ * sc.T⁻¹ by rw [sq, mul_inv]]
      calc 1000 * Θ * (sc.T⁻¹ * sc.T⁻¹) ≤ sc.T * (sc.T⁻¹ * sc.T⁻¹) :=
            mul_le_mul_of_nonneg_right hPowBound_3 (by positivity)
        _ = sc.T⁻¹ := by rw [← mul_assoc, mul_inv_cancel₀ hT0Impl.ne', one_mul]
    have hr : 30 / (generalTypeAdjoin algebraMapInProof h Θ : ℝ) ≤ 30 * (sc.T ^ 2)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) htT) (by norm_num)
    exact TPowEnvTheory.lenLeAdd_3 hValueNonneg_22 hk2Impl hOneStrictBound_2 H.hONonneg inlInr hLogBound_64 hAlgebraMapNeZero hl (by positivity) hq
      (by positivity) hr
  ·
    have hε : ε ≤ Θ ^ (-c₁) / 100 := by
      refine le_trans H.cardDepLe ?_
      have hcc : c₁ + 1 ≤ (c : ℝ) := by
        have h1 : ((⌈c₁⌉₊ + 1 : ℕ) : ℝ) ≤ c := by exact_mod_cast (by omega : ⌈c₁⌉₊ + 1 ≤ c)
        push_cast at h1
        linarith [Nat.le_ceil c₁]
      calc Θ ^ (-(c : ℝ)) ≤ Θ ^ (-c₁ + -1) := Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 (by linarith)
        _ = Θ ^ (-c₁) * Θ⁻¹ := by rw [Real.rpow_add hFrameIdentity_4, Real.rpow_neg_one]
        _ ≤ Θ ^ (-c₁) / 100 := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (by linarith))
            (Real.rpow_nonneg hFrameIdentity_4.le _)
    exact TPowEnvTheory.addLeQ hValueNonneg_22 hk2Impl (Real.rpow_nonneg hFrameIdentity_4.le _) hε hAlgebraMap_10 hAlgebraMap_18
  ·
    have hk0Impl : (0 : ℝ) < matrixValuationSubring algebraMapInProof Θ := lt_of_lt_of_le (by positivity) F.powLeCur
    have hkT : (matrixValuationSubring algebraMapInProof Θ : ℝ) ≤ sc.T := by
      refine le_trans F.submoduleMatrixBound ?_
      calc 2 * ((Θ ^ 4) ^ algebraMapInProof * Θ ^ 20) ≤ Θ * Θ ^ (4 * algebraMapInProof + 20) := by
            rw [← pow_mul, ← pow_add]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = Θ ^ (4 * algebraMapInProof + 21) := by ring
        _ ≤ sc.T := F.hPowBound_7 _ (by omega)
    exact TPowEnvTheory.powLeLen_2 rowInProof_10 inlInr hLogBound_64 hl hLogEqLogNonneg_5 hℓ (Real.log_le_log hk0Impl hkT)
  ·
    intro δ' hLe_2
    have hmarkedImpl : 100 / (generalTypeAdjoin algebraMapInProof h Θ : ℝ) ≤ 100 * o₁ sc := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left ((inv_anti₀ (by positivity) htT).trans (hT2Impl.trans hPowEqCoefficientNorm_2))
        (by norm_num)
    exact TPowEnvTheory.lenLePow_5 hValueNonneg_22 hk2Impl rowInProof_10 hLe_2 H.hONonneg inlInr hLogBound_64 hAlgebraMapNeZero hl
      (inv_nonneg.mpr hT0Impl.le) hPowEqCoefficientNorm_2 (by positivity) hmarkedImpl (Real.sqrt_nonneg η)

end ArtinLSeries.FilterExpCondition.NSideTheory_2

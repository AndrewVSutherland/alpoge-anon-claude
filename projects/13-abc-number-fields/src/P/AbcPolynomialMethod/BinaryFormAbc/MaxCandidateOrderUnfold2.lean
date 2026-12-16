import P.NumberFieldHouses.CandidateOrderBounds.MaxCandidateOrder

section

noncomputable section
namespace Arithmetic.BinaryForms
open Arithmetic.modularFormCard

private theorem addBound_416 {T q s u r l K' h o A N : ℝ} (hT : 8 ≤ T) (hq : 3 ≤ q) (hs : 0 ≤ s)
    (hu : 1 ≤ u)
    (hr : r = 6 * q * u) (hl : l = 6 * u * (q + 1) * (s + 1)) (hK : 4 * q ≤ K') (hh : 0 < h)
    (ho : 0 ≤ o)
    (hOLeH : 3 * (K' * (T * (l - (2 * s + 1)))) * o ≤ h) (hA : A ≤ q * h + o)
    (hN : N ≤ (q - 2 - 1 / u) * h) :
    (K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o)
        - T * ((r - 1) * l - (s + 1) * r) / r * (q * h - A + o) + h ≤
      T * (l - (2 * s + 1)) * (K' * (h - o) + (1 - 2 / r) * A - N - o) := by
  have hu0 : 0 < u := by linarith
  replace hK : 12 ≤ K' := by linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr2Impl : 2 ≤ r := by rw [hr]; nlinarith
  have h4 : 4 ≤ u * (q + 1) := by nlinarith
  have hPowEqPowLePowRight_48 : 24 * (s + 1) ≤ l := by
    rw [hl]; nlinarith [mul_le_mul_of_nonneg_right h4 (by linarith : (0:ℝ) ≤ s + 1)]
  have hT0Impl : 0 ≤ T := by linarith
  set G := T * (l - (2 * s + 1)) with hG
  have hG0Impl : 0 ≤ G := mul_nonneg hT0Impl (by linarith)
  set c := T * s + T * (l - 4 * s - 2) / r with hc
  have hc0 : 0 ≤ c := add_nonneg (mul_nonneg hT0Impl hs)
      (div_nonneg (mul_nonneg hT0Impl (by linarith)) hr0.le)
  have hA' : c * A ≤ c * (q * h + o) := mul_le_mul_of_nonneg_left hA hc0
  have hN' : G * N ≤ G * ((q - 2 - 1 / u) * h) := mul_le_mul_of_nonneg_left hN hG0Impl
  have h3 : G * (1 - 2 / r) * (q * h + o) - G * ((q - 2 - 1 / u) * h) - G * o =
      G * (2 + 2 / (3 * u)) * h - 2 * G * o / r := by
    rw [hr]; field_simp; ring
  have h5 : G * (2 / (3 * u)) = T * (4 * (q + 1) * (s + 1)) - T * (2 * (2 * s + 1)) / (3 * u) := by
    rw [hG, hl]; field_simp; ring
  have h6Impl : T * (2 * (2 * s + 1)) / (3 * u) ≤ T * (2 * (2 * s + 1)) / 3 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have h7 : 13 * T ≤ G * (2 + 2 / (3 * u)) - 2 * T * (l + s) := by
    have e : G * (2 + 2 / (3 * u)) = 2 * G + G * (2 / (3 * u)) := by ring
    rw [e, h5, hG]
    nlinarith [mul_nonneg (mul_nonneg hT0Impl (by linarith : (0:ℝ) ≤ q - 3))
        (by linarith : (0:ℝ) ≤ s + 1),
      mul_nonneg hT0Impl hs]
  have h8Impl : 13 * T * h ≤ (G * (2 + 2 / (3 * u)) - 2 * T * (l + s)) * h :=
    mul_le_mul_of_nonneg_right h7 hh.le
  have h9Impl : 2 * G * o / r ≤ G * o := by
    rw [div_le_iff₀ hr0]; nlinarith [mul_nonneg hG0Impl ho]
  have h10Impl : 2 * T * (l + s) * o ≤ 3 * G * o := by
    apply mul_le_mul_of_nonneg_right _ ho; rw [hG]; nlinarith
  have h11Impl : 12 * G * o ≤ K' * G * o := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hG0Impl) ho
  have e : G * (K' * (h - o) + (1 - 2 / r) * A - N - o) -
      ((K' * G + 2 * T * (l + s)) * (h + o)
        - (T * (l - (s + 1)) - T * l / r) * (q * h - A + o) + h) =
      (c * (q * h + o) - c * A) + (G * ((q - 2 - 1 / u) * h) - G * N) +
      (G * (1 - 2 / r) * (q * h + o) - G * ((q - 2 - 1 / u) * h) - G * o) - 2 * K' * G * o
        - 2 * T * (l + s) * (h + o) - h := by
    rw [hc, hG]; ring
  have hgr : T * ((r - 1) * l - (s + 1) * r) / r = T * (l - (s + 1)) - T * l / r := by
    field_simp; ring
  rw [hgr]
  rw [h3] at e
  have intermediateFieldInProof_131 : 8 * h ≤ T * h := mul_le_mul_of_nonneg_right hT hh.le
  linarith

private theorem addNonneg_6 {K D g q h o A : ℝ} (hg : 0 ≤ g)
    (hToNatIdentity : g * (q * h + o) ≤ K * (h + o))
    (hD : 0 ≤ D) (hAddNonneg_2 : 0 ≤ h + o) (hA0Impl : 0 ≤ A) :
    0 ≤ (K + D) * (h + o) - g * (q * h - A + o) := by
  have h1 : g * (q * h - A + o) ≤ g * (q * h + o) := mul_le_mul_of_nonneg_left (by linarith) hg
  nlinarith [mul_nonneg hD hAddNonneg_2]

private theorem maxCandidateOrderNonneg {q r : ℕ} {h o A J : ℝ} (w : IhCases r → ℝ) (hq : 2 ≤ q)
    (hr : 0 < r)
    (hJImpl : 0 < J) (ho : 0 ≤ o) : maxBeta q r (betaInProof q r h o A J w) = (h + o) / J := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have e1 : betaInProof q r h o A J w IhCases.polynomialMvPolynomial_4 = (h + o) / J := by simp [betaInProof]
  have e2 : betaInProof q r h o A J w IhCases.valuationEqSubring = (h + o) / J := by simp [betaInProof]
  have e3Impl : betaInProof q r h o A J w IhCases.beta = (q * h - A + o) / (r * J) := by simp [betaInProof]
  have e4 : betaInProof q r h o A J w IhCases.sMemEval = (A + o) / J := by simp [betaInProof]
  have hb : ((r : ℝ) * ((q * h - A + o) / (r * J)) + (A + o) / J) / q ≤ (h + o) / J := by
    rw [show (r : ℝ) * ((q * h - A + o) / (r * J)) + (A + o) / J = (q * h + 2 * o) / J by
      field_simp; ring]
    rw [div_div, div_le_div_iff₀ (by positivity) hJImpl]
    nlinarith [mul_nonneg ho hJImpl.le]
  rw [maxBeta, e1, e2, e3Impl, e4, max_eq_left hb, max_self]

theorem maxCandidateOrderUnfold_2 : MaxCandidateOrderInlCondition := by
  intro d q t s m κ h o A N w hd hq hh ho hOLeH hA0Impl hA hN
  have hr0 : 0 < maxCandidateOrder q t := by unfold maxCandidateOrder; positivity
  have hr2Impl : 2 ≤ maxCandidateOrder q t := by unfold maxCandidateOrder; nlinarith
  have hOneBound_36 : 6 * (s + 1) ≤ cardMaxCandidateOrder s q t := by
    have : 6 * 1 * 1 * (s + 1) ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega
    unfold cardMaxCandidateOrder; omega
  have hslImpl : 2 * s + 1 ≤ cardMaxCandidateOrder s q t := by omega
  have hrlImpl : (s + 1) * maxCandidateOrder q t ≤ (maxCandidateOrder q t - 1) * cardMaxCandidateOrder s q t := by
    calc (s + 1) * maxCandidateOrder q t ≤ cardMaxCandidateOrder s q t := by
          unfold maxCandidateOrder cardMaxCandidateOrder
          calc (s + 1) * (6 * q * (t + 1)) = 6 * (t + 1) * q * (s + 1) := by ring
            _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr; omega
      _ ≤ (maxCandidateOrder q t - 1) * cardMaxCandidateOrder s q t := Nat.le_mul_of_pos_left _ (by omega)
  have hP : 4 * q ≤ submoduleMaxBeta_2 q m := by unfold submoduleMaxBeta_2; nlinarith
  have hk : 10 * (2 * submoduleMaxBeta_2 q m + 9 * d * q) ≤ arithmeticAbelianHeights_8 s m κ d q t := by
    have hDLtQ : 1 ≤ d * q := by nlinarith
    have h1 : 100 * d * q * submoduleMaxBeta_2 q m ≤ arithmeticAbelianHeights_8 s m κ d q t := by
      unfold arithmeticAbelianHeights_8 cardInProof
      calc 100 * d * q * submoduleMaxBeta_2 q m = 100 * d * q * 1 * (submoduleMaxBeta_2 q m + 0 + 0 + 0) := by ring
        _ ≤ _ := by gcongr <;> first | exact Nat.one_le_pow _ _ hr0 | exact Nat.zero_le _
    nlinarith [Nat.mul_le_mul hDLtQ (show 12 ≤ submoduleMaxBeta_2 q m by omega)]
  set l := cardMaxCandidateOrder s q t with hl
  set T : ℝ := (submoduleInProof_26 m : ℝ) with hT
  set K' : ℝ := (submoduleMaxBeta_2 q m : ℝ) with hK'
  have hderivPowAt : 8 ≤ T := by rw [hT, submoduleInProof_26]; push_cast; nlinarith
                               [sq_nonneg (m : ℝ), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hrR : (maxCandidateOrder q t : ℝ) = 6 * q * ((t : ℝ) + 1) := by rw [maxCandidateOrder]; push_cast; ring
  have logInProof_159 : (l : ℝ) = 6 * ((t : ℝ) + 1) * (q + 1) * (s + 1) := by
    rw [hl, cardMaxCandidateOrder]; push_cast; ring
  have hG : (submoduleInProof_77 s l m : ℝ) = T * (l - (2 * s + 1)) := by
    rw [submoduleInProof_77, Nat.cast_mul, Nat.cast_sub hslImpl]; push_cast; ring
  have hg : (submoduleInProof_99 (maxCandidateOrder q t) s l m : ℝ) =
      T * ((maxCandidateOrder q t - 1) * l - (s + 1) * maxCandidateOrder q t) := by
    rw [submoduleInProof_99, Nat.cast_mul, Nat.cast_sub hrlImpl, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ maxCandidateOrder q t)]
    push_cast; ring
  have hK : (submoduleMaxBeta q s l m : ℝ) = K' * (T * (l - (2 * s + 1))) := by rw [submoduleMaxBeta, Nat.cast_mul, hG]
  have hD : (totalDegreeNatDegree s l m : ℝ) = 2 * T * (l + s) := by rw [totalDegreeNatDegree]; push_cast; ring
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hr' : (0 : ℝ) < maxCandidateOrder q t := by exact_mod_cast hr0
  have hJImpl : 0 < arithmeticInProof_25 d q m h := by unfold arithmeticInProof_25; positivity
  have hW := maxCandidateOrderNonneg (h := h) (A := A) w (by omega : 2 ≤ q) hr0 hJImpl ho
  have hS : inlInProof_4 d q (maxCandidateOrder q t) s l m κ
      (betaInProof q (maxCandidateOrder q t) h o A (arithmeticInProof_25 d q m h) w) 0 =
      d / arithmeticInProof_25 d q m h * ((submoduleMaxBeta q s l m + totalDegreeNatDegree s l m) * (h + o)
        - submoduleInProof_99 (maxCandidateOrder q t) s l m / (maxCandidateOrder q t : ℝ) * (q * h - A + o)) := by
    rw [inlInProof_4, hW]; simp only [betaInProof]; simp
    field_simp
  have hltInProof : (l : ℝ) ≤ 4 * (l - (2 * s + 1)) := by
    have : ((6 * (s + 1) : ℕ) : ℝ) ≤ l := by exact_mod_cast hOneBound_36
    push_cast at this; linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hT0Impl : (0 : ℝ) ≤ T := by linarith
  have hG0Impl : 0 ≤ T * ((l : ℝ) - (2 * s + 1)) := mul_nonneg hT0Impl (by linarith)
  have hP' : 4 * (q : ℝ) ≤ K' := by rw [hK']; exact_mod_cast hP
  have hgl : (submoduleInProof_99 (maxCandidateOrder q t) s l m : ℝ) / maxCandidateOrder q t ≤ T * l := by
    rw [div_le_iff₀ hr']
    have : submoduleInProof_99 (maxCandidateOrder q t) s l m ≤ submoduleInProof_26 m * (l * maxCandidateOrder q t) := by
      unfold submoduleInProof_99
      exact Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans
          (by rw [Nat.mul_comm l]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
    have : (submoduleInProof_99 (maxCandidateOrder q t) s l m : ℝ) ≤ submoduleInProof_26 m * (l * maxCandidateOrder q t) := by exact_mod_cast this
    rw [hT]; linarith
  have hAddIdentity_138 : 0 ≤ (q : ℝ) * h + o := by positivity
  have hX : 0 ≤ ((submoduleMaxBeta q s l m : ℝ) + totalDegreeNatDegree s l m) * (h + o)
      - submoduleInProof_99 (maxCandidateOrder q t) s l m / (maxCandidateOrder q t : ℝ) * (q * h - A + o) := by
    apply addNonneg_6 (by positivity) _ (by positivity) (by positivity) hA0Impl
    rw [hK]
    have e1 := mul_le_mul_of_nonneg_right hgl hAddIdentity_138
    have e2 := mul_le_mul_of_nonneg_right hltInProof hT0Impl
    have e3Impl := mul_le_mul_of_nonneg_right hP' (mul_nonneg hG0Impl hh.le)
    have e4 := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ K' by linarith) (mul_nonneg hG0Impl ho)
    have e5 := mul_le_mul_of_nonneg_right e2 hAddIdentity_138
    linarith only [e1, e3Impl, e4, e5]
  refine ⟨by rw [hS]; exact mul_nonneg (by positivity) hX, ?_⟩
  have hValueEqZero_15 : (10 * (2 * K' + 9 * d * q) : ℝ) ≤ arithmeticAbelianHeights_8 s m κ d q t := by
    rw [hK']; exact_mod_cast hk
  have hPowEqOneLePow_4 : 1 / (arithmeticAbelianHeights_8 s m κ d q t : ℝ) ≤ d / arithmeticInProof_25 d q m h * h := by
    rw [show (d : ℝ) / arithmeticInProof_25 d q m h * h = 1 / (10 * (2 * K' + 9 * d * q)) by
      unfold arithmeticInProof_25; rw [hK']; field_simp]
    exact one_div_le_one_div_of_le (by positivity) hValueEqZero_15
  have hAddEqBy_68 : 3 * (K' * (T * (l - (2 * s + 1)))) * o ≤ h := by
    rw [hK] at hOLeH; linarith only [hOLeH, mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) ho]
  have key := addBound_416 (u := (t : ℝ) + 1) hderivPowAt hq' hs0
      (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
    hrR logInProof_159 hP' hh ho hAddEqBy_68 hA hN
  have hDMemJ : 0 ≤ (d : ℝ) / arithmeticInProof_25 d q m h := by positivity
  have keyImpl := mul_le_mul_of_nonneg_left key hDMemJ
  rw [hS, hK, hD, hG, hg]
  calc _ ≤ (d : ℝ) / arithmeticInProof_25 d q m h * ((K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o) -
          T * ((maxCandidateOrder q t - 1) * l - (s + 1) * maxCandidateOrder q t) / maxCandidateOrder q t * (q * h - A + o)) +
          d / arithmeticInProof_25 d q m h * h := by gcongr
    _ = (d : ℝ) / arithmeticInProof_25 d q m h * ((K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o) -
          T * ((maxCandidateOrder q t - 1) * l - (s + 1) * maxCandidateOrder q t) / maxCandidateOrder q t *
              (q * h - A + o) + h) := by ring
    _ ≤ _ := keyImpl
    _ = _ := by ring

end Arithmetic.BinaryForms

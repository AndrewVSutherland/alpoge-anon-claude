module
public import P.GaloisPrimeEstimates.ScaleParameters.ResDistSmul
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS
public import P.GaloisPrimeEstimates.ScaleParameters.DistLeSqrt
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixEqZero

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane.SqrtLeLeftSqrtNonnegTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

theorem cardBound_200 {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ} [NeZero q] (L : κ → MixedSampleSpace → ZMod q)
    (hL : IsUniformLocal fun ω k => L k ω) (Ω : κ → ℕ) :
    H (fun ω k => (L k ω).val / Ω k) ≤ Fintype.card κ * Real.log q := by
  have h1 : H (fun ω k => (L k ω).val / Ω k) ≤ H (fun ω k => L k ω) :=
    logIdentityCardBoundLe hL.1 (fun ω ω' h => by
      funext k
      have := congrFun h k
      simp only [this])
  refine h1.trans (le_of_eq ?_)
  rw [hL.H]
  simp [Fintype.card_fun, ZMod.card, Real.log_pow]

theorem cardBound_69 {σ : Type} [Fintype σ] [DecidableEq σ] {N q : ℕ} [NeZero q] (L : σ × Fin N → MixedSampleSpace → ZMod q)
    (hL : IsUniformLocal fun ω k => L k ω) (Ω : σ → ℕ) {z : ℝ} (hq : Real.log q ≤ z) :
    H (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1) ≤ Fintype.card σ * N * z := by
  refine (cardBound_200 L hL (fun k => Ω k.1)).trans ?_
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hq (by positivity)

theorem spanEqZero_10 {A : ArithmeticGaussianGeometry} {κ : Type} [Fintype κ] (S : κ → A.M.F) (F : A.M.F) (t : ℝ≥0)
    (hS : ∀ k, (S k).firstMoment = 0) (hF : F.firstMoment = 0) : (boxSum Finset.univ S ⊞₂ t • F).firstMoment = 0 := by
  rw [L2Filtration.addIdentity, L2Filtration.mulIdentity_2, hF, mul_zero, add_zero]
  unfold boxSum
  generalize (Finset.univ : Finset κ).toList = l
  induction l with
  | nil => exact L2Filtration.valueEqZero_6
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [L2Filtration.addIdentity, hS i, ih, add_zero]

theorem sqrtInProof_10 (w : PairMemDomUpperData) {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) (r : ℝ≥0) {K z T T' N R δ : ℝ}
    {m : ℕ} (hHZ : H Z ≤ K * z) (hK1 : 1 ≤ K) (hK : K ≤ T * N) (hz0Impl : 0 ≤ z) (hzT : z ≤ T) (hT : 100 ≤ T)
    (hN1 : 1 ≤ N) (hR1 : 1 ≤ R) (hT' : T' = T ^ 20) (hδ : δ = T'⁻¹) (hr1 : 1 ≤ (r : ℝ))
    (hr2Impl : (r : ℝ) ≤ 2 * T ^ 3) (hm : 2 ≤ m) :
    w.IsHomogeneousSubalgebraCondition (r • entropyFiltration w.A.toGaussianGeometry Z) ((N * R * T') ^ m) (r * (2000 * (Real.sqrt (K * z) + 2))) δ := by
  have hValuationIdentity_8 : 0 ≤ K * z := mul_nonneg (by linarith) hz0Impl
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (K * z) := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hsq : s ^ 2 = K * z := hs ▸ Real.sq_sqrt hValuationIdentity_8
  have hM1 : 1 ≤ s + 1 := by linarith
  have housePhase : H Z ≤ (s + 1) ^ 2 := by nlinarith
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hScEqHT : 1 ≤ T' := by rw [hT']; exact one_le_pow₀ coefficientNormInProof
  have hValuationEqZeroLtIff : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact inv_le_one_of_one_le₀ hScEqHT
  have hr0 : (0 : ℝ) < r := by linarith
  have hδr : 0 < δ / r := div_pos hValuationEqZeroLtIff hr0
  have hDivLeOneIdentity_3 : δ / r ≤ 1 := (div_le_one hr0).mpr (hδ1.trans hr1)
  have hA := PairMemDomUpperData.IsHomogeneousSubalgebraCondition.smul w (algebraMapInProof_9 w hZImpl hM1 hδr hDivLeOneIdentity_3 housePhase) r
  refine PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w hA ?_ ?_ ?_
  · have hz' : K * z ≤ T * N * T := by
      have := mul_le_mul hK hzT hz0Impl (by positivity)
      linarith
    have hsle : s ≤ K * z + 1 := by nlinarith
    have hM2 : (s + 1) ^ 2 ≤ 4 * T ^ 2 * N := by nlinarith
    have e1 : (r : ℝ) * (10 * (s + 1) ^ 2 / (δ / r)) = 10 * (r : ℝ) ^ 2 * (s + 1) ^ 2 * T' := by
      rw [hδ]; field_simp
    have hScEqLeTrans_2 : (160 : ℝ) ≤ T ^ 12 := le_trans (by nlinarith : (160 : ℝ) ≤ T ^ 2) (pow_le_pow_right₀ coefficientNormInProof (by norm_num))
    have hScIdentity_11 : 1 ≤ N * R * T' :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 hR1) hScEqHT
    rw [e1]
    calc 10 * (r : ℝ) ^ 2 * (s + 1) ^ 2 * T' ≤ 10 * (2 * T ^ 3) ^ 2 * (4 * T ^ 2 * N) * T' := by gcongr
      _ = (160 * T ^ 8) * (N * T') := by ring
      _ ≤ (N * T') * (N * T') := by
          have h : 160 * T ^ 8 ≤ N * T' := by
            rw [hT']
            calc 160 * T ^ 8 ≤ T ^ 12 * T ^ 8 := by gcongr
              _ = T ^ 20 := by ring
              _ ≤ N * T ^ 20 := le_mul_of_one_le_left (by positivity) hN1
          exact mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ (N * R * T') ^ 2 := by
          rw [sq]
          have : N * T' ≤ N * R * T' := by
            have h := mul_le_mul_of_nonneg_left hR1 (by linarith : (0 : ℝ) ≤ N)
            nlinarith
          exact mul_le_mul this this (by positivity) (by positivity)
      _ ≤ (N * R * T') ^ m := pow_le_pow_right₀ hScIdentity_11 hm
  · exact le_of_eq (by ring)
  · exact le_of_eq (by field_simp)

theorem addBound_19 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (x y : X) :
    radius (x ⊞₂ y) ≤ radius x + radius y := by
  have h := distBound x y (0 : X) 0
  have h0 : (0 : X) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem spanLeCard_3 {A : ArithmeticGaussianGeometry} {κ : Type} (s : Finset κ) (S : κ → A.M.F) :
    radius (boxSum s S) ≤ ∑ k ∈ s, radius (S k) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (addBound_19 _ _).trans (add_le_add le_rfl ih)

theorem spanLePow {A : ArithmeticGaussianGeometry} {κ : Type} [Fintype κ] (S : κ → A.M.F) (F : A.M.F) (r : ℝ≥0) {K z T : ℝ}
    (hS : ∀ k, radius (S k) ≤ 2 * Real.sqrt (2 * T)) (hF : radius F ^ 2 ≤ K * z) (hcard : (Fintype.card κ : ℝ) = K)
    (hK1 : 1 ≤ K) (hz0Impl : 0 ≤ z) (hzT : z ≤ T) (hT : 100 ≤ T) (hr2Impl : (r : ℝ) ≤ 2 * T ^ 3)
    (spanUniv_33 : (boxSum Finset.univ S ⊞₂ (2 * r) • F).firstMoment = 0) :
    radius (boxSum Finset.univ S ⊞₂ (2 * r) • F).shiftByNegFirstMoment ≤ 10 * T ^ 4 * K := by
  rw [yIdentity_5 spanUniv_33]
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hsum : ∑ k, radius (S k) ≤ K * (2 * Real.sqrt (2 * T)) := by
    calc ∑ k, radius (S k) ≤ ∑ _k : κ, 2 * Real.sqrt (2 * T) := Finset.sum_le_sum fun k _ => hS k
      _ = K * (2 * Real.sqrt (2 * T)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hSqrtEqMulSelfSqrt : Real.sqrt (2 * T) ≤ 2 * T := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hOneLeMul_2 : 1 ≤ K * T := one_le_mul_of_one_le_of_one_le hK1 coefficientNormInProof
  have hFn : radius F ≤ K * T := by
    have h1 : K * z ≤ (K * T) ^ 2 := by
      have : K * z ≤ K * T := mul_le_mul_of_nonneg_left hzT (by linarith)
      nlinarith
    exact (pow_le_pow_iff_left₀ (valueNonneg _) (by linarith) (by norm_num)).mp (hF.trans h1)
  have coefficientNormMvPolynomial : (4 : ℝ) ≤ T ^ 3 := le_trans (by linarith) (le_self_pow₀ coefficientNormInProof (by norm_num))
  have hcoordEach_2 : 4 * T ≤ T ^ 4 := by
    calc 4 * T ≤ T ^ 3 * T := mul_le_mul_of_nonneg_right coefficientNormMvPolynomial (by linarith)
      _ = T ^ 4 := by ring
  have hr0 : (0 : ℝ) ≤ r := r.2
  calc radius (boxSum Finset.univ S ⊞₂ (2 * r) • F) ≤ radius (boxSum Finset.univ S) + radius ((2 * r) • F) := addBound_19 _ _
    _ = radius (boxSum Finset.univ S) + 2 * r * radius F := by rw [valuationIdentity_3]; push_cast; ring
    _ ≤ K * (2 * (2 * T)) + 2 * (2 * T ^ 3) * (K * T) := by
        have h1 : radius (boxSum Finset.univ S) ≤ K * (2 * (2 * T)) :=
          (spanLeCard_3 _ _).trans (hsum.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))
        have h2 : 2 * (r : ℝ) * radius F ≤ 2 * (2 * T ^ 3) * (K * T) :=
          mul_le_mul (by linarith) hFn (valueNonneg _) (by positivity)
        linarith
    _ = K * (4 * T) + 4 * T ^ 4 * K := by ring
    _ ≤ K * T ^ 4 + 4 * T ^ 4 * K := by gcongr
    _ ≤ 10 * T ^ 4 * K := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ T by linarith) 4]

end ZeroFreeHalfPlane.SqrtLeLeftSqrtNonnegTheory

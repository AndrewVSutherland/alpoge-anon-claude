module
public import Mathlib

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.OneAddMulLePowRepeatTheory

theorem logBound_6 {M a c : ℕ} (hM : 1 ≤ M) (hc : 1000 * (a + 2) * M ≤ c) :
    (M + 1) * (21 * a + 132) ≤ c := by
  nlinarith [Nat.mul_le_mul_left a hM]

set_option maxHeartbeats 800000 in
theorem logLeMul_2 {T β N R G' ValuationSubringOverCondition BsImpl B₁ B₂ algebraMapInProof : ℝ} {c c₁ mvPolynomialBound k : ℕ}
    (hT : 2 ≤ T) (hAlgebraMapLeT : 1 ≤ algebraMapInProof) (hcLT : algebraMapInProof ^ 10 ≤ T) (hβ : T ^ c ≤ β) (hR : 1 ≤ R) (hPowBound_112 : R ^ c ≤ β)
    (hN1 : 1 ≤ N) (hN : N ≤ (T ^ 20) ^ c₁ + 1) (hOneBound_40 : 1 ≤ G') (hG' : Real.log (β * G') ≤ T ^ 20)
    (hcCImpl : mvPolynomialBound ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) (hc : 1000 * (mvPolynomialBound + 2) * (k + 2) * (c₁ + 2) ≤ c) (hc₁ : 100 ≤ c₁)
    (hValueNonneg_78 : 0 ≤ B₁) (hB₁ : B₁ ≤ (N * T ^ k) ^ (c₁ + 2)) (hValueNonneg_86 : 0 ≤ B₂) (hB₂ : B₂ ≤ (N * T ^ k) ^ (c₁ + 2))
    (hOneBound_56 : 1 ≤ ValuationSubringOverCondition) (hRs : ValuationSubringOverCondition ≤ (N * R * T ^ 20) ^ mvPolynomialBound + (T ^ k) ^ (c₁ + 110)) (hValueNonneg_72 : 0 ≤ BsImpl)
    (hBs : BsImpl ≤ N * G' + (N * R * T ^ 20) ^ mvPolynomialBound + β * (T ^ k) ^ c₁) :
    2 * (N * R * T ^ 20 * Real.log (β * G')) ^ mvPolynomialBound + 2 * B₁ + B₂ +
        100 * algebraMapInProof * ValuationSubringOverCondition * Real.log (100 * ValuationSubringOverCondition / ((T ^ k) ^ 20)⁻¹) +
        100 * algebraMapInProof ^ 3 * (22 * ValuationSubringOverCondition + 56) * Real.log (100 * algebraMapInProof * (22 * ValuationSubringOverCondition + 56) *
          (2 * BsImpl + 2 * B₁ + 100 * algebraMapInProof * ValuationSubringOverCondition * Real.log (100 * ValuationSubringOverCondition / ((T ^ k) ^ 20)⁻¹) + B₂ + 3) / ((T ^ k) ^ 20)⁻¹) ^ 2 ≤
      N * β := by
  simp only [div_inv_eq_mul]
  have coefficientNormInProof : (1:ℝ) ≤ T := by linarith
  have hT0Impl : (0:ℝ) ≤ T := by linarith
  have hAddBound_15 : (1:ℝ) ≤ β := le_trans (one_le_pow₀ coefficientNormInProof) hβ
  have filterInProof_54 : (0:ℝ) ≤ β := by linarith
  have hR0Impl : (0:ℝ) ≤ R := by linarith
  have inlInr : (0:ℝ) ≤ N := by linarith
  have hAlgebraMapNonneg : (0:ℝ) ≤ algebraMapInProof := by linarith
  have hValueNonneg_81 : (0:ℝ) ≤ ValuationSubringOverCondition := by linarith
  have hMulZeroDistinct : (0:ℝ) ≤ G' := by linarith
  obtain ⟨M0, hM0Impl⟩ : ∃ M0 : ℕ, M0 = (k + 2) * (c₁ + 2) := ⟨_, rfl⟩
  have hAddIdentity_430 : k + 2 ≤ M0 := by rw [hM0Impl]; nlinarith
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = T ^ M0 * R := ⟨_, rfl⟩
  have symplecticGroupInProof_18 : 1 ≤ T ^ M0 := one_le_pow₀ coefficientNormInProof
  have hg1 : 1 ≤ g := by rw [hg]; exact one_le_mul_of_one_le_of_one_le symplecticGroupInProof_18 hR
  have hg0 : 0 ≤ g := by linarith
  have hExpIdentity_3 : ∀ j, j ≤ M0 → T ^ j ≤ g := fun j hj => by
    rw [hg]
    calc T ^ j ≤ T ^ M0 := pow_le_pow_right₀ coefficientNormInProof hj
      _ ≤ T ^ M0 * R := le_mul_of_one_le_right (by linarith) hR
  have hRLeG : R ≤ g := by rw [hg]; exact le_mul_of_one_le_left hR0Impl symplecticGroupInProof_18
  have hRepeat : T ≤ g := by simpa using hExpIdentity_3 1 (by omega)
  have hByIdentity_421 : (100:ℝ) ≤ g := by
    have h2 : (2:ℝ) ^ 7 ≤ T ^ 7 := pow_le_pow_left₀ (by norm_num) hT 7
    have := hExpIdentity_3 7 (by omega)
    norm_num at h2; linarith
  have hgp : ∀ a b : ℕ, a ≤ b → g ^ a ≤ g ^ b := fun a b h => pow_le_pow_right₀ hg1 h
  have hPowEqOneLePow_73 : ∀ a : ℕ, 1 ≤ g ^ a := fun a => one_le_pow₀ hg1
  have hgn : ∀ n : ℕ, (n:ℝ) ≤ g ^ n := fun n => by
    have h1 := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) n
    have h2 : (2:ℝ) ^ n ≤ g ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) n
    norm_num at h1; linarith
  have hN' : N ≤ T ^ (20 * c₁ + 1) := by
    have e1 : (T ^ 20) ^ c₁ = T ^ (20 * c₁) := by rw [← pow_mul]
    have e2 : T ^ (20 * c₁ + 1) = T ^ (20 * c₁) * T := pow_succ _ _
    have h1 : (1:ℝ) ≤ T ^ (20 * c₁) := one_le_pow₀ coefficientNormInProof
    have h2 := mul_le_mul_of_nonneg_left hT (by linarith : (0:ℝ) ≤ T ^ (20 * c₁))
    rw [e2]; rw [e1] at hN; linarith
  have hUnivGtGood_2 : N ≤ g := hN'.trans (hExpIdentity_3 _ (by omega))
  have hPowEqLeTrans_4 : T ^ 20 ≤ g := hExpIdentity_3 20 (by omega)
  have hZ1 : 1 ≤ β * G' := one_le_mul_of_one_le_of_one_le hAddBound_15 hOneBound_40
  have hL0Impl : 0 ≤ Real.log (β * G') := Real.log_nonneg hZ1
  have hAddLeL : Real.log (β * G') ≤ g := hG'.trans hPowEqLeTrans_4
  have hScIdentity_11 : N * R * T ^ 20 ≤ g ^ 3 := by
    calc N * R * T ^ 20 ≤ g * g * g := by
          gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ 3 := by ring
  have hA : 2 * (N * R * T ^ 20 * Real.log (β * G')) ^ mvPolynomialBound ≤ g ^ (21 * mvPolynomialBound + 131) := by
    have h1 : N * R * T ^ 20 * Real.log (β * G') ≤ g ^ 4 := by
      calc N * R * T ^ 20 * Real.log (β * G') ≤ g ^ 3 * g := by
            gcongr
            all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
        _ = g ^ 4 := by ring
    have h2 : (N * R * T ^ 20 * Real.log (β * G')) ^ mvPolynomialBound ≤ g ^ (4 * mvPolynomialBound) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h1 mvPolynomialBound
    have h3 : g ^ (4 * mvPolynomialBound + 1) = g ^ (4 * mvPolynomialBound) * g := pow_succ _ _
    have h4 := hgp (4 * mvPolynomialBound + 1) (21 * mvPolynomialBound + 131) (by omega)
    have h5 := mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ g) (pow_nonneg hg0 (4 * mvPolynomialBound))
    linarith
  have frameInProof_3 : 2 * B₁ + B₂ ≤ g ^ 3 := by
    have cardInProof_125 : N * T ^ k ≤ (T ^ (k + 2)) ^ 2 := by
      calc N * T ^ k ≤ T ^ (20 * c₁ + 1) * T ^ k := mul_le_mul_of_nonneg_right hN' (by positivity)
        _ = T ^ (20 * c₁ + 1 + k) := (pow_add T (20 * c₁ + 1) k).symm
        _ ≤ T ^ ((k + 2) * 2) := pow_le_pow_right₀ coefficientNormInProof (by omega)
        _ = (T ^ (k + 2)) ^ 2 := by rw [pow_mul]
    have hP : (N * T ^ k) ^ (c₁ + 2) ≤ g ^ 2 := by
      calc (N * T ^ k) ^ (c₁ + 2) ≤ ((T ^ (k + 2)) ^ 2) ^ (c₁ + 2) :=
            pow_le_pow_left₀ (by positivity) cardInProof_125 _
        _ = (T ^ M0) ^ 2 := by rw [hM0Impl]; ring
        _ ≤ g ^ 2 := pow_le_pow_left₀ (by positivity) (hExpIdentity_3 M0 le_rfl) 2
    have h3 : g ^ 3 = g ^ 2 * g := pow_succ _ _
    have h5 := mul_le_mul_of_nonneg_left (by linarith : (3:ℝ) ≤ g) (pow_nonneg hg0 2)
    linarith
  have hB : 2 * B₁ + B₂ ≤ g ^ (21 * mvPolynomialBound + 131) := frameInProof_3.trans (hgp _ _ (by omega))
  have hdimLe : (N * R * T ^ 20) ^ mvPolynomialBound ≤ g ^ (3 * mvPolynomialBound) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hScIdentity_11 mvPolynomialBound
  have hPowEqBy_134 : ValuationSubringOverCondition ≤ g ^ (3 * mvPolynomialBound + 4) := by
    have h2 : (T ^ k) ^ (c₁ + 110) ≤ g ^ 3 := by
      calc (T ^ k) ^ (c₁ + 110) = T ^ (k * (c₁ + 110)) := by rw [← pow_mul]
        _ ≤ T ^ (M0 * 3) := pow_le_pow_right₀ coefficientNormInProof (by rw [hM0Impl]; nlinarith [Nat.mul_le_mul_left k hc₁])
        _ = (T ^ M0) ^ 3 := by rw [pow_mul]
        _ ≤ g ^ 3 := pow_le_pow_left₀ (by positivity) (hExpIdentity_3 M0 le_rfl) 3
    have h3 := hgp (3 * mvPolynomialBound) (3 * mvPolynomialBound + 3) (by omega)
    have h4 := hgp 3 (3 * mvPolynomialBound + 3) (by omega)
    have h5 : g ^ (3 * mvPolynomialBound + 4) = g ^ (3 * mvPolynomialBound + 3) * g := pow_succ _ _
    have h6Impl := mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ g) (pow_nonneg hg0 (3 * mvPolynomialBound + 3))
    linarith
  have hPowEqPowLePowLeft_37 : (T ^ k) ^ 20 ≤ g ^ 20 := pow_le_pow_left₀ (by positivity) (hExpIdentity_3 k (by omega)) 20
  have hPowEqOneLePow_39 : (1:ℝ) ≤ (T ^ k) ^ 20 := one_le_pow₀ (one_le_pow₀ coefficientNormInProof)
  have hAlgebraMapEqLeSelfPow_2 : algebraMapInProof ≤ g := (le_self_pow₀ hAlgebraMapLeT (by norm_num : (10:ℕ) ≠ 0)).trans (hcLT.trans hRepeat)
  set injectiveNeSubmatrix := 100 * ValuationSubringOverCondition * (T ^ k) ^ 20 with hX1
  have hByIdentity_695 : 1 ≤ injectiveNeSubmatrix := by
    rw [hX1]; exact one_le_mul_of_one_le_of_one_le (by linarith) hPowEqOneLePow_39
  have hL1Impl : Real.log injectiveNeSubmatrix ≤ g ^ (3 * mvPolynomialBound + 25) := by
    calc Real.log injectiveNeSubmatrix ≤ injectiveNeSubmatrix := Real.log_le_self (by linarith)
      _ ≤ g * g ^ (3 * mvPolynomialBound + 4) * g ^ 20 := by
          rw [hX1]; gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ (3 * mvPolynomialBound + 25) := by ring
  have frameInProof_19 : 0 ≤ Real.log injectiveNeSubmatrix := Real.log_nonneg hByIdentity_695
  have hC0Impl : 0 ≤ 100 * algebraMapInProof * ValuationSubringOverCondition * Real.log injectiveNeSubmatrix := by positivity
  have hC : 100 * algebraMapInProof * ValuationSubringOverCondition * Real.log injectiveNeSubmatrix ≤ g ^ (6 * mvPolynomialBound + 31) := by
    calc 100 * algebraMapInProof * ValuationSubringOverCondition * Real.log injectiveNeSubmatrix ≤ g * g * g ^ (3 * mvPolynomialBound + 4) * g ^ (3 * mvPolynomialBound + 25) := by
          gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ (6 * mvPolynomialBound + 31) := by ring
  have hC' : 100 * algebraMapInProof * ValuationSubringOverCondition * Real.log injectiveNeSubmatrix ≤ g ^ (21 * mvPolynomialBound + 131) := hC.trans (hgp _ _ (by omega))
  have hValueNonneg_70 : BsImpl ≤ g * G' + g ^ (3 * mvPolynomialBound) + β * g := by
    have h1 : (T ^ k) ^ c₁ ≤ g := by rw [← pow_mul]; exact hExpIdentity_3 _ (by rw [hM0Impl]; nlinarith)
    linarith [mul_le_mul_of_nonneg_right hUnivGtGood_2 hMulZeroDistinct, mul_le_mul_of_nonneg_left h1 filterInProof_54]
  set Z := β * G' with hZImpl
  set w := g ^ (6 * mvPolynomialBound + 31) with hw
  have hw1 : 1 ≤ w := hPowEqOneLePow_73 _
  have hEvalEqZero : g ≤ w := by simpa using hgp 1 (6 * mvPolynomialBound + 31) (by omega)
  have hByIdentity_647 : G' ≤ Z := by
    have := mul_le_mul_of_nonneg_right hAddBound_15 hMulZeroDistinct; rw [one_mul] at this; rw [hZImpl]; exact this
  have hIsIntegralEqBy : β ≤ Z := by rw [hZImpl]; exact le_mul_of_one_le_right filterInProof_54 hOneBound_40
  set I := 2 * BsImpl + 2 * B₁ + 100 * algebraMapInProof * ValuationSubringOverCondition * Real.log injectiveNeSubmatrix + B₂ + 3 with hI
  have powIdentity_9 : 3 ≤ I := by rw [hI]; linarith
  have hI' : I ≤ 11 * (w * Z) := by
    have e1 : g * G' ≤ w * Z := mul_le_mul hEvalEqZero hByIdentity_647 hMulZeroDistinct (by linarith)
    have e2 : β * g ≤ w * Z := by
      have := mul_le_mul hIsIntegralEqBy hEvalEqZero hg0 (by linarith : 0 ≤ Z); linarith [mul_comm Z w]
    have e3Impl : g ^ (3 * mvPolynomialBound) ≤ w := hgp _ _ (by omega)
    have e4 : g ^ 3 ≤ w := hgp _ _ (by omega)
    have e5 : w ≤ w * Z := le_mul_of_one_le_right (by linarith) hZ1
    have e6 : 1 ≤ w * Z := one_le_mul_of_one_le_of_one_le hw1 hZ1
    rw [hI]; linarith
  set Y := 100 * algebraMapInProof * (22 * ValuationSubringOverCondition + 56) * I * (T ^ k) ^ 20 with hY
  have hHahnSeriesIdentity : 1 ≤ Y := by
    rw [hY]
    have a1 : 1 ≤ 100 * algebraMapInProof := by linarith
    have a2 : 1 ≤ 22 * ValuationSubringOverCondition + 56 := by linarith
    have a3 : 1 ≤ I := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le a1 a2) a3) hPowEqOneLePow_39
  have hYbEqLam : Y ≤ g ^ (9 * mvPolynomialBound + 59) * Z := by
    have a1 : 100 * algebraMapInProof ≤ g * g := mul_le_mul hByIdentity_421 hAlgebraMapEqLeSelfPow_2 hAlgebraMapNonneg hg0
    have a2 : 22 * ValuationSubringOverCondition + 56 ≤ 78 * g ^ (3 * mvPolynomialBound + 4) := by linarith
    calc Y ≤ (g * g) * (78 * g ^ (3 * mvPolynomialBound + 4)) * (11 * (w * Z)) * g ^ 20 := by
          rw [hY]; gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = 858 * ((g * g) * g ^ (3 * mvPolynomialBound + 4) * w * g ^ 20 * Z) := by ring
      _ ≤ (g * g) * ((g * g) * g ^ (3 * mvPolynomialBound + 4) * w * g ^ 20 * Z) := by
          apply mul_le_mul_of_nonneg_right (by linarith [mul_le_mul hByIdentity_421 hByIdentity_421 (by norm_num) hg0] : (858:ℝ) ≤ g * g)
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ (9 * mvPolynomialBound + 59) * Z := by rw [hw]; ring
  have hLogBound_41 : Real.log Y ≤ g ^ (9 * mvPolynomialBound + 61) := by
    have hgl : Real.log g ≤ g := Real.log_le_self hg0
    have hLogEqLogNonneg_138 : 0 ≤ Real.log g := Real.log_nonneg hg1
    have hn := hgn (9 * mvPolynomialBound + 59)
    calc Real.log Y ≤ Real.log (g ^ (9 * mvPolynomialBound + 59) * Z) := Real.log_le_log (by linarith) hYbEqLam
      _ = ((9 * mvPolynomialBound + 59 : ℕ) : ℝ) * Real.log g + Real.log Z := by
          rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]
      _ ≤ g ^ (9 * mvPolynomialBound + 59) * g + g := by
          gcongr
      _ ≤ g ^ (9 * mvPolynomialBound + 61) := by
          have e1 : g ^ (9 * mvPolynomialBound + 61) = g ^ (9 * mvPolynomialBound + 59) * g * g := by ring
          have u1 : g ≤ g ^ (9 * mvPolynomialBound + 59) * g := le_mul_of_one_le_left hg0 (hPowEqOneLePow_73 _)
          have primrecGtUnpair := mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ g) (by linarith : 0 ≤ g ^ (9 * mvPolynomialBound + 59) * g)
          linarith
  have hLogEqLogNonneg_12 : 0 ≤ Real.log Y := Real.log_nonneg hHahnSeriesIdentity
  have hD : 100 * algebraMapInProof ^ 3 * (22 * ValuationSubringOverCondition + 56) * Real.log Y ^ 2 ≤ g ^ (21 * mvPolynomialBound + 131) := by
    have a1 : algebraMapInProof ^ 3 ≤ g ^ 3 := pow_le_pow_left₀ hAlgebraMapNonneg hAlgebraMapEqLeSelfPow_2 3
    have a2 : 22 * ValuationSubringOverCondition + 56 ≤ 78 * g ^ (3 * mvPolynomialBound + 4) := by linarith
    have a3 : Real.log Y ^ 2 ≤ (g ^ (9 * mvPolynomialBound + 61)) ^ 2 := pow_le_pow_left₀ hLogEqLogNonneg_12 hLogBound_41 2
    calc 100 * algebraMapInProof ^ 3 * (22 * ValuationSubringOverCondition + 56) * Real.log Y ^ 2
        ≤ g * g ^ 3 * (78 * g ^ (3 * mvPolynomialBound + 4)) * (g ^ (9 * mvPolynomialBound + 61)) ^ 2 := by
          gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = 78 * g ^ (21 * mvPolynomialBound + 130) := by ring
      _ ≤ g * g ^ (21 * mvPolynomialBound + 130) :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hg0 _)
      _ = g ^ (21 * mvPolynomialBound + 131) := by ring
  have hc0 : c ≠ 0 := by
    intro h; rw [h] at hc
    have : 0 < 1000 * (mvPolynomialBound + 2) * (k + 2) * (c₁ + 2) := by positivity
    omega
  have maxInProof_113 : 1 ≤ M0 := by omega
  have hexpImpl : (M0 + 1) * (21 * mvPolynomialBound + 132) ≤ c := by
    have e : 1000 * (mvPolynomialBound + 2) * (k + 2) * (c₁ + 2) = 1000 * (mvPolynomialBound + 2) * M0 := by rw [hM0Impl]; ring
    rw [e] at hc
    exact logBound_6 maxInProof_113 hc
  have hfin : g ^ (21 * mvPolynomialBound + 132) ≤ β := by
    have h : (g ^ (21 * mvPolynomialBound + 132)) ^ c ≤ β ^ c := by
      calc (g ^ (21 * mvPolynomialBound + 132)) ^ c
          = (T ^ c) ^ (M0 * (21 * mvPolynomialBound + 132)) * (R ^ c) ^ (21 * mvPolynomialBound + 132) := by rw [hg]; ring
        _ ≤ β ^ (M0 * (21 * mvPolynomialBound + 132)) * β ^ (21 * mvPolynomialBound + 132) := by
          gcongr
        _ = β ^ ((M0 + 1) * (21 * mvPolynomialBound + 132)) := by ring
        _ ≤ β ^ c := pow_le_pow_right₀ hAddBound_15 hexpImpl
    exact (pow_le_pow_iff_left₀ (by positivity) filterInProof_54 hc0).1 h
  have h4 : 4 * g ^ (21 * mvPolynomialBound + 131) ≤ g ^ (21 * mvPolynomialBound + 132) := by
    have e : g ^ (21 * mvPolynomialBound + 132) = g ^ (21 * mvPolynomialBound + 131) * g := pow_succ _ _
    have := mul_le_mul_of_nonneg_left (by linarith : (4:ℝ) ≤ g) (pow_nonneg hg0 (21 * mvPolynomialBound + 131))
    linarith
  have hMulMemO : β ≤ N * β := le_mul_of_one_le_left filterInProof_54 hN1
  linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.OneAddMulLePowRepeatTheory

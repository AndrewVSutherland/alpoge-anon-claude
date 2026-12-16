module

public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.ExpLog

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IsGaloisBigOperatorsTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem maxLeGam (a : ℝ) (ha : 0 ≤ a) (cH d gam_2 primitiveElementConstantImpl c' matrixInProof_11 gamPrimitiveElementConstant_8 : ℕ) (realInProof_152 : ℝ) (hOneBound_62 : 1 ≤ realInProof_152) (hcTImpl : 2 ≤ gam_2)
    (epInProof_3 : gamPrimitiveElementConstant_8 ≤ gam_2) (hcR : matrixInProof_11 = gamPrimitiveElementConstant_8 + 8) (houseCoeff : matrixInProof_11 ≤ c') (intermediateFieldInProof_131 : 5 * gam_2 * realInProof_152 + 1 ≤ primitiveElementConstantImpl) :
    ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ (x T h lo Y Λ algebraMapInProof Z : ℝ), x₀ ≤ x → x ^ c ≤ T →
      T ^ c ≤ h → (h * T) ^ c ≤ lo → (h * T) ^ c ≤ Λ → lo ≤ Y → Real.log Y ≤ B * Real.log x → x ≤ Z →
      Z ≤ x ^ (40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31))) → 10 * realInProof_152 * max algebraMapInProof 1 ≤ Z →
      Z ^ (10 * (gam_2 + primitiveElementConstantImpl) + 100) ≤ h ∧ (Z ^ gam_2) ^ 20 ≤ T ∧ (Z ^ gam_2) ^ c' ≤ T ∧ (x ^ (a + 12)) ^ (cH + 1) ≤ T ∧
      (T ^ c)⁻¹ ≤ ((Z ^ gam_2) ^ (matrixInProof_11 + 2))⁻¹ ∧ (T ^ c)⁻¹ ≤ ((Z ^ gam_2) ^ matrixInProof_11)⁻¹ ∧ (T ^ c)⁻¹ ≤ (T ^ c')⁻¹ ∧
      (⌈Z⌉₊ : ℝ) * Real.log Y ≤ Z ^ gam_2 ∧ 1 ≤ h * x * Z ^ gam_2 ∧ (h * x * Z ^ gam_2) ^ c' ≤ lo ∧
      (h * x * Z ^ gam_2 * Z ^ gam_2) ^ c' ≤ Λ ∧ h * x * (Z ^ gam_2) ^ (c' + 1) ≤ Real.exp ((Z ^ gam_2) ^ 5) ∧
      (c' : ℝ) ≤ Z ^ gam_2 ∧ Z ^ 2 * Real.exp (((Z ^ gam_2) ^ 5) ^ realInProof_152 * realInProof_152) ≤ Real.exp (Z ^ primitiveElementConstantImpl) ∧
      realInProof_152 * max algebraMapInProof 1 * (Z ^ gam_2) ^ 2 * (10 * (((Z ^ gam_2) ^ matrixInProof_11)⁻¹ * (Z ^ gam_2) ^ 2)) ≤ ((Z ^ gam_2) ^ gamPrimitiveElementConstant_8)⁻¹ ∧
      ∀ β₁ : ℝ, h * x / (Real.exp 1 * Z) ≤ β₁ → β₁ ≤ h * x →
        (Z ^ gam_2) ^ c' ≤ β₁ ∧ (Z ^ gam_2) ^ matrixInProof_11 ≤ β₁ ∧ (β₁ * Z ^ gam_2) ^ matrixInProof_11 ≤ lo ∧ (β₁ * Z ^ gam_2) ^ matrixInProof_11 ≤ Λ ∧
          1 ≤ β₁ * Z ∧ β₁ * Z ≤ Real.exp ((Z ^ gam_2) ^ 5) := by
  subst hcR
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31)) ≤ K :=
    ⟨_, Nat.le_ceil _⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, (a + 12) * ((cH + 1 : ℕ) : ℝ) ≤ A := ⟨_, Nat.le_ceil _⟩
  refine ⟨K * (10 * (gam_2 + primitiveElementConstantImpl) + 100 + gam_2 * (c' + 2) + 20 * gam_2 + 2) + A + c' + 1,
    fun c hc B => ?_⟩
  obtain ⟨B', hB'⟩ : ∃ B' : ℝ, B' = 2 * (|B| + 1 + (K : ℝ) * gam_2 * (c' + 1)) := ⟨_, rfl⟩
  refine ⟨max 10 (max (c' : ℝ) (4 * B' ^ 2)), ?_⟩
  intro x T h lo Y Λ algebraMapInProof Z hx hxTImpl algebraMapInProof_207 hlo hΛ hLtOfMulLtMulLeft hY hxZImpl hZE hLocIdentity_6
  have hPowLeS_5 : 10 ≤ x := le_trans (le_max_left _ _) hx
  have hLeTransIdentity_46 : (c' : ℝ) ≤ x := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hx
  have hxB : 4 * B' ^ 2 ≤ x := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hPowBound_108 : 10 ≤ Z := by linarith
  have hZ1 : 1 ≤ Z := by linarith
  have hZ0 : 0 < Z := by linarith
  have hZne : Z ≠ 0 := hZ0.ne'
  have hCeilPosIdentity_2 : gam_2 ≠ 0 := by omega
  have boundedDegree_145 : Z ≤ x ^ K := by
    calc Z ≤ x ^ (40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31))) := hZE
      _ ≤ x ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hK
      _ = x ^ K := Real.rpow_natCast x K
  have hCInProof_5 : c' ≤ c := by omega
  have coefficientNormInProof : 1 ≤ T := le_trans (one_le_pow₀ hx1) hxTImpl
  have hT0Impl : 0 < T := by linarith
  have hHaIdentity_2 : ∀ m : ℕ, m ≤ c → x ^ m ≤ T := fun m hm =>
    le_trans (pow_le_pow_right₀ hx1 hm) hxTImpl
  have hZT : ∀ n : ℕ, n ≤ 10 * (gam_2 + primitiveElementConstantImpl) + 100 + gam_2 * (c' + 2) + 20 * gam_2 + 2 →
      Z ^ n ≤ T := by
    intro n hn
    calc Z ^ n ≤ (x ^ K) ^ n := pow_le_pow_left₀ hZ0.le boundedDegree_145 n
      _ = x ^ (K * n) := (pow_mul x K n).symm
      _ ≤ T := hHaIdentity_2 _ (le_trans (Nat.mul_le_mul_left K hn) (by omega))
  have hPowEqLeSelfPow_15 : T ≤ T ^ c := le_self_pow₀ coefficientNormInProof (by omega)
  have hSwapIdentity : T ≤ h := le_trans hPowEqLeSelfPow_15 algebraMapInProof_207
  have hh1Impl : 1 ≤ h := le_trans coefficientNormInProof hSwapIdentity
  have listHeightLog : 0 < h := by linarith
  have hMulEqOneLeMulOfOneLeOfOneLe : 1 ≤ h * T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
  have hMulEqLeSelfPow_2 : ∀ m : ℕ, m ≤ c → (h * T) ^ m ≤ lo := fun m hm =>
    le_trans (pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe hm) hlo
  have hPowIdentity_598 : ∀ m : ℕ, m ≤ c → (h * T) ^ m ≤ Λ := fun m hm =>
    le_trans (pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe hm) hΛ
  have hLogEqBy_16 : h ≤ Y := by
    have h1 : h ≤ h * T := le_mul_of_one_le_right listHeightLog.le coefficientNormInProof
    have h2 := hMulEqLeSelfPow_2 1 (by omega)
    rw [pow_one] at h2
    linarith
  have hHahnSeriesIdentity : 1 ≤ Y := by linarith
  have hY0Impl : 0 < Y := by linarith
  have hLogIdentity_8 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hLogEqLogNonneg_12 : 0 ≤ Real.log Y := Real.log_nonneg hHahnSeriesIdentity
  have hKc : (0 : ℝ) ≤ (K : ℝ) * gam_2 * (c' + 1) := by positivity
  have hMulNonneg_3 : 0 ≤ B' := by rw [hB']; positivity
  have hkeyImpl : B' * Real.log x ≤ x := by
    have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    have logInProof_155 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
    have hLogIdentity_3 : Real.log x = 2 * Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt hx0.le]; ring
    have hsB : 2 * B' ≤ Real.sqrt x :=
      (Real.le_sqrt (by positivity) hx0.le).mpr (by linarith [show (2 * B') ^ 2 = 4 * B' ^ 2 by ring])
    have hl : Real.log x ≤ 2 * Real.sqrt x := by linarith
    calc B' * Real.log x ≤ B' * (2 * Real.sqrt x) := mul_le_mul_of_nonneg_left hl hMulNonneg_3
      _ = (2 * B') * Real.sqrt x := by ring
      _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_right hsB hs0
      _ = x := hss
  have hCardEqBy_3 : Real.log Z ≤ K * Real.log x := by
    calc Real.log Z ≤ Real.log (x ^ K) := Real.log_le_log hZ0 boundedDegree_145
      _ = K * Real.log x := by rw [Real.log_pow]
  have hLogBound_41 : Real.log Y ≤ |B| * Real.log x :=
    le_trans hY (mul_le_mul_of_nonneg_right (le_abs_self B) hLogIdentity_8)
  have hLogLeS_3 : Real.log h ≤ Real.log Y := Real.log_le_log listHeightLog hLogEqBy_16
  have hZW : Z ≤ Z ^ gam_2 := le_self_pow₀ hZ1 hCeilPosIdentity_2
  have hW1Impl : 1 ≤ Z ^ gam_2 := le_trans hZ1 hZW
  have hPolynomialGtAlgebraMap : 0 < Z ^ gam_2 := by linarith
  have hxW : x * Z ^ gam_2 ≤ T := by
    calc x * Z ^ gam_2 ≤ Z * Z ^ gam_2 := mul_le_mul_of_nonneg_right hxZImpl hPolynomialGtAlgebraMap.le
      _ = Z ^ (gam_2 + 1) := (pow_succ' Z gam_2).symm
      _ ≤ T := hZT _ (by omega)
  have hGamEqBy_5 : x * Z ^ gam_2 * Z ^ gam_2 ≤ T := by
    calc x * Z ^ gam_2 * Z ^ gam_2 ≤ Z * Z ^ gam_2 * Z ^ gam_2 := by gcongr
      _ = Z ^ (2 * gam_2 + 1) := by rw [pow_succ', two_mul, pow_add];       ring
      _ ≤ T := hZT _ (by omega)
  have hP : h * x * (Z ^ gam_2) ^ (c' + 1) ≤ Real.exp ((Z ^ gam_2) ^ 5) := by
    have hP0 : 0 < h * x * (Z ^ gam_2) ^ (c' + 1) := by positivity
    rw [← Real.exp_log hP0, Real.exp_le_exp, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hPowEqPowLePowRight_6 : Z ≤ (Z ^ gam_2) ^ 5 := by
      rw [← pow_mul]; exact le_self_pow₀ hZ1 (Nat.mul_ne_zero hCeilPosIdentity_2 (by norm_num))
    have submoduleMatrix_215 : ((c' + 1 : ℕ) : ℝ) * ((gam_2 : ℝ) * Real.log Z) ≤
        (K : ℝ) * gam_2 * (c' + 1) * Real.log x := by
      push_cast
      calc ((c' : ℝ) + 1) * ((gam_2 : ℝ) * Real.log Z) = (((c' : ℝ) + 1) * gam_2) * Real.log Z := by
            ring
        _ ≤ (((c' : ℝ) + 1) * gam_2) * (K * Real.log x) :=
            mul_le_mul_of_nonneg_left hCardEqBy_3 (by positivity)
        _ = (K : ℝ) * gam_2 * (c' + 1) * Real.log x := by ring
    have hS : (|B| + 1 + (K : ℝ) * gam_2 * (c' + 1)) * Real.log x ≤ B' * Real.log x :=
      mul_le_mul_of_nonneg_right (by rw [hB']; linarith [abs_nonneg B]) hLogIdentity_8
    push_cast at submoduleMatrix_215 ⊢
    linarith [hLogLeS_3, hLogBound_41, submoduleMatrix_215, hS, hkeyImpl, hxZImpl, hPowEqPowLePowRight_6]
  have hceil : (⌈Z⌉₊ : ℝ) ≤ Z + 1 := (Nat.ceil_lt_add_one hZ0.le).le
  have hLogEqLogLeLog_25 : Real.log Y ≤ Z / 2 := by
    have : |B| * Real.log x ≤ B' / 2 * Real.log x :=
      mul_le_mul_of_nonneg_right (by rw [hB']; linarith) hLogIdentity_8
    linarith [hLogBound_41, hkeyImpl, hxZImpl]
  have hGamEqPowLePowRight_3 : Z ^ 2 ≤ Z ^ gam_2 := pow_le_pow_right₀ hZ1 hcTImpl
  have hV : ((Z ^ gam_2) ^ 5) ^ realInProof_152 = Z ^ ((gam_2 : ℝ) * 5 * realInProof_152) := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hZ0.le]
    congr 1
    push_cast
    ring
  have hGamIdentity_7 : (2 : ℝ) ≤ gam_2 := by exact_mod_cast hcTImpl
  have hGamEqBy_8 : Z ^ 2 ≤ ((Z ^ gam_2) ^ 5) ^ realInProof_152 := by
    rw [hV, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hZ1
    push_cast
    linarith [mul_le_mul hGamIdentity_7 hOneBound_62 zero_le_one (by positivity : (0 : ℝ) ≤ gam_2)]
  have hGamEqBy_6 : Z * ((Z ^ gam_2) ^ 5) ^ realInProof_152 ≤ Z ^ primitiveElementConstantImpl := by
    rw [hV, ← Real.rpow_natCast Z primitiveElementConstantImpl]
    calc Z * Z ^ ((gam_2 : ℝ) * 5 * realInProof_152) = Z ^ ((gam_2 : ℝ) * 5 * realInProof_152 + 1) := by
          rw [Real.rpow_add_one hZne]; ring
      _ ≤ Z ^ (primitiveElementConstantImpl : ℝ) := Real.rpow_le_rpow_of_exponent_le hZ1 (by linarith)
  have hMulEqLeTrans_8 : 10 * realInProof_152 ≤ Z := le_trans (le_mul_of_one_le_right (by positivity)
    (le_max_right _ _)) hLocIdentity_6
  have hcM : 10 * realInProof_152 * max algebraMapInProof 1 ≤ (Z ^ gam_2) ^ 4 :=
    le_trans hLocIdentity_6 (le_trans hZW (le_self_pow₀ hW1Impl (by norm_num)))
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hMulEqMulNonneg_6 : 0 < Real.exp 1 * Z := by positivity
  have hGamEqBy : ∀ β₁ : ℝ, h * x / (Real.exp 1 * Z) ≤ β₁ → (Z ^ gam_2) ^ c' ≤ β₁ := by
    intro β₁ hAddBound_15
    refine le_trans ?_ hAddBound_15
    rw [le_div_iff₀ hMulEqMulNonneg_6]
    calc (Z ^ gam_2) ^ c' * (Real.exp 1 * Z) ≤ (Z ^ gam_2) ^ c' * (Z * Z) := by
          gcongr; linarith
      _ = Z ^ (gam_2 * c' + 2) := by rw [← pow_mul, pow_add, sq]
      _ ≤ T := hZT _ (by have := Nat.mul_le_mul_left gam_2 (Nat.le_add_right c' 2); omega)
      _ ≤ h := hSwapIdentity
      _ ≤ h * x := le_mul_of_one_le_right listHeightLog.le hx1
  refine ⟨(hZT _ (by omega)).trans hSwapIdentity, by rw [← pow_mul]; exact hZT _ (by omega),
    by rw [← pow_mul]; exact hZT _ (by have := Nat.mul_le_mul_left gam_2 (Nat.le_add_right c' 2); omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hP, ?_, ?_,
    ?_, fun β₁ hAddBound_15 hBBound_7 => ?_⟩
  · calc (x ^ (a + 12)) ^ (cH + 1) = x ^ ((a + 12) * ((cH + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      _ ≤ x ^ (A : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hA
      _ = x ^ A := Real.rpow_natCast x A
      _ ≤ T := hHaIdentity_2 _ (by omega)
  · exact inv_anti₀ (by positivity) (by
      rw [← pow_mul]; exact (hZT _ (by have := Nat.mul_le_mul_left gam_2 (show gamPrimitiveElementConstant_8 + 8 + 2 ≤ c' + 2 by omega); omega)).trans hPowEqLeSelfPow_15)
  · exact inv_anti₀ (by positivity) (by
      rw [← pow_mul]; exact (hZT _ (by have := Nat.mul_le_mul_left gam_2 (show gamPrimitiveElementConstant_8 + 8 ≤ c' + 2 by omega); omega)).trans hPowEqLeSelfPow_15)
  · exact inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hCInProof_5)
  · calc (⌈Z⌉₊ : ℝ) * Real.log Y ≤ (Z + 1) * (Z / 2) :=
          mul_le_mul hceil hLogEqLogLeLog_25 hLogEqLogNonneg_12 (by linarith)
      _ ≤ Z ^ 2 := by linarith [mul_nonneg hZ0.le (sub_nonneg.mpr hZ1)]
      _ ≤ Z ^ gam_2 := hGamEqPowLePowRight_3
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hh1Impl hx1) hW1Impl
  · refine le_trans (pow_le_pow_left₀ (by positivity) ?_ c') (hMulEqLeSelfPow_2 c' hCInProof_5)
    calc h * x * Z ^ gam_2 = h * (x * Z ^ gam_2) := by ring
      _ ≤ h * T := mul_le_mul_of_nonneg_left hxW listHeightLog.le
  · refine le_trans (pow_le_pow_left₀ (by positivity) ?_ c') (hPowIdentity_598 c' hCInProof_5)
    calc h * x * Z ^ gam_2 * Z ^ gam_2 = h * (x * Z ^ gam_2 * Z ^ gam_2) := by ring
      _ ≤ h * T := mul_le_mul_of_nonneg_left hGamEqBy_5 listHeightLog.le
  · linarith
  · calc Z ^ 2 * Real.exp (((Z ^ gam_2) ^ 5) ^ realInProof_152 * realInProof_152)
        ≤ Real.exp (Z ^ 2) * Real.exp (((Z ^ gam_2) ^ 5) ^ realInProof_152 * realInProof_152) := by
          gcongr; linarith [Real.add_one_le_exp (Z ^ 2)]
      _ = Real.exp (Z ^ 2 + ((Z ^ gam_2) ^ 5) ^ realInProof_152 * realInProof_152) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (Z ^ primitiveElementConstantImpl) := by
          rw [Real.exp_le_exp]
          have hV0 : 0 ≤ ((Z ^ gam_2) ^ 5) ^ realInProof_152 := by positivity
          linarith [mul_nonneg (show 0 ≤ Z - realInProof_152 - 1 by linarith) hV0, hGamEqBy_6, hGamEqBy_8]
  · have hp0 : 0 < (Z ^ gam_2) ^ gamPrimitiveElementConstant_8 := by positivity
    have hOneBound_37 : 0 < (Z ^ gam_2) ^ 4 := by positivity
    calc realInProof_152 * max algebraMapInProof 1 * (Z ^ gam_2) ^ 2 * (10 * (((Z ^ gam_2) ^ (gamPrimitiveElementConstant_8 + 8))⁻¹ * (Z ^ gam_2) ^ 2))
        = (10 * realInProof_152 * max algebraMapInProof 1) / (Z ^ gam_2) ^ 4 * ((Z ^ gam_2) ^ gamPrimitiveElementConstant_8)⁻¹ := by
          rw [pow_add]; field_simp
      _ ≤ 1 * ((Z ^ gam_2) ^ gamPrimitiveElementConstant_8)⁻¹ := by
          gcongr; exact (div_le_one hOneBound_37).mpr  hcM
      _ = ((Z ^ gam_2) ^ gamPrimitiveElementConstant_8)⁻¹ := one_mul _
  · have filterInProof_54 : 0 < h * x / (Real.exp 1 * Z) := by positivity
    have hExpPosIdentity : 0 < β₁ := lt_of_lt_of_le filterInProof_54 hAddBound_15
    have hByIdentity_87 : β₁ * Z ^ gam_2 ≤ h * T := by
      calc β₁ * Z ^ gam_2 ≤ h * x * Z ^ gam_2 := by gcongr
        _ = h * (x * Z ^ gam_2) := by ring
        _ ≤ h * T := mul_le_mul_of_nonneg_left           hxW     listHeightLog.le
    refine ⟨hGamEqBy β₁ hAddBound_15, le_trans (pow_le_pow_right₀ hW1Impl houseCoeff) (hGamEqBy β₁ hAddBound_15),
      le_trans (pow_le_pow_left₀ (by positivity) hByIdentity_87 _) (hMulEqLeSelfPow_2 _ (by omega)),
      le_trans (pow_le_pow_left₀ (by positivity) hByIdentity_87 _) (hPowIdentity_598 _ (by omega)), ?_, ?_⟩
    · have hxh : x ≤ h * x := le_mul_of_one_le_left    hx0.le hh1Impl
      have h1 : 1 ≤ h * x / Real.exp 1 := (one_le_div  he0).mpr (by linarith)
      calc (1 : ℝ) ≤ h * x / Real.exp 1 := h1
        _ = h * x / (Real.exp 1 * Z) * Z := by
            rw [div_mul_eq_mul_div, mul_div_mul_right  _ _ hZne]
        _ ≤ β₁ * Z := by gcongr
    · calc β₁ * Z ≤ h * x * Z := by gcongr
        _ ≤ h * x * (Z ^ gam_2) ^ (c' + 1) := by
            gcongr
            rw [← pow_mul]
            exact le_self_pow₀ hZ1 (Nat.mul_ne_zero hCeilPosIdentity_2 (by omega))
        _ ≤ _ := hP

end ArtinLSeries.IsGaloisBigOperatorsTheory

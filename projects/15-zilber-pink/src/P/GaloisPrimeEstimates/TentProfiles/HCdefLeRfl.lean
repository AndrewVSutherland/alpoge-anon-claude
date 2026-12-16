module
public import P.GaloisPrimeEstimates.TowerConstants.LamNeZeroCondition
public import P.GaloisPrimeEstimates.TowerConstants.NeZeroLogCondition
public import P.GaloisPrimeEstimates.ProfileRealization.IocGt
public import P.GaloisPrimeEstimates.TentProfiles.MvPolynomialEqMin
public import P.GaloisPrimeEstimates.TentProfiles.MaxEqLeftMaxLeMax
public import P.GaloisPrimeEstimates.TentProfiles.MaxMvPolynomial
public import P.GaloisPrimeEstimates.ProfileRealization.Reindex3
public import P.GaloisPrimeEstimates.TentProfiles.PowLeMax
public import P.GaloisPrimeEstimates.TentProfiles.PowLeLam

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.CeilLtAddOneDivLeDivIffTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem monoInProof_5 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {a : Nat.Primes → Unit → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : Unit → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.SrcCompatAevalIffTgtData ω S n a β q B e) (hB : B ≤ B')
    (he : e ≤ e') : w.SrcCompatAevalIffTgtData ω S n a β q B' e' := fun X hX => (h X hX).mono hB he

private theorem evalIff_24 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S₁ S : ℝ} {n : ℕ} {a : Nat.Primes → Unit → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : Unit → ℕ} [∀ α, NeZero (q α)] {B e : ℝ} (h : w.SrcCompatAevalIffTgtData ω S₁ n a β q B e) (h₁ : 1 ≤ S₁)
    (h₂ : S₁ ≤ S) : w.SrcCompatAevalIffTgtData ω S n a β q B e := fun X hX => PairMemDomUpperData.FamilyCondition.evalIff h₁ h₂ (h X hX)

theorem hCdefLeRfl (h : LamNeZeroCondition L) : NeZeroLogCondition L := by
  obtain ⟨c, hc⟩ := h
  refine ⟨3000 * (c + 1) ^ 2 + 60000, ?_⟩
  intro w ω β S G T lo hi Y n j q _ hreg hcLT hT hTS consValFinOne logInProof_151 hj hjn hlo hX hlh hY hΛ hq hLogLePow_13
  set C : ℕ := 3000 * (c + 1) ^ 2 + 60000 with hCdef
  have hC : 3000 * (c + 1) ^ 2 + 60000 ≤ C := le_rfl
  clear_value C
  have hcomapImpl : 1 ≤ C := by omega
  have hcCImpl : c ≤ C := by
    have : c + 1 ≤ (c + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hLoNonneg_2 : (0 : ℝ) < lo := by linarith
  have hhi : (1 : ℝ) ≤ hi := by linarith
  have hT0Impl : (0 : ℝ) < T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hdT : (Fintype.card w.D : ℝ) ≤ T := w.algebraMapInProof_5.finrankPos.trans hcLT
  have hCardEqBy_8 : ∀ x : ℝ, 0 ≤ x → x ≤ T ^ 12 → (Fintype.card w.D : ℝ) * x ≤ T ^ 24 := fun x hx0 hx =>
    calc (Fintype.card w.D : ℝ) * x ≤ T * T ^ 12 := mul_le_mul hdT hx hx0 hT0Impl.le
      _ = T ^ 13 := by ring
      _ ≤ T ^ 24 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hAlgebraMapEqLogBound : w.algebraMapInProof ^ 10 ≤ T ^ 24 :=
    (pow_le_pow_left₀ (by linarith [w.algebraMapInProof_5.hundred]) hcLT 10).trans (pow_le_pow_right₀ coefficientNormInProof (by norm_num))
  have hRestrictNormalEqPowOrderOfEqOne : w.algebraMapInProof ≤ T ^ 2 := hcLT.trans (le_self_pow₀ coefficientNormInProof (by norm_num))
  obtain ⟨evalEvalInProof_14, hLogBound_39, logInProof_158, hDivDivEqMulDiv, hLogLeT_2⟩ := factorialBound_7 hcomapImpl hS hhi (hj.trans hjn) logInProof_151 hY hq hLogLePow_13
  have hjT : (j : ℝ) ≤ T := le_trans (by exact_mod_cast hjn) hLogBound_39
  obtain ⟨hPowLePowLeftIdentity_2, hLogBound_120, hLogBound_118, hLogBound_119, hSBound_8, hStepInProof_2, hLogEqMulLeMulOfNonnegRight, h12⟩ := logBound_169 hC hT evalEvalInProof_14 hTS hhi hLogLeT_2 hS
  have hSequenceIdentity : w.UltrafilterFilterAtTopUniformOnData ω (T ^ 24) ((hi * (T ^ 24) ^ (c + 20)) ^ 3) :=
    ⟨⟨hPowLePowLeftIdentity_2, hLogBound_120, hLogBound_118, hLogBound_119.trans hΛ⟩, hreg.2.1, hAlgebraMapEqLogBound⟩
  obtain ⟨extInProof_19, hB2, hHePowBound_2, hJBound_2, hbEq, heImpl⟩ := powBoundInProof_268 hT hjT
  set N : ℕ := (4 * j + 2) ^ 3 with hXIdentity_2
  set B : ℕ := ⌈300 * (N : ℝ) * T ^ 3⌉₊ with hBdefImpl
  set n' : ℕ := 2 * B + 5 with hPInProof_8
  have hN1 : (1 : ℝ) ≤ N := by
    have : 1 ≤ N := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hsq : Real.sqrt (T ^ 24) = T ^ 12 := by
    rw [show T ^ 24 = (T ^ 12) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  have hSqrtEqPowLePowRight_2 : (n' : ℝ) ≤ Real.sqrt (T ^ 24) := hsq ▸ hHePowBound_2.trans (pow_le_pow_right₀ coefficientNormInProof (by norm_num))
  have hSqrtEqPowLePowRight : (N : ℝ) ≤ Real.sqrt (T ^ 24) := hsq ▸ extInProof_19.trans (pow_le_pow_right₀ coefficientNormInProof (by norm_num))
  have hPowEqMono_7 : w.SubalgebraIdealCondition ω Y ((T ^ 24) ^ c)⁻¹ := PairMemDomUpperData.SubalgebraIdealCondition.mono w (by
    apply inv_anti₀ (by positivity)
    calc (T ^ 24) ^ c ≤ S ^ c := pow_le_pow_left₀ (by positivity) hSBound_8 c
      _ ≤ S ^ C := pow_le_pow_right₀ (by linarith) hcCImpl) consValFinOne
  have hMulLeOne_7 : (n : ℝ) * (S ^ C)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    calc (n : ℝ) ≤ T := hLogBound_39
      _ ≤ T ^ C := le_self_pow₀ coefficientNormInProof (by omega)
      _ ≤ S := hTS
      _ ≤ S ^ C := le_self_pow₀ (by linarith) (by omega)
  have hP : ∀ P ∈ ω.S, (P : ℝ) ≤ 2 * Y ∧ (P : ℝ) ^ n ≤ 3 * (Y : ℝ) ^ n := fun P hP =>
    pLePow (hj.trans hjn) (by positivity) (by positivity) hMulLeOne_7 (by positivity) (consValFinOne.1 P hP).2
  have hHahnSeriesIdentity : 1 ≤ Y := by exact_mod_cast (by linarith : (1 : ℝ) ≤ Y)
  set s : ℕ := ⌈T ^ 24⌉₊ with hsdef
  have hs0 : 0 < s := Nat.ceil_pos.mpr (by positivity)
  have hPowEqLeCeil_6 : T ^ 24 ≤ (s : ℝ) := Nat.le_ceil _
  set q₀ : ℕ := max q (8 * (2 * Y) ^ n') * s ^ 20 with distBound_312
  set q₁ : ℕ := q₀ * s ^ 40 with hPInProof_11
  have hPosOfNeZeroIdentity_3 : 0 < q₀ :=
    Nat.mul_pos (lt_of_lt_of_le (Nat.mul_pos (by norm_num) (pow_pos (by omega) _)) (le_max_right _ _)) (pow_pos hs0 _)
  have hCastPosIdentity_5 : 0 < q₁ := Nat.mul_pos hPosOfNeZeroIdentity_3 (pow_pos hs0 _)
  have : NeZero q₀ := ⟨hPosOfNeZeroIdentity_3.ne'⟩
  have : NeZero q₁ := ⟨hCastPosIdentity_5.ne'⟩
  have hMaxIdentity_12 : (q₀ : ℝ) = max (q : ℝ) (8 * (2 * Y) ^ n') * (s : ℝ) ^ 20 := by
    simp only [distBound_312]; push_cast; rfl
  have hPowIdentity_45 : (q₁ : ℝ) = (q₀ : ℝ) * (s : ℝ) ^ 40 := by simp only [hPInProof_11]; push_cast; rfl
  have hLogIdentity_107 : Real.log q₁ ≤ T ^ 12 := logLePow_4 hT hLogLePow_13 (by linarith) logInProof_158 hHePowBound_2
  have hByIdentity_145 : (q₀ : ℝ) ≤ q₁ := by
    rw [hPowIdentity_45]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast hs0))
  have realInProof_66 : ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * (T ^ 24) ^ 20 ≤ q₀ := by
    intro P hP'
    rw [hMaxIdentity_12]
    calc 8 * (P : ℝ) ^ n' * (T ^ 24) ^ 20 ≤ 8 * (2 * Y) ^ n' * (s : ℝ) ^ 20 := by
          gcongr; exact (hP P hP').1
      _ ≤ max (q : ℝ) (8 * (2 * Y) ^ n') * (s : ℝ) ^ 20 := by gcongr; exact le_max_right _ _
  have hPowEqBy_115 : w.MatrixPosCardBitsData ω (T ^ 24) n (fun _ : Unit => q) := by
    intro _
    refine ⟨?_, fun P hP' => ?_⟩
    · have hq0Impl : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
      exact hCardEqBy_8 _ (Real.log_natCast_nonneg q)
        (((Real.log_le_iff_le_exp hq0Impl).mpr hLogLePow_13).trans (le_self_pow₀ coefficientNormInProof (by norm_num)))
    · calc 4 * (P : ℝ) ^ n * (T ^ 24) ^ 20 ≤ 4 * (3 * (Y : ℝ) ^ n) * (T ^ 24) ^ 20 := by
            gcongr; exact (hP P hP').2
        _ = (Y : ℝ) ^ n * (12 * (T ^ 24) ^ 20) := by ring
        _ ≤ (Y : ℝ) ^ n * (hi * S) ^ C := by gcongr
        _ ≤ q := hq
  have hPowIdentity_160 : w.MatrixPosCardBitsData ω (T ^ 24) n' (fun _ : Unit => q₀) := fun _ =>
    ⟨hCardEqBy_8 _ (Real.log_natCast_nonneg q₀)
      ((Real.log_le_log (by exact_mod_cast hPosOfNeZeroIdentity_3) hByIdentity_145).trans hLogIdentity_107), fun P hP' => le_trans (by gcongr; norm_num) (realInProof_66 P hP')⟩
  have hPowIdentity_166 : w.MatrixPosCardBitsData ω (T ^ 24) n' (fun _ : Unit => q₁) := fun _ =>
    ⟨hCardEqBy_8 _ (Real.log_natCast_nonneg q₁) hLogIdentity_107, fun P hP' => ((hPowIdentity_160 ()).2 P hP').trans hByIdentity_145⟩
  have realInProof_95 : (q : ℝ) * (T ^ 24) ^ 20 ≤ q₀ := by
    rw [hMaxIdentity_12]; gcongr; exact le_max_left _ _
  have realInProof_120 : (q₀ : ℝ) * (⌈T ^ 24⌉₊ : ℝ) ^ 40 ≤ q₁ := hPowIdentity_45.symm.le
  have hAevalIdentity_19 : Real.log Y ≤ T ^ 2 := by
    calc Real.log Y ≤ Real.log (2 * Y) := Real.log_le_log (by positivity) (by linarith)
      _ ≤ T := logInProof_158
      _ ≤ T ^ 2 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have hL2 : (2 : ℝ) ≤ T ^ 2 := (by linarith : (2 : ℝ) ≤ T).trans (le_self_pow₀ coefficientNormInProof (by norm_num))
  have hNatDegreeLeN_3 : 2 * B + 5 ≤ n' := hPInProof_8.ge
  have one : ∀ (lam : ℝ) (k : ℕ), 0 < lam → 1 ≤ k → (T ^ 24) ^ c ≤ k → ((k : ℝ) * T ^ 24) ^ c ≤ lam / k →
      lam ^ c ≤ Y → lam ≤ hi * (T ^ 24) ^ (c + 2) →
      w.SrcCompatAevalIffTgtData ω (T ^ 24) n' (fun _ (_ : Unit) => pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 (lam / k) lam) (1 / (2 * (B : ℝ))) N)
        β (fun _ : Unit => q₁) (N * (hi * (T ^ 24) ^ (c + 2)) * T ^ 12 * (T ^ 2) ^ c) (10 * N / T ^ 24) := by
    intro lam k hlam hk hk1Impl hk2Impl hl1Impl hl2Impl
    have realInProof_36 : lam ^ 3 ≤ (hi * (T ^ 24) ^ (c + 20)) ^ 3 := by
      gcongr
      exact hl2Impl.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (by linarith))
    have hrunImpl := hc w ω β (T ^ 24) ((hi * (T ^ 24) ^ (c + 20)) ^ 3) (T ^ 2) (T ^ 12) lam Y n' B N k q₁ hSequenceIdentity hRestrictNormalEqPowOrderOfEqOne hPowEqMono_7
      hL2 hLogEqMulLeMulOfNonnegRight hStepInProof_2 hAevalIdentity_19 hB2 hNatDegreeLeN_3 hSqrtEqPowLePowRight_2 hSqrtEqPowLePowRight hk1Impl hk2Impl hl1Impl realInProof_36 hPowIdentity_166 (one_le_pow₀ coefficientNormInProof) hLogIdentity_107 hsq.ge
    have heq : minLam k lam = FilterPrimesPrimesCondition.mvPolynomialInProof_4 (lam / k) lam :=
      funext fun μ => (FilterPrimesPrimesCondition.mvPolynomialEqMin hlam (by omega) μ).symm
    rw [heq] at hrunImpl
    exact monoInProof_5 hrunImpl (by gcongr) le_rfl
  set m : ℕ := ⌈(T ^ 24) ^ c⌉₊ with hMEqAdd
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hPowEqOneLePow_41 : (1 : ℝ) ≤ (T ^ 24) ^ c := one_le_pow₀ (by linarith)
  have hAddSubgroupMembership_2 : ∀ x : ℝ, x ≤ 8 * T ^ 5 * hi → x ≤ 66 * hi * (T ^ 24) ^ (c + 1) := by
    intro x hx
    have h5 : T ^ 5 ≤ (T ^ 24) ^ (c + 1) :=
      (pow_le_pow_right₀ coefficientNormInProof (by norm_num : 5 ≤ 24)).trans (le_self_pow₀ (by linarith) (by omega))
    calc x ≤ 8 * T ^ 5 * hi := hx
      _ = hi * (8 * T ^ 5) := by ring
      _ ≤ hi * (66 * (T ^ 24) ^ (c + 1)) := by gcongr; linarith
      _ = 66 * hi * (T ^ 24) ^ (c + 1) := by ring
  have hk1Impl : ∀ k : ℕ, (T ^ 24) ^ c ≤ k → 1 ≤ k := fun k hk => by exact_mod_cast hPowEqOneLePow_41.trans hk
  have hlH : lo ≤ 8 * N * hi := hlh.le.trans (le_mul_of_one_le_left (by linarith) (by linarith))
  have hPowEqGcongr_3 : 8 * (N : ℝ) * hi ≤ 8 * T ^ 5 * hi := by gcongr
  obtain ⟨expInProof_149, hH2, hAevalIdentity_15⟩ := powLeLam_7 (c := c) hT hLoNonneg_2 hlH hPowEqGcongr_3
  obtain ⟨hHP_15, hAddIdentity_35, hHP_12⟩ := powLeLam_8 hC hT hSBound_8 hlo hlh hX hY (by positivity) hH2 hAevalIdentity_15 (hAddSubgroupMembership_2 _ hPowEqGcongr_3)
  have coeffCondition_100 := one _ _ (by positivity) (hk1Impl _ expInProof_149) expInProof_149 hHP_15 hAddIdentity_35 hHP_12
  have hH := FilterPrimesPrimesCondition.lamPos_4 hLoNonneg_2 (by positivity : (0 : ℝ) < 8 * N * hi) hm1 rfl
  have hLLeU : lo ≤ 2 * hi := by linarith
  have hPowEqBy_130 : 2 * hi ≤ 8 * T ^ 5 * hi := by
    have : (1 : ℝ) ≤ T ^ 5 := one_le_pow₀ coefficientNormInProof
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  obtain ⟨extInProof, hU2Impl, hNormLeExp⟩ := powLeLam_7 (c := c) hT hLoNonneg_2 hLLeU hPowEqBy_130
  obtain ⟨hHP_16, hHP_14, hHP_11⟩ := powLeLam_8 hC hT hSBound_8 hlo hlh hX hY (by positivity) hU2Impl hNormLeExp (hAddSubgroupMembership_2 _ hPowEqBy_130)
  have unitInProof_4 := one _ _ (by positivity) (hk1Impl _ extInProof) extInProof hHP_16 hHP_14 hHP_11
  have hU := FilterPrimesPrimesCondition.lamPos_4 hLoNonneg_2 (by positivity : (0 : ℝ) < 2 * hi) hm1 rfl
  obtain ⟨hL1Impl, hLogHeightIdentity_3, hL3, frameInProof_5, frameInProof_10⟩ := addLePow_20 (c := c) hT hLoNonneg_2 hlh
  set realInProof_67 : ℕ := 8 * ⌈hi / lo⌉₊ * m + 1 with hPInProof_9
  have hHP_2 : (realInProof_67 : ℝ) ≠ 0 := by positivity
  have hLc := FilterPrimesPrimesCondition.mulIdentity_336 hLoNonneg_2 hlh hL1Impl
  set hEvalEqBy : ℝ := 2 * lo * (1 - 1 / (realInProof_67 : ℝ)) with hPInProof_10
  have eNNRealOfReal_9 : (realInProof_67 : ℝ) * hEvalEqBy / realInProof_67 = hEvalEqBy := mul_div_cancel_left₀ _ hHP_2
  have hBlockTriangularEqBy : lo / (4 * (T ^ 24) ^ c) ≤ (realInProof_67 : ℝ) * hEvalEqBy / realInProof_67 := by
    rw [eNNRealOfReal_9]; exact (div_le_self hLoNonneg_2.le (by linarith)).trans frameInProof_5
  obtain ⟨hOneLeC_2, hRestrictNormalEqPowOrderOfEqOne, hAlgebraMapEqPowLePowRight⟩ := powLeLam_8 hC hT hSBound_8 hlo hlh hX hY (hLc.1.trans hLc.2.1) hL3 hBlockTriangularEqBy frameInProof_10
  have hLr := one _ _ (hLc.1.trans hLc.2.1) (hk1Impl _ hLogHeightIdentity_3) hLogHeightIdentity_3 hOneLeC_2 hRestrictNormalEqPowOrderOfEqOne hAlgebraMapEqPowLePowRight
  rw [eNNRealOfReal_9] at hLr
  have hzeroImpl : ∀ {t lam : ℝ}, 0 < t → t ≤ lam → ∀ i, n' ≤ i → ∀ μ,
      pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 t lam) (1 / (2 * (B : ℝ))) N i μ = 0 := by
    intro t lam ht htlImpl i hi μ
    show (MaxLeMaxAntitoneTheory.pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 t lam μ) (1 / (2 * (B : ℝ))) N i).toNNReal = 0
    rw [MaxLeMaxAntitoneTheory.pairIdentityEqZero (FilterPrimesPrimesCondition.mvPolynomialLeOne_4 ht htlImpl μ) (by omega : 1 ≤ B) N (by omega : B ≤ i)]
    simp
  have hdivImpl : ∀ {lam : ℝ} {k : ℕ}, 0 < lam → 1 ≤ k → lam / k ≤ lam := fun hl hk =>
    div_le_self hl.le (by exact_mod_cast hk)
  have hz : ∀ i, n' ≤ i → ∀ μ, pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 (8 * N * hi / _) (8 * N * hi)) (1 / (2 * (B : ℝ))) N i μ = 0 ∧
      pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 (2 * hi / _) (2 * hi)) (1 / (2 * (B : ℝ))) N i μ = 0 ∧
      pairIdentity_3 (FilterPrimesPrimesCondition.mvPolynomialInProof_4 hEvalEqBy (realInProof_67 * hEvalEqBy)) (1 / (2 * (B : ℝ))) N i μ = 0 := fun i hi μ =>
    ⟨hzeroImpl hH.1 (hdivImpl (by positivity) (hk1Impl _ expInProof_149)) i hi μ, hzeroImpl hU.1 (hdivImpl (by positivity) (hk1Impl _ extInProof)) i hi μ,
      hzeroImpl hLc.1 hLc.2.1.le i hi μ⟩
  obtain ⟨hfG, hAlgebraMapEqAeval_2, hf1, hfe⟩ := powLeMax_2 (N := N) hC hT hhi extInProof_19 hjT
  have hde : (0 : ℝ) < 1 / (12 * T ^ 3) := by positivity
  have hDeBound : 1 / (12 * T ^ 3) ≤ (1 : ℝ) / 10 := by
    have : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ coefficientNormInProof
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hSumEqZero := w.iocGt hSequenceIdentity hj hjn hJBound_2 hLoNonneg_2 hlh hde hDeBound hbEq (by positivity) heImpl
    ⟨hH.1, hH.2, le_rfl⟩ ⟨hU.1, hU.2, rfl⟩ hLc hz hPowIdentity_166 hPowIdentity_160 hPowEqBy_115 realInProof_120 realInProof_95 realInProof_66 (by positivity) hfG
    (by positivity) hf1 coeffCondition_100 unitInProof_4 hLr
  exact monoInProof_5 (evalIff_24 hSumEqZero (by linarith) hSBound_8) hAlgebraMapEqAeval_2 hfe

end ZeroFreeHalfPlane.Field.QuantitativeImpl

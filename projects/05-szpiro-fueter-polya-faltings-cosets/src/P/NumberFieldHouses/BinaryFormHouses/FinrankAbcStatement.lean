import P.NumberFieldHouses.BinaryFormHouses.ArithmeticCondition2

noncomputable section
namespace Arithmetic.BinaryForms
open NumberField Module Arithmetic.modularFormCard Arithmetic.F
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)

namespace ArithmeticCondition_293

theorem oneBound_5 (F : Type) [Field F] [NumberField F] : 1 ≤ logDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold logDiscr
  linarith

theorem addLePow_76 (d q r : ℕ) :
    2 * (q + 1) * (d + q + 2) ≤ arithmeticInProof_8 d q r ∧ d + arithmeticAbelianHeights_7 d ≤ arithmeticInProof_8 d q r ∧
      r ^ 4 * d ≤ arithmeticInProof_8 d q r := by
  have h1 : 1 ≤ (q + 1) ^ 2 * (d + q + 2) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : 2 * (q + 1) * (d + q + 2) ≤ 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 := by
    have e : 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 =
        100 * ((q + 1) * (d + q + 2)) * ((q + 1) ^ 2 * (d + q + 2)) := by ring
    rw [e]
    nlinarith
  have h3 : 1 ≤ (r + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos r)
  have h4 : r ^ 4 ≤ (r + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ r) 4
  have h5 : d ≤ 100 * d * (r + 1) ^ 4 := by nlinarith
  have h6Impl : r ^ 4 * d ≤ 100 * d * (r + 1) ^ 4 := by nlinarith
  unfold arithmeticInProof_8
  exact ⟨h2.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    Nat.add_le_add_right (h5.trans (Nat.le_add_left _ _)) _,
    h6Impl.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))⟩

theorem addLeMax_3 {C m : ℕ} {L B h : ℝ} (hm : m ≤ C) (hcomapImpl : 1 ≤ C) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hC : (C : ℝ) * (L + B) ≤ h) : B + m * L ≤ h := by
  have e1 : (m : ℝ) ≤ C := by exact_mod_cast hm
  have e2 : (1 : ℝ) ≤ C := by exact_mod_cast hcomapImpl
  nlinarith

theorem logIdentity_152 {n : ℤ} (hn : n ≠ 0) : intLogHeight n = Real.log |(n : ℝ)| := by
  have h : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  unfold intLogHeight
  rw [max_eq_right h]

theorem powLeMul (scaleInProof_6 : MaxDerivationCondition) {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (n : ℕ) :
    varLocalHeight (x ^ n) ≤ n * varLocalHeight x := by
  induction n with
  | zero =>
    have h := ((scaleInProof_6 F 1 1).2.2.2.2.2.2.2 1).1
    simp only [Int.cast_one] at h
    simp [h, intLogHeight]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [(scaleInProof_6 F (x ^ n) x).1]

theorem oneLeLogDiscr_4 {F : Type} [Field F] [NumberField F] {q r : ℕ} {B h : ℝ} (hB : 0 ≤ B)
    (hC : (arithmeticInProof_8 (finrank ℚ F) q r : ℝ) * (logDiscr F + B) ≤ h) :
    1 ≤ logDiscr F ∧ logDiscr F ≤ h ∧ 1 ≤ h ∧ B + 2 * (q + 1) * (finrank ℚ F + q + 2) * logDiscr F ≤ h ∧ r * logDiscr F ≤ h ∧
      (r : ℝ) ^ 4 * finrank ℚ F * logDiscr F ≤ h ∧ finrank ℚ F * logDiscr F + arithmeticAbelianHeights_7 (finrank ℚ F) * logDiscr F ≤ h := by
  have hd1Impl : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hL1Impl : 1 ≤ logDiscr F := oneBound_5 F
  obtain ⟨hK1, hK2, subgroupInProof_124⟩ := addLePow_76 (finrank ℚ F) q r
  have hCPos : 1 ≤ arithmeticInProof_8 (finrank ℚ F) q r := le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) hK1
  have key : ∀ m : ℕ, m ≤ arithmeticInProof_8 (finrank ℚ F) q r → B + m * logDiscr F ≤ h :=
    fun m hm => addLeMax_3 hm hCPos (by linarith) hB hC
  have h1 := key 1 hCPos
  have h2 := key _ hK1
  have h3 := key r (le_trans (Nat.le_self_pow (by norm_num) r) (le_trans (Nat.le_mul_of_pos_right _ hd1Impl) subgroupInProof_124))
  have h4 := key _ subgroupInProof_124
  have h5 := key _ hK2
  push_cast at h1 h2 h4 h5
  refine ⟨hL1Impl, by linarith, by linarith, h2, by linarith, by linarith, by linarith⟩

theorem numLeAbcStatement (hFV : NumberFieldMvPolynomialCondition_17) {F : Type} [Field F] [NumberField F] {q r : ℕ}
    {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} {a b : 𝓞 F} {R : NumberFieldNumDenBetaData F r} (hB : 0 ≤ B) (hR : R.ValuationCondition q G a b B)
    (hC : (arithmeticInProof_8 (finrank ℚ F) q r : ℝ) * (logDiscr F + B) ≤ AbcStatement.ht ((a : F) / b)) :
    varLocalHeight R.num ≤ 2 * AbcStatement.ht ((a : F) / b) ∧ varLocalHeight R.den ≤ 2 * AbcStatement.ht ((a : F) / b) ∧
      varLocalHeight (R.valueImpl G) ≤ (2 * q + 1) * AbcStatement.ht ((a : F) / b) := by
  set d : ℕ := finrank ℚ F with hSubEqD
  set h : ℝ := AbcStatement.ht ((a : F) / b) with hHEqSum
  set L : ℝ := logDiscr F with logInProof_181
  obtain ⟨hL1Impl, hunitInProof_8, -, hk, -, -, -⟩ := oneLeLogDiscr_4 hB hC
  have hnum : varLocalHeight R.num ≤ 2 * h := by
    have h1 : varLocalHeight R.num ≤ h + L + Real.log ((d : ℝ) + q + 1) := hR.hNumLeAbcStatement
    have h2 : Real.log ((d : ℝ) + q + 1) ≤ (d : ℝ) + q + 1 := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < d + q + 1)
      linarith
    have h3 : (d : ℝ) + q + 2 ≤ 2 * (q + 1) * (d + q + 2) := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ L)
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ d + q + 1) (sub_nonneg.mpr hL1Impl)]
  have hden : varLocalHeight R.den ≤ 2 * h := by
    have h1 : varLocalHeight R.den ≤ h + L := hR.hDenLeAbcStatement
    linarith
  refine ⟨hnum, hden, ?_⟩
  have hB' : 0 ≤ B + q * Real.log (2 * ((d : ℝ) + q + 1)) + Real.log ((q : ℝ) + 1) := by
    have l1 : 0 ≤ Real.log (2 * ((d : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
    have l2Impl : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
    have := mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) l1
    linarith
  have h0 := hFV F q (R.natDegreeIdentity G) _ R.num R.den hR.evalDistinct_2 hB' hR.coeff
  have hmax : max (varLocalHeight R.num) (varLocalHeight R.den) ≤ 2 * h := max_le hnum hden
  have l1 : Real.log (2 * ((d : ℝ) + q + 1)) ≤ 2 * ((d : ℝ) + q + 1) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * ((d : ℝ) + q + 1))
    linarith
  have l2Impl : Real.log ((q : ℝ) + 1) ≤ q + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (q : ℝ) + 1)
    linarith
  have e1 := mul_le_mul_of_nonneg_left l1 (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have e2 := mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have e3Impl : (q : ℝ) * (2 * ((d : ℝ) + q + 1)) + 2 * (q + 1) ≤ 2 * (q + 1) * (d + q + 2) := by nlinarith
  have e4 : (2 * (q + 1) * (d + q + 2) : ℝ) ≤ 2 * (q + 1) * (d + q + 2) * L :=
    le_mul_of_one_le_right (by positivity) hL1Impl
  show varLocalHeight (rangeCoeff (R.natDegreeIdentity G) R.num R.den) ≤ _
  linarith

end ArithmeticCondition_293

open ArithmeticCondition_293 in
theorem finrankAbcStatement : ArithmeticCondition_293 := by
  intro hFV scaleInProof_6 F _ _ q r K' G B a b R hq hr hB hR hC x
  set d : ℕ := finrank ℚ F with hSubEqD
  set h : ℝ := AbcStatement.ht ((a : F) / b) with hHEqSum
  set L : ℝ := logDiscr F with logInProof_181
  have hd1Impl : 1 ≤ d := Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1Impl
  have hd0Impl : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have hMulLeM : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨hL1Impl, hunitInProof_8, hh1Impl, -, hAevalDistinct, hBeta_2, hContinuousIdentity_6⟩ := oneLeLogDiscr_4 hB hC
  obtain ⟨hnum, hden, hV⟩ := numLeAbcStatement hFV hB hR hC
  have listHeightLog : 0 ≤ h := by linarith
  have hCastNeZeroDistinct_2 : 0 ≤ (d : ℝ) * L := by positivity
  have hValuationDistinct_2 : 0 ≤ (arithmeticAbelianHeights_7 d : ℝ) * L := by positivity
  have algebraMapInProof_150 : (d : ℝ) * L ≤ h := by linarith
  have hr4 : (r : ℝ) ^ 4 * L ≤ h := by
    have : (r : ℝ) ^ 4 * L ≤ (r : ℝ) ^ 4 * d * L := by
      have := mul_le_mul_of_nonneg_left hdR (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 4)
      nlinarith
    linarith
  have hV0 : 0 ≤ varLocalHeight (R.valueImpl G) := (scaleInProof_6 F (R.valueImpl G) 1).2.2.2.1
  have inlInr : 0 ≤ normFinrank (R.valueImpl G) := ((scaleInProof_6 F (R.valueImpl G) 1).2.2.2.2.2.1 hR.iffBasicOpen).1
  have hNV : normFinrank (R.valueImpl G) ≤ d * varLocalHeight (R.valueImpl G) := ((scaleInProof_6 F (R.valueImpl G) 1).2.2.2.2.2.1 hR.iffBasicOpen).2
  have hr0 : (0 : ℝ) < r := by linarith
  have hbeta : varLocalHeight R.beta ≤ (2 * q + 2) * h := by
    have h1 : varLocalHeight R.beta ≤ (varLocalHeight (R.valueImpl G) - normFinrank (R.valueImpl G) / d) / r + d * L := hR.hBetaLeValue
    have h2 : (varLocalHeight (R.valueImpl G) - normFinrank (R.valueImpl G) / d) / r ≤ varLocalHeight (R.valueImpl G) := by
      rw [div_le_iff₀ hr0]
      have : 0 ≤ normFinrank (R.valueImpl G) / d := div_nonneg inlInr (by positivity)
      nlinarith
    linarith
  have polynomialPadicAlgCl_2 : varLocalHeight (R.valueImpl G * R.zeta ^ r) ≤ (2 * q + 2) * h := by
    have h1 : varLocalHeight (R.valueImpl G * R.zeta ^ r) ≤ normFinrank (R.valueImpl G) / d + r * L := hR.hValueLeNormFinrank
    have h2 : normFinrank (R.valueImpl G) / d ≤ varLocalHeight (R.valueImpl G) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hBetaDistinct : R.beta ≠ 0 := by
    intro h0
    have e := hR.isOpenMemTarget
    rw [h0, mul_zero] at e
    exact hR.hRangeDistinct.1 (Int.cast_eq_zero.mp e.symm)
  have hZetaDistinct : varLocalHeight R.zeta ≤ (1 + ((d : ℝ) - 1) * (2 * q + 2)) * h := by
    have h1 := (scaleInProof_6 F R.zeta R.beta).2.2.2.2.1 hBetaDistinct
    rw [hR.isOpenMemTarget, ((scaleInProof_6 F 0 0).2.2.2.2.2.2.2 _).1, logIdentity_152 hR.hRangeDistinct.1] at h1
    have h2 : Real.log |(R.integerInProof_8 : ℝ)| ≤ d * L := hR.algebraMapInProof_17
    have h3 := mul_le_mul_of_nonneg_left hbeta hd0Impl
    linarith
  have hP : (∏ j, R.part j ^ ex r j) ≠ 0 := by
    intro h0
    have e := hR.split
    rw [h0, zero_mul] at e
    exact mul_ne_zero (Int.cast_ne_zero.mpr hR.hRangeDistinct.2.1) hR.iffBasicOpen e
  have hPs : varLocalHeight (∏ j, R.part j ^ ex r j) ≤ (2 * q + 2) * h := by
    have h1 : varLocalHeight (∏ j, R.part j ^ ex r j) ≤ varLocalHeight (R.valueImpl G) + (r : ℝ) ^ 4 * L :=
      hR.finiteIndexInProof_7 _ (fun _ => le_rfl)
    linarith
  have hrestImpl : varLocalHeight R.sumMemSubmodule_2 ≤ (d * (2 * q + 2)) * h := by
    have h1 := (scaleInProof_6 F R.sumMemSubmodule_2 _).2.2.2.2.1 hP
    rw [show R.sumMemSubmodule_2 * ∏ j, R.part j ^ ex r j = R.corollariesInProof_36 * R.valueImpl G by
      rw [mul_comm]; exact hR.split.symm] at h1
    have h2 := (scaleInProof_6 F (R.corollariesInProof_36 : 𝓞 F) (R.valueImpl G)).1
    rw [((scaleInProof_6 F 0 0).2.2.2.2.2.2.2 _).1, logIdentity_152 hR.hRangeDistinct.2.1] at h2
    have h3 : Real.log |(R.corollariesInProof_36 : ℝ)| ≤ (r : ℝ) ^ 4 * d * L := hR.hLogLeFinrank_2
    have h5 := mul_le_mul_of_nonneg_left hPs hd0Impl
    linarith
  have nonnegativeLeMax : ∀ j, varLocalHeight (R.part j) ≤ (2 * q + 2) * h := by
    intro j
    have hk : ∀ i, (Pi.single j 1 : Fin (r ^ 2 + 1) → ℕ) i ≤ ex r i := by
      intro i
      by_cases hij : i = j
      · subst hij
        simp only [Pi.single_eq_same, ex]
        split_ifs with hj0
        · omega
        · exact Nat.one_le_iff_ne_zero.mpr (fun e => hj0 (Fin.ext (by simp [e])))
      · simp [hij]
    have h1 := hR.finiteIndexInProof_7 _ hk
    have e : ∏ i, R.part i ^ (Pi.single j 1 : Fin (r ^ 2 + 1) → ℕ) i = R.part j := by
      simp [Pi.single_apply, pow_ite]
    rw [e] at h1
    linarith
  have hlead : varLocalHeight (R.num ^ K' * R.mvPolynomialInProof_4) ≤ (2 * K' + (2 * q + 2)) * h := by
    have h1 := (scaleInProof_6 F (R.num ^ K') R.mvPolynomialInProof_4).1
    have h2 := powLeMul scaleInProof_6 R.num K'
    have h3 := mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg K' : (0 : ℝ) ≤ K')
    have h4 : varLocalHeight R.mvPolynomialInProof_4 ≤ varLocalHeight (R.valueImpl G) + (r : ℝ) ^ 4 * L :=
      hR.finiteIndexInProof_7 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    linarith
  have hInlInrEqBy : varLocalHeight R.inlInr_9 ≤ (2 * d + 1) * h := by
    have h1 : varLocalHeight R.inlInr_9 ≤ d * varLocalHeight R.den + arithmeticAbelianHeights_7 d * L := hR.hInlInrLeFinrank
    have h2 := mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    linarith
  have hInlInrEqBy_2 : varLocalHeight R.inlInr_12 ≤ (4 * d + 3) * h := by
    have e : R.inlInr_12 * R.den = R.integerInProof_9 + -(R.inlInr_9 * R.num) := by
      rw [← hR.normIdentity_2]
      ring
    have h1 := (scaleInProof_6 F R.inlInr_12 R.den).2.2.2.2.1 hR.denNeZero
    rw [e] at h1
    have h2 := (scaleInProof_6 F (R.integerInProof_9 : 𝓞 F) (-(R.inlInr_9 * R.num))).2.1
    rw [(scaleInProof_6 F (R.inlInr_9 * R.num) 0).2.2.1, ((scaleInProof_6 F 0 0).2.2.2.2.2.2.2 _).1,
      logIdentity_152 hR.hRangeDistinct.2.2.1] at h2
    have h3 := (scaleInProof_6 F R.inlInr_9 R.num).1
    have h4 : Real.log |(R.integerInProof_9 : ℝ)| ≤
        Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) + arithmeticAbelianHeights_7 d * L := hR.hLogBound_24
    have h5 : Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) ≤ d * L := hR.hLogLeFinrank
    have hm0 : 0 ≤ varLocalHeight (R.inlInr_9 * R.num) := (scaleInProof_6 F (R.inlInr_9 * R.num) 1).2.2.2.1
    have hLogNonneg : 0 ≤ Real.log |(R.integerInProof_9 : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs hR.hRangeDistinct.2.2.1)
    have h6Impl := max_le_add_of_nonneg hLogNonneg hm0
    have h7 := mul_le_mul_of_nonneg_left hden hd0Impl
    linarith
  have hDLtQ : 3 * (d : ℝ) ≤ d * q := by nlinarith
  have hNatDegreeStrictBound : (q : ℝ) ≤ d * q := by nlinarith
  have hK0 : (0 : ℝ) ≤ K' := Nat.cast_nonneg K'
  have bound : ∀ y : 𝓞 F, ∀ c : ℝ, varLocalHeight y ≤ c * h → c ≤ 2 * K' + 9 * d * q →
      varLocalHeight y ≤ (2 * K' + 9 * d * q) * h :=
    fun y c hy hc => hy.trans (mul_le_mul_of_nonneg_right hc listHeightLog)
  rcases x with i | j
  · fin_cases i
    · exact bound _ _ hnum (by nlinarith only [hDLtQ, hNatDegreeStrictBound, hK0, hMulLeM, hdR])
    · exact bound _ _ hden (by nlinarith only [hDLtQ, hNatDegreeStrictBound, hK0, hMulLeM, hdR])
    · exact bound _ _ hbeta (by nlinarith only [hDLtQ, hNatDegreeStrictBound, hK0, hMulLeM, hdR])
    · exact bound _ _ polynomialPadicAlgCl_2 (by nlinarith only [hDLtQ, hNatDegreeStrictBound, hK0, hMulLeM, hdR])
    · exact bound _ _ hZetaDistinct (by nlinarith only [hDLtQ, hNatDegreeStrictBound, hK0, hMulLeM, hdR])
    · exact bound _ _ hrestImpl (by nlinarith only [hDLtQ, hNatDegreeStrictBound, hK0, hMulLeM, hdR])
    · exact bound _ _ hlead (by nlinarith only [hDLtQ, hNatDegreeStrictBound, hK0, hMulLeM, hdR])
    · exact bound _ _ hInlInrEqBy (by nlinarith only [hDLtQ, hNatDegreeStrictBound, hK0, hMulLeM, hdR])
    · exact bound _ _ hInlInrEqBy_2 (by nlinarith only [hDLtQ, hNatDegreeStrictBound, hK0, hMulLeM, hdR])
  · exact bound _ _ (nonnegativeLeMax j) (by nlinarith only [hDLtQ, hNatDegreeStrictBound, hK0, hMulLeM, hdR])

end Arithmetic.BinaryForms

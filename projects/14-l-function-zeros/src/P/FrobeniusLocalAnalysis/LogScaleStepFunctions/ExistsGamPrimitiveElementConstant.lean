module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.IccLog
public import P.GaloisResidueFamilies.DepthFamilyConstruction.EqvTop
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.PrimeEqMul
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.FrameEqPow
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ValuationSubringPrimes
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.PowBound
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.XLeExp
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.ValuationSubringIsRatCondition
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.AlgebraMapBound
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.MaxLeGam
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.LeTransQuantitative
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.PrimeLeNumberField

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


open IsGaloisBigOperatorsTheory

open Classical in
theorem existsGamPrimitiveElementConstant (hH : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroMeasurableConditionCondition L) (hR : AlgebraMapToExtCondition L) (hC : IicPrimeCardCondition (frobeniusWeight L)) :
    ∃ K₀ Q cH : ℕ, ∀ (β₀ A a : ℝ), 0 < β₀ → β₀ ≤ 1 / 10 → 12 ≤ A → 0 ≤ a → ∀ gamPrimitiveElementConstant_8 : ℕ,
    ∃ gam_2 primitiveElementConstantImpl c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → ∀ B : ℝ, ∃ x₀ : ℝ,
    ∀ subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B, x₀ ≤ subalgebraInProof.x → 1 ≤ subalgebraInProof.I → Nonempty (SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl) := by
  obtain ⟨Q, hQp, hPowEqOneLePow_5, hNatDegreeLeN_2⟩ := primeLeNumberField L
  obtain ⟨hExistsSc, hAlgebraMapIdentity_99⟩ := existsSc_2 L hH 20
  obtain ⟨realInProof_152, hOneBound_62, hPolynomialBound⟩ := existsAlgebraMapToExt hR
  obtain ⟨X₀, hValuationIdentity_3⟩ := primeEqMul_2 hC
  refine ⟨max Q (NumberField.discr L).natAbs, Q, max hExistsSc 1, ?_⟩
  intro β₀ A a hβ₀ hLe_68 hA ha gamPrimitiveElementConstant_8
  have hd1Impl : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  obtain ⟨c', hPowIdentity_190, flagInProof⟩ := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.cIdentity_29 hH (gamPrimitiveElementConstant_8 + 8) (by omega)
  have intermediateFieldInProof_131 : 5 * ((gamPrimitiveElementConstant_8 + 2 : ℕ) : ℝ) * realInProof_152 + 1 ≤ ((5 * (gamPrimitiveElementConstant_8 + 2) * ⌈realInProof_152⌉₊ + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil realInProof_152
    push_cast
    nlinarith
  obtain ⟨hMaxCard_3, hpowImpl⟩ := maxLeGam a ha (max hExistsSc 1) (Fintype.card (L ≃ₐ[ℚ] L)) (gamPrimitiveElementConstant_8 + 2)
    (5 * (gamPrimitiveElementConstant_8 + 2) * ⌈realInProof_152⌉₊ + 1) c' (gamPrimitiveElementConstant_8 + 8) gamPrimitiveElementConstant_8 realInProof_152 hOneBound_62 (by omega) (by omega) rfl hPowIdentity_190 intermediateFieldInProof_131
  refine ⟨gamPrimitiveElementConstant_8 + 2, 5 * (gamPrimitiveElementConstant_8 + 2) * ⌈realInProof_152⌉₊ + 1, max hMaxCard_3 (max hExistsSc 1), fun c hc B => ?_⟩
  obtain ⟨hLeOfMaxLeLeft_5, hxp⟩ := hpowImpl c (le_of_max_le_left hc) B
  obtain ⟨hNone_2, hxs⟩ := algebraMapBound_16 a ha (max hExistsSc 1) (Fintype.card (L ≃ₐ[ℚ] L)) (max Q (NumberField.discr L).natAbs)
    hd1Impl realInProof_152 B
  obtain ⟨hScInProof_39, hxg⟩ := powEqLog_6 a ha
  obtain ⟨hScInProof_51, hxt⟩ := xLeExp_6 a ha
  refine ⟨max (max (max hLeOfMaxLeLeft_5 hNone_2) (max hScInProof_39 hScInProof_51)) (max X₀ 100), fun subalgebraInProof hx hI => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨hPtsEqConnectedComponentInSubset, hxs'⟩, hxgImpl, hHxIdentity_2⟩, hZModIdentity_21, hLeTransIdentity_6⟩ := hx
  have hS := subalgebraInProof.isDedekindDomainNeIsIntegral
  have hx1 : (1 : ℝ) ≤ subalgebraInProof.x := by linarith
  have hx0 : (0 : ℝ) < subalgebraInProof.x := by linarith
  have hcpos : 1 ≤ c := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hc)
  have coefficientNormInProof : (1 : ℝ) ≤ subalgebraInProof.sc.T := by linarith [subalgebraInProof.sc.tEqLeSelfPowLe]
  have hh1Impl : (1 : ℝ) ≤ subalgebraInProof.h := le_trans (one_le_pow₀ coefficientNormInProof) hS.hPowLeH
  have listHeightLog : (0 : ℝ) < subalgebraInProof.h := by linarith
  have hMulEqOneLeMulOfOneLeOfOneLe : (1 : ℝ) ≤ subalgebraInProof.h * subalgebraInProof.sc.T := by nlinarith
  have hOneLeLo : (1 : ℝ) ≤ subalgebraInProof.sc.lo := le_trans (one_le_pow₀ hMulEqOneLeMulOfOneLeOfOneLe) hS.mulBoundInProof_2
  have hLtOfMulLtMulLeft : subalgebraInProof.sc.lo ≤ subalgebraInProof.sc.Y := by
    obtain ⟨P, hP⟩ : subalgebraInProof.sc.ω.S.Nonempty := by
      by_contra hNeInProof
      rw [Finset.not_nonempty_iff_eq_empty] at hNeInProof
      have := subalgebraInProof.sc.ω.expLeAdd
      rw [hNeInProof, Finset.sum_empty] at this
      exact zero_ne_one this
    exact le_trans (subalgebraInProof.sc.existsComputableEffectiveCase P hP).1 (subalgebraInProof.sc.existsComputableEffectiveCase P hP).2
  have submoduleMatrix_8 : (1 : ℝ) ≤ artinLSeries_40 a (max hExistsSc 1) := by
    unfold artinLSeries_40
    have : (0 : ℝ) ≤ ((max hExistsSc 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hXLeMax : X₀ ≤ subalgebraInProof.x ^ artinLSeries_40 a (max hExistsSc 1) := by
    refine le_trans hZModIdentity_21 ?_
    calc subalgebraInProof.x = subalgebraInProof.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ subalgebraInProof.x ^ artinLSeries_40 a (max hExistsSc 1) := Real.rpow_le_rpow_of_exponent_le hx1 submoduleMatrix_8
  obtain ⟨q₀, hExistsPrimeLtAndLeTwoMulExp, hBaseInProof_5, hOutIdentity_3, hShiftLastCoordEqBy⟩ := hValuationIdentity_3 _ hXLeMax
  obtain ⟨hZLePow, hZBound_4, hxZImpl, hAlgebraMapLeZ, hScInProof_46, algebraMapInProof_154, hMulEqLeTrans_8, hScInProof_50, hxq, hScInProof_62, hScInProof_40, hScInProof_52, hScInProof_48, hqqImpl⟩ :=
    hxs subalgebraInProof.x hxs' subalgebraInProof.sc.lo subalgebraInProof.sc.Y subalgebraInProof.w.algebraMapInProof subalgebraInProof.q q₀ hOneLeLo hLtOfMulLtMulLeft hS.hLogBound_5 hS.algebraMapLeS subalgebraInProof.hPowLeLog (Nat.cast_pos.2 (Nat.pos_of_ne_zero subalgebraInProof.neZeroInProof.out)) hOutIdentity_3 hShiftLastCoordEqBy
  have hMaxEqBy_39 : 10 * realInProof_152 * max subalgebraInProof.w.algebraMapInProof 1 ≤ artinLSeries_46 (Fintype.card (L ≃ₐ[ℚ] L)) q₀ subalgebraInProof.x a := by
    rwa [abs_of_pos (by linarith : (0 : ℝ) < realInProof_152)] at hMulEqLeTrans_8
  set Z := artinLSeries_46 (Fintype.card (L ≃ₐ[ℚ] L)) q₀ subalgebraInProof.x a with spaceInProof_38
  obtain ⟨hScInProof_56, hPowEqLeTrans_4, hPowEqPowLePowRight_35, hpad, hinv2, hByIdentity_131, hScInProof_54, naturalInProof_40, hB1, hLeCeilIdentity_3, hMem_39, hSumIdentity_14, hScInProof_49, hIocEqBy, hγ, hβ₁⟩ :=
    hxp subalgebraInProof.x subalgebraInProof.sc.T subalgebraInProof.h subalgebraInProof.sc.lo subalgebraInProof.sc.Y subalgebraInProof.sc.ω.Λ subalgebraInProof.w.algebraMapInProof Z hPtsEqConnectedComponentInSubset hS.tEqLeSelfPowLe hS.hPowLeH hS.mulBoundInProof_2 hS.hPowBound hLtOfMulLtMulLeft
      hS.hLogBound_5 hxZImpl hZLePow hMaxEqBy_39
  have hZ1 : (1 : ℝ) ≤ Z := by linarith
  have hLeTransIdentity_36 : Z ≤ Z ^ (gamPrimitiveElementConstant_8 + 2) := le_self_pow₀ hZ1 (by omega)
  have hPowEqLeTrans_22 : (100 : ℝ) ≤ Z ^ (gamPrimitiveElementConstant_8 + 2) := le_trans hZBound_4 hLeTransIdentity_36
  have hSubalgebraEqLeTrans_11 : subalgebraInProof.w.algebraMapInProof ^ 10 ≤ Z ^ (gamPrimitiveElementConstant_8 + 2) := le_trans hAlgebraMapLeZ hLeTransIdentity_36
  have hn1 : 1 ≤ ⌈Z⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨c'', sc', hcImpl, hScIdentity_4, hScIdentity_5, hY', hn', hT', heImpl, hτ', hG', ⟨ℛ⟩⟩ :=
    flagInProof subalgebraInProof.w subalgebraInProof.sc (Z ^ (gamPrimitiveElementConstant_8 + 2)) ⌈Z⌉₊ (subalgebraInProof.h * subalgebraInProof.x * Z ^ (gamPrimitiveElementConstant_8 + 2))
      (ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.SubalgebraIdealCondition.mono (w := subalgebraInProof.w) hScInProof_54 hS.thinInProof) hS.powBoundInProof_17 hS.realInProof_7 hPowEqLeTrans_22 hSubalgebraEqLeTrans_11 hPowEqPowLePowRight_35 hn1 naturalInProof_40
      hB1 hLeCeilIdentity_3 hMem_39
  have hPowEqLtOfLtOfLe_3 : (0 : ℝ) < Z ^ (gamPrimitiveElementConstant_8 + 2) := lt_of_lt_of_le one_pos (le_trans hZ1 hLeTransIdentity_36)
  have hZ0 : (0 : ℝ) < Z := lt_of_lt_of_le one_pos hZ1
  have he'' : sc'.e = (sc'.T ^ (gamPrimitiveElementConstant_8 + 8))⁻¹ := by rw [heImpl, hT']
  have hValuePos_37 : 0 < subalgebraInProof.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) subalgebraInProof.hPowBound_8
  have hSubalgebraEqLeCeil : subalgebraInProof.x ^ 6 ≤ ((⌈subalgebraInProof.x ^ 6⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hSubalgebraEqBy_45 : ((⌈subalgebraInProof.x ^ 6⌉₊ : ℕ) : ℝ) ≤ subalgebraInProof.x ^ 7 := by
    have h1 : ((⌈subalgebraInProof.x ^ 6⌉₊ : ℕ) : ℝ) < subalgebraInProof.x ^ 6 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h6Impl : (1 : ℝ) ≤ subalgebraInProof.x ^ 6 := one_le_pow₀ hx1
    have h2 : subalgebraInProof.x ^ 6 + 1 ≤ subalgebraInProof.x ^ 7 := by
      rw [pow_succ]
      have h7 : subalgebraInProof.x ^ 6 * 2 ≤ subalgebraInProof.x ^ 6 * subalgebraInProof.x := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    linarith
  have hSubalgebraEqLtOfLtOfLe_2 : (0 : ℝ) < ((⌈subalgebraInProof.x ^ 6⌉₊ : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hSubalgebraEqLeCeil
  have hSubalgebraIdentity_53 : 0 < ⌈subalgebraInProof.x ^ 6⌉₊ := by exact_mod_cast hSubalgebraEqLtOfLtOfLe_2
  have hLogHeightEqBy : subalgebraInProof.x ^ (-6 : ℝ) = (subalgebraInProof.x ^ 6)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have hKeyIdentity_2 : subalgebraInProof.x ^ (-7 : ℝ) = (subalgebraInProof.x ^ 7)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have hSubalgebraEqBy_30 : subalgebraInProof.η * subalgebraInProof.x ^ (-7 : ℝ) ≤ subalgebraInProof.η / ((⌈subalgebraInProof.x ^ 6⌉₊ : ℕ) : ℝ) := by
    rw [hKeyIdentity_2, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hValuePos_37.le hSubalgebraEqLtOfLtOfLe_2 hSubalgebraEqBy_45
  have hSubalgebraEqBy_50 : subalgebraInProof.η / ((⌈subalgebraInProof.x ^ 6⌉₊ : ℕ) : ℝ) ≤ subalgebraInProof.η * subalgebraInProof.x ^ (-6 : ℝ) := by
    rw [hLogHeightEqBy, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hValuePos_37.le (by positivity) hSubalgebraEqLeCeil
  have hSubalgebraEqDivPos : 0 < subalgebraInProof.η / ((⌈subalgebraInProof.x ^ 6⌉₊ : ℕ) : ℝ) := div_pos hValuePos_37 hSubalgebraEqLtOfLtOfLe_2
  have hSubalgebraIdentity_61 : subalgebraInProof.η / ((⌈subalgebraInProof.x ^ 6⌉₊ : ℕ) : ℝ) ≤ 1 / 50 :=
    le_trans (div_le_self hValuePos_37.le (by exact_mod_cast hSubalgebraIdentity_53)) subalgebraInProof.hLe_3
  have hK₁ : ((⌈subalgebraInProof.x ^ 6⌉₊ * subalgebraInProof.K : ℕ) : ℝ) * (subalgebraInProof.η / ((⌈subalgebraInProof.x ^ 6⌉₊ : ℕ) : ℝ)) = Real.log subalgebraInProof.x := by
    rw [← subalgebraInProof.valuationIdentityIdentity_5]; push_cast; field_simp
  obtain ⟨hSubalgebra_14, hHggPhi, hSubalgebra_19, hSubalgebra_15⟩ := hxt subalgebraInProof.x hHxIdentity_2 subalgebraInProof.η (subalgebraInProof.η / ((⌈subalgebraInProof.x ^ 6⌉₊ : ℕ) : ℝ)) subalgebraInProof.h Z q₀
    (⌈subalgebraInProof.x ^ 6⌉₊ * subalgebraInProof.K) listHeightLog hSubalgebraEqDivPos hSubalgebraIdentity_61 subalgebraInProof.hPowBound_8 hSubalgebraEqBy_30 hK₁ hxq hScInProof_62
  have hPowEqOneLePow_2 : (1 : ℝ) ≤ q₀ := le_trans hx1 hxq
  have hPowEqOneLeRpow : (1 : ℝ) ≤ subalgebraInProof.x ^ (4 * (a + 30)) := Real.one_le_rpow hx1 (by linarith)
  have hPowEqBy_585 : (q₀ : ℝ) ^ 3 ≤ Z := by
    have h3 : (q₀ : ℝ) ^ 3 ≤ (q₀ : ℝ) ^ 10 := pow_le_pow_right₀ hPowEqOneLePow_2 (by norm_num)
    have h10Impl : (q₀ : ℝ) ^ 10 ≤ (q₀ : ℝ) ^ 10 * subalgebraInProof.x ^ (4 * (a + 30)) :=
      le_mul_of_one_le_right (by positivity) hPowEqOneLeRpow
    linarith
  have hPowEqLeTrans_56 : (q₀ : ℝ) ^ 2 ≤ Z := le_trans (pow_le_pow_right₀ hPowEqOneLePow_2 (by norm_num)) hPowEqBy_585
  have hHxNeMapZero : 0 ≤ subalgebraInProof.h * subalgebraInProof.x := by positivity
  have hAddLeFoldl : ∀ g : TendstoFinsetSumCondition, (g.K : ℝ) ≤ Z → Real.exp (g.K * g.η) ≤ Z → subalgebraInProof.h * subalgebraInProof.x / (Real.exp 1 * Z) ≤ g.β →
      g.β ≤ subalgebraInProof.h * subalgebraInProof.x → subalgebraInProof.w.RpowNonnegCondition (gamPrimitiveElementConstant_8 + 8) sc' g := by
    intro g hK hE hb1 hb2
    obtain ⟨hPowEqMulNonneg_12, hScInProof_55, hLoBound_3, hLatticeEqBy_2, -, -⟩ := hβ₁ g.β hb1 hb2
    have consValFinOne := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.SubalgebraIdealCondition.mono (w := subalgebraInProof.w) hByIdentity_131 hS.thinInProof
    have hw : SubringOrderExponentTestData (gamPrimitiveElementConstant_8 + 8) sc' g sc'.T := by
      unfold ZeroFreeHalfPlane.SubringOrderExponentTestData
      rw [hT', hScIdentity_5, hY', hScIdentity_4]
      exact ⟨le_trans hK hLeTransIdentity_36, le_trans hE hLeTransIdentity_36, hScInProof_55, hLoBound_3, hLatticeEqBy_2, hS.realInProof_7, consValFinOne.totalDegreeEqZero, hS.powBoundInProof_17⟩
    refine ⟨⟨⟨le_of_eq he'', ?_⟩, hw⟩, hw, ?_, ?_⟩
    · rw [hτ']
      exact inv_anti₀ (pow_pos hPowEqLtOfLtOfLe_3 _) (le_trans (pow_le_pow_right₀ (le_trans hZ1 hLeTransIdentity_36) hcImpl) hPowEqMulNonneg_12)
    · rw [hT', hScIdentity_4, hScIdentity_5]; exact consValFinOne
    · rw [hT']; exact hSubalgebraEqLeTrans_11
  obtain ⟨cp, hcp⟩ := hPolynomialBound subalgebraInProof.w.toSubmoduleMaskElimMaskData subalgebraInProof.w.algebraMapInProof subalgebraInProof.w.m0 subalgebraInProof.w.algebraMapInProof_5
  obtain ⟨s, hs, hscard⟩ := valuationSubringLeFinrank (L := L) (q₀ ^ 2)
  have hCoeffMembership : Q ≤ max Q (NumberField.discr L).natAbs := le_max_left _ _
  have hMaxIdentity_51 : max Q (NumberField.discr L).natAbs < q₀ := by exact_mod_cast hScInProof_50
  have hPowEqLeSelfPow_49 : q₀ ≤ q₀ ^ 2 := Nat.le_self_pow (by norm_num) _
  have hmem : ∀ p : valuationSubringInProof L, p ∈ s.filter (fun p : valuationSubringInProof L => max Q (NumberField.discr L).natAbs < (p.1.P : ℕ) ∨
      (p.1.P : ℕ) = Q) ↔ (max Q (NumberField.discr L).natAbs < (p.1.P : ℕ) ∧ (p.1.P : ℕ) ≤ q₀ ^ 2) ∨
      (p.1.P : ℕ) = Q := by
    intro p
    rw [Finset.mem_filter, hs]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr h2
    · rintro (⟨h1, h2⟩ | h2)
      · exact ⟨h2, Or.inl h1⟩
      · exact ⟨by omega, Or.inr h2⟩
  set supp := s.filter (fun p : valuationSubringInProof L => max Q (NumberField.discr L).natAbs < (p.1.P : ℕ) ∨ (p.1.P : ℕ) = Q)
    with hsupp
  have hPowEqLeTrans_39 : ∀ p ∈ supp, 5 ≤ (p.1.P : ℕ) := by
    intro p hp
    rcases (hmem p).1 hp with ⟨h1, -⟩ | h2 <;> omega
  have hleq : ∀ p ∈ supp, (p.1.P : ℕ) ≤ q₀ ^ 2 := fun p hp => (hs p).1 (Finset.mem_filter.1 hp).1
  have subInProof_11 := fun (p : valuationSubringInProof L) (hp : p ∈ supp) =>
    hxg subalgebraInProof.x hxgImpl subalgebraInProof.h Z q₀ (p.1.P : ℕ) listHeightLog (hPowEqLeTrans_39 p hp) (hleq p hp) hxq hScInProof_62
  have hSubalgebraEqUnfold : 0 < infinitePlaceInProof_12 subalgebraInProof.h subalgebraInProof.x q₀ := by unfold infinitePlaceInProof_12; positivity
  have hSubalgebraEqBy_37 : subalgebraInProof.h * subalgebraInProof.x / (Real.exp 1 * Z) ≤ infinitePlaceInProof_12 subalgebraInProof.h subalgebraInProof.x q₀ := by
    unfold infinitePlaceInProof_12
    refine div_le_div_of_nonneg_left hHxNeMapZero (by positivity) ?_
    have : Z ≤ Real.exp 1 * Z := le_mul_of_one_le_left hZ0.le (by linarith [Real.add_one_le_exp (1 : ℝ)])
    linarith
  have hSubalgebraEqBy_35 : infinitePlaceInProof_12 subalgebraInProof.h subalgebraInProof.x q₀ ≤ subalgebraInProof.h * subalgebraInProof.x := by
    unfold infinitePlaceInProof_12
    exact div_le_self hHxNeMapZero (one_le_pow₀ hPowEqOneLePow_2)
  have matrixInProof_976 : ((gamPrimitiveElementConstant_8 + 8 : ℕ) : ℝ) ≤ sc'.T := by
    rw [hT']; exact le_trans (by exact_mod_cast hPowIdentity_190) hScInProof_49
  have hExpEqAddOneLeExp_2 : ∀ y : ℝ, y ≤ Z → y ≤ Real.exp (sc'.T ^ 5) := by
    intro y hy
    have h1 : Z ≤ sc'.T ^ 5 := by
      rw [hT']
      exact le_trans hLeTransIdentity_36 (le_self_pow₀ (le_trans hZ1 hLeTransIdentity_36) (by norm_num))
    linarith [Real.add_one_le_exp (sc'.T ^ 5)]
  have hSubalgebraEqBy_51 : subalgebraInProof.w.algebraMapInProof ≤ Real.exp (sc'.T ^ 5) := by
    refine hExpEqAddOneLeExp_2 _ (le_trans (le_max_left _ 1) (le_trans ?_ hMaxEqBy_39))
    have : (1 : ℝ) ≤ 10 * realInProof_152 := by linarith
    have h0 : (0 : ℝ) ≤ max subalgebraInProof.w.algebraMapInProof 1 := le_trans zero_le_one (le_max_right _ _)
    exact le_mul_of_one_le_left h0 this
  have hScEqBy_12 : sc'.G ≤ Real.exp (sc'.T ^ 5) := by
    rw [hG', hT']
    have hc : (Z ^ (gamPrimitiveElementConstant_8 + 2)) ^ c'' ≤ (Z ^ (gamPrimitiveElementConstant_8 + 2)) ^ c' := pow_le_pow_right₀ (le_trans hZ1 hLeTransIdentity_36) hcImpl
    calc subalgebraInProof.h * subalgebraInProof.x * Z ^ (gamPrimitiveElementConstant_8 + 2) * (Z ^ (gamPrimitiveElementConstant_8 + 2)) ^ c''
        ≤ subalgebraInProof.h * subalgebraInProof.x * Z ^ (gamPrimitiveElementConstant_8 + 2) * (Z ^ (gamPrimitiveElementConstant_8 + 2)) ^ c' :=
          mul_le_mul_of_nonneg_left hc (mul_nonneg hHxNeMapZero hPowEqLtOfLtOfLe_3.le)
      _ = subalgebraInProof.h * subalgebraInProof.x * (Z ^ (gamPrimitiveElementConstant_8 + 2)) ^ (c' + 1) := by ring
      _ ≤ _ := hSumIdentity_14
  let G : ∀ p : valuationSubringInProof L, p ∈ supp → TendstoFinsetSumCondition := fun p hp =>
    infinitePlaceLog subalgebraInProof.x a subalgebraInProof.h q₀ (p.1.P : ℕ) hSubalgebraEqUnfold (subInProof_11 p hp).1 (subInProof_11 p hp).2.1
  have hSubalgebraIdentity_69 : ∀ p (hp : p ∈ supp), subalgebraInProof.w.RpowNonnegCondition (gamPrimitiveElementConstant_8 + 8) sc' (G p hp) := fun p hp =>
    hAddLeFoldl _ (subInProof_11 p hp).2.2.2.2.2.2.2.1 (subInProof_11 p hp).2.2.2.2.2.2.2.2.1 hSubalgebraEqBy_37 hSubalgebraEqBy_35
  have hScEqBy_15 : ∀ g : TendstoFinsetSumCondition, g.β ≤ subalgebraInProof.h * subalgebraInProof.x → g.β * sc'.T ≤ subalgebraInProof.h * subalgebraInProof.x * Z ^ (gamPrimitiveElementConstant_8 + 2) := by
    intro g hg
    rw [hT']
    exact mul_le_mul_of_nonneg_right hg hPowEqLtOfLtOfLe_3.le
  have hSubalgebraMemSupp : ∀ p : valuationSubringInProof L, ∃ S : LamDenseIsDenseLamData subalgebraInProof.w.toSubmoduleMaskElimMaskData cp p, ∀ hp : p ∈ supp,
      S.len ≤ Real.exp ((sc'.T ^ 5) ^ realInProof_152 * realInProof_152) ∧
      Indep S (neZeroSubmodule ℛ (G p hp)) ((G p hp).β * Z).toNNReal sc'.T
        (realInProof_152 * max subalgebraInProof.w.algebraMapInProof 1 * sc'.T ^ 2 * (10 * (sc'.e * sc'.T ^ 2))) := by
    intro p
    by_cases hp : p ∈ supp
    · obtain ⟨hA1, hMulLeExp_5⟩ := (hβ₁ _ hSubalgebraEqBy_37 hSubalgebraEqBy_35).2.2.2.2
      obtain ⟨S, h1, h2⟩ := lenLeExp_2 ℛ hOneBound_62 hcp p (G p hp) Z (by omega) matrixInProof_976 he''
        (by rw [hScIdentity_5, hY']; exact hLtOfMulLtMulLeft) (hSubalgebraIdentity_69 p hp) (hScEqBy_15 _ hSubalgebraEqBy_35) hA1 (by rw [hT']; exact hMulLeExp_5) hScEqBy_12 hSubalgebraEqBy_51
      exact ⟨S, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨(wIdentity_21 hcp p).some, fun h => absurd h hp⟩
  have hBotDistinct : (0 : ℝ) < q₀ := by linarith
  have hu : (0 : ℝ) < (q₀ : ℝ) ^ subalgebraInProof.sc.n * subalgebraInProof.sc.lo ^ 3 := mul_pos (pow_pos hBotDistinct _) (pow_pos (by linarith) _)
  have huqImpl : (q₀ : ℝ) ^ subalgebraInProof.sc.n * subalgebraInProof.sc.lo ^ 3 ≤ subalgebraInProof.q := by rw [hS.n_eq]; exact hqqImpl
  obtain ⟨r', hMaxEqMaxLt, hSubalgebraEqBy_4⟩ := powBoundInProof_756 (by omega : 2 ≤ Q) hu huqImpl
  have hℓ : 0 ≤ Real.exp ((sc'.T ^ 5) ^ realInProof_152 * realInProof_152) := (Real.exp_pos _).le
  have hcard : (supp.card : ℝ) ≤ Z := by
    have h1 : (supp.card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_filter_le _ _
    have h2 : (Module.finrank ℚ L : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    have h3 := hscard
    rw [h2] at h3
    push_cast at h3
    linarith
  have hAevalIdentityBound_3 : aevalIdentity_4 (fun p => Classical.choose (hSubalgebraMemSupp p)) supp ≤
      Real.exp (Z ^ (5 * (gamPrimitiveElementConstant_8 + 2) * ⌈realInProof_152⌉₊ + 1)) := by
    have h1 := aevalIdentityLeCard (fun p => Classical.choose (hSubalgebraMemSupp p)) supp hℓ (M := (q₀ : ℝ) ^ 2)
      (fun p hp => by exact_mod_cast hleq p hp) (fun p hp => ((Classical.choose_spec (hSubalgebraMemSupp p)) hp).1)
    refine le_trans h1 (le_trans ?_ hIocEqBy)
    have hAlgebraMapNeZero : 0 ≤ Real.log ((q₀ : ℝ) ^ 2) * Real.exp ((sc'.T ^ 5) ^ realInProof_152 * realInProof_152) :=
      mul_nonneg (Real.log_nonneg (one_le_pow₀ hPowEqOneLePow_2)) hℓ
    calc (supp.card : ℝ) * (Real.log ((q₀ : ℝ) ^ 2) * Real.exp ((sc'.T ^ 5) ^ realInProof_152 * realInProof_152))
        ≤ Z * (Z * Real.exp ((sc'.T ^ 5) ^ realInProof_152 * realInProof_152)) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_right hScInProof_48 hℓ) hAlgebraMapNeZero hZ0.le
      _ = Z ^ 2 * Real.exp (((Z ^ (gamPrimitiveElementConstant_8 + 2)) ^ 5) ^ realInProof_152 * realInProof_152) := by rw [hT']; ring
  refine ⟨{
    I_pos := hI
    rBound_4 := hA
    hANonneg := ha
    hValuePos_23 := hβ₀
    hLogBound_23 := hLe_68
    hQBound := hCoeffMembership
    logLeFinrank_3 := by rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_right _ _
    hNumberFieldDivisibility := hNatDegreeLeN_2
    expIdentityBound := leTransQuantitative (hAlgebraMapIdentity_99 subalgebraInProof.w) (le_max_left _ _)
    hOneLeCH := le_max_right _ _
    hCHLeC := le_trans (le_max_right _ _) hc
    hSubalgebraBound_7 := hpad
    primeInProof_3 := hQp
    hQBound_2 := hPowEqOneLePow_5
    M₀ := ⌈subalgebraInProof.x ^ 6⌉₊
    hValuePos_9 := hSubalgebraIdentity_53
    hSubalgebraBound_8 := hSubalgebraEqBy_30
    hSubalgebraBound_4 := hSubalgebraEqBy_50
    q₀ := q₀
    primeInProof_2 := hExistsPrimeLtAndLeTwoMulExp
    hPrimeDiscrEqOne := hBaseInProof_5
    hSubalgebraBound_2 := hOutIdentity_3
    hSubalgebraBound := hShiftLastCoordEqBy
    Z := Z
    hCardLeZ := le_of_eq rfl
    sBound_2 := hZLePow
    hZBound := hZBound_4
    sc' := sc'
    B' := subalgebraInProof.h * subalgebraInProof.x * Z ^ (gamPrimitiveElementConstant_8 + 2)
    matrixInProof_11 := gamPrimitiveElementConstant_8 + 8
    ℛ := ℛ
    hScEqGam := hT'
    n'_eq := hn'
    hScEqSubalgebra_2 := hScIdentity_4
    hScEqSubalgebra := hScIdentity_5
    Y'_eq := hY'
    algebraMapLeS := hAlgebraMapLeZ
    hZLeSc := by rw [hn']; exact Nat.le_ceil _
    hLogLeSqrt_2 := by rw [hScIdentity_5]; exact hScInProof_46
    hLogLeSqrt := by rw [hY']; exact algebraMapInProof_154
    hLtInProof_5 := hMaxIdentity_51
    hGamLeSubalgebra := hScInProof_56
    mulLeSubring_3 := by rw [hT']; exact hPowEqLeTrans_4
    hMatrixBound_6 := by omega
    e'_eq := he''
    addLeLog := by
      calc subalgebraInProof.sc.e ≤ (subalgebraInProof.sc.T ^ c)⁻¹ := hS.addLeLog
        _ ≤ ((Z ^ (gamPrimitiveElementConstant_8 + 2)) ^ (gamPrimitiveElementConstant_8 + 8 + 2))⁻¹ := hinv2
        _ = sc'.e / sc'.T ^ 2 := by rw [heImpl, hT', pow_add, mul_inv, div_eq_mul_inv]
    scInProof_4 := expLog_5 subalgebraInProof.x (subalgebraInProof.η / ((⌈subalgebraInProof.x ^ 6⌉₊ : ℕ) : ℝ)) subalgebraInProof.h q₀ (⌈subalgebraInProof.x ^ 6⌉₊ * subalgebraInProof.K) listHeightLog hSubalgebraEqDivPos hSubalgebraIdentity_61
    naturalInProof_22 := logInProof_83 subalgebraInProof.x (subalgebraInProof.η / ((⌈subalgebraInProof.x ^ 6⌉₊ : ℕ) : ℝ)) q₀
    hSubalgebraIdentity_4 := rfl
    hSubalgebraIdentity_3 := rfl
    hSubalgebraBound_6 := hSubalgebra_14
    hSubalgebraBound_5 := hHggPhi
    subalgebraMatrix_3 := by
      refine hAddLeFoldl _ hSubalgebra_19 hSubalgebra_15 (le_trans ?_ hSubalgebra_14) (le_trans hHggPhi (div_le_self hHxNeMapZero (one_le_pow₀ hPowEqOneLePow_2)))
      refine div_le_div_of_nonneg_left hHxNeMapZero (by positivity) ?_
      exact mul_le_mul_of_nonneg_left hPowEqLeTrans_56 (Real.exp_pos 1).le
    hScBound_2 := hScEqBy_15 _ (le_trans hHggPhi (div_le_self hHxNeMapZero (one_le_pow₀ hPowEqOneLePow_2)))
    hSubalgebraIdentity_2 := rfl
    cp := cp
    valuationSubringSubalgebra := fun p => Classical.choose (hSubalgebraMemSupp p)
    supp := supp
    mem_supp := hmem
    β := infinitePlaceInProof_12 subalgebraInProof.h subalgebraInProof.x q₀
    β_eq := rfl
    γ := realInProof_152 * max subalgebraInProof.w.algebraMapInProof 1 * sc'.T ^ 2 * (10 * (sc'.e * sc'.T ^ 2))
    pl := fun p hp => {
      mBound := hPowEqLeTrans_39 p hp
      pow_le := by
        rw [cardIdentity_27 subalgebraInProof.w.toSubmoduleMaskElimMaskData]
        refine le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _) hScInProof_40
        exact_mod_cast hleq p hp
      frameInProof := Classical.choose (frameEqPow_2 p)
      frob := Classical.choose_spec (frameEqPow_2 p)
      g := G p hp
      logBound := hSubalgebraIdentity_69 p hp
      hMulLeB := hScEqBy_15 _ hSubalgebraEqBy_35
      monotoneLe_2 := (subInProof_11 p hp).2.2.2.2.2.2.2.1
      expBound_4 := (subInProof_11 p hp).2.2.2.2.2.2.2.2.1
      N₁ := artinLSeries_39 subalgebraInProof.x a
      m₁ := logInProof_78 subalgebraInProof.x a (p.1.P : ℕ)
      intermediateFieldAlgebraicClosure := logInProof_84 subalgebraInProof.x a q₀ (p.1.P : ℕ)
      hLe_11 := (subInProof_11 p hp).2.2.1
      hOneBound_2 := (subInProof_11 p hp).2.2.2.1
      hLe_27 := (subInProof_11 p hp).2.2.2.2.1
      hMulBound_4 := (subInProof_11 p hp).2.2.2.2.2.1
      cellInProof := (subInProof_11 p hp).2.2.2.2.2.2.1
      valuationIdentityIdentity_5 := rfl
      υ := logInProof_93 subalgebraInProof.sc.lo (p.1.P : ℕ)
      hPowBound_9 := by rw [hScIdentity_5]; exact (powBoundInProof_627 hOneLeLo (by have := hPowEqLeTrans_39 p hp; omega)).1
      hPowBound_21 := by rw [hScIdentity_5]; exact (powBoundInProof_627 hOneLeLo (by have := hPowEqLeTrans_39 p hp; omega)).2
      γ := realInProof_152 * max subalgebraInProof.w.algebraMapInProof 1 * sc'.T ^ 2 * (10 * (sc'.e * sc'.T ^ 2))
      hValuePos_13 := by
        have h1 : (0 : ℝ) < max subalgebraInProof.w.algebraMapInProof 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
        have h2 : (0 : ℝ) < sc'.T := by rw [hT']; exact hPowEqLtOfLtOfLe_3
        have h3 : (0 : ℝ) < sc'.e := by rw [he'']; positivity
        have h4 : (0 : ℝ) < realInProof_152 := by linarith
        positivity
      indep := ((Classical.choose_spec (hSubalgebraMemSupp p)) hp).2 }
    hEqInProof_5 := fun _ _ => rfl
    hEqInProof_26 := fun _ _ => rfl
    hSubalgebraIdentity := fun _ _ => rfl
    hLogIdentity_2 := fun _ _ => rfl
    hSubalgebraLeExp := fun p hp => (subInProof_11 p hp).2.2.2.2.2.2.2.2.2.1
    hExpStrictBound := fun p hp => (subInProof_11 p hp).2.2.2.2.2.2.2.2.2.2
    hZBound_2 := fun p hp => ⟨by show gamPrimitiveElementConstant_8 ≤ gamPrimitiveElementConstant_8 + 8; omega,
      by show Z ^ gamPrimitiveElementConstant_8 ≤ sc'.T; rw [hT']; exact pow_le_pow_right₀ hZ1 (by omega),
      by
        show realInProof_152 * max subalgebraInProof.w.algebraMapInProof 1 * sc'.T ^ 2 * (10 * (sc'.e * sc'.T ^ 2)) ≤ (sc'.T ^ gamPrimitiveElementConstant_8)⁻¹
        rw [heImpl, hT']; exact hγ⟩
    logHeightLeBound := hAevalIdentityBound_3
    r' := r'
    hSubalgebraBound_3 := by rw [mul_assoc]; exact hMaxEqMaxLt
    hSubalgebraStrictBound := by rw [mul_assoc]; exact hSubalgebraEqBy_4 }⟩

end ArtinLSeries

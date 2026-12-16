import P.NumberFieldHouses.IntegralPointsAllDegrees.Model
import P.NumberFieldHouses.EffectiveCurveHeights.ValueNonnegSuccLeOfLt
import P.NumberFieldHouses.EffectiveCurveHeights.Hcoeff
import P.NumberFieldHouses.EffectiveCurveHeights.Derivative
import P.NumberFieldHouses.EffectiveCurveHeights.EvalWittVector2
import P.NumberFieldHouses.IntegralPointsAllDegrees.Factorial2
import P.NumberFieldHouses.EffectiveCurveHeights.AlgebraMapArithmetic

noncomputable section
namespace Arithmetic.IntegralPoints.AllDegrees
open NumberField Polynomial ArithmeticProofFramework ArithmeticIntegralPointsCondition
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)
open D (matrixInProof_245 addCasesInProof matrixIdentity_222 natDegreeLeAdd_2 addLeGcd)
open modularFormCard (varLocalHeight)
open AllDegreesForm (algebraMapArithmetic)

theorem factorialInProof_134 : NumberFieldNatDegreeCondition := hbasisApplyValueNonneg factorialInProof_64

theorem houseLeTrans : NumberFieldFinrankCondition_191 := by
  intro n N F _ _ A B L hA0Impl hAn hNatDegreeLeN_3 hA hB hR
  classical
  have hz : varLocalHeight (0 : 𝓞 F) = 0 := by simp [varLocalHeight, house]
  have hL : 0 ≤ L := le_trans (Real.log_nonneg (le_max_left _ _)) (hA 0)
  set M := matrixInProof_245 n A.natDegree A B with hM
  have hMb : ∀ i j, varLocalHeight (M i j) ≤ L := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [hM, matrixInProof_245, Matrix.of_apply, addCasesInProof, Fin.addCases_left]
      rw [coeff_X_pow_mul']
      split_ifs
      · exact hA _
      · rw [hz]; exact hL
    | right j =>
      simp only [hM, matrixInProof_245, Matrix.of_apply, addCasesInProof, Fin.addCases_right]
      rw [coeff_X_pow_mul']
      split_ifs
      · exact hB _
      · rw [hz]; exact hL
  obtain ⟨E₁, hCoeffMemExpBound, hl₁, hK₁⟩ := algebraMapArithmetic F _ _ M L hL hMb
  set M₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => A.coeff A.natDegree with hOneBound_23
  obtain ⟨E₂, monicInProof_35, hl₂, hK₂⟩ := algebraMapArithmetic F 1 1 M₀ L hL fun _ _ => hA _
  have inj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective _ _
  refine ⟨E₁ * E₂, mul_ne_zero hCoeffMemExpBound monicInProof_35, ?_, fun K _ φ hE => ?_⟩
  · have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hm : ((n + A.natDegree : ℕ) : ℝ) ≤ 2 * n := by
      have : (A.natDegree : ℝ) ≤ n := by exact_mod_cast hAn
      push_cast; linarith
    have hm0 : (0 : ℝ) ≤ ((n + A.natDegree : ℕ) : ℝ) := Nat.cast_nonneg _
    generalize ((n + A.natDegree : ℕ) : ℝ) = m at hl₁ hm hm0
    have g₁ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < m + m + 1 by positivity)
    have g₂ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by positivity)
    have hltImpl : 0 ≤ (n : ℝ) * L := mul_nonneg hn0Impl hL
    have b₁ : L + Real.log (m + m + 1) ≤ 4 * (n + 1) * (1 + L) := by nlinarith
    have b₂ : L + Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤ 4 * (n + 1) * (1 + L) := by
      push_cast at g₂ ⊢; nlinarith
    have c₁ : varLocalHeight E₁ ≤ 4 * (n + 1) * (4 * (n + 1) * (1 + L)) :=
      (hl₁.trans (mul_le_mul_of_nonneg_left b₁ (by positivity))).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have c₂ : varLocalHeight E₂ ≤ 4 * (n + 1) * (4 * (n + 1) * (1 + L)) :=
      (hl₂.trans (mul_le_mul_of_nonneg_left b₂ (by positivity))).trans
        (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity))
    have e : (0 : ℝ) ≤ (n + 1) ^ 2 * (1 + L) := by positivity
    calc varLocalHeight (E₁ * E₂) ≤ varLocalHeight E₁ + varLocalHeight E₂ := mulLeAdd_3 _ _
      _ ≤ 32 * ((n + 1) ^ 2 * (1 + L)) := by linarith
      _ ≤ 50 * (n + 1) ^ 2 * (1 + L) := by linarith
  · rw [map_mul] at hE
    have hlc : φ (A.coeff A.natDegree) ≠ 0 := by
      intro h0
      have hr := hK₂ K φ (right_ne_zero_of_mul hE)
      have hzeroImpl : M₀.map φ = 0 := by
        ext i j
        simp only [hOneBound_23, Matrix.map_apply, Matrix.of_apply, h0, Matrix.zero_apply]
      have hunit : IsUnit (M₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ inj).2 (leadingCoeff_ne_zero.2 hA0Impl))
      rw [hzeroImpl, Matrix.rank_zero, Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have hdegImpl : (A.map φ).natDegree = A.natDegree := natDegree_map_of_leadingCoeff_ne_zero φ hlc
    have hNeInProof : A.map φ ≠ 0 := fun h0 => hlc (by rw [← coeff_map, h0, coeff_zero])
    refine ⟨hNeInProof, fun h h₁ h₂ => ?_⟩
    have k₁ := natDegreeLeAdd_2 (e := n) hdegImpl.le hNeInProof (natDegree_map_le.trans hNatDegreeLeN_3) h₁ h₂
    have k₂ := addLeGcd (e := n) (φ := B.map (algebraMap (𝓞 F) F))
      (natDegree_map_eq_of_injective inj A) ((Polynomial.map_ne_zero_iff inj).2 hA0Impl) (natDegree_map_le.trans hNatDegreeLeN_3)
    have k₃ := hR _ (gcd_dvd_right _ _) (gcd_dvd_left _ _)
    have k₄ := hK₁ K φ (left_ne_zero_of_mul hE)
    rw [hM, matrixIdentity_222, matrixIdentity_222] at k₄
    omega

open IntegralPoints.NumberFieldFinrankCondition_152 SystemLeadCondition in
theorem valueNonnegSuccLeOfLt : NumberFieldFinrankCondition_152 := by
  have h0 := D.algebraMapAlgebraicClosure_2
  have hp := D.natDegreeNatDegreeMul_2
  intro a N F _ _ matrixSubmoduleZMod Λ ha hN hLe_48 hB hirr
  have hΛ : 0 ≤ Λ := hB.valueNonneg_3
  have hN1 : 1 ≤ N := by omega
  have hC : 1 ≤ D.arithmeticInProof_36 a N := Nat.succ_le_of_lt (by unfold D.arithmeticInProof_36; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (D.arithmeticInProof_36 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ D.arithmeticInProof_36 a N); linarith
  have hEvalDistinctEqDeg : D.mvPolynomialAeval_9 (SystemLeadCondition.evalDistinct_2 a N matrixSubmoduleZMod) = matrixSubmoduleZMod := evalDistinctEqH hLe_48.deg.le hLe_48.wt
  obtain ⟨hRangeConst_2, hRangeConst⟩ := D.hcoefExp a N F (SystemLeadCondition.evalDistinct_2 a N matrixSubmoduleZMod) Λ hΛ (evalDistinct_9 hLe_48) (hB.evalDistinct_2 a N)
  rw [hEvalDistinctEqDeg] at hRangeConst_2 hRangeConst
  obtain ⟨hMatrix_22, hEtaleCoordinatesEqMulNonneg, hMatrix_26, hMatrix_27⟩ := algebraMapArithmetic F _ _ (D.matrixInProof_257 a N matrixSubmoduleZMod) _ hl hRangeConst_2
  obtain ⟨hFMembershipIdentity, hMatrix_23, hMatrix_25, hMatrix_28⟩ := algebraMapArithmetic F _ _ (D.matrixInProof_262 a N matrixSubmoduleZMod) _ hl hRangeConst
  have errInProof_15 := hLe_48.map (algebraMap (𝓞 F) F)
  obtain ⟨hSubring_7, hSubring_8⟩ := h0 D.primePrime F N (up matrixSubmoduleZMod) errInProof_15.monic errInProof_15.deg hN1 hirr
  obtain ⟨hAlgebraMap_2, -, hAlgebraMap_3, -⟩ := D.finiteDimensionalLinearMap a N (𝓞 F) matrixSubmoduleZMod F (algebraMap (𝓞 F) F) hN1 (degMulLeMulLeft errInProof_15)
  have finrankIntermediateField := hAlgebraMap_2 fun u w hu _ hR => hSubring_7 u w hu.1 hR
  have hLtOfLeOfLtIdentity_4 := hAlgebraMap_3 fun x y _ hy hxy => hSubring_8 x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨hMatrix_22 * hFMembershipIdentity, mul_ne_zero hEtaleCoordinatesEqMulNonneg hMatrix_23, ?_, ?_⟩
  · have normLeC := fun m n => D.logLeAdd 1 m n _ Λ hΛ hC
    simp only [Nat.cast_one, one_mul] at normLeC
    calc varLocalHeight (hMatrix_22 * hFMembershipIdentity) ≤ varLocalHeight hMatrix_22 + varLocalHeight hFMembershipIdentity := mulLeAdd_3 _ _
      _ ≤ _ := add_le_add (hMatrix_26.trans (normLeC _ _)) (hMatrix_25.trans (normLeC _ _))
      _ = (D.arithmeticInProof_31 a N 1 : ℝ) * (1 + Λ) := by unfold D.arithmeticInProof_31; push_cast; ring
      _ ≤ algebraMapIdentity a N 1 ^ 10 * (1 + Λ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          unfold algebraMapIdentity
          exact_mod_cast powBoundInProof_596 (d := 1) ha hN
  · intro p _ φ hFinrankEqBy hNLeP
    rw [map_mul] at hFinrankEqBy
    have rR := hMatrix_27 (PrimeFieldClosure p) φ (left_ne_zero_of_mul hFinrankEqBy)
    have dualInProof_5 := hMatrix_28 (PrimeFieldClosure p) φ (right_ne_zero_of_mul hFinrankEqBy)
    have inlInProof_58 := hLe_48.map φ
    obtain ⟨-, hSubfield_5, -, hSubfield_4⟩ := D.finiteDimensionalLinearMap a N (𝓞 F) matrixSubmoduleZMod (PrimeFieldClosure p) φ hN1 (degMulLeMulLeft inlInProof_58)
    by_contra hni
    rw [inlInProof_58.monic.irreducible_iff_natDegree] at hni
    push Not at hni
    obtain ⟨f, g, hf, hg, hfg, rEqZero, hg0⟩ := hni fun h1 => by
      have := inlInProof_58.deg; rw [h1, natDegree_one] at this; omega
    obtain ⟨hDivNeZeroDistinct, hcaseImpl⟩ := hp D.natDegreeNatDegreeMul (PrimeFieldClosure p) p a N _ f g hfg.symm hf hg (by omega) (by omega)
      inlInProof_58.deg hNLeP (submoduleInProof_351 inlInProof_58)
    rcases hcaseImpl with ⟨u, w, hu, hw', hR, hNeInProof⟩ | ⟨x, y, hx, hy, hxy, hNeInProof⟩
    · have := hSubfield_5 hDivNeZeroDistinct u w hu hw' hR hNeInProof; omega
    · have := hSubfield_4 x y hx hy hxy hNeInProof; omega

theorem hdiscLogNonneg : MvPolynomialSubtypeCondition := by
  intro a N l F _ _ matrixSubmoduleZMod m0 z Λ L hS hD hirr hB hl hm0 hz0Impl hz2 hx0 hw0 hdiscInProof_4 hdisc hrel
  have ha : 1 ≤ a := hD.a1
  have hN : 2 ≤ N := hD.N2
  have hValueNonneg_23 : 0 ≤ Λ := (Real.log_nonneg (by have := (Nat.cast_nonneg l : (0 : ℝ) ≤ l); linarith)).trans hl
  have hL0Impl : 0 ≤ L := (modularFormCard.valueNonneg_7 _).trans hz0Impl
  obtain ⟨hCoeffBound, hBD, hbasisApply⟩ := derivativeInProof_12 hS hB hl ha hN
  have hSubfieldIdentity_4 : (derivative matrixSubmoduleZMod).natDegree ≤ N := (natDegree_derivative_le _).trans (by rw [hS.deg]; omega)
  obtain ⟨hAevalEqMulLeMulRight, hasCompactSupportInProof_5⟩ := factorialInProof_134 a N F matrixSubmoduleZMod (derivative matrixSubmoduleZMod) (2 * Λ + algebraMapIdentity a N 1) ha hN hS hSubfieldIdentity_4
    (derivativeLeM hS) hbasisApply hBD
  obtain ⟨hAevalEqMulLeMulRight_2, hBc⟩ := factorialInProof_134 a N F matrixSubmoduleZMod (derivativeInProof_11 l matrixSubmoduleZMod) (2 * Λ + algebraMapIdentity a N 1) ha hN hS
    (derivativeLeN hS l) (derivativeLeMul hS l) hbasisApply hCoeffBound
  obtain ⟨A, hAEqAdd⟩ : ∃ A, A = idealEqLog matrixSubmoduleZMod (derivative matrixSubmoduleZMod) := ⟨_, rfl⟩
  obtain ⟨B, hBdefImpl⟩ : ∃ B, B = idealEqLog matrixSubmoduleZMod (derivativeInProof_11 l matrixSubmoduleZMod) := ⟨_, rfl⟩
  obtain ⟨CardDetCondition, hMapRingHom_11⟩ : ∃ CardDetCondition : ℝ, CardDetCondition = algebraMapIdentity a N 1 ^ 4 * (1 + (2 * Λ + algebraMapIdentity a N 1)) := ⟨_, rfl⟩
  rw [← hAEqAdd] at hAevalEqMulLeMulRight hasCompactSupportInProof_5
  rw [← hBdefImpl] at hAevalEqMulLeMulRight_2 hBc
  rw [← hMapRingHom_11] at hasCompactSupportInProof_5 hBc
  have hMapRingHom : ∀ (K : Type) [Field K] (ψ : 𝓞 F →+* K),
      A.map ψ = idealEqLog (matrixSubmoduleZMod.map (mapRingHom ψ)) (derivative (matrixSubmoduleZMod.map (mapRingHom ψ))) := by
    intro K _ ψ
    rw [hAEqAdd, mapRingHomIdentity_26 ψ hS.monic, derivative_map]
  have hBmap : ∀ (K : Type) [Field K] (ψ : 𝓞 F →+* K),
      B.map ψ = idealEqLog (matrixSubmoduleZMod.map (mapRingHom ψ))
        ((l : K[X][X]) * derivative (matrixSubmoduleZMod.map (mapRingHom ψ)) - D.vandermondeGtDet (matrixSubmoduleZMod.map (mapRingHom ψ))) := by
    intro K _ ψ
    rw [hBdefImpl, mapRingHomIdentity_26 ψ hS.monic, derivativeIdentity_16]
    rfl
  have hA0Impl : A ≠ 0 := by
    intro h
    have e := hMapRingHom F (algebraMap (𝓞 F) F)
    rw [h, Polynomial.map_zero] at e
    exact hD.ne e.symm
  obtain ⟨E1Impl, hE1, hMapRingHom_14, hMapRingHom_15⟩ := houseLeTrans (a * N ^ 2) N F A B CardDetCondition hA0Impl hAevalEqMulLeMulRight hAevalEqMulLeMulRight_2 hasCompactSupportInProof_5 hBc (by
    intro h h1 h2
    have e1 := hMapRingHom F (algebraMap (𝓞 F) F)
    have e2 := hBmap F (algebraMap (𝓞 F) F)
    rw [e1] at h1
    rw [e2] at h2
    have key : h.natDegree + N < (idealEqLog (matrixSubmoduleZMod.map (mapRingHom (algebraMap (𝓞 F) F)))
        (derivative (matrixSubmoduleZMod.map (mapRingHom (algebraMap (𝓞 F) F))))).natDegree := hD.R h h1 h2
    rw [← e1, natDegree_map_eq_of_injective (IsFractionRing.injective (𝓞 F) F)] at key
    exact key)
  obtain ⟨E2, hE2Impl, hMapRingHom_10, hMapRingHom_12⟩ := valueNonnegSuccLeOfLt a N F matrixSubmoduleZMod Λ ha hN hS hB hirr
  obtain ⟨mkSingle, isHomogeneousTotalDegree_4⟩ : ∃ mkSingle : 𝓞 F,
      mkSingle = ∑ j ∈ Finset.range (a * N ^ 2 + 1), A.coeff j * z 0 ^ j * z 2 ^ (2 * N * (a * N ^ 2 - j)) := ⟨_, rfl⟩
  have hAlgebraMapDistinct_32 : algebraMap (𝓞 F) F (z 2) ≠ 0 := fun h =>
    hw0 ((map_eq_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).1 h)
  have hLogIdentity_69 : mkSingle ≠ 0 := by
    intro h
    have e := rangeEqEval_2 (algebraMap (𝓞 F) F) A hAevalEqMulLeMulRight (2 * N) (z 0) (z 2) hAlgebraMapDistinct_32
    rw [← isHomogeneousTotalDegree_4, h, map_zero, hMapRingHom F (algebraMap (𝓞 F) F)] at e
    rcases mul_eq_zero.1 e.symm with h1 | h1
    · exact pow_ne_zero _ hAlgebraMapDistinct_32 h1
    · exact hdisc h1
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hb1 : algebraMapIdentity a N 1 = 30 * ((a : ℝ) * N ^ 2) := by unfold algebraMapIdentity; push_cast; ring
  have hPowIdentity_425 : CardDetCondition = (30 * ((a : ℝ) * N ^ 2)) ^ 4 * (1 + (2 * Λ + 30 * ((a : ℝ) * N ^ 2))) := by rw [hMapRingHom_11, hb1]
  have hMulNonnegIdentity_21 : 0 ≤ CardDetCondition := by rw [hPowIdentity_425]; exact mul_nonneg (by positivity) (by positivity)
  have hInrEqLog_3 : varLocalHeight (z 2) ≤ L := by nlinarith [modularFormCard.valueNonneg_7 (z 2)]
  have htermImpl : ∀ j ∈ Finset.range (a * N ^ 2 + 1),
      varLocalHeight (A.coeff j * z 0 ^ j * z 2 ^ (2 * N * (a * N ^ 2 - j))) ≤ CardDetCondition + ((a : ℝ) * N ^ 2) * L := by
    intro j hj
    have hj' : j ≤ a * N ^ 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h1 := mulLeAdd_3 (A.coeff j * z 0 ^ j) (z 2 ^ (2 * N * (a * N ^ 2 - j)))
    have h2 := mulLeAdd_3 (A.coeff j) (z 0 ^ j)
    have h3 := powLeMul (z 0) j
    have h4 := powLeMul (z 2) (2 * N * (a * N ^ 2 - j))
    have h5 := hasCompactSupportInProof_5 j
    have hcast : ((2 * N * (a * N ^ 2 - j) : ℕ) : ℝ) * varLocalHeight (z 2) =
        ((a * N ^ 2 - j : ℕ) : ℝ) * (2 * N * varLocalHeight (z 2)) := by push_cast; ring
    have h6Impl : ((a * N ^ 2 - j : ℕ) : ℝ) * (2 * N * varLocalHeight (z 2)) ≤ ((a * N ^ 2 - j : ℕ) : ℝ) * L :=
      mul_le_mul_of_nonneg_left hz2 (Nat.cast_nonneg _)
    have h7 : (j : ℝ) * varLocalHeight (z 0) ≤ j * L := mul_le_mul_of_nonneg_left hz0Impl (Nat.cast_nonneg _)
    have h8Impl : ((a * N ^ 2 - j : ℕ) : ℝ) * L + (j : ℝ) * L = ((a : ℝ) * N ^ 2) * L := by
      rw [Nat.cast_sub hj']; push_cast; ring
    linarith
  have hMkSingleEqBy : varLocalHeight mkSingle ≤ CardDetCondition + ((a : ℝ) * N ^ 2) * L + ((a : ℝ) * N ^ 2 + 1) := by
    have hb0Impl : 0 ≤ CardDetCondition + ((a : ℝ) * N ^ 2) * L := by positivity
    have := D.logLeCard_10 _ _ hb0Impl htermImpl
    rw [Finset.card_range, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one] at this
    rw [isHomogeneousTotalDegree_4]
    exact this
  have hc4Impl : (4 : ℝ) ≤ (a : ℝ) * N ^ 2 := by nlinarith
  have hfin := expBound_8 (e := 1) hc4Impl le_rfl hValueNonneg_23 hL0Impl hPowIdentity_425
  simp only [mul_one, one_mul] at hfin
  push_cast at hMapRingHom_14
  refine ⟨E1Impl * E2 * (z 0 * (z 2 * (m0 * mkSingle))),
    mul_ne_zero (mul_ne_zero hE1 hE2Impl) (mul_ne_zero hx0 (mul_ne_zero hw0 (mul_ne_zero hdiscInProof_4 hLogIdentity_69))), ?_, ?_⟩
  · rw [hb1] at hMapRingHom_10 ⊢
    linarith [mulLeAdd_3 (E1Impl * E2) (z 0 * (z 2 * (m0 * mkSingle))), mulLeAdd_3 E1Impl E2, mulLeAdd_3 (z 0) (z 2 * (m0 * mkSingle)),
      mulLeAdd_3 (z 2) (m0 * mkSingle), mulLeAdd_3 m0 mkSingle]
  · intro p _ σ hPDvdM hNLeP
    obtain ⟨ψ, hψ⟩ : ∃ ψ : 𝓞 F →+* PrimeFieldClosure p, ψ = (D.isReducedIdeal (p := p) (K := PrimeFieldClosure p)).comp σ := ⟨_, rfl⟩
    have hIdealIdentity_3 : ∀ u, ψ u = D.isReducedIdeal (σ u) := fun u => by rw [hψ]; rfl
    have hM : ψ (E1Impl * E2 * (z 0 * (z 2 * (m0 * mkSingle)))) ≠ 0 := by
      rw [hIdealIdentity_3]; exact (hPDvdM.map D.isReducedIdeal).ne_zero
    simp only [map_mul, mul_ne_zero_iff] at hM
    obtain ⟨⟨hMapRingHom_16, hMapRingHom_13⟩, hXRepEqHahnSeries, hTendstoIdentity_4, hHdisc, hDetIdentity_9⟩ := hM
    obtain ⟨hPolynomialEqAeval_2, hToSubringIffRange⟩ := hMapRingHom_15 (PrimeFieldClosure p) ψ hMapRingHom_16
    have inlInProof_58 : (matrixSubmoduleZMod.map (mapRingHom σ)).map (mapRingHom (D.isReducedIdeal (p := p) (K := PrimeFieldClosure p))) = matrixSubmoduleZMod.map (mapRingHom ψ) := by
      rw [hψ]; exact mapRingHomIdentity_22 σ _ matrixSubmoduleZMod
    refine ⟨mapRingHomInProof σ hS, ?_, ?_, ?_, hIdealIdentity_3 _ ▸ hXRepEqHahnSeries, hIdealIdentity_3 _ ▸ hTendstoIdentity_4, hIdealIdentity_3 _ ▸ hHdisc, ?_⟩
    · rw [inlInProof_58]
      exact ⟨ha, hN, mapRingHomInProof ψ hS, by rw [← hMapRingHom (PrimeFieldClosure p) ψ]; exact hPolynomialEqAeval_2,
        fun h h1 h2 => by rw [← hMapRingHom (PrimeFieldClosure p) ψ] at h1 ⊢; rw [← hBmap (PrimeFieldClosure p) ψ] at h2; exact hToSubringIffRange h h1 h2⟩
    · rw [inlInProof_58]; exact hMapRingHom_12 p ψ hMapRingHom_13 hNLeP
    · rw [inlInProof_58, ← hMapRingHom (PrimeFieldClosure p) ψ, ← hIdealIdentity_3, ← hIdealIdentity_3]
      have e := rangeEqEval_2 ψ A hAevalEqMulLeMulRight (2 * N) (z 0) (z 2) hTendstoIdentity_4
      rw [← isHomogeneousTotalDegree_4] at e
      intro h0
      apply hDetIdentity_9
      rw [e, h0, mul_zero]
    · intro q
      rw [keyMvPolynomial_3 a N (𝓞 F) (WittVector p (PrimeFieldClosure p)) σ matrixSubmoduleZMod m0 q, show (fun i => σ (z i)) = σ ∘ z from rfl,
        ← mvPolynomialIdentity_173, hrel q, map_zero]

end Arithmetic.IntegralPoints.AllDegrees

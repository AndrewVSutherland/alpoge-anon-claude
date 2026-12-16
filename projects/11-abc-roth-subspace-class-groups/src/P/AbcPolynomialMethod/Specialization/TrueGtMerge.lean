import P.AbcPolynomialMethod.Specialization.ArithmeticCondition
import P.AbcPolynomialMethod.Specialization.Arithmetic
import P.AbcPolynomialMethod.Specialization.OneLeAckBound
import P.AbcPolynomialMethod.Specialization.LogPosDivNonneg

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open Arithmetic Arithmetic.V ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module _root_.AbcStatement
  Height Arithmetic.V.EffectiveForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)
open Arithmetic.modularFormCard (varLocalHeight logDiscr)
open Fintype (card)

theorem trueGtMerge : ExplicitInequalitiesEffectiveForm := by
  intro a G G' hS trueGt merge matrixCard input trueGtMerge_2 quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d sz Q δ C0 r
    hW hn hsizeHcover hpostInProof idealSpan_48 hsize hcover hMulBound_32 hExpSymNonneg hLeTransIdentity_23
  classical
  have hW : 𝒜.W.natDegree = 1 := hW
  have denominator := AbcToolkit.AlgOfSizeQuotOfSizeCondition.logPosDivNonneg
  have bGt := AbcToolkit.AlgOfSizeQuotOfSizeCondition.finrankFinrankPos
  have hOneLeSz : 1 ≤ sz := Nat.one_le_iff_ne_zero.mpr fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hMulBound_32; linarith
  have hδ : 0 < δ := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg sz)
  have hCardIdentity_82 : card γ ≤ sz := by omega
  obtain ⟨mulBoundInProof, hsa⟩ : ∃ mulBoundInProof : ℕ, mulBoundInProof = sz + a := ⟨_, rfl⟩
  have hMulBoundIdentity_11 : sz ≤ mulBoundInProof := by omega
  have hCardIdentity_65 : card γ ≤ mulBoundInProof := by omega
  have hCardEqCardSum : card (σ ⊕ ν) ≤ mulBoundInProof := by rw [Fintype.card_sum]; omega
  obtain ⟨univIdentityMemSpan, hgSImpl⟩ : ∃ univIdentityMemSpan : ℕ, univIdentityMemSpan = sz + n * k := ⟨_, rfl⟩
  obtain ⟨den, cof, num, hDenCof, hValuedStrictBound, hnum, hpres⟩ :=
    matrixCard γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e univIdentityMemSpan hW (by omega) (boundedDegree_12 hcover (by omega))
  obtain ⟨infinitePlaceInProof_43, hgIImpl⟩ : ∃ infinitePlaceInProof_43 : ℕ, infinitePlaceInProof_43 = G univIdentityMemSpan + mulBoundInProof := ⟨_, rfl⟩
  obtain ⟨Hc, hHc⟩ : ∃ Hc : ℕ, Hc = NumberFieldAbc.NumberFieldAbelianVarietyCondition.ArithmeticCondition_3.arithmeticInProof_111 G mulBoundInProof := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g1 : ℕ, g1 = Hc + mulBoundInProof + n * k := ⟨_, rfl⟩
  obtain ⟨matrixInProof_2, hMatrixMerge, hMatrixBound_9⟩ :=
    merge ζ φ d (n * k) g1 (Hc : ℝ) (by omega) (by exact_mod_cast (by omega : Hc ≤ g1))
  obtain ⟨km, injRingHom⟩ : ∃ km : ℕ, km = G infinitePlaceInProof_43 + matrixInProof_2 + 2 * d * mulBoundInProof * mulBoundInProof + d * mulBoundInProof + 2 * mulBoundInProof + k + 1 :=
    ⟨_, rfl⟩
  have hKMembership_2 : G infinitePlaceInProof_43 ≤ km := by omega
  have hkkImpl : k + 1 ≤ km := by omega
  have hHpost_2 : 0 < km := by omega
  have hkN : (matrixInProof_2 : ℝ) ≤ km := by exact_mod_cast (show matrixInProof_2 ≤ km by omega)
  have hDetNeZero : 2 * d * Fintype.card (σ ⊕ ν) * (sz : ℝ) ≤ km := by
    have h1 : 2 * d * Fintype.card (σ ⊕ ν) * sz ≤ 2 * d * mulBoundInProof * mulBoundInProof :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hCardEqCardSum) hMulBoundIdentity_11
    exact_mod_cast (show 2 * d * Fintype.card (σ ⊕ ν) * sz ≤ km by omega)
  have hCardIdentity_21 : (d : ℝ) * Fintype.card γ ≤ km := by
    have h1 : d * Fintype.card γ ≤ d * mulBoundInProof := Nat.mul_le_mul_left _ hCardIdentity_65
    exact_mod_cast (show d * Fintype.card γ ≤ km by omega)
  have hHpost : (0 : ℝ) < km := by exact_mod_cast hHpost_2
  have hByIdentity_19 : 1 / (km : ℝ) ≤ δ / 2 := by
    have h1 : (2 * sz : ℝ) ≤ km := by exact_mod_cast (show 2 * sz ≤ km by omega)
    rw [div_le_div_iff₀ hHpost two_pos]
    nlinarith [mul_le_mul_of_nonneg_right h1 hδ.le]
  obtain ⟨continuousLinearMapInProof, hg3⟩ : ∃ continuousLinearMapInProof : ℕ, continuousLinearMapInProof = km + G univIdentityMemSpan + 8 * (mulBoundInProof * mulBoundInProof) + 8 * mulBoundInProof + 8 := ⟨_, rfl⟩
  have hcard3 : n + km + d + e + card (Option γ) + card (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier (σ ⊕ ν) φ) + card
      (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_7 ζ φ) +
      card (Option σ) ≤ continuousLinearMapInProof := by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    have h2 : card φ * (2 * card ζ) ≤ 2 * (mulBoundInProof * mulBoundInProof) := by
      have := Nat.mul_le_mul (show card φ ≤ mulBoundInProof by omega) (show card ζ ≤ mulBoundInProof by omega)
      calc card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
        _ ≤ 2 * (mulBoundInProof * mulBoundInProof) := by omega
    omega
  have hSqrtIdentity : card (Option σ) + d ≤ a := by rw [Fintype.card_option]; omega
  obtain ⟨hZeroGe_6, hOneBound_58, hTrueGtDen⟩ := trueGt (Option γ) (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier (σ ⊕ ν) φ)
      (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_7 ζ φ) (Option σ) den
    num AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.isOfFinOrderEqValuationIdentity (.inr (.inr 0)) n km d e continuousLinearMapInProof Q r hSqrtIdentity hn hHpost_2 hcard3
    (boundedDegree hDenCof (by omega)) (fun l => boundedDegree (hnum l) (by omega)) hLeTransIdentity_23
  have hE := logBound_6 hS (hCommuteEqUnits := card γ) (show n ≤ a by omega) (show d ≤ a by omega)
    (show k ≤ sz by omega) hCardIdentity_82 hsa hgSImpl hHc hg1 hMatrixMerge hgIImpl injRingHom hg3
  have hbasisApply : (Q + 2) ^ G continuousLinearMapInProof * (2 * d * card γ + 1) * ((2 * (d + 1) * matrixInProof_2 + 1) * sz) ≤
      (Q + 2) ^ G' sz := by
    rw [mul_assoc]; exact powBoundInProof_492 hE
  have hPowIdentity_318 : 1 ≤ (((Q + 2) ^ G continuousLinearMapInProof : ℕ) : ℝ) * hZeroGe_6 := by push_cast; exact hOneBound_58
  obtain ⟨ackBound_4, hAckBound_8, hAckBoundIdentity, hMinLeLeftIdentity_2, hCardEqBy_23, hCardEqBy_24, hMulEqLeMulOfOneLeLeft⟩ :=
    oneLeAckBound (Nat.one_le_pow _ _ (by omega)) hOneLeSz hMulBound_32 hPowIdentity_318 hbasisApply
  refine ⟨ackBound_4, by push_cast at hAckBound_8; exact hAckBound_8, ?_⟩
  intro F _ _ hd J c t ϑ pa pb hdisc hI hc httImpl hValuePos_4 hD oneLeExpExp hβ hfin hinf horder
  have hModularFormIdentity : logDiscr F ≤ ackBound_4 * J := hdisc
  have hBGtIdentity_2 : 1 ≤ logDiscr F := (bGt F).1
  have hJ0Impl : 0 < J := pos_of_mul_pos_right (by linarith) hAckBoundIdentity.le
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left hJ0Impl.le hMinLeLeftIdentity_2
    linarith
  have hMulLeOfLeOneLeftIdentity_2 : logDiscr F ≤ J := hModularFormIdentity.trans (mul_le_of_le_one_left hJ0Impl.le hMinLeLeftIdentity_2)
  have hHouseIdentity : ∀ x : 𝓞 F, 0 ≤ varLocalHeight x := fun x => ((bGt F).2 x 0).2.2.2.1
  have hBGtIdentity_3 : ∀ m : ℤ, varLocalHeight (m : 𝓞 F) = Arithmetic.intLogHeight m := fun m => ((bGt F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  have hMulEqMulLeMulOfNonnegRight : C0 * J ≤ sz * J := mul_le_mul_of_nonneg_right hExpSymNonneg hJ0Impl.le
  have hMulBoundIdentity_8 : (sz : ℝ) * J ≤ mulBoundInProof * J :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hMulBoundIdentity_11) hJ0Impl.le
  have hcJ : ∀ j, ht (c j) ≤ J := fun j => (hc j).trans (mul_le_of_le_one_left hJ0Impl.le hMinLeLeftIdentity_2)
  have htJ : ∀ l, ht (t l) ≤ sz * J := fun l => (httImpl l).trans hMulEqMulLeMulOfNonnegRight
  have hMulIdentity_182 : ht ϑ ≤ sz * J := hValuePos_4.trans hMulEqMulLeMulOfNonnegRight
  have hquot : ∀ P, NatDegreeBoundedDegreeCondition sz P → ht (evalMvPolynomial c t ϑ P / mvPolynomialInProof_13 c t 𝒜.D) ≤ Hc
      * J :=
    fun P hP => hHc ▸ NumberFieldAbc.NumberFieldAbelianVarietyCondition.ArithmeticCondition_3.derivationLeMul quot
        (boundedDegree hcover.1 hMulBoundIdentity_11)
      (boundedDegree_7 hP hMulBoundIdentity_11) hCardIdentity_65 hCardEqCardSum c t ϑ J hJ1 hcJ (fun l => (htJ l).trans hMulBoundIdentity_8)
      (hMulIdentity_182.trans hMulBoundIdentity_8)
  have hz : ∀ f i, ht (evalMvPolynomial c t ϑ (𝒜.z f i) / mvPolynomialInProof_13 c t 𝒜.D) ≤ Hc * J :=
    fun f i => hquot _ (hcover.2.2.1 f i)
  have hLiftLeIdentity : ∀ f, evalMvPolynomial c t ϑ (𝒜.β f) / mvPolynomialInProof_13 c t 𝒜.D ≠ 0 ∧
      ht (evalMvPolynomial c t ϑ (𝒜.β f) / mvPolynomialInProof_13 c t 𝒜.D) ≤ Hc * J :=
    fun f => ⟨div_ne_zero (hβ f) hD, hquot _ (hcover.2.2.2 f)⟩
  obtain ⟨SubfieldExplicitInequalities, pointSubmodule_2, hPointSubmoduleDenominator_2, hPointSubmoduleDenominator, hyc⟩ := denominator F γ c
  obtain ⟨PrimrecPredEncCondition, isSymmOneUnivIdentity, hDenominator_2, hDenominator, hytImpl⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (ackBound_4 * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, ackBound_4 * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, (sz : ℝ) * J :=
        Finset.sum_le_sum fun l _ => (httImpl l).trans hMulEqMulLeMulOfNonnegRight
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hLogEqBy_39 : Real.log SubfieldExplicitInequalities ≤ d * (Fintype.card γ * (ackBound_4 * J)) := by
    rw [← hdR]; exact hPointSubmoduleDenominator.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have hSubfieldIdentity_2 : ∀ g, varLocalHeight (pointSubmodule_2 g) ≤ 2 * d * (Fintype.card γ * (ackBound_4 * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have hLogEqBy_46 : Real.log PrimrecPredEncCondition ≤ d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := by
    rw [← hdR]; exact hDenominator.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have hCardIdentity_34 : ∀ l, varLocalHeight (isSymmOneUnivIdentity l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := fun l => by
    rw [← hdR]; exact (hytImpl l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have hLogIdentity_51 : varLocalHeight (SubfieldExplicitInequalities : 𝓞 F) = Real.log SubfieldExplicitInequalities := by
    rw [← AbcToolkit.AlgOfSizeQuotOfSizeCondition.logIdentity_3 hPointSubmoduleDenominator_2, ← hBGtIdentity_3]; norm_cast
  have hLogIdentity_58 : varLocalHeight (PrimrecPredEncCondition : 𝓞 F) = Real.log PrimrecPredEncCondition := by
    rw [← AbcToolkit.AlgOfSizeQuotOfSizeCondition.logIdentity_3 hDenominator_2, ← hBGtIdentity_3]; norm_cast
  have hCardEqBy_35 : 2 * d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right hDetNeZero hJ0Impl.le
    linarith
  obtain ⟨nn, ww, matrixInProof_43, gg, U, M, μ, hSubPos, hMatrixHnorm_2, hLe_49, hyg, hNormEqLtOfLeOfLt_4, hMatrixHnorm, hU0Impl, hMem_28, hM0Impl, hValuePos_36, formHeightInProof_9, hS0, hidImpl,
    hnorm⟩ :=
    hMatrixBound_9 F hd J (fun f i => evalMvPolynomial c t ϑ (𝒜.z f i) / mvPolynomialInProof_13 c t 𝒜.D)
      (fun f => evalMvPolynomial c t ϑ (𝒜.β f) / mvPolynomialInProof_13 c t 𝒜.D) pa pb hMulLeOfLeOneLeftIdentity_2 hz hLiftLeIdentity
          hfin hinf
  obtain ⟨pairIdentity, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have realInProof_32 : 0 ≤ hSubPos := (hHouseIdentity _).trans (hLe_49 pairIdentity true).2.1
  have hPairIdentityIdentity : 0 ≤ hMatrixHnorm_2 := (hHouseIdentity _).trans (hyg pairIdentity).1
  let x : AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (PrimrecPredEncCondition : 𝓞 F) isSymmOneUnivIdentity)
    (Sum.elim
      (fun q => if q.2 = 2 then matrixInProof_43 q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_7 ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let zzImpl : AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier (σ ⊕ ν) φ ⊕ AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_7 ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim (SubfieldExplicitInequalities : 𝓞 F) pointSubmodule_2
  let τ : AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier (σ ⊕ ν) φ ⊕ AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_7 ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then hMatrixHnorm_2 / J else if q.2 = 3 then (km : ℝ) else hSubPos / J)
        (fun j => if j = 0 then (km : ℝ) else varLocalHeight M / J)))
    (fun o => o.elim (km : ℝ) fun _ => hSubPos / J)
  have hxd : ∀ f s, x (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f s) = nn f s :=
      by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = matrixInProof_43 f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o))
    (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      change algebraMap (𝓞 F) F (pointSubmodule_2 g) = algebraMap (𝓞 F) F (SubfieldExplicitInequalities : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      change algebraMap (𝓞 F) F (isSymmOneUnivIdentity l) = algebraMap (𝓞 F) F (PrimrecPredEncCondition : 𝓞 F) * t l
      rw [map_natCast]; exact (hytImpl l).1) oneLeExpExp
  dsimp only at hP
  obtain ⟨hHpost_3, -, hHpost_4⟩ := hP
  have hBallMembership_2 :=
      fun j s => AbcToolkit.AlgOfSizeQuotOfSizeCondition.inrInlEqInr (n * k) (fun v => algebraMap (𝓞 F) F (x v))
          (mvPolynomialInProof_13 c t 𝒜.D)
    (fun f => evalMvPolynomial c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f true)) ^ (n * k) /
        (evalMvPolynomial c t ϑ (𝒜.β f) / mvPolynomialInProof_13 c t 𝒜.D) =
      ∑ f, (matrixInProof_43 f : F) * nn f true ^ (n * k) / (evalMvPolynomial c t ϑ (𝒜.β f) / mvPolynomialInProof_13 c t
          𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have frameInProof_2 : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f false)) ^ (n * k) /
        (evalMvPolynomial c t ϑ (𝒜.β f) / mvPolynomialInProof_13 c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (evalMvPolynomial c t ϑ (𝒜.β f) / mvPolynomialInProof_13 c
          t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have hprodImpl : ∏ f, evalMvPolynomial c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr
      fun f _ => hβ f
  have hNeInProof : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (mvPolynomialInProof_13 (fun o => algebraMap (𝓞 F) F (c' o))
      (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine hHpost_3.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f),
      ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (hNeInProof (Nat.cast_ne_zero.mpr hPointSubmoduleDenominator_2.ne'))
    · exact isUnit_iff_ne_zero.mpr (hNeInProof (Nat.cast_ne_zero.mpr hDenominator_2.ne'))
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (hNeInProof (hLe_49 f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (hNeInProof hU0Impl)
      · exact isUnit_iff_ne_zero.mpr (hNeInProof hM0Impl)
    · rw [hBallMembership_2, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero hprodImpl hS0)
  have hden : algebraMap (𝓞 F) F (mvPolynomialInProof_13 c' x den) =
      mvPolynomialInProof_13 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den :=
    AbcToolkit.AlgOfSizeQuotOfSizeCondition.algebraMapEqDerivation _ _ _
  have hrel := (hHpost_4 hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      change mvPolynomialInProof_13 c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (evalMvPolynomial c t ϑ (𝒜.z f i) / mvPolynomialInProof_13 c t 𝒜.D) := ((hLe_49 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [hBallMembership_2, hBallMembership_2, hS, frameInProof_2]
      change algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, evalMvPolynomial c t ϑ (𝒜.β f)) * hidImpl⟩
  have hMatrixEqMulLeMulOfNonnegRight : (matrixInProof_2 : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right hkN hJ0Impl.le
  have hcJ : 2 * ((d : ℝ) * (Fintype.card γ * (ackBound_4 * J))) ≤ hZeroGe_6 * J := by
    have := mul_le_mul_of_nonneg_right hCardEqBy_24 hJ0Impl.le
    linear_combination this
  have hCardIdentity_33 : 0 ≤ (d : ℝ) * (Fintype.card γ * (ackBound_4 * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := by positivity
  have hptImpl : AbcToolkit.AlgOfSizeQuotOfSizeCondition.NumberFieldDenMvPolynomialCofData den num km hZeroGe_6 J c' zzImpl τ (SubfieldExplicitInequalities : ℤ) := by
    refine ⟨hModularFormIdentity.trans (mul_le_mul_of_nonneg_right ?_ hJ0Impl.le), ?_, ?_, ?_, ?_, ?_⟩
    · exact hCardEqBy_23
    · intro o
      cases o with
      | none =>
        change varLocalHeight (SubfieldExplicitInequalities : 𝓞 F) ≤ hZeroGe_6 * J
        rw [hLogIdentity_51]
        linear_combination hLogEqBy_39 + hCardIdentity_33 + hcJ
      | some g =>
        change varLocalHeight (pointSubmodule_2 g) ≤ hZeroGe_6 * J
        linear_combination hSubfieldIdentity_2 g + hcJ
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change varLocalHeight (PrimrecPredEncCondition : 𝓞 F) ≤ km * J
          rw [hLogIdentity_58]
          linear_combination hLogEqBy_46 + hpost + hCardEqBy_35
        | some l =>
          exact ⟨(hCardIdentity_34 l).trans hCardEqBy_35, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · change varLocalHeight (nn f false) ≤ hSubPos / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']; exact (hLe_49 f false).2.1
          · change hSubPos / J ≤ km
            rw [div_le_iff₀ hJ0Impl]; exact hNormEqLtOfLeOfLt_4.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, ?_⟩
          · change varLocalHeight (nn f true) ≤ hSubPos / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']; exact (hLe_49 f true).2.1
          · change hSubPos / J ≤ km
            rw [div_le_iff₀ hJ0Impl]; exact hNormEqLtOfLeOfLt_4.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, ?_⟩
          · change varLocalHeight (matrixInProof_43 f) ≤ hMatrixHnorm_2 / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']; exact (hyg f).1
          · change hMatrixHnorm_2 / J ≤ km
            rw [div_le_iff₀ hJ0Impl]; exact hMatrixHnorm.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, le_rfl⟩
          change varLocalHeight (gg f) ≤ km * J
          exact (hyg f).2.trans hMatrixEqMulLeMulOfNonnegRight
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          change varLocalHeight U ≤ km * J
          exact hMem_28.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, ?_⟩
          · change varLocalHeight M ≤ varLocalHeight M / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']
          · change varLocalHeight M / J ≤ km
            rw [div_le_iff₀ hJ0Impl]
            exact (hValuePos_36.trans (mul_le_mul_of_nonneg_left hMulLeOfLeOneLeftIdentity_2 (Nat.cast_nonneg matrixInProof_2))).trans hMatrixEqMulLeMulOfNonnegRight
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change varLocalHeight μ ≤ km * J
          exact formHeightInProof_9.trans hMatrixEqMulLeMulOfNonnegRight
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change varLocalHeight (ww f s i) ≤ hSubPos / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']; exact ((hLe_49 f s).2.2 i).2
          · change hSubPos / J ≤ km
            rw [div_le_iff₀ hJ0Impl]; exact hNormEqLtOfLeOfLt_4.trans hMatrixEqMulLeMulOfNonnegRight
    · intro h0
      have h0Impl : mvPolynomialInProof_13 c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, h0Impl, map_zero])
    · intro l
      change mvPolynomialInProof_13 c' x den * w' l = mvPolynomialInProof_13 c' x (num l)
      apply inj
      rw [map_mul, hden, AbcToolkit.AlgOfSizeQuotOfSizeCondition.algebraMapEqDerivation]
      exact hrel l
    · refine ⟨Nat.cast_ne_zero.mpr hPointSubmoduleDenominator_2.ne', ?_⟩
      rw [AbcToolkit.AlgOfSizeQuotOfSizeCondition.logIdentity_3 hPointSubmoduleDenominator_2]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hJ0Impl.le hMinLeLeftIdentity_2)
        (by positivity : (0 : ℝ) ≤ d * Fintype.card γ)
      have h2 := mul_le_mul_of_nonneg_right hCardIdentity_21 hJ0Impl.le
      linear_combination hLogEqBy_39 + h1 + h2
  have hAddEqBy_3 : 0 ≤ varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J) := by
    have := hHouseIdentity M
    positivity
  have hNormEqInfinitePlace : ((d : ℝ) * (varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J)) + 1 / km) * J ≤
      Arithmetic.intLogHeight (Algebra.norm ℤ (zzImpl (.inl (.inr (.inr 0))))) := by
    change _ ≤ Arithmetic.intLogHeight (Algebra.norm ℤ U)
    have expand : ((d : ℝ) * (varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J)) + 1 / km) * J =
        d * varLocalHeight M + d * (hMatrixHnorm_2 + ((n * k : ℕ) : ℝ) * hSubPos) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have h_a : (d : ℝ) * varLocalHeight M ≤ d * (matrixInProof_2 * logDiscr F) := mul_le_mul_of_nonneg_left hValuePos_36 (Nat.cast_nonneg d)
    have hMulLeMulOfNonnegLeftIdentity_11 : ((d : ℝ) + 1) * matrixInProof_2 * logDiscr F ≤ ((d : ℝ) + 1) * matrixInProof_2 * (ackBound_4 * J) :=
      mul_le_mul_of_nonneg_left hModularFormIdentity (by positivity)
    have h_c : ((d : ℝ) + 1) * matrixInProof_2 * ackBound_4 * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hMulEqLeMulOfOneLeLeft hJ0Impl.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hByIdentity_19 hJ0Impl.le
    linear_combination hnorm + horder + h_a + hMulLeMulOfNonnegLeftIdentity_11 + h_c + h_e
  have hfam : ∀ (p : ℕ) [Fact p.Prime], km < p → ¬ (p : ℤ) ∣ (SubfieldExplicitInequalities : ℤ) →
      ∀ s : 𝓞 F →+* WittVector p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p), AbcToolkit.AlgOfSizeQuotOfSizeCondition.SizedFibreCondition p _ n
          (AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize (s ∘ c') den)
        (fun l => AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize (s ∘ c') (num l)) AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.isOfFinOrderEqValuationIdentity
            (.inr (.inr 0)) τ
        (varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J)) e km := by
    intro p _ hp coprimeCard s
    have hNatCastDvdNatCastIdentity : ¬ p ∣ SubfieldExplicitInequalities := fun h => coprimeCard (Int.natCast_dvd_natCast.mpr h)
    have hsN : IsUnit (s (SubfieldExplicitInequalities : 𝓞 F)) := by
      rw [map_natCast]
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      have h1 : (SubfieldExplicitInequalities : WittVector p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)).coeff 0 =
          WittVector.constantCoeff (SubfieldExplicitInequalities : WittVector p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) := rfl
      rw [h1, map_natCast]
      exact fun h0 => hNatCastDvdNatCastIdentity ((CharP.cast_eq_zero_iff (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) p SubfieldExplicitInequalities).mp h0)
    have hu : s (SubfieldExplicitInequalities : 𝓞 F) * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have hsatImpl := AbcToolkit.AlgOfSizeQuotOfSizeCondition.mulGt_11 hI SubfieldExplicitInequalities pointSubmodule_2 (fun g => (hyc g).1) s _ hu
    have himp := idealSpan_48 p (by omega) _ hsatImpl
    have hcWImpl : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (pointSubmodule_2 g)) := fun g => by
      change s (pointSubmodule_2 g) = s (SubfieldExplicitInequalities : 𝓞 F) * (↑hsN.unit⁻¹ * s (pointSubmodule_2 g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f true)) ≤ hSubPos / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ hMatrixHnorm_2 / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ hSubPos / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    have : Nonempty φ := ⟨pairIdentity⟩
    exact input γ σ ν ζ φ 𝒜 n k e infinitePlaceInProof_43 den cof num hn hW hpres (by omega)
      (boundedDegree_12 hcover (by omega)) (boundedDegree hDenCof (by omega))
      (boundedDegree hValuedStrictBound (by omega)) (fun l => boundedDegree (hnum l) (by omega)) p (s ∘ c') _
      hcWImpl himp τ (hSubPos / J) (hMatrixHnorm_2 / J) (div_nonneg realInProof_32 hJ0Impl.le) hτ km hKMembership_2
  have hform := hTrueGtDen F hd J _ c' zzImpl τ (SubfieldExplicitInequalities : ℤ) hptImpl hAddEqBy_3 hNormEqInfinitePlace hfam
  exact AbcToolkit.AlgOfSizeQuotOfSizeCondition.supportDegree_3 _ (PrimrecPredEncCondition : 𝓞 F) (Nat.cast_ne_zero.mpr hDenominator_2.ne')
    (fun l => isSymmOneUnivIdentity (.inl l)) (fun l => t (.inl l)) rfl (fun l => rfl)
    (fun l => by rw [map_natCast]; exact (hytImpl (.inl l)).1) hform

end ExplicitBounds.NumberFieldAbc.GrowthSteps

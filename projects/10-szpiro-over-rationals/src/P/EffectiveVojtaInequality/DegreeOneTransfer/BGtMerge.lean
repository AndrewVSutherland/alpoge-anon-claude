module
public import P.EffectiveVojtaInequality.DegreeOneCharPStep.LogIdentity

@[expose] public section

noncomputable section
namespace Arithmetic.V.DegreeOneTransfer
open MvPolynomial NumberField Module AbcStatement Arithmetic.WittVectorMethod.RationalPointInProof Height
open Arithmetic.modularFormCard (varLocalHeight logDiscr)

open MvPowerSeriesCondition in
theorem bGtMerge : SubmoduleMatrixCoreCondition_2 := by
  intro bGt trueGt merge matrixCard input denominator bGtTrueGt
  intro γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d hW hn hpostInProof idealSpan_48 δ hδ C0
  classical
  obtain ⟨den, cof, num, hpres⟩ := matrixCard γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e hW
  obtain ⟨k', hk'⟩ := input γ σ ν ζ φ 𝒜 n k e den cof num hn hW hpres
  choose matrixInProof_960 hAlgebraMapEqBy_33 mvPolynomialCastRingHom_6 using fun f i => addBound_239 (𝒜.z f i)
  choose hAlgOfSizeEqImp addBound_763 indepInProof_49 using fun f => addBound_239 (𝒜.β f)
  obtain ⟨MvPolynomialTotalDegreeCondition_5, hHpost_5, hAD⟩ := derivationLeAdd_2 𝒜.D
  have hSumEqSumNonneg_5 : 0 ≤ ∑ f, ∑ i, matrixInProof_960 f i := Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun i _ => hAlgebraMapEqBy_33 f i
  have hSumEqSumNonneg_6 : 0 ≤ ∑ f, hAlgOfSizeEqImp f := Finset.sum_nonneg fun f _ => addBound_763 f
  obtain ⟨ElimZeroCondition, hCz⟩ : ∃ ElimZeroCondition : ℝ, ElimZeroCondition = (∑ f, ∑ i, matrixInProof_960 f i + ∑ f, hAlgOfSizeEqImp f + MvPolynomialTotalDegreeCondition_5) * (|C0| + 2) := ⟨_, rfl⟩
  obtain ⟨matrixInProof_2, hMatrixBound_9⟩ := merge ζ φ d (n * k) ElimZeroCondition
  obtain ⟨km, injRingHom⟩ : ∃ km : ℕ, km = max k' (max (k + 1) (max matrixInProof_2 (max ⌈2 * d * Fintype.card (σ ⊕ ν) * |C0|⌉₊
      (max (d * Fintype.card γ) ⌈2 / δ⌉₊)))) := ⟨_, rfl⟩
  have hkk' : k' ≤ km := by omega
  have hkkImpl : k + 1 ≤ km := by omega
  have hHpost_2 : 0 < km := by omega
  have hkN : (matrixInProof_2 : ℝ) ≤ km := by exact_mod_cast (show matrixInProof_2 ≤ km by omega)
  have hDetNeZero : 2 * d * Fintype.card (σ ⊕ ν) * |C0| ≤ (km : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2 * d * Fintype.card (σ ⊕ ν) * |C0|⌉₊ ≤ km by omega))
  have hCardIdentity_21 : (d : ℝ) * Fintype.card γ ≤ km := by exact_mod_cast (show d * Fintype.card γ ≤ km by omega)
  have hUnivIdentity_4 : 2 / δ ≤ (km : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2 / δ⌉₊ ≤ km by omega))
  have hHpost : (0 : ℝ) < km := by exact_mod_cast hHpost_2
  have hByIdentity_19 : 1 / (km : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ hHpost two_pos]
    have := (div_le_iff₀ hδ).mp hUnivIdentity_4
    linarith
  intro r hr
  obtain ⟨hZeroGe_6, primesInProof_24, hTrueGtDen⟩ := trueGt (Option γ) (LeadInlCarrier (σ ⊕ ν) φ) (InrInlCarrier ζ φ) (Option σ) den num
    LeadInlCarrier.isOfFinOrderEqValuationIdentity (.inr (.inr 0)) n km d e hn hHpost_2 r hr
  obtain ⟨ackBound_4, kInProof⟩ : ∃ ackBound_4 : ℝ,
      ackBound_4 = min 1 (min (hZeroGe_6 / (2 * d * Fintype.card γ + 1)) (δ / (2 * (d + 1) * matrixInProof_2 + 1))) := ⟨_, rfl⟩
  have hAckBoundIdentity : 0 < ackBound_4 := by rw [kInProof]; positivity
  have hMinLeLeftIdentity_2 : ackBound_4 ≤ 1 := by rw [kInProof]; exact min_le_left _ _
  have hCardEqBy_23 : ackBound_4 ≤ hZeroGe_6 / (2 * d * Fintype.card γ + 1) := by
    rw [kInProof]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hMatrixEqBy_6 : ackBound_4 ≤ δ / (2 * (d + 1) * matrixInProof_2 + 1) := by
    rw [kInProof]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hCardEqBy_24 : 2 * d * Fintype.card γ * ackBound_4 ≤ hZeroGe_6 := by
    have := (le_div_iff₀ (by positivity)).mp hCardEqBy_23
    linear_combination this + hAckBoundIdentity.le
  have hMulEqLeMulOfOneLeLeft : ((d : ℝ) + 1) * matrixInProof_2 * ackBound_4 ≤ δ / 2 := by
    have := (le_div_iff₀ (by positivity)).mp hMatrixEqBy_6
    linear_combination this / 2 + hAckBoundIdentity.le / 2
  refine ⟨ackBound_4, hAckBoundIdentity, ?_⟩
  intro F _ _ hd J c t ϑ a b hdisc hI hc httImpl hValuePos_4 hD oneLeExpExp hβ hfin hinf horder
  have hModularFormIdentity : logDiscr F ≤ ackBound_4 * J := hdisc
  have hBGtIdentity_2 : 1 ≤ logDiscr F := (bGt F).1
  have hJ0Impl : 0 < J := by
    by_contra h
    have : ackBound_4 * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hAckBoundIdentity.le (not_lt.mp h)
    linarith
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left hJ0Impl.le hMinLeLeftIdentity_2
    linarith
  have hMulLeOfLeOneLeftIdentity_2 : logDiscr F ≤ J := hModularFormIdentity.trans (mul_le_of_le_one_left hJ0Impl.le hMinLeLeftIdentity_2)
  have hHouseIdentity : ∀ x : 𝓞 F, 0 ≤ varLocalHeight x := fun x => ((bGt F).2 x 0).2.2.2.1
  have hBGtIdentity_3 : ∀ m : ℤ, varLocalHeight (m : 𝓞 F) = intLogHeight m := fun m => ((bGt F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (|C0| + 1) * J := ⟨_, rfl⟩
  have hL0Impl : 0 ≤ L := by rw [hL]; positivity
  have hL1Impl : L + 1 ≤ (|C0| + 2) * J := by rw [hL]; linear_combination hJ1
  have hAlgebraMapLeT : ∀ g, ht (c g) ≤ L := fun g => (hc g).trans (by
    rw [hL]; exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C0]) hJ0Impl.le)
  have hMulEqMulLeMulOfNonnegRight : C0 * J ≤ |C0| * J := mul_le_mul_of_nonneg_right (le_abs_self C0) hJ0Impl.le
  have extInProof_5 : |C0| * J ≤ L := by rw [hL]; linear_combination hJ0Impl.le
  have eNNRealOfReal_9 : ∀ l, ht (t l) ≤ L := fun l => ((httImpl l).trans hMulEqMulLeMulOfNonnegRight).trans extInProof_5
  have hLogEqMulNonneg_6 : ht ϑ ≤ L := (hValuePos_4.trans hMulEqMulLeMulOfNonnegRight).trans extInProof_5
  have isHomogeneousTotalDegree_4 := hAD F c t L hL0Impl hAlgebraMapLeT eNNRealOfReal_9
  have hbig : ∀ A : ℝ, 0 ≤ A → A ≤ ∑ f, ∑ i, matrixInProof_960 f i + ∑ f, hAlgOfSizeEqImp f → (A + MvPolynomialTotalDegreeCondition_5) * (L + 1) ≤ ElimZeroCondition * J := by
    intro A hA0Impl hA
    rw [hCz]
    calc (A + MvPolynomialTotalDegreeCondition_5) * (L + 1) ≤ (∑ f, ∑ i, matrixInProof_960 f i + ∑ f, hAlgOfSizeEqImp f + MvPolynomialTotalDegreeCondition_5) * ((|C0| + 2) * J) :=
          mul_le_mul (by linarith) hL1Impl (by linarith) (by positivity)
      _ = _ := by ring
  have hz : ∀ f i, ht (evalDerivation c t ϑ (𝒜.z f i) / derivationInProof_2 c t 𝒜.D) ≤ ElimZeroCondition * J := by
    intro f i
    have h1 := mvPolynomialCastRingHom_6 f i F c t ϑ L hL0Impl hAlgebraMapLeT eNNRealOfReal_9 hLogEqMulNonneg_6
    have h2 := logBound_11 (evalDerivation c t ϑ (𝒜.z f i)) (derivationInProof_2 c t 𝒜.D)
    have h3 : matrixInProof_960 f i ≤ ∑ f, ∑ i, matrixInProof_960 f i :=
      (Finset.single_le_sum (fun i _ => hAlgebraMapEqBy_33 f i) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun f => ∑ i, matrixInProof_960 f i) (fun f _ => Finset.sum_nonneg fun i _ => hAlgebraMapEqBy_33 f i)
          (Finset.mem_univ f))
    have h4 := hbig (matrixInProof_960 f i) (hAlgebraMapEqBy_33 f i) (by linarith)
    linear_combination h2 + h1 + isHomogeneousTotalDegree_4 + h4
  have hLiftLeIdentity : ∀ f, evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D ≠ 0 ∧
      ht (evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) ≤ ElimZeroCondition * J := by
    intro f
    refine ⟨div_ne_zero (hβ f) hD, ?_⟩
    have h1 := indepInProof_49 f F c t ϑ L hL0Impl hAlgebraMapLeT eNNRealOfReal_9 hLogEqMulNonneg_6
    have h2 := logBound_11 (evalDerivation c t ϑ (𝒜.β f)) (derivationInProof_2 c t 𝒜.D)
    have h3 : hAlgOfSizeEqImp f ≤ ∑ f, hAlgOfSizeEqImp f := Finset.single_le_sum (fun f _ => addBound_763 f) (Finset.mem_univ f)
    have h4 := hbig (hAlgOfSizeEqImp f) (addBound_763 f) (by linarith)
    linear_combination h2 + h1 + isHomogeneousTotalDegree_4 + h4
  obtain ⟨SubfieldExplicitInequalities, pointSubmodule_2, hPointSubmoduleDenominator_2, hPointSubmoduleDenominator, hyc⟩ := denominator F γ c
  obtain ⟨PrimrecPredEncCondition, isSymmOneUnivIdentity, hDenominator_2, hDenominator, hytImpl⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (ackBound_4 * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, ackBound_4 * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * (|C0| * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, |C0| * J := Finset.sum_le_sum fun l _ => (httImpl l).trans hMulEqMulLeMulOfNonnegRight
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hLogEqBy_39 : Real.log SubfieldExplicitInequalities ≤ d * (Fintype.card γ * (ackBound_4 * J)) := by
    rw [← hdR]; exact hPointSubmoduleDenominator.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have hSubfieldIdentity_2 : ∀ g, varLocalHeight (pointSubmodule_2 g) ≤ 2 * d * (Fintype.card γ * (ackBound_4 * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have hLogEqBy_46 : Real.log PrimrecPredEncCondition ≤ d * (Fintype.card (σ ⊕ ν) * (|C0| * J)) := by
    rw [← hdR]; exact hDenominator.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have hCardIdentity_34 : ∀ l, varLocalHeight (isSymmOneUnivIdentity l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * (|C0| * J)) := fun l => by
    rw [← hdR]; exact (hytImpl l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have hLogIdentity_51 : varLocalHeight (SubfieldExplicitInequalities : 𝓞 F) = Real.log SubfieldExplicitInequalities := by
    rw [← logIdentity_3 SubfieldExplicitInequalities hPointSubmoduleDenominator_2, ← hBGtIdentity_3]; norm_cast
  have hLogIdentity_58 : varLocalHeight (PrimrecPredEncCondition : 𝓞 F) = Real.log PrimrecPredEncCondition := by
    rw [← logIdentity_3 PrimrecPredEncCondition hDenominator_2, ← hBGtIdentity_3]; norm_cast
  have hCardEqBy_35 : 2 * d * (Fintype.card (σ ⊕ ν) * (|C0| * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right hDetNeZero hJ0Impl.le
    linarith
  obtain ⟨nn, ww, matrixInProof_43, gg, U, M, μ, hSubPos, hMatrixHnorm_2, hLe_49, hyg, hNormEqLtOfLeOfLt_4, hMatrixHnorm, hU0Impl, hMem_28, hM0Impl, hValuePos_36, formHeightInProof_9, hS0, hidImpl, hnorm⟩ :=
    hMatrixBound_9 F hd J (fun f i => evalDerivation c t ϑ (𝒜.z f i) / derivationInProof_2 c t 𝒜.D)
      (fun f => evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) a b hMulLeOfLeOneLeftIdentity_2 hz hLiftLeIdentity hfin hinf
  obtain ⟨pairIdentity, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have realInProof_32 : 0 ≤ hSubPos := (hHouseIdentity _).trans (hLe_49 pairIdentity true).2.1
  have hPairIdentityIdentity : 0 ≤ hMatrixHnorm_2 := (hHouseIdentity _).trans (hyg pairIdentity).1
  let x : LeadInlCarrier (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (PrimrecPredEncCondition : 𝓞 F) isSymmOneUnivIdentity)
    (Sum.elim (fun q => if q.2 = 2 then matrixInProof_43 q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : InrInlCarrier ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let zzImpl : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim (SubfieldExplicitInequalities : 𝓞 F) pointSubmodule_2
  let τ : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then hMatrixHnorm_2 / J else if q.2 = 3 then (km : ℝ) else hSubPos / J)
        (fun j => if j = 0 then (km : ℝ) else varLocalHeight M / J)))
    (fun o => o.elim (km : ℝ) fun _ => hSubPos / J)
  have hxd : ∀ f s, x (LeadInlCarrier.polynomialMvPolynomial_5 f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = matrixInProof_43 f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      show algebraMap (𝓞 F) F (pointSubmodule_2 g) = algebraMap (𝓞 F) F (SubfieldExplicitInequalities : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      show algebraMap (𝓞 F) F (isSymmOneUnivIdentity l) = algebraMap (𝓞 F) F (PrimrecPredEncCondition : 𝓞 F) * t l
      rw [map_natCast]; exact (hytImpl l).1) oneLeExpExp
  dsimp only at hP
  obtain ⟨hHpost_3, -, hHpost_4⟩ := hP
  have hBallMembership_2 := fun j s => inrInlEqInr (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (derivationInProof_2 c t 𝒜.D)
    (fun f => evalDerivation c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) * algebraMap (𝓞 F) F (x (LeadInlCarrier.polynomialMvPolynomial_5 f true)) ^ (n * k)
      / (evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) =
      ∑ f, (matrixInProof_43 f : F) * nn f true ^ (n * k) / (evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have frameInProof_2 : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) * algebraMap (𝓞 F) F (x (LeadInlCarrier.polynomialMvPolynomial_5 f false)) ^ (n * k)
      / (evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have hprodImpl : ∏ f, evalDerivation c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have hNeInProof : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 := fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (derivationInProof_2 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine hHpost_3.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f), ?_, ?_, ?_⟩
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
  have hden : algebraMap (𝓞 F) F (derivationInProof_2 c' x den) =
      derivationInProof_2 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den := algebraMapEqDerivation _ _ _
  have hrel := (hHpost_4 hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      show derivationInProof_2 c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (evalDerivation c t ϑ (𝒜.z f i) / derivationInProof_2 c t 𝒜.D) := ((hLe_49 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [hBallMembership_2, hBallMembership_2, hS, frameInProof_2]
      show algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, evalDerivation c t ϑ (𝒜.β f)) * hidImpl⟩
  have hMatrixEqMulLeMulOfNonnegRight : (matrixInProof_2 : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right hkN hJ0Impl.le
  have hcJ : 2 * ((d : ℝ) * (Fintype.card γ * (ackBound_4 * J))) ≤ hZeroGe_6 * J := by
    have := mul_le_mul_of_nonneg_right hCardEqBy_24 hJ0Impl.le
    linear_combination this
  have hCardIdentity_33 : 0 ≤ (d : ℝ) * (Fintype.card γ * (ackBound_4 * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * (|C0| * J)) := by positivity
  have hptImpl : NumberFieldDenMvPolynomialCofData den num km hZeroGe_6 J c' zzImpl τ (SubfieldExplicitInequalities : ℤ) := by
    refine ⟨hModularFormIdentity.trans (mul_le_mul_of_nonneg_right ?_ hJ0Impl.le), ?_, ?_, ?_, ?_, ?_⟩
    · have : ackBound_4 ≤ hZeroGe_6 := hCardEqBy_23.trans (div_le_self primesInProof_24.le (by linarith [show (0 : ℝ) ≤ 2 * d * Fintype.card γ by positivity]))
      exact this
    · intro o
      cases o with
      | none =>
        show varLocalHeight (SubfieldExplicitInequalities : 𝓞 F) ≤ hZeroGe_6 * J
        rw [hLogIdentity_51]
        linear_combination hLogEqBy_39 + hCardIdentity_33 + hcJ
      | some g =>
        show varLocalHeight (pointSubmodule_2 g) ≤ hZeroGe_6 * J
        linear_combination hSubfieldIdentity_2 g + hcJ
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show varLocalHeight (PrimrecPredEncCondition : 𝓞 F) ≤ km * J
          rw [hLogIdentity_58]
          linear_combination hLogEqBy_46 + hpost + hCardEqBy_35
        | some l =>
          exact ⟨(hCardIdentity_34 l).trans hCardEqBy_35, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · show varLocalHeight (nn f false) ≤ hSubPos / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']; exact (hLe_49 f false).2.1
          · show hSubPos / J ≤ km
            rw [div_le_iff₀ hJ0Impl]; exact hNormEqLtOfLeOfLt_4.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, ?_⟩
          · show varLocalHeight (nn f true) ≤ hSubPos / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']; exact (hLe_49 f true).2.1
          · show hSubPos / J ≤ km
            rw [div_le_iff₀ hJ0Impl]; exact hNormEqLtOfLeOfLt_4.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, ?_⟩
          · show varLocalHeight (matrixInProof_43 f) ≤ hMatrixHnorm_2 / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']; exact (hyg f).1
          · show hMatrixHnorm_2 / J ≤ km
            rw [div_le_iff₀ hJ0Impl]; exact hMatrixHnorm.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, le_rfl⟩
          show varLocalHeight (gg f) ≤ km * J
          exact (hyg f).2.trans hMatrixEqMulLeMulOfNonnegRight
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          show varLocalHeight U ≤ km * J
          exact hMem_28.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, ?_⟩
          · show varLocalHeight M ≤ varLocalHeight M / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']
          · show varLocalHeight M / J ≤ km
            rw [div_le_iff₀ hJ0Impl]
            exact (hValuePos_36.trans (mul_le_mul_of_nonneg_left hMulLeOfLeOneLeftIdentity_2 (Nat.cast_nonneg matrixInProof_2))).trans hMatrixEqMulLeMulOfNonnegRight
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show varLocalHeight μ ≤ km * J
          exact formHeightInProof_9.trans hMatrixEqMulLeMulOfNonnegRight
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · show varLocalHeight (ww f s i) ≤ hSubPos / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']; exact ((hLe_49 f s).2.2 i).2
          · show hSubPos / J ≤ km
            rw [div_le_iff₀ hJ0Impl]; exact hNormEqLtOfLeOfLt_4.trans hMatrixEqMulLeMulOfNonnegRight
    · intro h0
      have h0Impl : derivationInProof_2 c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, h0Impl, map_zero])
    · intro l
      show derivationInProof_2 c' x den * w' l = derivationInProof_2 c' x (num l)
      apply inj
      rw [map_mul, hden, algebraMapEqDerivation]
      exact hrel l
    · refine ⟨Nat.cast_ne_zero.mpr hPointSubmoduleDenominator_2.ne', ?_⟩
      rw [logIdentity_3 SubfieldExplicitInequalities hPointSubmoduleDenominator_2]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hJ0Impl.le hMinLeLeftIdentity_2)
        (by positivity : (0 : ℝ) ≤ d * Fintype.card γ)
      have h2 := mul_le_mul_of_nonneg_right hCardIdentity_21 hJ0Impl.le
      linear_combination hLogEqBy_39 + h1 + h2
  have hAddEqBy_3 : 0 ≤ varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J) := by
    have := hHouseIdentity M
    positivity
  have hNormEqInfinitePlace : ((d : ℝ) * (varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J)) + 1 / km) * J ≤
      intLogHeight (Algebra.norm ℤ (zzImpl (.inl (.inr (.inr 0))))) := by
    show _ ≤ intLogHeight (Algebra.norm ℤ U)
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
  have hfam : ∀ (p : ℕ) [Fact p.Prime], km < p → ¬ (p : ℤ) ∣ (SubfieldExplicitInequalities : ℤ) → ∀ s : 𝓞 F →+* WittVector p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p),
      MvPolynomialDenCondition p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) LeadInlCarrier.isOfFinOrderEqValuationIdentity (.inr (.inr 0)) τ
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
    have hsatImpl := mulGt_11 hI SubfieldExplicitInequalities pointSubmodule_2 (fun g => (hyc g).1) s _ hu
    obtain ⟨m, Q, A, R, h, listHeightLog, hTotalDegreeIdentity, logInProof_171, hQ⟩ := idealSpan_48 p (by omega) _ hsatImpl
    have hcWImpl : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (pointSubmodule_2 g)) := fun g => by
      show s (pointSubmodule_2 g) = s (SubfieldExplicitInequalities : 𝓞 F) * (↑hsN.unit⁻¹ * s (pointSubmodule_2 g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (LeadInlCarrier.polynomialMvPolynomial_5 f true)) ≤ hSubPos / J ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ hMatrixHnorm_2 / J ∧
        ∀ i, τ (.inr (some (f, true, i))) ≤ hSubPos / J := fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hk' p (s ∘ c') _ hcWImpl m Q A R h listHeightLog hTotalDegreeIdentity logInProof_171 hQ τ (hSubPos / J) (hMatrixHnorm_2 / J) (div_nonneg realInProof_32 hJ0Impl.le) hτ km hkk'
  have hform := hTrueGtDen F hd J _ c' zzImpl τ (SubfieldExplicitInequalities : ℤ) hptImpl hAddEqBy_3 hNormEqInfinitePlace hfam
  exact supportDegree bGt _ (PrimrecPredEncCondition : 𝓞 F) (Nat.cast_ne_zero.mpr hDenominator_2.ne') (fun l => isSymmOneUnivIdentity (.inl l))
    (fun l => t (.inl l)) rfl (fun l => rfl) (fun l => by rw [map_natCast]; exact (hytImpl (.inl l)).1) hform

end Arithmetic.V.DegreeOneTransfer

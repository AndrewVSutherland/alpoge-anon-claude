module

public import P.ResidueConePoints.GaloisConjugateShifts.ContainsSpecialLinear
public import P.RationalPointApproximation.RationalPointSteps.ExistsIsRatLog
public import P.ResidueConePoints.GaloisConjugateShifts.UnivEqRes
public import P.ResidueConePoints.GaloisConjugateShifts.MeasurableCondition2
public import P.ResidueConePoints.GaloisConjugateShifts.ToFunAevalIdentity
public import P.ResidueConePoints.GaloisConjugateShifts.ExistsPrimes
public import P.RationalPointApproximation.StepIntegrals.AddBound
public import P.ResidueConePoints.GaloisConjugateShifts.MeasurableCondition
public import P.ResidueConePoints.GaloisConjugateShifts.Matrix
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.ModulusChanges.DistLeSc
public import P.RationalPointApproximation.RationalPointSteps.SupportMonomialLeDist

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
set_option maxHeartbeats 800000 in
theorem aevalEqAlgebraMap (w₀ : PairMemDomUpperData L) {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ)
    (elimNode : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : PairMemDomUpperData L, w.toSubmoduleMaskElimMaskData = w₀.toSubmoduleMaskElimMaskData →
    ∀ {ω : TotalDegreeRegularCondition} {S G : ℝ}, w.UltrafilterFilterAtTopUniformOnData ω S G → (∀ P ∈ ω.S, C ≤ (P : ℝ)) →
    ∀ {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) {c₀ : ℝ≥0}, 0 < c₀ → c₀ ≤ 1 →
    (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S →
    (∀ P ∈ ω.S, r < (P : ℕ)) → ∀ {β₀ : ℝ}, AddMonoidAlgebraCondition ω n k f β₀ h η → S ^ 12 ≤ h → h / c₀ ≤ G →
    ∀ {q₂ : ℕ} [NeZero q₂], ContainsSpecialLinearImpl ω S n q₂ →
    w.MatrixPosCardBitsData ω S n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₂) →
    ∀ {R B e δ ν : ℝ}, 1 ≤ R → R ≤ S ^ 5 → B ≤ G → 0 ≤ e → e ≤ 1 → 0 ≤ δ → δ ≤ S⁻¹ ^ 10 → 0 ≤ ν →
    (∀ P ∈ ω.S, ∀ (s : ZMod ((P : ℕ) ^ n))
      (E : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)),
      IsUniformLocal (fun o i => E i o) → radius (resInProof_7 w P n (fun β i => c₀ • artinLSeries (n := k) f h η r β i) (fun _ => s) E) ≤ ν) →
    (∀ v : ℤ, 1 ≤ v → v ≤ 3 →
      CondSuccCondition w ω S n (κ := Fin N × Fin k × Fin M) q₂ (fun β i => c₀ • artinLSeries (n := k) f h η r β i) (fun P _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n)))
        R B e δ) →
    ∀ τ : L ≃ₐ[ℚ] L,
      CondSuccCondition w ω S n (κ := Fin N × Fin k × Fin M) q₂ (fun β i => c₀ • artinLSeries_7 (n := k) f h η r h β i) (fun P _ => w.fractionRingAlgebraMap P n (τ • ϖ))
        (3 * R + 20) (B + C * (h / c₀ * (ν + 3 * e + 2) ^ 2 + R * Real.log (2 * h * R / c₀))) (e + 1 / S)
        (3 * δ + S⁻¹ ^ 11) := by
  obtain ⟨C₁, hTransLeIdentity, hC₁⟩ := MeasureTheoryBigOperatorsTheory.existsPrimes elimNode
  obtain ⟨HsImpl, hHs⟩ := NatCastEqNatCastHvvTheory.numberFieldBound_4 ϖ
  obtain ⟨subgroupEquiv_3, hAddNonneg_3, hCm⟩ := BinaryFormHeights.diteEqLeftDiteEqRightEq w₀.toSubmoduleMaskElimMaskData 3 3 HsImpl
  have hCf : 4 * subgroupEquiv_3 + 1 ≤ max C₁ (4 * subgroupEquiv_3 + 1) := le_max_right _ _
  refine ⟨max C₁ (4 * subgroupEquiv_3 + 1) + 8, by linarith, ?_⟩
  intro w hw ω S G hreg scaleInProof_5 n N k M r f h η c₀ hc₀ hByIdentity_38 hcard asIdealInProof_4 β₀ hIcoInclusion depInProof_133 hFInProof_3 q₂ _ hbig elimSym_2 R B e δ ν
    hR1 hRS hbasisApply he0 he1 hValueNonneg hSBound_5 realInProof_32 hν valuationAlgebraMap_5 τ
  have hSBound_3 : (100 : ℝ) ≤ S := hreg.1.1
  have hSLeSubmoduleCompletion : S ^ 50 ≤ G := hreg.1.2.1
  have hPowEqPowLePowRight : G ^ 1000 ≤ ω.Λ := hreg.1.2.2.2
  have hIn : w.subalgebraInProof ω := hreg.2.1
  have hAlgebraMapLeT : w.algebraMapInProof ^ 10 ≤ S := hreg.2.2
  have hOneLeC_2 : (1 : ℝ) ≤ w.algebraMapInProof := le_trans (by norm_num) w.algebraMapInProof_5.hundred
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hPowEqLeSelfPow_46 : S ≤ S ^ 50 := le_self_pow₀ hS1 (by norm_num)
  have hHtt_4 : S ≤ G := hPowEqLeSelfPow_46.trans hSLeSubmoduleCompletion
  have hScEqLeTrans : (100 : ℝ) ≤ G := hSBound_3.trans hHtt_4
  have hG1Impl : (1 : ℝ) ≤ G := by linarith
  have hCBound_6 : w.algebraMapInProof ≤ S := (le_self_pow₀ hOneLeC_2 (by norm_num)).trans hAlgebraMapLeT
  have hPowEqOneLePow_17 : (1 : ℝ) ≤ S ^ 12 := one_le_pow₀ hS1
  have hh1Impl : (1 : ℝ) ≤ h := hIcoInclusion.2.2.2.2.2.2.1
  have hLtOfLtOfLeIdentity_3 : 0 < h := by linarith
  have hn1 : 1 ≤ n := hIcoInclusion.2.2.1
  have hHtt : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have hHtt_5 : (c₀ : ℝ) ≤ 1 := by exact_mod_cast hByIdentity_38
  have hδ1 : δ ≤ 1 / 2 := by
    have h1 : S⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) hSBound_3
    have h2 : S⁻¹ ^ 10 ≤ S⁻¹ := pow_le_of_le_one (by positivity) (h1.trans (by norm_num)) (by norm_num)
    linarith [show (100 : ℝ)⁻¹ ≤ 1 / 2 by norm_num]
  set t : ℝ≥0 := ⟨h / c₀, div_nonneg hLtOfLtOfLeIdentity_3.le hHtt.le⟩ with ht
  set t' : ℝ≥0 := ⟨c₀ / (3 * h), div_nonneg hHtt.le (by linarith)⟩ with ht'
  set a : ℝ≥0 := ⟨h, hLtOfLtOfLeIdentity_3.le⟩ with ha
  have htrImpl : (t : ℝ) = h / c₀ := rfl
  have hRangeIffPow : (t' : ℝ) = c₀ / (3 * h) := rfl
  have completionEqZero : (a : ℝ) = h := rfl
  have hBMembershipEqLtOfLtOfLe : 0 < a := NNReal.coe_pos.mp hLtOfLtOfLeIdentity_3
  have hMulEqNNReal_4 : t * c₀ = a := NNReal.eq (by push_cast [htrImpl, completionEqZero]; field_simp)
  have hMulEqNNReal_3 : t' * (3 * a) = c₀ := NNReal.eq (by push_cast [hRangeIffPow, completionEqZero]; field_simp)
  have htt' : (t' : ℝ) * t = 1 / 3 := by rw [htrImpl, hRangeIffPow]; field_simp; try ring
  have hFinrankIdentity : h ≤ (t : ℝ) := by rw [htrImpl]; exact le_div_self hLtOfLtOfLeIdentity_3.le hHtt hHtt_5
  have hPowEqLeTrans_96 : (100 : ℝ) ≤ S ^ 12 := le_trans hSBound_3 (le_self_pow₀ hS1 (by norm_num))
  have ht2Impl : (2 : ℝ) ≤ t := by linarith
  have realInProof_49 : (t : ℝ) ≤ G := hFInProof_3
  have hByIdentity_723 : (t' : ℝ) ≤ 1 / 3 := by
    rw [hRangeIffPow, div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  intro Z hZImpl
  have hIsRat_3 : ∀ v : Fin 3, ∃ y : w.W.M.F, w.IsRat y R B ∧
      ∀ E : (P : Nat.Primes) → ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n),
        (∀ P ∈ ω.S, w.ScCondition P n (rankLeMinpoly S) (E P) fun ν => w.submoduleInProof_5 1 (Z ν)) →
          PrimeAlgebraicNumbersPadicAlgClMul w ω y (fun P => resInProof_7 w P n (fun β i => c₀ • artinLSeries (n := k) f h η r β i)
            (fun _ => ((((v.val + 1 : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n))) (E P)) e δ := fun v =>
    valuationAlgebraMap_5 ((v.val + 1 : ℕ) : ℤ) (by omega) (by have := v.isLt; omega) Z hZImpl
  choose y hyR hyCImpl using hIsRat_3
  have hE0 : ∀ P ∈ ω.S, ∃ E : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n),
      w.ScCondition P n (rankLeMinpoly S) E fun ν => w.submoduleInProof_5 1 (Z ν) := by
    intro P hP
    have hPs : P ∈ w.submoduleAddSubmonoid := hIn hP
    have hQExpansionIdentity : ((P : ℕ) : ℝ) ^ n * S ^ 80 ≤ q₂ := hbig P hP
    have hPowEqPowPos_4 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
    have hPowEqOneLePow_33 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ hS1
    have hPowEqLeTrans_76 : ((P : ℕ) : ℝ) ^ n ≤ q₂ := le_trans (le_mul_of_one_le_right hPowEqPowPos_4 hPowEqOneLePow_33) hQExpansionIdentity
    have hPQ : (P : ℕ) ^ n ≤ q₂ := by exact_mod_cast hPowEqLeTrans_76
    have hq : (0 : ℝ) < q₂ := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q₂))
    have hd : (Fintype.card w.D : ℝ) ≤ S := w.cardLeAlgebraMap.trans hCBound_6
    have hd0Impl : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have hErrBound : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ ≤ rankLeMinpoly S := by
      show _ ≤ S⁻¹ ^ 20
      rw [div_le_iff₀ hq]
      push_cast
      have hLogEqMulNonneg_3 : S ≤ S⁻¹ ^ 20 * S ^ 80 := by
        rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        calc S * S ^ 20 = S ^ 21 := by ring
          _ ≤ S ^ 80 := pow_le_pow_right₀ hS1 (by norm_num)
      calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ n ≤ S * ((P : ℕ) : ℝ) ^ n := mul_le_mul_of_nonneg_right hd hPowEqPowPos_4
        _ ≤ (S⁻¹ ^ 20 * S ^ 80) * ((P : ℕ) : ℝ) ^ n := mul_le_mul_of_nonneg_right hLogEqMulNonneg_3 hPowEqPowPos_4
        _ = S⁻¹ ^ 20 * (((P : ℕ) : ℝ) ^ n * S ^ 80) := by ring
        _ ≤ S⁻¹ ^ 20 * q₂ := mul_le_mul_of_nonneg_left hQExpansionIdentity (by positivity)
    obtain ⟨E, hE⟩ := w.zModGt_4 hPs n (q := fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₂) q₂ hPQ
      (fun _ => le_rfl) Z (by convert hZImpl)
    exact ⟨E, by convert ScHYTheory.scCondition w hE hErrBound⟩
  let E₀ : (P : Nat.Primes) → ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n) :=
    fun P => if hP : P ∈ ω.S then (hE0 P hP).choose else fun _ _ => 0
  have distInProof_12 : ∀ P ∈ ω.S, w.ScCondition P n (rankLeMinpoly S) (E₀ P) fun ν => w.submoduleInProof_5 1 (Z ν) := fun P hP => by
    simp only [E₀, dif_pos hP]; exact (hE0 P hP).choose_spec
  have sqrtLog_7 : ∀ v, radius (y v) ≤ ν + 3 * e + δ := fun v =>
    MeasureTheoryBigOperatorsTheory.addBound_268 w hIn (hyR v) (hyCImpl v E₀ distInProof_12) hδ1 (fun P hP => hν P hP _ _ (by convert (distInProof_12 P hP).1))
  let existsIsUnitFactorial : Fin 3 → Matrix (Fin 2) (Fin 2) (𝓞 L) := NatCastEqNatCastHvvTheory.matrixInProof_13
  have hoff : ∀ v, existsIsUnitFactorial v 0 0 * (τ • ϖ) + existsIsUnitFactorial v 0 1 ≠ 0 := NatCastEqNatCastHvvTheory.matrixNeZero_42 (elimNode τ)
  have hMV : BinaryFormHeights.NumberFieldHouseCondition_10 w.toSubmoduleMaskElimMaskData 3 3 HsImpl subgroupEquiv_3 := by rw [hw]; exact hCm
  have hG3 : (100 : ℝ) ≤ G ^ 3 := le_trans hScEqLeTrans (le_self_pow₀ hG1Impl (by norm_num))
  have isOfFinAddOrderInProof_5 : R ≤ G := le_trans hRS (le_trans (pow_le_pow_right₀ hS1 (by norm_num : 5 ≤ 50)) hSLeSubmoduleCompletion)
  have normAddLe : (t : ℝ) * R ≤ G * G := mul_le_mul realInProof_49 isOfFinAddOrderInProof_5 (by linarith) (by linarith)
  have liftInProof_38 : 9 ≤ G * G := by nlinarith
  have hPowEqLeTrans_66 : 4 * (G * G) ≤ G ^ 3 := by
    have := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ G by linarith) (mul_nonneg (by linarith : (0:ℝ) ≤ G) (by linarith : (0:ℝ) ≤ G))
    calc 4 * (G * G) ≤ G * (G * G) := this
      _ = G ^ 3 := by ring
  have hρ : ((3 : ℕ) : ℝ) * ((t : ℝ) * R + 3) ≤ G ^ 3 := by push_cast; linarith
  have htBImpl : (t : ℝ) * B ≤ G * G :=
    le_trans (mul_le_mul_of_nonneg_left hbasisApply t.2) (mul_le_mul_of_nonneg_right realInProof_49 (by linarith))
  have hBs : ∑ _v : Fin 3, (t : ℝ) * B ≤ G ^ 3 := by simp only [Fin.sum_univ_three]; linarith
  have hLamIdentity_36 : (G ^ 3) ^ 20 ≤ ω.Λ := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ hG1Impl (by norm_num)) hPowEqPowLePowRight
  have hLogIdentity_5 : Real.log ((3 : ℕ) : ℝ) ≤ G ^ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((3 : ℕ) : ℝ) by norm_num)
    push_cast at this ⊢; linarith
  have hAlgebraMapLeG : w.algebraMapInProof ≤ G ^ 3 := by linarith [le_self_pow₀ hG1Impl (show 3 ≠ 0 by norm_num)]
  obtain ⟨x, hx, hDepGtIdentity⟩ := MeasureTheoryBigOperatorsTheory.existsIsRatLog w ω (S := G ^ 3) (δ := (G ^ 3)⁻¹) (by linarith) hIn
    hAlgebraMapLeG (by rw [one_div]) (inv_le_one_of_one_le₀ (by linarith)) existsIsUnitFactorial NatCastEqNatCastHvvTheory.onePointNeZero NatCastEqNatCastHvvTheory.pairwiseGtMatrix NatCastEqNatCastHvvTheory.numberFieldHouse (by norm_num) hLogIdentity_5 (τ • ϖ)
    (hHs τ) hoff hAddNonneg_3 hMV (y := fun v => t • y v) (R := (t : ℝ) * R) (B := fun _ => (t : ℝ) * B)
    (fun v => IsRat.isRatInProof (hyR v) t) (by positivity) hρ hBs hLamIdentity_36
  refine ⟨t' • x, ?_, ?_⟩
  · have hx' := IsRat.isRatInProof hx t'
    refine IntegralNonposBasicTheory.mono hx' ?_ ?_
    · push_cast
      have e1 : (t' : ℝ) * (3 * ((t : ℝ) * R + 3) + 2 * 3) = 3 * ((t' : ℝ) * t) * R + 15 * t' := by ring
      rw [e1, htt']; linarith
    · set subringMvPolynomial_2 := max C₁ (4 * subgroupEquiv_3 + 1) + 8 with toFiniteToAffine
      have hSubgroupEquivIdentity_2 : subgroupEquiv_3 ≤ subringMvPolynomial_2 := by linarith
      have hSubgroupEquivIdentity : 8 / 3 * subgroupEquiv_3 ≤ subringMvPolynomial_2 := by linarith
      have hClosedBallMembership : 0 ≤ (ν + 3 * e + 2) ^ 2 := sq_nonneg _
      have hsmulImpl : ∀ v, radius (t • y v) = (t : ℝ) * radius (y v) := fun v => by
        have h1 := MeasureTheoryBigOperatorsTheory.distIdentity_41 (y v) 0 t
        first
          | rw [RadialMetricAction.valueEqZero_10] at h1
          | rw [_root_.valueEqZero_10] at h1
        exact h1
      have htermImpl : ∀ v, (radius (t • y v) + 2) ^ 2 ≤ ((t : ℝ) * (ν + 3 * e + 2)) ^ 2 := fun v => by
        rw [hsmulImpl]
        have h0 : 0 ≤ radius (y v) := dist_nonneg
        have h1 := sqrtLog_7 v
        have h2 : (t : ℝ) * radius (y v) ≤ t * (ν + 3 * e + δ) := mul_le_mul_of_nonneg_left h1 t.2
        have h3 : (t : ℝ) * δ ≤ t * (1 / 2) := mul_le_mul_of_nonneg_left hδ1 t.2
        have h4 : (0 : ℝ) ≤ t * radius (y v) := mul_nonneg t.2 h0
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      have hsum2 : ∑ v : Fin 3, (radius ((fun v => t • y v) v) + 2) ^ 2 ≤ 3 * ((t : ℝ) * (ν + 3 * e + 2)) ^ 2 := by
        simp only [Fin.sum_univ_three]; linarith [htermImpl 0, htermImpl 1, htermImpl 2]
      have hMulEqBy_95 : (2 : ℝ) ≤ t * R := by
        have := mul_le_mul ht2Impl hR1 (by norm_num) (by positivity : (0 : ℝ) ≤ t); linarith
      have differentiableOnEqExp : Real.log (2 * ((t : ℝ) * R + 3)) ≤ 2 * Real.log (2 * t * R) := by
        have h1 := Real.log_pow (2 * (t : ℝ) * R) 2
        push_cast at h1
        rw [← h1]
        apply Real.log_le_log (by positivity)
        have hq := mul_le_mul_of_nonneg_right hMulEqBy_95 (by linarith : (0 : ℝ) ≤ t * R)
        linarith
      have hLogNonneg : 0 ≤ Real.log (2 * ((t : ℝ) * R + 3)) := Real.log_nonneg (by linarith)
      have hlinImpl : ((t : ℝ) * R + 3) * Real.log (2 * ((t : ℝ) * R + 3)) ≤ (4 * t * R) * (2 * Real.log (2 * t * R)) :=
        mul_le_mul (by linarith) differentiableOnEqExp hLogNonneg (by positivity)
      have hRangeEqInfinitePlace : ∑ _v : Fin 3, (t : ℝ) * B = 3 * (t * B) := by simp only [Fin.sum_univ_three]; ring
      rw [hRangeEqInfinitePlace]
      have hA := mul_le_mul_of_nonneg_left hsum2 hAddNonneg_3
      have hA' := mul_le_mul_of_nonneg_left hlinImpl hAddNonneg_3
      have hstepImpl : (t' : ℝ) * (3 * (t * B) + subgroupEquiv_3 * ∑ v : Fin 3, (radius ((fun v => t • y v) v) + 2) ^ 2 +
          subgroupEquiv_3 * ((t : ℝ) * R + 3) * Real.log (2 * ((t : ℝ) * R + 3))) ≤
          (t' : ℝ) * (3 * (t * B) + subgroupEquiv_3 * (3 * ((t : ℝ) * (ν + 3 * e + 2)) ^ 2) +
            subgroupEquiv_3 * ((4 * t * R) * (2 * Real.log (2 * t * R)))) := by
        apply mul_le_mul_of_nonneg_left _ t'.2
        linarith
      have heq : (t' : ℝ) * (3 * (t * B) + subgroupEquiv_3 * (3 * ((t : ℝ) * (ν + 3 * e + 2)) ^ 2) +
            subgroupEquiv_3 * ((4 * t * R) * (2 * Real.log (2 * t * R)))) =
          B + subgroupEquiv_3 * (t * (ν + 3 * e + 2) ^ 2) + 8 / 3 * subgroupEquiv_3 * (R * Real.log (2 * t * R)) := by
        have e2 : (t' : ℝ) * (3 * (t * B) + subgroupEquiv_3 * (3 * ((t : ℝ) * (ν + 3 * e + 2)) ^ 2) +
            subgroupEquiv_3 * ((4 * t * R) * (2 * Real.log (2 * t * R)))) = 3 * ((t' : ℝ) * t) * B +
            3 * ((t' : ℝ) * t) * (subgroupEquiv_3 * (t * (ν + 3 * e + 2) ^ 2)) + 8 * ((t' : ℝ) * t) * (subgroupEquiv_3 * (R * Real.log (2 * t * R))) := by
          ring
        rw [e2, htt']; ring
      have e4 : 2 * h * R / c₀ = 2 * t * R := by rw [htrImpl]; ring
      rw [e4, ← htrImpl]
      have logInProof_152 : 0 ≤ Real.log (2 * (t : ℝ) * R) := Real.log_nonneg (by linarith)
      have hc1 := mul_le_mul_of_nonneg_right hSubgroupEquivIdentity_2 (mul_nonneg t.2 hClosedBallMembership)
      have hc2Impl := mul_le_mul_of_nonneg_right hSubgroupEquivIdentity (mul_nonneg (by linarith : (0 : ℝ) ≤ R) logInProof_152)
      beta_reduce at hstepImpl
      have hfin : B + subgroupEquiv_3 * ((t : ℝ) * (ν + 3 * e + 2) ^ 2) + 8 / 3 * subgroupEquiv_3 * (R * Real.log (2 * t * R)) ≤
          B + subringMvPolynomial_2 * ((t : ℝ) * (ν + 3 * e + 2) ^ 2 + R * Real.log (2 * t * R)) := by
        have hOneLeC_3 : subgroupEquiv_3 * ((t : ℝ) * (ν + 3 * e + 2) ^ 2) ≤ subringMvPolynomial_2 * ((t : ℝ) * (ν + 3 * e + 2) ^ 2) := hc1
        have hC2NeNonZeroDivisors : 8 / 3 * subgroupEquiv_3 * (R * Real.log (2 * (t : ℝ) * R)) ≤ subringMvPolynomial_2 * (R * Real.log (2 * (t : ℝ) * R)) := hc2Impl
        linarith only [hOneLeC_3, hC2NeNonZeroDivisors]
      exact (hstepImpl.trans_eq heq).trans hfin
  · intro E hE
    choose g hg0 hgs hgm using fun v : Fin 3 => hyCImpl v E hE
    have hS0 : (0 : ℝ) < S := by linarith
    have hMulEqBy_159 : 100 * S ≤ h := by
      have : S ^ 2 ≤ S ^ 12 := pow_le_pow_right₀ hS1 (by norm_num)
      have h2 := mul_le_mul_of_nonneg_right hSBound_3 hS0.le
      linarith
    have hMulEqBy_66 : 7 * (t' : ℝ) ≤ 1 / S := by
      rw [hRangeIffPow]
      have hcSImpl := mul_le_mul_of_nonneg_right hHtt_5 hS0.le
      calc 7 * (c₀ / (3 * h)) = 7 * c₀ / (3 * h) := by ring
        _ ≤ 1 / S := by
          rw [div_le_div_iff₀ (by positivity) hS0]; linarith
    have hPowEqBy_736 : (G ^ 3)⁻¹ ≤ S⁻¹ ^ 11 := by
      rw [inv_pow]
      apply inv_anti₀ (by positivity)
      calc S ^ 11 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
        _ ≤ G := hSLeSubmoduleCompletion
        _ ≤ G ^ 3 := le_self_pow₀ hG1Impl (by norm_num)
    have hPowEqInvLeOneOfOneLe_3 : (G ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    refine ⟨fun P => (1 / 3) * (g 0 P + g 1 P + g 2 P) + 7 * (t' : ℝ), fun P =>
      add_nonneg (mul_nonneg (by norm_num) (add_nonneg (add_nonneg (hg0 0 P) (hg0 1 P)) (hg0 2 P)))
        (by positivity), ?_, ?_⟩
    · have hsplit : ∑ P ∈ ω.S, ω.w P * ((1 / 3) * (g 0 P + g 1 P + g 2 P) + 7 * (t' : ℝ)) =
          (1 / 3) * (∑ P ∈ ω.S, ω.w P * g 0 P) + (1 / 3) * (∑ P ∈ ω.S, ω.w P * g 1 P) +
          (1 / 3) * (∑ P ∈ ω.S, ω.w P * g 2 P) + 7 * (t' : ℝ) * ∑ P ∈ ω.S, ω.w P := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun P _ => by ring
      refine (le_of_eq hsplit).trans ?_
      rw [ω.expLeAdd]
      linarith [hgs 0, hgs 1, hgs 2]
    · refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω hDepGtIdentity (hgm 0))
        (hgm 1)) (hgm 2)) (by linarith) ?_
      rintro P hP ⟨⟨⟨hQ, hAevalGtElim⟩, hQ1Impl⟩, hQ2Impl⟩
      beta_reduce
      have hP' : P ∈ w.submoduleAddSubmonoid := hIn hP
      have hHPdefIdentity := scaleInProof_5 P hP
      have hmxImpl := le_max_right C₁ (4 * subgroupEquiv_3 + 1)
      have hLeMaxLeftIdentity_6 := le_max_left C₁ (4 * subgroupEquiv_3 + 1)
      have hHtt_3 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by linarith
      have naturalInProof_35 : 7 ≤ (P : ℕ) := by exact_mod_cast hHtt_3
      have hHtt_2 : C₁ ≤ ((P : ℕ) : ℝ) := by linarith
      have hU : IsUniformLocal (fun o i => E P i o) := by convert (hE P hP).1
      have hrp := asIdealInProof_4 P hP
      have hb : ∀ β : Fin N × Fin k × Fin M, MeasurableCondition n (matrixOfApply f h η β) := fun β => MeasureTheoryBigOperatorsTheory.measurableCondition_29 hIcoInclusion β
      have hc : ∀ β : Fin N × Fin k × Fin M, MeasurableCondition n (matrixOfApply_2 (n := k) f h η β.1) :=
        fun β => MeasureTheoryBigOperatorsTheory.measurableCondition_26 hIcoInclusion β.1
      have hbs : ∀ (β : Fin N × Fin k × Fin M) j μ, matrixOfApply f h η β j μ ≠ 0 →
          μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange (P : ℕ) ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * (a : ℝ) :=
        fun β j μ hNeInProof => MeasureTheoryBigOperatorsTheory.logPos_14 w.fueterPolyaConjectureStatement hIcoInclusion hP β j μ hNeInProof
      have hMulIdentity_422 : ∀ (β : Fin N × Fin k × Fin M) j μ, matrixOfApply f h η β j μ ≠ 0 → 0 ≤ μ ∧ μ ≤ 2 * (a : ℝ) :=
        fun β j μ hNeInProof => by
          obtain ⟨-, h1, h2⟩ := hbs β j μ hNeInProof
          rw [completionEqZero] at h1 h2 ⊢
          exact ⟨by linarith, by linarith⟩
      let T : Fin 3 → (w.A.res P).M.F := fun v => resInProof_7 w P n (fun β i => c₀ • artinLSeries (n := k) f h η r β i)
        (fun _ => ((((v.val + 1 : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n))) (E P)
      have hst : ∀ (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)), MeasurableCondition n (c₀ • artinLSeries (n := k) f h η r β i) :=
        fun β i => MeasureTheoryBigOperatorsTheory.measurableCondition_11 (MeasureTheoryBigOperatorsTheory.measurableCondition_15 (hb β) (hc β) i) c₀
      have hPrimesEqBy : ∀ (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)),
          MeasurableCondition n ((a • artinLSeries_2 r (matrixOfApply f h η β) (matrixOfApply_2 (n := k) f h η β.1)) i) :=
        fun β i => MeasureTheoryBigOperatorsTheory.measurableCondition_11 (MeasureTheoryBigOperatorsTheory.measurableCondition_15 (hb β) (hc β) i) a
      have hT' : ∀ v : Fin 3, resInProof_7 w P n (fun β i => (a • artinLSeries_2 r (matrixOfApply f h η β) (matrixOfApply_2 (n := k) f h η β.1)) i)
          (fun _ => ((((v.val + 1 : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n))) (E P) = t • T v := by
        intro v
        rw [show t • T v = resInProof_7 w P n (fun β i => t • (c₀ • artinLSeries (n := k) f h η r β i))
            (fun _ => ((((v.val + 1 : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n))) (E P) from
          (MeasureTheoryBigOperatorsTheory.derivationUnfoldGt w P naturalInProof_35 n (fun β i => c₀ • artinLSeries (n := k) f h η r β i) hst t _ (E P) (by convert hU)).symm]
        congr 1
        funext β i
        rw [← hMulEqNNReal_4, mul_smul]
        rfl
      let nd : Fin 3 → OnePoint (AlgebraicClosureZMod P) := fun v => ((((v.val + 1 : ℕ) : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))
      have hnd : Function.Injective nd := NatCastEqNatCastHvvTheory.injectiveGtOnePoint (P : ℕ) (by omega)
      have hHPIdentity_3 : ∀ v, w.ι P hP' (existsIsUnitFactorial v 0 0) * (BinaryForms.homogeneousCoords (nd v)).1 + w.ι P hP' (existsIsUnitFactorial v 0 1) * (BinaryForms.homogeneousCoords (nd v)).2 = 0 := by
        intro v
        simp [existsIsUnitFactorial, NatCastEqNatCastHvvTheory.matrixInProof_13, nd, BinaryForms.homogeneousCoords, map_intCast]
      let s : OnePoint (AlgebraicClosureZMod P) := ((((w.fractionRingAlgebraMap P n (τ • ϖ)).val : ℕ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))
      have hs : s ∉ Set.range nd := by
        rintro ⟨v, hvImpl⟩
        have h1 : (((v.val + 1 : ℕ) : ℤ) : AlgebraicClosureZMod P) = (((w.fractionRingAlgebraMap P n (τ • ϖ)).val : ℕ) : AlgebraicClosureZMod P) :=
          OnePoint.coe_injective hvImpl
        rw [← MeasureTheoryBigOperatorsTheory.neZeroPowNeZeroEq w hP' hn1] at h1
        have hvl := v.isLt
        exact hC₁ w P hP' hHtt_2 τ ((v.val + 1 : ℕ) : ℤ) (by omega) (by omega) h1.symm
      have hptImpl : (BinaryForms.homogeneousCoords s).1 = (BinaryForms.homogeneousCoords s).2 * w.ι P hP' (τ • ϖ) := by
        have e1 : BinaryForms.homogeneousCoords s = ((((w.fractionRingAlgebraMap P n (τ • ϖ)).val : ℕ) : AlgebraicClosureZMod P), 1) := by simp [s, BinaryForms.homogeneousCoords]
        rw [e1, MeasureTheoryBigOperatorsTheory.neZeroPowNeZeroEq w hP' hn1, one_mul]
      let z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F := fun p =>
        if p = nd 0 then t • T 0 else if p = nd 1 then t • T 1 else t • T 2
      have hzvImpl : ∀ v, z (nd v) = t • T v := by
        intro v
        simp only [z]
        split_ifs with h0 h1
        · rw [hnd h0]
        · rw [hnd h1]
        · revert h0 h1
          fin_cases v
          exacts [fun h0 _ => (h0 rfl).elim, fun _ h1 => (h1 rfl).elim, fun _ _ => rfl]
      have hZModEqValuationSubring := MeasureTheoryBigOperatorsTheory.univEqRes w P naturalInProof_35 hn1 hrp (E P) (by convert hU) hBMembershipEqLtOfLtOfLe (fun β => matrixOfApply f h η β)
        (fun β => matrixOfApply_2 (n := k) f h η β.1) hb hc (fun β j μ => MeasureTheoryBigOperatorsTheory.unfoldMatrixEq_2 f h η β j μ) hbs
        (fun β j μ => MeasureTheoryBigOperatorsTheory.isLtSumApply hIcoInclusion β j μ) z (fun v => (hzvImpl v).trans (hT' v).symm)
        (w.fractionRingAlgebraMap P n (τ • ϖ))
      have hH : frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s = resInProof_7 w P n
          (fun β i => ((3 * a) • matrixZModToNNReal r (a : ℝ) (matrixOfApply f h η β) (matrixOfApply_2 (n := k) f h η β.1)) i)
          (fun _ => w.fractionRingAlgebraMap P n (τ • ϖ)) (E P) := hZModEqValuationSubring
      have hCardEqBy_10 : ∀ (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)),
          MeasurableCondition n (((3 * a) • matrixZModToNNReal r (a : ℝ) (matrixOfApply f h η β) (matrixOfApply_2 (n := k) f h η β.1)) i) :=
        fun β i => MeasureTheoryBigOperatorsTheory.measurableCondition_11 (MeasureTheoryBigOperatorsTheory.measurableCondition_36 hLtOfLtOfLeIdentity_3 (hb β) (hc β) (hMulIdentity_422 β) i) (3 * a)
      have hTargetEqMapSource : resInProof_7 w P n (fun β i => c₀ • artinLSeries_7 (n := k) f h η r h β i) (fun _ => w.fractionRingAlgebraMap P n (τ • ϖ)) (E P) =
          t' • resInProof_7 w P n (fun β i => ((3 * a) • matrixZModToNNReal r (a : ℝ) (matrixOfApply f h η β) (matrixOfApply_2 (n := k) f h η β.1)) i)
            (fun _ => w.fractionRingAlgebraMap P n (τ • ϖ)) (E P) := by
        rw [← MeasureTheoryBigOperatorsTheory.derivationUnfoldGt w P naturalInProof_35 n
          (fun β i => ((3 * a) • matrixZModToNNReal r (a : ℝ) (matrixOfApply f h η β) (matrixOfApply_2 (n := k) f h η β.1)) i) hCardEqBy_10 t' _ (E P) (by convert hU)]
        congr 1
        funext β i
        rw [← hMulEqNNReal_3, mul_smul]
        rfl
      have hm : ∀ v, (z (nd v)).firstMoment = 0 := fun v => by
        rw [hzvImpl v, ← hT' v]
        exact MeasureTheoryBigOperatorsTheory.valueEqZero_805 w P naturalInProof_35 n _ hPrimesEqBy _ (E P) (by convert hU)
      have hRangeNotMem : ∀ v, dist (w.polynomialIdentity P (t • y v)) (z (nd v)) = (t : ℝ) * dist (w.polynomialIdentity P (y v)) (T v) := fun v => by
        rw [hzvImpl v, w.polynomialIdentityEqResidue, MeasureTheoryBigOperatorsTheory.distIdentity_41]
      have hQx := hQ hP' nd hnd hHPIdentity_3 s hs hptImpl z
      beta_reduce at hQx
      simp only [Fin.sum_univ_three, hm, add_zero, abs_zero, hRangeNotMem] at hQx
      have hD : dist (w.polynomialIdentity P x) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
          (t : ℝ) * (g 0 P + δ) + t * (g 1 P + δ) + t * (g 2 P + δ) + 6 + (G ^ 3)⁻¹ := by
        have e0 := mul_le_mul_of_nonneg_left hAevalGtElim (NNReal.coe_nonneg t)
        have e1 := mul_le_mul_of_nonneg_left hQ1Impl (NNReal.coe_nonneg t)
        have e2 := mul_le_mul_of_nonneg_left hQ2Impl (NNReal.coe_nonneg t)
        push_cast at hQx
        linarith
      rw [hTargetEqMapSource, w.polynomialIdentityEqResidue, MeasureTheoryBigOperatorsTheory.distIdentity_41, ← hH]
      have h1 := mul_le_mul_of_nonneg_left hD (NNReal.coe_nonneg t')
      have e : (t' : ℝ) * ((t : ℝ) * (g 0 P + δ) + t * (g 1 P + δ) + t * (g 2 P + δ) + 6 + (G ^ 3)⁻¹) =
          ((t' : ℝ) * t) * (g 0 P + g 1 P + g 2 P) + 3 * ((t' : ℝ) * t) * δ + 6 * t' + t' * (G ^ 3)⁻¹ := by ring
      rw [e, htt'] at h1
      have h2 : (t' : ℝ) * (G ^ 3)⁻¹ ≤ t' := mul_le_of_le_one_right (NNReal.coe_nonneg t') hPowEqInvLeOneOfOneLe_3
      have h3 : (0 : ℝ) ≤ S⁻¹ ^ 11 := by positivity
      linarith

end ArtinLSeries.GaloisConjugateShifts

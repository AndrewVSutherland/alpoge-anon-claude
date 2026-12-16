module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.NeZeroLeLog5
public import P.EntropyEstimates.ScaleWindowEstimates.NeZeroLeLog
public import P.EntropyEstimates.ScaleWindowEstimates.ExpMulPos
public import P.EntropyEstimates.ShiftedEntropyInequality.PadicAlgClMono
public import P.ResidueBoxFamilies.FamilyOperations.BoxMatrixEq
public import P.ResidueBoxFamilies.BoxPlaceSplittings.Small

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.RLeRpowNegOneTheory

theorem powBoundInProof_1714 {T x : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hx : 1 / 1000 ≤ x) : 400 ≤ T ^ x := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h1 : T ^ (1 / 1000 : ℝ) ≤ T ^ x := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof hx
  have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 1000 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have h3 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h3] at h2
  linarith

theorem powBoundInProof_1548 {T Θ e b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ) (hPowLeT : Θ ^ 6000 ≤ T)
    (he0 : 0 ≤ e) (he : e ≤ T ^ (-20 : ℝ)) (hb0Impl : 0 ≤ b)
    (hb : b ^ 2 ≤ Θ ^ 8 + Θ * (Θ + 1) * T ^ (1 / 1000 : ℝ) + 2) :
    T ^ (-((1 / 3 : ℝ) ^ 5)) * (2 * b + 3) + Θ * (Θ + 1) * (100 * e * T) ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hT0Impl : (0 : ℝ) < T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hGenEqBy : ∀ k : ℕ, (T ^ (1 / 6000 : ℝ)) ^ k = T ^ ((k : ℝ) / 6000) := by
    intro k
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    congr 1
    ring
  set u := T ^ (1 / 6000 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hT0Impl _
  have hMulLeU : Θ ≤ u := by
    have h := Real.rpow_le_rpow (by positivity) hPowLeT (by norm_num : (0 : ℝ) ≤ 1 / 6000)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      show ((6000 : ℕ) : ℝ) * (1 / 6000) = 1 by norm_num, Real.rpow_one] at h
  have hOneDivIdentity_2 : 100 ≤ u := le_trans hΘ hMulLeU
  have h6Impl : T ^ (1 / 1000 : ℝ) = u ^ 6 := by
    rw [hGenEqBy]
    norm_num
  have a1 : Θ ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by linarith) hMulLeU 8
  have a2 : Θ * (Θ + 1) ≤ 2 * u ^ 2 := by nlinarith
  have a3 : Θ * (Θ + 1) * u ^ 6 ≤ 2 * u ^ 8 := by
    have := mul_le_mul_of_nonneg_right a2 (by positivity : (0 : ℝ) ≤ u ^ 6)
    calc Θ * (Θ + 1) * u ^ 6 ≤ 2 * u ^ 2 * u ^ 6 := this
      _ = 2 * u ^ 8 := by ring
  have a4Impl : (100 : ℝ) ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by norm_num) hOneDivIdentity_2 8
  have hb' : b ^ 2 ≤ (2 * u ^ 4) ^ 2 := by
    rw [h6Impl] at hb
    nlinarith
  have hb2 : b ≤ 2 * u ^ 4 := (pow_le_pow_iff_left₀ hb0Impl (by positivity) (by norm_num)).1 hb'
  have ackBound_2 : (100 : ℝ) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hOneDivIdentity_2 4
  have coeffInProof_53 : 2 * b + 3 ≤ u ^ 5 := by
    have : u ^ 5 = u * u ^ 4 := by ring
    rw [this]
    nlinarith
  have h5 : u ^ 5 = T ^ ((5 : ℝ) / 6000) := by
    rw [hGenEqBy]
    norm_num
  have e5 : -((1 / 3 : ℝ) ^ 5) = -(1 / 243) := by norm_num
  have e6 : -((1 / 3 : ℝ) ^ 6) = -(1 / 729) := by norm_num
  rw [e5, e6]
  have t1 : T ^ (-(1 / 243) : ℝ) * (2 * b + 3) ≤ T ^ (-(1 / 729) : ℝ) / 400 := by
    have hsplit : T ^ (-(1 / 729) : ℝ) = T ^ (-(1 / 243) + 5 / 6000 : ℝ) * T ^ ((2 / 729 - 1 / 1200) : ℝ) := by
      rw [← Real.rpow_add hT0Impl]
      congr 1
      ring
    have hPowEqLeTrans_16 : 400 ≤ T ^ ((2 / 729 - 1 / 1200) : ℝ) := powBoundInProof_1714 hT (by norm_num)
    have hpos : 0 ≤ T ^ (-(1 / 243) + 5 / 6000 : ℝ) := (Real.rpow_pos_of_pos hT0Impl _).le
    calc T ^ (-(1 / 243) : ℝ) * (2 * b + 3) ≤ T ^ (-(1 / 243) : ℝ) * u ^ 5 :=
          mul_le_mul_of_nonneg_left coeffInProof_53 (Real.rpow_pos_of_pos hT0Impl _).le
      _ = T ^ (-(1 / 243) + 5 / 6000 : ℝ) := by rw [h5, ← Real.rpow_add hT0Impl]
      _ ≤ T ^ (-(1 / 729) : ℝ) / 400 := by
          rw [hsplit, le_div_iff₀ (by norm_num)]
          nlinarith
  have t2 : Θ * (Θ + 1) * (100 * e * T) ≤ T ^ (-(1 / 729) : ℝ) / 2 := by
    have hu2 : u ^ 2 ≤ T := by
      rw [hGenEqBy]
      calc T ^ ((2 : ℕ) / 6000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
        _ = T := Real.rpow_one T
    have hExpIdentity_2 : e * T ^ 3 ≤ 1 := by
      have h1 : T ^ (-20 : ℝ) ≤ T ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      have h2 : T ^ (-3 : ℝ) * T ^ 3 = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hT0Impl]
        norm_num
      have h3 : e * T ^ 3 ≤ T ^ (-3 : ℝ) * T ^ 3 :=
        mul_le_mul_of_nonneg_right (he.trans h1) (by positivity)
      linarith
    have hsplit : T ^ (-(1 / 729) : ℝ) = T ^ (-1 : ℝ) * T ^ ((728 / 729) : ℝ) := by
      rw [← Real.rpow_add hT0Impl]
      congr 1
      ring
    have hPowEqLeTrans_16 : 400 ≤ T ^ ((728 / 729) : ℝ) := powBoundInProof_1714 hT (by norm_num)
    have hinv : T ^ (-1 : ℝ) * T = 1 := by
      rw [Real.rpow_neg_one]
      exact inv_mul_cancel₀ hT0Impl.ne'
    have hm1 : 0 ≤ T ^ (-1 : ℝ) := (Real.rpow_pos_of_pos hT0Impl _).le
    have k1Impl : Θ * (Θ + 1) * (100 * e * T) ≤ 2 * T * (100 * e * T) :=
      mul_le_mul_of_nonneg_right (a2.trans (by linarith)) (by positivity)
    have k2Impl : 2 * T * (100 * e * T) * T = 200 * (e * T ^ 3) := by ring
    have k3 : 2 * T * (100 * e * T) ≤ 200 * T ^ (-1 : ℝ) := by
      have : 2 * T * (100 * e * T) * T ≤ 200 * T ^ (-1 : ℝ) * T := by
        rw [k2Impl, mul_assoc, hinv]
        linarith
      exact le_of_mul_le_mul_right this hT0Impl
    calc Θ * (Θ + 1) * (100 * e * T) ≤ 200 * T ^ (-1 : ℝ) := k1Impl.trans k3
      _ ≤ T ^ (-(1 / 729) : ℝ) / 2 := by
          rw [hsplit]
          have := mul_le_mul_of_nonneg_left hPowEqLeTrans_16 hm1
          linarith
  have hpos : 0 ≤ T ^ (-(1 / 729) : ℝ) := (Real.rpow_pos_of_pos hT0Impl _).le
  calc _ ≤ T ^ (-(1 / 729) : ℝ) / 400 + T ^ (-(1 / 729) : ℝ) / 2 := add_le_add t1 t2
    _ ≤ _ := by linarith

end ArtinLSeries.Filter.RLeRpowNegOneTheory

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

theorem neZeroLeLog_19 (hH : NeZeroMeasurableConditionCondition) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), 𝓔.Nonempty → Function.Injective (matrixInProof_47 𝓔 N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, qInProof * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q α.2) (icoIndicator_2 g i₀ kl hMap α),
      |FamilyOperations.submoduleInProof_46 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) ^ 2 -
          ∑ α : matrixInProof_2 κ m, rangeIoi sc.n (icoIndicator_2 g i₀ kl hMap α) (icoIndicator_2 g i₀ kl hMap α)| ≤ ResidueFamilyEstimates.oneInProof sc 6 := by
  classical
  obtain ⟨CsImpl, cs, hs⟩ := neZeroLeLog_3 hH
  obtain ⟨subringMvPolynomial_2, cf, hf⟩ := RLeRpowNegOneTheory.neZeroLeLog_11 hH
  refine ⟨CsImpl + subringMvPolynomial_2, cs + cf + 6000, ?_⟩
  intro w sc g hE ε Θ r κ m N inlInr ϖ i₀ kl hMap hS 𝓔 hNeInProof hinj qInProof hToRingEquivEqBy hLogLePow_15 Q hAevalGtElim hQ1Impl hQ2Impl J
  have hSMembership_2 := hS.mono (C' := CsImpl) (c' := cs) (by omega) (by omega)
  have hSfLeMul := hS.mono (C' := subringMvPolynomial_2) (c' := cf) (by omega) (by omega)
  have submoduleSpanInProof_53 := hE.mono (c' := cs) (by omega)
  have algebraMapInProof_166 := hE.mono (c' := cf) (by omega)
  have hQs : ∀ i, qInProof * sc.T ^ cs ≤ Q i := fun i => powLeQ_2 sc (Nat.cast_nonneg _) (by omega) (hQ1Impl i)
  have hQf : ∀ i, qInProof * sc.T ^ cf ≤ Q i := fun i => powLeQ_2 sc (Nat.cast_nonneg _) (by omega) (hQ1Impl i)
  obtain ⟨e0, he0⟩ := hNeInProof
  haveI : Nonempty (CoeffEvalCondition 𝓔 N) := ⟨(⟨e0, he0⟩, 0)⟩
  obtain ⟨U, hU, -⟩ := isRatLeSqrt (AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N) (AbsSubLeExpectEqSumDivCardTheory.locGtC ())
  set B' : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q := fun o => (U o).1 with submoduleInProof_707
  set X : MixedSampleSpace → CoeffEvalCondition 𝓔 N := fun o => (U o).2 with submoduleInProof_713
  have hBX : IsUniformLocal (pairVariables B' X) := hU
  have hB' : IsUniformLocal B' := (indepIff.1 hBX).1
  have hX : IsUniformLocal X := (indepIff.1 hBX).2.1
  have hind : Indep B' X := (indepIff.1 hBX).2.2
  set y := arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl with rpowPosOfPos_5
  set a := y.Y X with rpowPosOfPos_2
  set f := entropyFiltration w.A.toGaussianGeometry B' with rpowPosOfPos_4
  set submoduleInProof_39 : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q := fun o => zMod_19 1 (B' o) (X o) with submoduleZMod_156
  set b := (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y submoduleInProof_39 with famProductSubmodules_10
  have sqrtLog_7 : FamilyOperations.submoduleInProof_46 y = radius a := FamilyOperations.submoduleIdentity_5 y X hX
  have hordle : IsUniformLocal submoduleInProof_39 := FamilyOperations.comapGt zModToFun (pairVariables B' X) hBX
  have hMatrixIdentity_6 : conePairing a f = 0 :=
    ResidueFamilyEstimates.TilesHXTheory.matrixEqZero_43 hind.symm (matrixCondition_2 (y.mean X hX)) (y.fix X hX) (submoduleMatrix_3 hB'.1)
  have hDistGtToNNReal := hs w sc g submoduleSpanInProof_53 ε Θ r κ m N ϖ i₀ kl hMap hSMembership_2 𝓔 hinj qInProof hToRingEquivEqBy hLogLePow_15 Q hQs hQ2Impl J B' X hBX
  have submoduleZMod_126 := hf w sc g algebraMapInProof_166 ε Θ r κ m N ϖ i₀ kl hMap hSfLeMul 𝓔 hinj qInProof hToRingEquivEqBy hLogLePow_15 Q hQf hQ2Impl J B' X hBX
  have hBc := (iffCardSubmoduleIndep (E := fun α ω => submoduleInProof_39 ω α)).1 hordle
  have prodApply : ∀ α, (J α).Y (fun o => submoduleInProof_39 o α) ∈ submoduleMatrix_14 w.A (fun o => submoduleInProof_39 o α) :=
    fun α => ⟨(J α).fix _ (hBc.1 α), (J α).mean _ (hBc.1 α)⟩
  have P : radius b ^ 2 = ∑ α, radius ((J α).Y fun o => submoduleInProof_39 o α) ^ 2 := by
    rw [← matrixEqPow]
    simp only [← matrixEqPow]
    exact ResidueFamilyEstimates.InvLeInvMulLtMulTheory.matrixIdentity_82 hBc.2 prodApply prodApply
  have coefficientNormInProof_3 : (10 : ℝ) ^ 5000 ≤ sc.T := hE.subfieldIdentity_2.1
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) coefficientNormInProof_3
  have hΘ := hS.leTransLe
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.hMLeR) hS.r_le
  have realInProof_62 : (κ * (m + 1) : ℝ) ≤ Θ * (Θ + 1) :=
    mul_le_mul hS.realInProof_6 (by linarith) (by positivity) (by linarith)
  have hEBound : 0 ≤ 100 * sc.e * sc.T := mul_nonneg (mul_nonneg (by norm_num) sc.valuePos.le) hT0Impl.le
  set G := ∑ α : matrixInProof_2 κ m, rangeIoi sc.n (icoIndicator_2 g i₀ kl hMap α) (icoIndicator_2 g i₀ kl hMap α) with matrixOfApply_12
  have hNatDegreeIdentity_19 : |radius b ^ 2 - G| ≤ Θ * (Θ + 1) * (100 * sc.e * sc.T) := by
    rw [P, matrixOfApply_12, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun α _ => (J α).rangeIoiLeMul w (hBc.1 α)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_le_mul_of_nonneg_right realInProof_62 hEBound
  have hPowEqSubfieldIdentity : radius b ≤ Θ ^ 4 := RpowLeRpowRLeTheory.famProductSubmodules_2 hE.subfieldIdentity_2 hS J submoduleInProof_39 hordle
  have hf2 : radius f ^ 2 ≤ Θ * (Θ + 1) * sc.T ^ (1 / 1000 : ℝ) := by
    have h1 := radius_sq_entropyFiltration_eq_entropy (W := w.A.toGaussianGeometry) hB'.1
    rw [IsUniformLocal.H hB', Fintype.card_pi] at h1
    simp only [ZMod.card] at h1
    rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α.2))] at h1
    rw [h1]
    have ht : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hT0Impl.le _
    calc ∑ α : matrixInProof_2 κ m, Real.log (Q α.2) ≤ ∑ _α : matrixInProof_2 κ m, sc.T ^ (1 / 1000 : ℝ) / 2 :=
          Finset.sum_le_sum fun α _ => hQ2Impl α.2
      _ = (κ * (m + 1) : ℝ) * (sc.T ^ (1 / 1000 : ℝ) / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring
      _ ≤ Θ * (Θ + 1) * sc.T ^ (1 / 1000 : ℝ) := by
          have h2 := mul_le_mul_of_nonneg_right realInProof_62 ht
          have h3 : (0 : ℝ) ≤ κ * (m + 1) := by positivity
          nlinarith
  have hOneBoundIdentity_7 : ResidueFamilyEstimates.oneInProof sc 5 ≤ 1 := oneBound_59 sc 5
  have hValueNonnegIdentity_28 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := valueNonneg_13 sc 5
  have hA2 : radius (a ⊞₂ f) ^ 2 = radius a ^ 2 + radius f ^ 2 := by
    rw [powEqMatrix, hMatrixIdentity_6]
    ring
  have hB2 : radius (b ⊞₂ f) ^ 2 = radius b ^ 2 + radius f ^ 2 + 2 * conePairing b f := powEqMatrix b f
  have hd : |radius (a ⊞₂ f) - radius (b ⊞₂ f)| ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
    show |dist (a ⊞₂ f) 0 - dist (b ⊞₂ f) 0| ≤ ResidueFamilyEstimates.oneInProof sc 5
    exact (abs_dist_sub_le _ _ 0).trans hDistGtToNNReal
  set A := radius (a ⊞₂ f) with coeNonneg_2
  set MvPolynomialCardCondition_2 := radius (b ⊞₂ f) with rpowPosOfPos_6
  have hA0Impl : 0 ≤ A := valueNonneg _
  have hValueNonnegIdentity_16 : 0 ≤ MvPolynomialCardCondition_2 := valueNonneg _
  have hAB : |A ^ 2 - MvPolynomialCardCondition_2 ^ 2| ≤ ResidueFamilyEstimates.oneInProof sc 5 * (2 * MvPolynomialCardCondition_2 + 1) := by
    have h1 : A ^ 2 - MvPolynomialCardCondition_2 ^ 2 = (A - MvPolynomialCardCondition_2) * (A + MvPolynomialCardCondition_2) := by ring
    have hAle : A ≤ MvPolynomialCardCondition_2 + ResidueFamilyEstimates.oneInProof sc 5 := by linarith [(abs_le.1 hd).2]
    rw [h1, abs_mul, abs_of_nonneg (by linarith : 0 ≤ A + MvPolynomialCardCondition_2)]
    calc |A - MvPolynomialCardCondition_2| * (A + MvPolynomialCardCondition_2) ≤ ResidueFamilyEstimates.oneInProof sc 5 * (A + MvPolynomialCardCondition_2) := mul_le_mul_of_nonneg_right hd (by linarith)
      _ ≤ ResidueFamilyEstimates.oneInProof sc 5 * (2 * MvPolynomialCardCondition_2 + 1) := mul_le_mul_of_nonneg_left (by linarith) hValueNonnegIdentity_28
  have hPowEqBy_593 : MvPolynomialCardCondition_2 ^ 2 ≤ Θ ^ 8 + Θ * (Θ + 1) * sc.T ^ (1 / 1000 : ℝ) + 2 := by
    rw [hB2]
    have h1 : radius b ^ 2 ≤ Θ ^ 8 :=
      calc radius b ^ 2 ≤ (Θ ^ 4) ^ 2 := pow_le_pow_left₀ (valueNonneg b) hPowEqSubfieldIdentity 2
        _ = Θ ^ 8 := by ring
    have h2 : conePairing b f ≤ 1 := le_trans (le_abs_self _) (submoduleZMod_126.trans hOneBoundIdentity_7)
    linarith
  have hPowLeT : Θ ^ 6000 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega : 6000 ≤ cs + cf + 6000)) hS.hPowBound_7
  have hSumMemPowerset := RLeRpowNegOneTheory.powBoundInProof_1548 coefficientNormInProof_3 hΘ hPowLeT sc.valuePos.le hE.subfieldIdentity_2.2.2 hValueNonnegIdentity_16 hPowEqBy_593
  have key : radius a ^ 2 - G = (A ^ 2 - MvPolynomialCardCondition_2 ^ 2) + 2 * conePairing b f + (radius b ^ 2 - G) := by
    rw [hA2, hB2]
    ring
  rw [sqrtLog_7, key]
  have h3 := abs_add_three (A ^ 2 - MvPolynomialCardCondition_2 ^ 2) (2 * conePairing b f) (radius b ^ 2 - G)
  rw [abs_mul, abs_two] at h3
  have h4 : ResidueFamilyEstimates.oneInProof sc 6 = sc.T ^ (-((1 / 3 : ℝ) ^ 6)) := rfl
  have h5 : ResidueFamilyEstimates.oneInProof sc 5 = sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := rfl
  rw [h4]
  rw [h5] at hAB submoduleZMod_126
  nlinarith

end ArtinLSeries.Filter

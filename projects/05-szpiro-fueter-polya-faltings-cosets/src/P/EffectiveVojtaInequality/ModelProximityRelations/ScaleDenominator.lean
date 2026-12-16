import P.EffectiveVojtaInequality.ModelProximityRelations.MvPolynomial2
import P.EffectiveVojtaInequality.DegreeOneCharPStep.LogIdentity
import P.EffectiveVojtaInequality.DegreeOneTransfer.Arithmetic

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework MvPolynomial NumberField Module AbcStatement Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.V.DegreeOneTransfer MonotoneIterateOfLeMapQuotTheory
open Arithmetic.modularFormCard (varLocalHeight logDiscr)
open Fintype (card)

set_option maxHeartbeats 400000 in
open MvPowerSeriesCondition in
theorem scaleDenominator : EffectiveFormLiftCondition := by
  intro denominator G G' hGG' trueGt merge matrixCard input bGtTrueGt quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d
    g δ C0 r hW hn hpostInProof idealSpan_48 hsize hcov hδ hC0Impl hr
  classical
  have bGt := finrankFinrankPos
  have hG := hGG'.1
  have it : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => powBoundInProof_6 hG g h
  have hle : ∀ i, g ≤ G^[i] g := fun i => it (Nat.zero_le i)
  have hsucc : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have hMulBound_24 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hValueNonneg : 0 < δ := by by_contra! h; nlinarith
  have hr0 : 0 < r := by by_contra! h; nlinarith
  have h0 : ∀ x, x ≤ g → x ≤ G^[0] g := fun _ h => h
  have hnk : n * k ≤ G^[1] g :=
    (addLePow_21 hG (h0 n (by omega)) (h0 k (by omega)) (m := 1) (by norm_num)
      (by norm_num)).2
  have hAevalIdentity_6 : n * k + e + card ζ + card φ ≤ G^[2] g := by
    have := (addLePow_21 hG hnk (h0 (e + card ζ + card φ) (by omega)) (m := 2)
      (by norm_num) (by norm_num)).1
    omega
  obtain ⟨den, cof, num, hden, hValuedStrictBound, hnum, hpres⟩ :=
    matrixCard γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (G^[2] g) hW hAevalIdentity_6 (boundedDegree_34 (hle 2) hcov)
  rw [hsucc] at hden hValuedStrictBound hnum
  have hk' := input γ σ ν ζ φ 𝒜 n k e (G^[3] g) den cof num hn hW hpres
    (by have := hle 3; omega) (boundedDegree_34 (hle 3) hcov) hden hValuedStrictBound hnum
  rw [hsucc] at hk'
  obtain ⟨ElimZeroCondition, hCz⟩ : ∃ ElimZeroCondition : ℕ, ElimZeroCondition = G (2 * g) * (1 + card (Option (γ ⊕ (σ ⊕ ν))) * g) := ⟨_, rfl⟩
  have hPowEqBy_513 : ElimZeroCondition ≤ G^[4] g := by
    have h2g := (addLePow_21 hG (h0 g le_rfl) (h0 g le_rfl) (m := 1) (by norm_num)
      (by norm_num)).1
    have hG2Impl : G (2 * g) ≤ G^[2] g := by rw [← hsucc]; exact hG.1 (by omega)
    have hm : card (Option (γ ⊕ (σ ⊕ ν))) ≤ G^[1] g := by
      have := (addLePow_21 hG (h0 g le_rfl) (h0 1 hg1) (m := 1) (by norm_num)
        (by norm_num)).1
      simp only [Fintype.card_option, Fintype.card_sum]
      omega
    have hmgImpl := (addLePow_21 hG hm (h0 g le_rfl) (m := 2) (by norm_num) (by norm_num)).2
    have hHsucc_5 := (addLePow_21 hG (h0 1 hg1) hmgImpl (m := 3) (by norm_num) (by norm_num)).1
    rw [hCz]
    exact (addLePow_21 hG hG2Impl hHsucc_5 (m := 4) (by norm_num) (by norm_num)).2
  have hCardEqBy_15 : card ζ + card φ + d + n * k ≤ G^[4] g := by
    have := (addLePow_21 hG hnk (h0 (card ζ + card φ + d) (by omega)) (m := 2)
      (by norm_num) (by norm_num)).1
    have := it (show 2 ≤ 4 by norm_num)
    omega
  obtain ⟨matrixInProof_2, hMatrixMerge_2, hMatrixBound_9⟩ := merge ζ φ d (n * k) (G^[4] g) (ElimZeroCondition : ℝ) hCardEqBy_15 (by exact_mod_cast hPowEqBy_513)
  rw [hsucc] at hMatrixMerge_2
  obtain ⟨km, injRingHom⟩ : ∃ km : ℕ, km = G^[6] g := ⟨_, rfl⟩
  have hkk' : G^[4] g ≤ km := injRingHom ▸ it (by norm_num)
  have hkkImpl : k + 1 ≤ km := by
    have := (addLePow_21 hG (h0 k (by omega)) (h0 1 hg1) (m := 1) (by norm_num)
      (by norm_num)).1
    have := it (show 1 ≤ 6 by norm_num)
    omega
  have hHpost_2 : 0 < km := by omega
  have hMatrixIdentity_233 : matrixInProof_2 ≤ km := injRingHom ▸ hMatrixMerge_2.trans (it (by norm_num))
  have hCardEqBy_189 : 2 * d * card (σ ⊕ ν) * g ≤ km := by
    have h2InProof_3 := (addLePow_21 hG (h0 d (by omega)) (h0 d (by omega)) (m := 1) (by norm_num)
      (by norm_num)).1
    have hc := (addLePow_21 hG (show 2 * d ≤ G^[1] g by omega)
      (h0 (card (σ ⊕ ν)) (by rw [Fintype.card_sum]; omega)) (m := 2) (by norm_num) (by norm_num)).2
    have := (addLePow_21 hG hc (h0 g le_rfl) (m := 3) (by norm_num) (by norm_num)).2
    have := it (show 3 ≤ 6 by norm_num)
    omega
  have hCardEqBy_159 : d * card γ ≤ km := by
    have := (addLePow_21 hG (h0 d (by omega)) (h0 (card γ) (by omega)) (m := 1)
      (by norm_num) (by norm_num)).2
    have := it (show 1 ≤ 6 by norm_num)
    omega
  have hMulEqUnits_2 : 2 * g ≤ km := by
    have := (addLePow_21 hG (h0 g le_rfl) (h0 g le_rfl) (m := 1) (by norm_num)
      (by norm_num)).1
    have := it (show 1 ≤ 6 by norm_num)
    omega
  have hCard_6 : n + km + d + e + card (Option γ) + card (LeadInlCarrier (σ ⊕ ν) φ) +
      card (InrInlCarrier ζ φ) + card (Option σ) ≤ G^[7] g := by
    have toIntegerInProof : (g + 2) ^ 3 ≤ G^[1] g :=
      (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ g + 2)).trans (hG.2 g)
    have hCardEqMulLeMul : card φ * card ζ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    have hrestImpl : n + d + e + card (Option γ) + card (LeadInlCarrier (σ ⊕ ν) φ) + card (InrInlCarrier ζ φ) +
        card (Option σ) ≤ G^[1] g := by
      simp only [DegreeOneTransfer.LeadInlCarrier, DegreeOneTransfer.InrInlCarrier, Fintype.card_option, Fintype.card_sum,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      nlinarith
    have := (addLePow_21 hG (le_of_eq injRingHom) hrestImpl (m := 7) (by norm_num) (by norm_num)).1
    omega
  have hrM : 1 ≤ ((G^[7] g : ℕ) : ℝ) * r := by
    have : (g : ℝ) ≤ G^[7] g := by exact_mod_cast hle 7
    nlinarith
  obtain ⟨hZeroGe_6, primesInProof_24, hTrueGtDen⟩ := trueGt (Option γ) (LeadInlCarrier (σ ⊕ ν) φ) (InrInlCarrier ζ φ) (Option σ) den num
    LeadInlCarrier.isOfFinOrderEqValuationIdentity (.inr (.inr 0)) n km d e (G^[7] g) r hn hHpost_2 hCard_6
    (boundedDegree_8 (it (by norm_num)) hden) (fun l => boundedDegree_8 (it (by norm_num)) (hnum l)) hrM
  rw [hsucc] at primesInProof_24
  have hByIdentity_114 : 0 < hZeroGe_6 := by
    by_contra! h
    have : ((G^[8] g : ℕ) : ℝ) * hZeroGe_6 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have hPowEqHGG_2 : G^[99] g ≤ G' g := hGG'.2 g
  have hOneBound_58 : (2 * d * card γ + 1) * G^[8] g ≤ G' g := by
    have h1 : 2 * d * card γ + 1 ≤ G^[8] g := by
      have h2InProof_3 := (addLePow_21 hG (h0 d (by omega)) (h0 d (by omega)) (m := 1)
        (by norm_num) (by norm_num)).1
      have hc := (addLePow_21 hG (show 2 * d ≤ G^[1] g by omega) (h0 (card γ) (by omega))
        (m := 2) (by norm_num) (by norm_num)).2
      have := (addLePow_21 hG hc (h0 1 hg1) (m := 3) (by norm_num) (by norm_num)).1
      have := it (show 3 ≤ 8 by norm_num)
      omega
    exact ((addLePow_21 hG h1 le_rfl (m := 9) (by norm_num) (by norm_num)).2.trans
      (it (by norm_num))).trans hPowEqHGG_2
  have hPowEqInvMulCancel : g * (2 * (d + 1) * matrixInProof_2 + 1) ≤ G' g := by
    have h2InProof_3 := (addLePow_21 hG (h0 (d + 1) (by omega)) (h0 (d + 1) (by omega)) (m := 1)
      (by norm_num) (by norm_num)).1
    have hN := (addLePow_21 hG (show 2 * (d + 1) ≤ G^[1] g by omega) hMatrixMerge_2 (m := 6)
      (by norm_num) (by norm_num)).2
    have hN1 := (addLePow_21 hG hN (h0 1 hg1) (m := 7) (by norm_num) (by norm_num)).1
    exact ((addLePow_21 hG (h0 g le_rfl) hN1 (m := 8) (by norm_num) (by norm_num)).2.trans
      (it (by norm_num))).trans hPowEqHGG_2
  have hkN : (matrixInProof_2 : ℝ) ≤ km := by exact_mod_cast hMatrixIdentity_233
  have hDetNeZero : 2 * d * Fintype.card (σ ⊕ ν) * (g : ℝ) ≤ km := by exact_mod_cast hCardEqBy_189
  have hCardIdentity_21 : (d : ℝ) * Fintype.card γ ≤ km := by exact_mod_cast hCardEqBy_159
  have hHpost : (0 : ℝ) < km := by exact_mod_cast hHpost_2
  have hByIdentity_19 : 1 / (km : ℝ) ≤ δ / 2 := by
    have : (2 * g : ℝ) ≤ km := by exact_mod_cast hMulEqUnits_2
    rw [div_le_div_iff₀ hHpost two_pos]
    nlinarith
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
  refine ⟨ackBound_4, ?_, ?_⟩
  · have hCardEqBy_186 : ((G^[8] g : ℕ) : ℝ) * (2 * d * card γ + 1) ≤ G' g := by
      rw [mul_comm]; exact_mod_cast hOneBound_58
    have hMatrixIdentity_119 : (g : ℝ) * (2 * (d + 1) * matrixInProof_2 + 1) ≤ G' g := by exact_mod_cast hPowEqInvMulCancel
    have hOneBound_40 : (1 : ℝ) ≤ G' g := by exact_mod_cast hg1.trans ((hle 99).trans hPowEqHGG_2)
    have hMulZeroDistinct : (0 : ℝ) ≤ G' g := by linarith
    rw [kInProof, mul_min_of_nonneg _ _ hMulZeroDistinct, mul_min_of_nonneg _ _ hMulZeroDistinct, mul_one]
    refine le_min hOneBound_40 (le_min ?_ ?_)
    · rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
      calc (2 * d * card γ + 1 : ℝ) ≤ (2 * d * card γ + 1) * ((G^[8] g : ℕ) * hZeroGe_6) :=
            le_mul_of_one_le_right (by positivity) primesInProof_24
        _ = ((G^[8] g : ℕ) * (2 * d * card γ + 1)) * hZeroGe_6 := by ring
        _ ≤ G' g * hZeroGe_6 := mul_le_mul_of_nonneg_right hCardEqBy_186 hByIdentity_114.le
    · rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
      calc (2 * (d + 1) * matrixInProof_2 + 1 : ℝ) ≤ (2 * (d + 1) * matrixInProof_2 + 1) * (g * δ) :=
            le_mul_of_one_le_right (by positivity) hδ
        _ = (g * (2 * (d + 1) * matrixInProof_2 + 1)) * δ := by ring
        _ ≤ G' g * δ := mul_le_mul_of_nonneg_right hMatrixIdentity_119 hValueNonneg.le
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
  have hgJ : J ≤ g * J := le_mul_of_one_le_left hJ0Impl.le hMulBound_24
  have hcg : ∀ j, ht (c j) ≤ g * J := fun j =>
    ((hc j).trans (mul_le_of_le_one_left hJ0Impl.le hMinLeLeftIdentity_2)).trans hgJ
  have eqnCutSubIff : ∀ l, ht (t l) ≤ g * J := fun l =>
    (httImpl l).trans (mul_le_mul_of_nonneg_right hC0Impl hJ0Impl.le)
  have hMulEqMulLeMulOfNonnegRight_29 : ht ϑ ≤ g * J := hValuePos_4.trans (mul_le_mul_of_nonneg_right hC0Impl hJ0Impl.le)
  have hz : ∀ f i, ht (evalDerivation c t ϑ (𝒜.z f i) / derivationInProof_2 c t 𝒜.D) ≤ ElimZeroCondition * J := fun f i => by
    rw [hCz]; exact evalDerivationLeCard quot hJ1 hcov.1 (hcov.2.2.1 f i) hcg eqnCutSubIff hMulEqMulLeMulOfNonnegRight_29 hD
  have hLiftLeIdentity : ∀ f, evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D ≠ 0 ∧
      ht (evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) ≤ ElimZeroCondition * J := fun f => ⟨div_ne_zero (hβ f) hD,
    by rw [hCz]; exact evalDerivationLeCard quot hJ1 hcov.1 (hcov.2.2.2 f) hcg eqnCutSubIff hMulEqMulLeMulOfNonnegRight_29 hD⟩
  obtain ⟨SubfieldExplicitInequalities, pointSubmodule_2, hPointSubmoduleDenominator_2, hPointSubmoduleDenominator, hyc⟩ := denominator F γ c
  obtain ⟨PrimrecPredEncCondition, isSymmOneUnivIdentity, hDenominator_2, hDenominator, hytImpl⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (ackBound_4 * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, ackBound_4 * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * (g * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, g * J := Finset.sum_le_sum fun l _ => eqnCutSubIff l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hLogEqBy_39 : Real.log SubfieldExplicitInequalities ≤ d * (Fintype.card γ * (ackBound_4 * J)) := by
    rw [← hdR]; exact hPointSubmoduleDenominator.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have hSubfieldIdentity_2 : ∀ g, varLocalHeight (pointSubmodule_2 g) ≤ 2 * d * (Fintype.card γ * (ackBound_4 * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have hLogEqBy_46 : Real.log PrimrecPredEncCondition ≤ d * (Fintype.card (σ ⊕ ν) * (g * J)) := by
    rw [← hdR]; exact hDenominator.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have hCardIdentity_34 : ∀ l, varLocalHeight (isSymmOneUnivIdentity l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * (g * J)) := fun l => by
    rw [← hdR]; exact (hytImpl l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have hLogIdentity_51 : varLocalHeight (SubfieldExplicitInequalities : 𝓞 F) = Real.log SubfieldExplicitInequalities := by
    rw [← logIdentity_3 SubfieldExplicitInequalities hPointSubmoduleDenominator_2, ← hBGtIdentity_3]; norm_cast
  have hLogIdentity_58 : varLocalHeight (PrimrecPredEncCondition : 𝓞 F) = Real.log PrimrecPredEncCondition := by
    rw [← logIdentity_3 PrimrecPredEncCondition hDenominator_2, ← hBGtIdentity_3]; norm_cast
  have hCardEqBy_35 : 2 * d * (Fintype.card (σ ⊕ ν) * (g * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right hDetNeZero hJ0Impl.le
    linarith
  obtain ⟨nn, ww, matrixInProof_43, gg, U, M, μ, hSubPos, hMatrixHnorm_2, hLe_49, hyg, hNormEqLtOfLeOfLt_4, hMatrixHnorm, hU0Impl, hMem_28, hM0Impl, hValuePos_36, formHeightInProof_9, hS0, hidImpl,
      hnorm⟩ :=
    hMatrixBound_9 F hd J (fun f i => evalDerivation c t ϑ (𝒜.z f i) / derivationInProof_2 c t 𝒜.D)
      (fun f => evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) a b hMulLeOfLeOneLeftIdentity_2 hz hLiftLeIdentity hfin hinf
  obtain ⟨pairIdentity, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have realInProof_32 : 0 ≤ hSubPos := (hHouseIdentity _).trans (hLe_49 pairIdentity true).2.1
  have hPairIdentityIdentity : 0 ≤ hMatrixHnorm_2 := (hHouseIdentity _).trans (hyg pairIdentity).1
  let x : LeadInlCarrier (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (PrimrecPredEncCondition : 𝓞 F) isSymmOneUnivIdentity)
    (Sum.elim
      (fun q => if q.2 = 2 then matrixInProof_43 q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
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
  have hP :=
    (hpres F (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      change algebraMap (𝓞 F) F (pointSubmodule_2 g) = algebraMap (𝓞 F) F (SubfieldExplicitInequalities : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      change algebraMap (𝓞 F) F (isSymmOneUnivIdentity l) = algebraMap (𝓞 F) F (PrimrecPredEncCondition : 𝓞 F) * t l
      rw [map_natCast]; exact (hytImpl l).1) oneLeExpExp
  dsimp only at hP
  obtain ⟨hHpost_3, -, hHpost_4⟩ := hP
  have hBallMembership_2 := fun j s =>
    inrInlEqInr (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (derivationInProof_2 c t 𝒜.D)
    (fun f => evalDerivation c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (LeadInlCarrier.polynomialMvPolynomial_5 f true)) ^ (n * k)
      / (evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) =
      ∑ f, (matrixInProof_43 f : F) * nn f true ^ (n * k) / (evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have frameInProof_2 : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (LeadInlCarrier.polynomialMvPolynomial_5 f false)) ^ (n * k)
      / (evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have hprodImpl : ∏ f, evalDerivation c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have hNeInProof : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 := fun hu h =>
    hu (inj (by rw [h, map_zero]))
  have hunit :
      IsUnit (derivationInProof_2 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))
        den) := by
    refine hHpost_3.mpr
      ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f), ?_, ?_, ?_⟩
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
      derivationInProof_2 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den :=
    algebraMapEqDerivation _ _ _
  have hrel := (hHpost_4 hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      change derivationInProof_2 c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (evalDerivation c t ϑ (𝒜.z f i) / derivationInProof_2 c t 𝒜.D) := ((hLe_49 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [hBallMembership_2, hBallMembership_2, hS, frameInProof_2]
      change algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, evalDerivation c t ϑ (𝒜.β f)) * hidImpl⟩
  have hMatrixEqMulLeMulOfNonnegRight : (matrixInProof_2 : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right hkN hJ0Impl.le
  have hcJ : 2 * ((d : ℝ) * (Fintype.card γ * (ackBound_4 * J))) ≤ hZeroGe_6 * J := by
    have := mul_le_mul_of_nonneg_right hCardEqBy_24 hJ0Impl.le
    linear_combination this
  have hCardIdentity_33 : 0 ≤ (d : ℝ) * (Fintype.card γ * (ackBound_4 * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * (g * J)) := by positivity
  have hptImpl : NumberFieldDenMvPolynomialCofData den num km hZeroGe_6 J c' zzImpl τ (SubfieldExplicitInequalities : ℤ) := by
    refine ⟨hModularFormIdentity.trans (mul_le_mul_of_nonneg_right ?_ hJ0Impl.le), ?_, ?_, ?_, ?_, ?_⟩
    · have : ackBound_4 ≤ hZeroGe_6 := hCardEqBy_23.trans (div_le_self hByIdentity_114.le
        (by linarith [show (0 : ℝ) ≤ 2 * d * Fintype.card γ by positivity]))
      exact this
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
      have h0Impl : derivationInProof_2 c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, h0Impl, map_zero])
    · intro l
      change derivationInProof_2 c' x den * w' l = derivationInProof_2 c' x (num l)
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
    change _ ≤ intLogHeight (Algebra.norm ℤ U)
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
      ∀ s : 𝓞 F →+* WittVector p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p),
      MvPolynomialDenCondition p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) LeadInlCarrier.isOfFinOrderEqValuationIdentity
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
    have hsatImpl := mulGt_11 hI SubfieldExplicitInequalities pointSubmodule_2 (fun g => (hyc g).1) s _ hu
    obtain ⟨m, Q, A, R, h, listHeightLog, hTotalDegreeIdentity, logInProof_171, hQ⟩ := idealSpan_48 p (by omega) _ hsatImpl
    have hcWImpl : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (pointSubmodule_2 g)) := fun g => by
      change s (pointSubmodule_2 g) = s (SubfieldExplicitInequalities : 𝓞 F) * (↑hsN.unit⁻¹ * s (pointSubmodule_2 g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (LeadInlCarrier.polynomialMvPolynomial_5 f true)) ≤ hSubPos / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ hMatrixHnorm_2 / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ hSubPos / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hk' p (s ∘ c') _ hcWImpl m Q A R h listHeightLog hTotalDegreeIdentity logInProof_171 hQ τ (hSubPos / J) (hMatrixHnorm_2 / J)
      (div_nonneg realInProof_32 hJ0Impl.le) hτ km hkk'
  have hform := hTrueGtDen F hd J _ c' zzImpl τ (SubfieldExplicitInequalities : ℤ) hptImpl hAddEqBy_3 hNormEqInfinitePlace hfam
  exact supportDegree bGt _ (PrimrecPredEncCondition : 𝓞 F) (Nat.cast_ne_zero.mpr hDenominator_2.ne')
    (fun l => isSymmOneUnivIdentity (.inl l)) (fun l => t (.inl l)) rfl (fun l => rfl)
    (fun l => by rw [map_natCast]; exact (hytImpl (.inl l)).1) hform


end Arithmetic.V.EffectiveForm.ModelProximityRelations

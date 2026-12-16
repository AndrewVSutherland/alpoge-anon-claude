import P.EffectiveVojtaInequality.FunctionFieldDerivations.EffectiveFormLiftCondition
import P.EffectiveVojtaInequality.DegreeOneCharPStep.Hcover

noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module Arithmetic.V Arithmetic.WittVectorMethod.RationalPointInProof modularFormCard Arithmetic.V.DegreeOneTransfer
open AbcStatement (ht)
open Arithmetic.V.EffectiveForm (Bounded NumberFieldQuotOfSizeCondition)
open Fintype (card)

namespace EffectiveFormLiftCondition

theorem mulGt_16 {γ F R : Type} [Fintype γ] [Field F] [NumberField F] [CommRing R]
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → F} (hc : AevalCondition_2 I c) (m : 𝓞 F) (y : γ → 𝓞 F)
    (hy : ∀ g, algebraMap (𝓞 F) F (y g) = algebraMap (𝓞 F) F m * c g) (s : 𝓞 F →+* R) (u : R)
    (hu : s m * u = 1) : AevalCondition_2 I fun g => u * s (y g) := by
  intro P hP
  have h0 : aeval c P = 0 := hc P hP
  set D := P.totalDegree
  have hF := MvPowerSeriesCondition.evalEqSupport (Int.castRingHom F) P D le_rfl (algebraMap (𝓞 F) F m) c
  rw [← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom, h0, mul_zero] at hF
  set X : 𝓞 F := ∑ a ∈ P.support, Int.castRingHom (𝓞 F) (P.coeff a) * m ^ (D - a.degree) * ∏ i, y i ^ a i
    with hX
  have hClosedBallMembership : X = 0 := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [hX, map_zero, hF, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, hy]
  have hR := MvPowerSeriesCondition.evalEqSupport (Int.castRingHom R) P D le_rfl (s m) fun g => u * s (y g)
  have hSumMemSupport : ∑ a ∈ P.support, Int.castRingHom R (P.coeff a) * s m ^ (D - a.degree) * ∏ i, (s m * (u * s (y i))) ^ a i
      = s X := by
    rw [hX, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, ← mul_assoc, hu, one_mul]
  rw [hSumMemSupport, hClosedBallMembership, map_zero, ← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom] at hR
  have hunit : IsUnit (s m ^ D) := (isUnit_iff_exists_inv.mpr ⟨u, hu⟩).pow D
  exact hunit.mul_right_eq_zero.mp hR

theorem finrankFinrankPosLe {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : normFinrank x ≤ varLocalHeight x := by
  have h := ((Arithmetic.V.DegreeOneTransfer.finrankFinrankPos F).2 x 0).2.2.2.2.2.2.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold normFinrank
  rw [div_le_iff₀ hd]
  linarith

end EffectiveFormLiftCondition

open EffectiveFormLiftCondition Arithmetic.V.EffectiveForm.ModelProximityRelations.EffectiveFormLiftCondition Arithmetic.V.DegreeOneTransfer.MvPowerSeriesCondition in
theorem scaleDenominator : EffectiveFormLiftCondition := by
  intro scale denominator G G' hGG' trueGt merge matrixCard input quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g δ C0 r hW hn
    hpostInProof idealSpan_48 hsize hcover hδ hC0Impl hr
  classical
  have hG := hGG'.1
  have house := Arithmetic.V.DegreeOneTransfer.finrankFinrankPos
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have hMulBound_24 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hValueNonneg : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hr0 : 0 < r := by
    by_contra h
    have : (g : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hcard : card γ + card (σ ⊕ ν) ≤ g := by rw [Fintype.card_sum]; omega
  have hnk : n * k ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨den, cof, num, hDenCof, hInrIdentity_14, hBoundedDegreeIdentity_6, hpres⟩ := matrixCard γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (g + g * g) hW
    (by omega) (boundedDegree_12 hcover (by omega))
  have hk' := input γ σ ν ζ φ 𝒜 n k e (G (g + g * g) + g) den cof num hn hW hpres (by omega)
    (boundedDegree_12 hcover (by omega)) (boundedDegree hDenCof (by omega)) (boundedDegree hInrIdentity_14 (by omega))
    (fun l => boundedDegree (hBoundedDegreeIdentity_6 l) (by omega))
  obtain ⟨ElimZeroCondition, hCz⟩ : ∃ ElimZeroCondition : ℕ, ElimZeroCondition = hcoverInProof G g := ⟨_, rfl⟩
  obtain ⟨matrixInProof_2, hMatrixMerge, hMatrixBound_9⟩ := merge ζ φ (n * k) (ElimZeroCondition + g * g + g) (ElimZeroCondition : ℝ) (by omega)
    (by exact_mod_cast (show ElimZeroCondition ≤ ElimZeroCondition + g * g + g by omega))
  obtain ⟨km, injRingHom⟩ : ∃ km : ℕ, km = G (G (g + g * g) + g) + matrixInProof_2 + (g + 1) ^ 4 := ⟨_, rfl⟩
  have hCardIdentity_69 : card (σ ⊕ ν) ≤ g := by omega
  have hPowEqZeroLe : g * g + 2 * g + 2 ≤ (g + 1) ^ 4 := by
    ring_nf; nlinarith only [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2), hg1]
  have hMulGt_2 : card (σ ⊕ ν) * g ≤ g * g := Nat.mul_le_mul hCardIdentity_69 le_rfl
  have hkk' : G (G (g + g * g) + g) ≤ km := by omega
  have hkkImpl : k + 1 ≤ km := by omega
  have hHpost_2 : 0 < km := by omega
  have hkN : (matrixInProof_2 : ℝ) ≤ km := by exact_mod_cast (show matrixInProof_2 ≤ km by omega)
  have hMulLeCard : (card (σ ⊕ ν) : ℝ) * g + 2 ≤ km := by
    exact_mod_cast (show card (σ ⊕ ν) * g + 2 ≤ km by omega)
  have hCardIdentity_21 : (card γ : ℝ) + 2 ≤ km := by exact_mod_cast (show card γ + 2 ≤ km by omega)
  have hMulEqUnits_2 : (2 * g : ℝ) ≤ km := by exact_mod_cast (show 2 * g ≤ km by omega)
  have hHpost : (0 : ℝ) < km := by exact_mod_cast hHpost_2
  have hByIdentity_19 : 1 / (km : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ hHpost two_pos]
    nlinarith only [mul_le_mul_of_nonneg_right hMulEqUnits_2 hValueNonneg.le, hδ]
  obtain ⟨intermediateFieldInProof_7, hGLeM⟩ : ∃ intermediateFieldInProof_7 : ℕ, intermediateFieldInProof_7 = km + G (g + g * g) + 8 * (g + 1) ^ 2 := ⟨_, rfl⟩
  have hsq : g ≤ (g + 1) ^ 2 := (Nat.le_succ g).trans (Nat.le_self_pow two_ne_zero _)
  have hCardEqMulLeMul : card φ * card ζ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have hPowEqZeroLe_2 : 2 * g * g + 10 * g + 6 ≤ 8 * (g + 1) ^ 2 := by
    ring_nf; nlinarith only [Nat.zero_le (g ^ 2), Nat.zero_le g]
  obtain ⟨hZeroGe_6, primesInProof_24, hTrueGtDen⟩ := trueGt (Option γ) (LeadInlCarrier (σ ⊕ ν) φ) (InrInlCarrier ζ φ) (Option σ) den num
    LeadInlCarrier.isOfFinOrderEqValuationIdentity (.inr (.inr 0)) n km e intermediateFieldInProof_7 r hn hHpost_2
    (by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      have h2 : card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
      rw [h2]
      linarith)
    (boundedDegree hDenCof (by omega)) (fun l => boundedDegree (hBoundedDegreeIdentity_6 l) (by omega))
    (by
      have : (g : ℝ) ≤ intermediateFieldInProof_7 := by exact_mod_cast (show g ≤ intermediateFieldInProof_7 by omega)
      nlinarith only [mul_le_mul_of_nonneg_right this hr0.le, hr])
  have hByIdentity_114 : 0 < hZeroGe_6 := by
    by_contra h
    have : (G intermediateFieldInProof_7 : ℝ) * hZeroGe_6 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith only [primesInProof_24, this]
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = (card γ + 3) * G intermediateFieldInProof_7 + (4 * matrixInProof_2 + 1) * g + 1 := ⟨_, rfl⟩
  have hchain : G intermediateFieldInProof_7 ≤ G' g ∧ T ≤ G' g := by
    have analyticAtInProof : g ≤ G^[0] g := le_rfl
    have hPowLeG : G g ≤ G^[1] g := le_rfl
    have l1 : g + 1 ≤ G^[1] g := by have := hG.addBound_4 g; show g + 1 ≤ G g; omega
    have zetaInProof_6 : 1 ≤ G^[1] g := by have := hG.addBound_4 g; show 1 ≤ G g; omega
    have hPowEqAddBound : 2 ≤ G^[1] g := by have := hG.addBound_4 g; show 2 ≤ G g; omega
    have hPowEqBy_271 : 4 ≤ G^[1] g := by
      show 4 ≤ G g
      have h1 : 2 ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have := hG.2 g
      omega
    have hPowEqLeTrans_72 : 8 ≤ G^[2] g := le_trans (by norm_num) (hG.powBoundInProof_7 g)
    have hCardIdentity_72 : card γ ≤ G^[0] g := show card γ ≤ g by omega
    have sq := hG.derivIdealSheafIterate_pow_le l1 hPowEqAddBound
    have q4Impl := hG.derivIdealSheafIterate_pow_le l1 hPowEqBy_271
    have a1 := (addLeMax_3 hG hPowLeG sq).2
    have a2 := (addLeMax_3 hG analyticAtInProof l1).2
    have a3 := (addLeMax_3 hG zetaInProof_6 a1).1
    have a4Impl := (addLeMax_3 hG a3 a2).1
    have ackBound_2 := (addLeMax_3 hG l1 a4Impl).2
    have ackBound_3 := (le_of_eq hCz).trans (addLeMax_3 hG ackBound_2 a1).1
    have b1Impl := (addLeMax_3 hG analyticAtInProof analyticAtInProof).2
    have b3Impl := (addLeMax_3 hG (addLeMax_3 hG ackBound_3 b1Impl).1 analyticAtInProof).1
    have nm := hMatrixMerge.trans (hG.powBoundInProof_4 b3Impl)
    have c2 := hG.powBoundInProof_4 (addLeMax_3 hG analyticAtInProof b1Impl).1
    have ofNatCond := hG.powBoundInProof_4 (addLeMax_3 hG c2 analyticAtInProof).1
    have hLeOfEqIdentity_2 := (le_of_eq injRingHom).trans (addLeMax_3 hG (addLeMax_3 hG ofNatCond nm).1 q4Impl).1
    have hLeOfEqIdentity_3 := (le_of_eq hGLeM).trans (addLeMax_3 hG (addLeMax_3 hG hLeOfEqIdentity_2 c2).1 (addLeMax_3 hG hPowEqLeTrans_72 sq).2).1
    have f1 := hG.powBoundInProof_4 hLeOfEqIdentity_3
    have t3Impl : card γ + 3 ≤ G^[max 0 1 + 1] g := le_trans (by omega) (addLeMax_3 hG hCardIdentity_72 hPowEqBy_271).1
    have univPiFinset := (addLeMax_3 hG t3Impl f1).2
    have submoduleIffSubalgebra := (addLeMax_3 hG (addLeMax_3 hG hPowEqBy_271 nm).2 zetaInProof_6).1
    have t10 := (addLeMax_3 hG (addLeMax_3 hG univPiFinset (addLeMax_3 hG submoduleIffSubalgebra analyticAtInProof).2).1 zetaInProof_6).1
    exact ⟨hGG'.le f1 (by decide), hGG'.le ((le_of_eq hT).trans t10) (by decide)⟩
  obtain ⟨ackBound_4, kInProof⟩ : ∃ ackBound_4 : ℝ, ackBound_4 = min 1 (min (hZeroGe_6 / (card γ + 3)) (δ / (4 * matrixInProof_2 + 1))) := ⟨_, rfl⟩
  have hAckBoundIdentity : 0 < ackBound_4 := by rw [kInProof]; positivity
  have hMinLeLeftIdentity_2 : ackBound_4 ≤ 1 := by rw [kInProof]; exact min_le_left _ _
  have hCardEqBy_23 : ackBound_4 ≤ hZeroGe_6 / (card γ + 3) := by
    rw [kInProof]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hMatrixEqBy_6 : ackBound_4 ≤ δ / (4 * matrixInProof_2 + 1) := by
    rw [kInProof]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hToRealEqENNReal : (0 : ℝ) < card γ + 3 := by positivity
  have hToRealEqENNReal_2 : (0 : ℝ) < 4 * matrixInProof_2 + 1 := by positivity
  have hCardEqBy_24 : ((card γ : ℝ) + 2) * ackBound_4 ≤ hZeroGe_6 := by
    have := (le_div_iff₀ hToRealEqENNReal).mp hCardEqBy_23
    linarith
  have hMulEqLeMulOfOneLeLeft : 4 * (matrixInProof_2 : ℝ) * ackBound_4 ≤ δ := by
    have := (le_div_iff₀ hToRealEqENNReal_2).mp hMatrixEqBy_6
    linarith
  have hAckBoundEqBy : ackBound_4 ≤ hZeroGe_6 := by
    have : (0 : ℝ) ≤ card γ + 1 := by positivity
    nlinarith only [hCardEqBy_24, this, hAckBoundIdentity]
  have hGBound_2 : 1 ≤ (G' g : ℝ) * ackBound_4 := by
    have hTR : (T : ℝ) = (card γ + 3) * G intermediateFieldInProof_7 + (4 * matrixInProof_2 + 1) * g + 1 := by rw [hT]; push_cast; ring
    have coefficientNormInProof : 1 ≤ (T : ℝ) * ackBound_4 := by
      rw [kInProof, mul_min_of_nonneg _ _ (Nat.cast_nonneg T), mul_min_of_nonneg _ _ (Nat.cast_nonneg T)]
      refine le_min ?_ (le_min ?_ ?_)
      · rw [hTR]
        have : (0 : ℝ) ≤ (card γ + 3) * G intermediateFieldInProof_7 + (4 * matrixInProof_2 + 1) * g := by positivity
        linarith only [this]
      · rw [← mul_div_assoc, le_div_iff₀ hToRealEqENNReal, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left primesInProof_24 hToRealEqENNReal.le
        have h2 : (0 : ℝ) ≤ ((4 * matrixInProof_2 + 1) * g + 1) * hZeroGe_6 := by positivity
        nlinarith only [h1, h2]
      · rw [← mul_div_assoc, le_div_iff₀ hToRealEqENNReal_2, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left hδ hToRealEqENNReal_2.le
        have h2 : (0 : ℝ) ≤ ((card γ + 3) * G intermediateFieldInProof_7 + 1) * δ := by positivity
        nlinarith only [h1, h2]
    exact coefficientNormInProof.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hchain.2) hAckBoundIdentity.le)
  have hOneBound_40 : 1 ≤ G' g := by
    rcases Nat.eq_zero_or_pos (G' g) with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hGBound_2; linarith
    · exact h
  refine ⟨ackBound_4, hGBound_2, ?_⟩
  intro F _ _ J c t ϑ a b hPowLeJ_5 hI hc httImpl hValuePos_4 hD oneLeExpExp hβ hfin hinf horder
  have hs1 : 1 ≤ logFinrank (G' g) F := ((scale F).2 (G' g)).1
  have hfE : cfInProof_2 F ≤ logFinrank (G' g) F := by
    rw [← (scale F).1]; exact ((scale F).2 1).2.2 _ hOneBound_40
  have hJ0Impl : 0 < J := by
    by_contra h
    have : ackBound_4 * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hAckBoundIdentity.le (not_lt.mp h)
    linarith only [this, hPowLeJ_5, hs1]
  have hAckBoundEqMulLeOfLeOneLeft : ackBound_4 * J ≤ J := mul_le_of_le_one_left hJ0Impl.le hMinLeLeftIdentity_2
  have hJ1 : 1 ≤ J := by linarith only [hAckBoundEqMulLeOfLeOneLeft, hPowLeJ_5, hs1]
  have hMulEqLog : cfInProof_2 F ≤ ackBound_4 * J := hfE.trans hPowLeJ_5
  have hRels_2 : cfInProof_2 F ≤ J := hMulEqLog.trans hAckBoundEqMulLeOfLeOneLeft
  have hd0Impl : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have inj := IsFractionRing.injective (𝓞 F) F
  have hgJ : (0 : ℝ) ≤ g * J := by positivity
  have hMulEqMulLeMulOfNonnegRight : C0 * J ≤ g * J := mul_le_mul_of_nonneg_right hC0Impl hJ0Impl.le
  have hMulEqLeMulOfOneLeRight_2 : (g : ℝ) * J ≤ (g + 1) * J := by linarith only [hJ0Impl]
  have hAlgebraMapLeT : ∀ i, ht (c i) ≤ (g + 1) * J := fun i => by linarith only [hc i, hAckBoundEqMulLeOfLeOneLeft, hgJ]
  have eNNRealOfReal_9 : ∀ l, ht (t l) ≤ (g + 1) * J := fun l => (httImpl l).trans (hMulEqMulLeMulOfNonnegRight.trans hMulEqLeMulOfOneLeRight_2)
  have hLogEqMulNonneg_6 : ht ϑ ≤ (g + 1) * J := hValuePos_4.trans (hMulEqMulLeMulOfNonnegRight.trans hMulEqLeMulOfOneLeRight_2)
  have hz : ∀ f i, ht (evalDerivation c t ϑ (𝒜.z f i) / derivationInProof_2 c t 𝒜.D) ≤ (ElimZeroCondition : ℝ) * J := fun f i => by
    rw [hCz]; exact evalDerivationLeMul quot (hcover.2.2.1 f i) hcover.1 hcard hJ1 c t ϑ hAlgebraMapLeT eNNRealOfReal_9 hLogEqMulNonneg_6
  have hLiftLeIdentity : ∀ f, evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D ≠ 0 ∧
      ht (evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) ≤ (ElimZeroCondition : ℝ) * J := fun f =>
    ⟨div_ne_zero (hβ f) hD, by rw [hCz]; exact evalDerivationLeMul quot (hcover.2.2.2 f) hcover.1 hcard hJ1 c t ϑ hAlgebraMapLeT eNNRealOfReal_9 hLogEqMulNonneg_6⟩
  obtain ⟨matrixInProof_8, pointSubmodule_2, hMatrixPointSubmodule_2, hMatrixPointSubmodule, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, isSymmOneUnivIdentity, hSubNeNormPosIff, hDenominatorUniv, hytImpl⟩ := denominator F (σ ⊕ ν) Finset.univ t
  have hSc : ∑ g ∈ Finset.univ, ht (c g) ≤ card γ * (ackBound_4 * J) :=
    calc ∑ g ∈ Finset.univ, ht (c g) ≤ ∑ _g : γ, ackBound_4 * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card (σ ⊕ ν) * ((g : ℝ) * J) :=
    calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : σ ⊕ ν, (g : ℝ) * J :=
          Finset.sum_le_sum fun l _ => (httImpl l).trans hMulEqMulLeMulOfNonnegRight
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hCBound_2 : ∑ g ∈ Finset.univ, ht (c g) + 2 * cfInProof_2 F ≤ hZeroGe_6 * J := by
    have := mul_le_mul_of_nonneg_right hCardEqBy_24 hJ0Impl.le
    nlinarith only [hSc, hMulEqLog, this]
  have hUnivEqBy_2 : ∑ g ∈ Finset.univ, ht (c g) + 2 * cfInProof_2 F ≤ km * J := by
    have h1 := mul_le_mul_of_nonneg_right hCardIdentity_21 hJ0Impl.le
    have h2 : (card γ : ℝ) * (ackBound_4 * J) ≤ card γ * J := mul_le_mul_of_nonneg_left hAckBoundEqMulLeOfLeOneLeft (Nat.cast_nonneg _)
    nlinarith only [hSc, hRels_2, h1, h2]
  have htBImpl : ∑ l ∈ Finset.univ, ht (t l) + 2 * cfInProof_2 F ≤ km * J := by
    have := mul_le_mul_of_nonneg_right hMulLeCard hJ0Impl.le
    nlinarith only [hSt, hRels_2, this]
  obtain ⟨nn, ww, matrixInProof_43, gg, U, M, μ, hSubPos, hMatrixHnorm_2, hLe_49, hyg, hNormEqLtOfLeOfLt_4, hMatrixHnorm, hU0Impl, hMem_28, hM0Impl, hValuePos_36, formHeightInProof_9, hS0, hidImpl, hnorm⟩ :=
    hMatrixBound_9 F J (fun f i => evalDerivation c t ϑ (𝒜.z f i) / derivationInProof_2 c t 𝒜.D)
      (fun f => evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) a b hRels_2 hz hLiftLeIdentity hfin hinf
  obtain ⟨pairIdentity, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have hHouseIdentity : ∀ x : 𝓞 F, 0 ≤ varLocalHeight x := fun x => ((house F).2 x 0).2.2.2.1
  have realInProof_32 : 0 ≤ hSubPos := (hHouseIdentity _).trans (hLe_49 pairIdentity true).2.1
  let x : LeadInlCarrier (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim mt isSymmOneUnivIdentity)
    (Sum.elim (fun q => if q.2 = 2 then matrixInProof_43 q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : InrInlCarrier ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let zzImpl : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim matrixInProof_8 pointSubmodule_2
  let τ : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then hMatrixHnorm_2 / J else if q.2 = 3 then (km : ℝ) else hSubPos / J)
        (fun j => if j = 0 then (km : ℝ) else varLocalHeight M / J)))
    (fun o => o.elim (km : ℝ) fun _ => hSubPos / J)
  have hxd : ∀ f s, x (LeadInlCarrier.polynomialMvPolynomial_5 f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = matrixInProof_43 f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (hytImpl l (Finset.mem_univ _)).1) oneLeExpExp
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
    · exact isUnit_iff_ne_zero.mpr (hNeInProof hMatrixPointSubmodule_2)
    · exact isUnit_iff_ne_zero.mpr (hNeInProof hSubNeNormPosIff)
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
  have hptImpl : NumberFieldDenMvPolynomialMonData den num km (G intermediateFieldInProof_7) hZeroGe_6 J c' zzImpl τ matrixInProof_8 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hmono := ((scale F).2 (G intermediateFieldInProof_7)).2.2 (G' g) hchain.1
      have := mul_le_mul_of_nonneg_right hAckBoundEqBy hJ0Impl.le
      linarith only [hmono, hPowLeJ_5, this]
    · intro o
      cases o with
      | none => exact hMatrixPointSubmodule.trans hCBound_2
      | some g => exact (hyc g (Finset.mem_univ _)).2.trans hCBound_2
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none => exact ⟨hDenominatorUniv.trans htBImpl, le_rfl⟩
        | some l => exact ⟨(hytImpl l (Finset.mem_univ _)).2.trans htBImpl, le_rfl⟩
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
            exact (hValuePos_36.trans (mul_le_mul_of_nonneg_left hRels_2 (Nat.cast_nonneg matrixInProof_2))).trans hMatrixEqMulLeMulOfNonnegRight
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
    · exact ⟨hMatrixPointSubmodule_2, (finrankFinrankPosLe matrixInProof_8).trans (hMatrixPointSubmodule.trans hUnivEqBy_2)⟩
  have hAddEqBy_3 : 0 ≤ varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J) := by
    have := hHouseIdentity M
    have := (hHouseIdentity _).trans (hyg pairIdentity).1
    positivity
  have hNormEqInfinitePlace : (varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J) + 1 / km) * J ≤
      normFinrank (zzImpl (.inl (.inr (.inr 0)))) := by
    show _ ≤ normFinrank U
    have expand : (varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J) + 1 / km) * J =
        varLocalHeight M + (hMatrixHnorm_2 + ((n * k : ℕ) : ℝ) * hSubPos) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have subgroupZMod_3 : δ * J ≤ infinitePlaceMult_2 (fun f => evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) a b / finrank ℚ F := by
      rw [le_div_iff₀ hd0Impl]; linarith only [horder]
    have h_a : (matrixInProof_2 : ℝ) * cfInProof_2 F ≤ matrixInProof_2 * (ackBound_4 * J) := mul_le_mul_of_nonneg_left hMulEqLog (Nat.cast_nonneg matrixInProof_2)
    have h_c : 4 * (matrixInProof_2 : ℝ) * ackBound_4 * J ≤ δ * J := mul_le_mul_of_nonneg_right hMulEqLeMulOfOneLeLeft hJ0Impl.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hByIdentity_19 hJ0Impl.le
    nlinarith only [hnorm, subgroupZMod_3, hValuePos_36, h_a, h_c, h_e]
  have hfam : ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittVectorSubfieldCarrier p), km < p → IsUnit (s matrixInProof_8) →
      MvPolynomialDenCondition p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) LeadInlCarrier.isOfFinOrderEqValuationIdentity (.inr (.inr 0)) τ
        (varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J)) e km := by
    intro p _ s hp hsN
    have hu : s matrixInProof_8 * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have hsatImpl := mulGt_16 hI matrixInProof_8 pointSubmodule_2 (fun g => (hyc g (Finset.mem_univ _)).1) s _ hu
    obtain ⟨m, Q, A, R, h, listHeightLog, hTotalDegreeIdentity, logInProof_171, hQ⟩ := idealSpan_48 p (by omega) _ hsatImpl
    have hcWImpl : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (pointSubmodule_2 g)) := fun g => by
      show s (pointSubmodule_2 g) = s matrixInProof_8 * (↑hsN.unit⁻¹ * s (pointSubmodule_2 g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (LeadInlCarrier.polynomialMvPolynomial_5 f true)) ≤ hSubPos / J ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ hMatrixHnorm_2 / J ∧
        ∀ i, τ (.inr (some (f, true, i))) ≤ hSubPos / J := fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hk' p (s ∘ c') _ hcWImpl m Q A R h listHeightLog hTotalDegreeIdentity logInProof_171 hQ τ (hSubPos / J) (hMatrixHnorm_2 / J) (div_nonneg realInProof_32 hJ0Impl.le) hτ km hkk'
  have hform := hTrueGtDen F J _ c' zzImpl τ matrixInProof_8 hptImpl hAddEqBy_3 hNormEqInfinitePlace hfam
  exact supportDegree house _ mt hSubNeNormPosIff (fun l => isSymmOneUnivIdentity (.inl l)) (fun l => t (.inl l)) rfl (fun l => rfl)
    (fun l => (hytImpl (.inl l) (Finset.mem_univ _)).1) hform

end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl

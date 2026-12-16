import P.EffectiveVojtaInequality.DegreeOneTransfer.RangeConditionArithmeticCondition
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveVojtaInequality.DegreeOneTransfer.Arithmetic

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.MatrixDetNumberFieldCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module AbcStatement Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.V.DegreeOneTransfer
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.DegreeOneTransfer.SubstitutionMonTheory
open Arithmetic.modularFormCard (varLocalHeight logDiscr)
open Fintype (card)

namespace RangeConditionArithmeticCondition

variable {G : ℕ → ℕ} {b : ℕ}

theorem addMemLeMaxLeft (h : ValuationCondition G) {i j l x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b)
    (hl : max i j + 1 ≤ l := by omega) : x + y ≤ G^[l] b :=
  h.up (h.add_memInProof (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))) hl

theorem leMaxLeftLeMaxRight (h : ValuationCondition G) {i j l x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b)
    (hl : max i j + 1 ≤ l := by omega) : x * y ≤ G^[l] b :=
  h.up (h.mulLeMax (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))) hl

theorem derivIdealSheafIteratePowLeLeMax (h : ValuationCondition G) {i j l x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b)
    (hl : max i j + 1 ≤ l := by omega) : x ^ y ≤ G^[l] b :=
  h.up (h.derivIdealSheafIterate_pow_le (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))) hl

theorem powBoundInProof_517 (h : ValuationCondition G) {i l x : ℕ} (hx : x ≤ G^[i] b) (hl : i + 1 ≤ l := by omega) : G x ≤ G^[l] b :=
  h.up (h.powBoundInProof_4 hx) hl

theorem factorialInProof_142 (h : ValuationCondition G) {i l x : ℕ} (hx : x ≤ G^[i] b) (hl : i + 1 ≤ l := by omega) :
    x.factorial ≤ G^[l] b :=
  h.up (h.factorialLeExp hx) hl

theorem cLePow_5 (h : ValuationCondition G) (c : ℕ) : c ≤ G^[c] b := (Nat.le_add_left c b).trans (h.addLeMax c b)

theorem liftInProof_26 {G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') {i x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99 := by omega) :
    x ≤ G' b :=
  (ClosedConditionDimCondition.lift (i := 0) hJImpl).le hx hi

theorem logDiscrMulLeMulOfNonnegRight {d : ℕ} {μ : Type} [Fintype μ] [DecidableEq μ] {C C' : ℝ} (hC : C ≤ C')
    (h : NumberFieldFinrankCondition_244 d μ C) : NumberFieldFinrankCondition_244 d μ C' := by
  intro F _ _ hd y w L Y hL hy differentiableOnEqExp hind
  have hOneLeLogDiscr : 1 ≤ logDiscr F := (finrankFinrankPos F).1
  have hClosureMembership : C * logDiscr F ≤ C' * logDiscr F := mul_le_mul_of_nonneg_right hC (by linarith)
  obtain ⟨t, v, hdetImpl, hb⟩ := h F hd y w L Y hL hy (by linarith) hind
  exact ⟨t, v, hdetImpl, fun b i => ⟨(hb b i).1.trans (by linarith), (hb b i).2⟩⟩

theorem oneLeMin_2 {x y z : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ x * y) (hz : 1 ≤ x * z) : 1 ≤ x * min y z := by
  rw [mul_min_of_nonneg _ _ hx]; exact le_min hy hz

end RangeConditionArithmeticCondition


set_option maxHeartbeats 800000 in
open RangeConditionArithmeticCondition in
theorem wideAlgebra_2 : RangeConditionArithmeticCondition := by
  intro wideAlgebra_3 liftInProof_39 wideAlgebra_4 cardCondition_61 hP G G' hJImpl wide algebra short bound γ α β σ _ _ _ _ den num e u n k d a a' κ E g r
    hn hsize hden hnum hgr
  have hG : ValuationCondition G := hJImpl.1
  have hg : 1 ≤ g := Nat.one_le_iff_ne_zero.2 (by rintro rfl; norm_num at hgr)
  have hMulBound_24 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨r₀, hr₀⟩ : ∃ x : ℝ, x = 1 / g := ⟨_, rfl⟩
  have hLtMaxOfLtRightIdentity : 0 < r₀ := by rw [hr₀]; positivity
  have hMulEqFieldSimp_14 : (g : ℝ) * r₀ = 1 := by rw [hr₀]; field_simp
  have hTanhEqTanhLtOne : r₀ ≤ 1 := by nlinarith
  have hr₀r : r₀ ≤ r := by nlinarith
  have hN₀ : TotalDegreeNumberFieldCondition γ α den (G g) := by
    obtain ⟨h1, h2⟩ := bound γ α den g hden
    exact ⟨fun R _ c => (h1 R c).trans (hG.valuationStrictBound_2 g).le, h2⟩
  have hLogBound_45 : ∀ q, TotalDegreeNumberFieldCondition γ (ArithmeticCarrier_2 α β (DegreeCarrier σ κ))
      (mvPolynomialInProof_71 den num e u a E (Subtype.val : DegreeCarrier σ κ → σ →₀ ℕ) q) (G (g + 2)) := by
    intro q
    obtain ⟨h1, h2⟩ := bound _ _ _ (g + 2) (liftInProof_39 γ α β σ den num e u a E κ g hden hnum (by omega) q)
    exact ⟨fun R _ c => (h1 R c).trans (hG.valuationStrictBound_2 _).le, h2⟩
  obtain ⟨C, hCLeSetoidSmul, hC⟩ := short d (DegreeCarrier σ κ)
  obtain ⟨C₀, hC₀⟩ : ∃ x : ℝ, x = max C 0 := ⟨_, rfl⟩
  have hValueNonneg_80 : 0 ≤ C₀ := hC₀ ▸ le_max_right C 0
  have hAbsOfNonnegIdentity : |C₀| = C₀ := abs_of_nonneg hValueNonneg_80
  have hDegreeCarrierEqLeMaxLeft : NumberFieldFinrankCondition_244 d (DegreeCarrier σ κ) C₀ := logDiscrMulLeMulOfNonnegRight (hC₀ ▸ le_max_left C 0) hC
  have hCardEqMaxLe : C₀ ≤ (G (d + card (DegreeCarrier σ κ)) : ℝ) := hC₀ ▸ max_le hCLeSetoidSmul (Nat.cast_nonneg _)
  obtain ⟨c₀, hMinLeRightIdentity_2, hc₀⟩ := algebra d (G g) n k a a' κ E hn
  obtain ⟨W₀, monicInProof_36⟩ : ∃ x : ℝ, x = r₀ + κ * k + |C₀| + 1 := ⟨_, rfl⟩
  obtain ⟨PullBindCondition, hSumMemRange⟩ : ∃ x : ℝ, x = G g * (k + 1) + 2 * d := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ x : ℝ, x = k + a * k + (d + 1 + E) * PullBindCondition + 2 * W₀ := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁⟩ : ∃ x : ℝ, x = k + d * (2 * PullBindCondition + W₀ + card (DegreeCarrier σ κ) * W₀ +
      (card (DegreeCarrier σ κ)).factorial) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ x : ℕ, x = 2 + κ * k + G (d + card (DegreeCarrier σ κ)) := ⟨_, rfl⟩
  obtain ⟨existsIsUnitFactorial_2, hpn⟩ : ∃ x : ℕ, x = G g * (k + 1) + 2 * d := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ x : ℕ, x = k + a * k + (d + 1 + E) * existsIsUnitFactorial_2 + 2 * w := ⟨_, rfl⟩
  obtain ⟨matrixInProof_63, haN⟩ : ∃ x : ℕ, x = c₀ * t + 1 + a' * w + d * a' * w := ⟨_, rfl⟩
  obtain ⟨bbImpl, hbbImpl⟩ : ∃ x : ℕ, x = matrixInProof_63 + w + g := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ x : ℕ, x = k + d * (2 * existsIsUnitFactorial_2 + w + card (DegreeCarrier σ κ) * w +
      (card (DegreeCarrier σ κ)).factorial) := ⟨_, rfl⟩
  have hHkIdentity_3 : (0 : ℝ) ≤ κ * k := by positivity
  have hAbsNonnegIdentity_16 : 0 ≤ W₀ := by rw [monicInProof_36]; linarith [abs_nonneg C₀]
  have hLa_8 : W₀ ≤ w := by rw [monicInProof_36, hAbsOfNonnegIdentity, hw]; push_cast; linarith
  have hLa_5 : PullBindCondition = existsIsUnitFactorial_2 := by rw [hSumMemRange, hpn]; push_cast; ring
  have tendstoFilter_6 : T ≤ t := by rw [hT, ht, hLa_5]; push_cast; linarith
  have hT0Impl : 0 ≤ T := by
    rw [hT, hLa_5]
    have : (0 : ℝ) ≤ (d + 1 + E) * existsIsUnitFactorial_2 := by positivity
    have : (0 : ℝ) ≤ a * k := by positivity
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hByIdentity_624 : K₁ ≤ K := by
    rw [hK₁, hK, hLa_5]
    have := mul_le_mul_of_nonneg_left hLa_8 (by positivity : (0 : ℝ) ≤ d * (1 + card (DegreeCarrier σ κ)))
    push_cast; linarith
  have hAa : c₀ * T + 1 + a' * W₀ + d * a' * W₀ ≤ matrixInProof_63 := by
    have := mul_le_mul_of_nonneg_left tendstoFilter_6 (by positivity : (0 : ℝ) ≤ c₀)
    have := mul_le_mul_of_nonneg_left hLa_8 (by positivity : (0 : ℝ) ≤ a' + d * a')
    rw [haN]; push_cast; linarith
  have hA0Impl : 0 ≤ c₀ * T + 1 + a' * W₀ + d * a' * W₀ := by
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ c₀) hT0Impl
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ a' + d * a') hAbsNonnegIdentity_16
    linarith
  have hLa_7 : g ≤ bbImpl := by rw [hbbImpl]; omega
  have hwbb : w ≤ bbImpl := by rw [hbbImpl]; omega
  have hMatrixIdentity_166 : matrixInProof_63 ≤ bbImpl := by rw [hbbImpl]; omega
  have hAb : c₀ * T + 1 + a' * W₀ + d * a' * W₀ ≤ bbImpl := hAa.trans (by exact_mod_cast hMatrixIdentity_166)
  have hsizeInProof_2 : W₀ ≤ bbImpl := hLa_8.trans (by exact_mod_cast hwbb)
  have hdb : d ≤ bbImpl := by omega
  have hbrImpl : 1 ≤ (bbImpl : ℝ) * r₀ := by
    have := mul_le_mul_of_nonneg_right (show (g : ℝ) ≤ bbImpl by exact_mod_cast hLa_7) hLtMaxOfLtRightIdentity.le
    linarith
  obtain ⟨Γ, hΓ, hPullEqSubmoduleSystem⟩ := cardCondition_61 _ W₀ r₀ d bbImpl hA0Impl hAbsNonnegIdentity_16 hLtMaxOfLtRightIdentity hAb hsizeInProof_2 hdb hbrImpl
  have hRangeEqBy_7 : ∑ j ∈ Finset.range d, Γ j ≤ d * (6 * bbImpl ^ 3 + 2) ^ (d + 1) := by
    calc ∑ j ∈ Finset.range d, Γ j ≤ ∑ _j ∈ Finset.range d, (6 * bbImpl ^ 3 + 2) ^ (d + 1) :=
          Finset.sum_le_sum fun j hj => (hPullEqSubmoduleSystem j).trans
            (Nat.pow_le_pow_right (by omega) (by rw [Finset.mem_range] at hj; omega))
      _ = d * (6 * bbImpl ^ 3 + 2) ^ (d + 1) := by simp
  obtain ⟨k₀, hk₀⟩ : ∃ x : ℕ, x = G (d + G g + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j) := ⟨_, rfl⟩
  have hLa_3 : PrimeCharPCondition_178 d (G g) n k a a' κ E c₀ Γ k₀ := by rw [hk₀]; exact hc₀ Γ
  obtain ⟨k', hk'⟩ : ∃ x : ℕ, x = k₀ + k + 2 + ⌈T⌉₊ + ∑ j ∈ Finset.range d, Γ j +
      ∑ _q : β ⊕ Bool ⊕ DegreeCarrier σ κ × DegreeCarrier σ κ, G (g + 2) + ⌈K₁⌉₊ := ⟨_, rfl⟩
  obtain ⟨ρ', hWideArithmeticCarrier, hLamBound_4⟩ := wide d (ArithmeticCarrier_2 α β (DegreeCarrier σ κ))
    (β ⊕ Bool ⊕ DegreeCarrier σ κ × DegreeCarrier σ κ) n (d + 1) k' hn (by omega)
  have hPosOfMulPosRightIdentity_3 : 0 < ρ' := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg _)
  have logLeNatAbs : g ≤ G^[0] g := le_rfl
  have ln : n ≤ G^[0] g := by show n ≤ g; omega
  have prodEqZero : k ≤ G^[0] g := by show k ≤ g; omega
  have ld : d ≤ G^[0] g := by show d ≤ g; omega
  have la : a ≤ G^[0] g := by show a ≤ g; omega
  have la' : a' ≤ G^[0] g := by show a' ≤ g; omega
  have hOnePointEqIndicatorIdentity : κ ≤ G^[0] g := by show κ ≤ g; omega
  have lE : E ≤ G^[0] g := by show E ≤ g; omega
  have lα : card α ≤ G^[0] g := by show card α ≤ g; omega
  have hCardIdentity_47 : card β ≤ G^[0] g := by show card β ≤ g; omega
  have hCardIdentity_7 : card σ ≤ G^[0] g := by show card σ ≤ g; omega
  have l1 : 1 ≤ G^[0] g := hg
  have l2Impl : 2 ≤ G^[2] g := cLePow_5 hG 2
  have expLeNorm : 3 ≤ G^[3] g := cLePow_5 hG 3
  have logLeMul : 4 ≤ G^[4] g := cLePow_5 hG 4
  have addLePow_2 : 6 ≤ G^[6] g := cLePow_5 hG 6
  have argumentInProof_5 : 8 ≤ G^[8] g := cLePow_5 hG 8
  have hPowIdentity_820 : κ + 1 ≤ G^[1] g := addMemLeMaxLeft hG hOnePointEqIndicatorIdentity l1
  have lm : card (DegreeCarrier σ κ) ≤ G^[2] g := (wideAlgebra_4 σ κ).trans (derivIdealSheafIteratePowLeLeMax hG hPowIdentity_820 hCardIdentity_7)
  have hPowEqPowBound_18 : G g ≤ G^[1] g := powBoundInProof_517 hG logLeNatAbs
  have linearIndependentInProof_56 : G (d + card (DegreeCarrier σ κ)) ≤ G^[4] g := powBoundInProof_517 hG (addMemLeMaxLeft (l := 3) hG ld lm)
  have lw : w ≤ G^[5] g := by
    rw [hw]; exact addMemLeMaxLeft hG (addMemLeMaxLeft (l := 3) hG l2Impl (leMaxLeftLeMaxRight (l := 1) hG hOnePointEqIndicatorIdentity prodEqZero)) linearIndependentInProof_56
  have hPowEqBy_375 : existsIsUnitFactorial_2 ≤ G^[4] g := by
    rw [hpn]; exact addMemLeMaxLeft hG (leMaxLeftLeMaxRight (l := 2) hG hPowEqPowBound_18 (addMemLeMaxLeft (l := 1) hG prodEqZero l1)) (leMaxLeftLeMaxRight (l := 3) hG l2Impl ld)
  have mulNonsingInvCancelLeftDetSmul : d + 1 ≤ G^[1] g := addMemLeMaxLeft hG ld l1
  have lt : t ≤ G^[7] g := by
    rw [ht]
    exact addMemLeMaxLeft hG (addMemLeMaxLeft (l := 6) hG (addMemLeMaxLeft (l := 2) hG prodEqZero (leMaxLeftLeMaxRight (l := 1) hG la prodEqZero))
      (leMaxLeftLeMaxRight (l := 5) hG (addMemLeMaxLeft (l := 2) hG mulNonsingInvCancelLeftDetSmul lE) hPowEqBy_375)) (leMaxLeftLeMaxRight (l := 6) hG l2Impl lw)
  have hPowIdentity_329 : d + G g + n + k + a + a' + κ + E ≤ G^[8] g :=
    addMemLeMaxLeft hG (addMemLeMaxLeft (l := 7) hG (addMemLeMaxLeft (l := 6) hG (addMemLeMaxLeft (l := 5) hG (addMemLeMaxLeft (l := 4) hG
      (addMemLeMaxLeft (l := 3) hG (addMemLeMaxLeft (l := 2) hG ld hPowEqPowBound_18) ln) prodEqZero) la) la') hOnePointEqIndicatorIdentity) lE
  have hPowEqPowBound_23 : c₀ ≤ G^[9] g := hMinLeRightIdentity_2.trans (powBoundInProof_517 hG hPowIdentity_329)
  have hMatrixEqBy_40 : matrixInProof_63 ≤ G^[13] g := by
    rw [haN]
    exact addMemLeMaxLeft hG (addMemLeMaxLeft (l := 12) hG (addMemLeMaxLeft (l := 11) hG (leMaxLeftLeMaxRight (l := 10) hG hPowEqPowBound_23 lt) l1)
      (leMaxLeftLeMaxRight (l := 6) hG la' lw)) (leMaxLeftLeMaxRight (l := 6) hG (leMaxLeftLeMaxRight (l := 1) hG ld la') lw)
  have hSpec_2 : bbImpl ≤ G^[15] g := by rw [hbbImpl]; exact addMemLeMaxLeft hG (addMemLeMaxLeft (l := 14) hG hMatrixEqBy_40 lw) logLeNatAbs
  have hRangeIdentity_36 : ∑ j ∈ Finset.range d, Γ j ≤ G^[20] g := hRangeEqBy_7.trans (leMaxLeftLeMaxRight hG ld (derivIdealSheafIteratePowLeLeMax (l := 19) hG
    (addMemLeMaxLeft (l := 18) hG (leMaxLeftLeMaxRight (l := 17) hG addLePow_2 (derivIdealSheafIteratePowLeLeMax (l := 16) hG hSpec_2 expLeNorm)) l2Impl) mulNonsingInvCancelLeftDetSmul))
  have hPowEqPowBound_46 : k₀ ≤ G^[22] g := by rw [hk₀]; exact powBoundInProof_517 hG (addMemLeMaxLeft (l := 21) hG hPowIdentity_329 hRangeIdentity_36)
  have locInProof_64 : ⌈T⌉₊ ≤ G^[7] g := (Nat.ceil_le.2 tendstoFilter_6).trans lt
  have hCardIdentity_125 : card (DegreeCarrier σ κ) * card (DegreeCarrier σ κ) ≤ G^[3] g := leMaxLeftLeMaxRight hG lm lm
  have hPowBound_83 : card (β ⊕ Bool ⊕ DegreeCarrier σ κ × DegreeCarrier σ κ) =
      card β + (2 + card (DegreeCarrier σ κ) * card (DegreeCarrier σ κ)) := by
    simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_prod]
  have hCardEqBy_151 : card (β ⊕ Bool ⊕ DegreeCarrier σ κ × DegreeCarrier σ κ) ≤ G^[5] g := by
    rw [hPowBound_83]; exact addMemLeMaxLeft hG hCardIdentity_47 (addMemLeMaxLeft (l := 4) hG l2Impl hCardIdentity_125)
  have hNEqSum : ∑ _q : β ⊕ Bool ⊕ DegreeCarrier σ κ × DegreeCarrier σ κ, G (g + 2) =
      card (β ⊕ Bool ⊕ DegreeCarrier σ κ × DegreeCarrier σ κ) * G (g + 2) := by
    simp [Finset.sum_const, Finset.card_univ]
  have hDegreeCarrierEqBy : ∑ _q : β ⊕ Bool ⊕ DegreeCarrier σ κ × DegreeCarrier σ κ, G (g + 2) ≤ G^[6] g := by
    rw [hNEqSum]; exact leMaxLeftLeMaxRight hG hCardEqBy_151 (powBoundInProof_517 (l := 4) hG (addMemLeMaxLeft (l := 3) hG logLeNatAbs l2Impl))
  have hXIdentity_3 : ⌈K₁⌉₊ ≤ G^[10] g := by
    refine (Nat.ceil_le.2 hByIdentity_624).trans ?_
    rw [hK]
    exact addMemLeMaxLeft hG prodEqZero (leMaxLeftLeMaxRight (l := 9) hG ld (addMemLeMaxLeft (l := 8) hG (addMemLeMaxLeft (l := 7) hG
      (addMemLeMaxLeft (l := 6) hG (leMaxLeftLeMaxRight (l := 5) hG l2Impl hPowEqBy_375) lw) (leMaxLeftLeMaxRight (l := 6) hG lm lw)) (factorialInProof_142 (l := 3) hG lm)))
  have hAppIdentity_4 : k' ≤ G^[28] g := by
    rw [hk']
    exact addMemLeMaxLeft hG (addMemLeMaxLeft (l := 27) hG (addMemLeMaxLeft (l := 26) hG (addMemLeMaxLeft (l := 25) hG (addMemLeMaxLeft (l := 24) hG
      (addMemLeMaxLeft (l := 23) hG hPowEqPowBound_46 prodEqZero) l2Impl) locInProof_64) hRangeIdentity_36) hDegreeCarrierEqBy) hXIdentity_3
  have hAddBound_27 : card (ArithmeticCarrier_2 α β (DegreeCarrier σ κ)) = card α + card β +
      (4 + (card (DegreeCarrier σ κ) + card (DegreeCarrier σ κ) * (card (DegreeCarrier σ κ) * 2))) := by
    simp only [ArithmeticCarrier_2, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have hCardEqBy_183 : card (ArithmeticCarrier_2 α β (DegreeCarrier σ κ)) ≤ G^[7] g := by
    rw [hAddBound_27]
    exact addMemLeMaxLeft hG (addMemLeMaxLeft (l := 1) hG lα hCardIdentity_47) (addMemLeMaxLeft (l := 6) hG logLeMul (addMemLeMaxLeft (l := 5) hG lm
      (leMaxLeftLeMaxRight (l := 4) hG lm (leMaxLeftLeMaxRight (l := 3) hG lm l2Impl))))
  have hCardDegreeCarrier : G (d + card (ArithmeticCarrier_2 α β (DegreeCarrier σ κ)) +
      card (β ⊕ Bool ⊕ DegreeCarrier σ κ × DegreeCarrier σ κ) + n + (d + 1) + k') ≤ G^[30] g :=
    powBoundInProof_517 hG (addMemLeMaxLeft (l := 29) hG (addMemLeMaxLeft (l := 11) hG (addMemLeMaxLeft (l := 10) hG (addMemLeMaxLeft (l := 9) hG
      (addMemLeMaxLeft (l := 8) hG ld hCardEqBy_183) hCardEqBy_151) ln) mulNonsingInvCancelLeftDetSmul) hAppIdentity_4)
  have hOneBound_40 : (1 : ℝ) ≤ G' g := by exact_mod_cast hg.trans (liftInProof_26 hJImpl logLeNatAbs)
  have hCardEqBy_155 : ((4 * g * (G (d + card (DegreeCarrier σ κ)) + 1) : ℕ) : ℝ) ≤ G' g := by
    exact_mod_cast liftInProof_26 hJImpl (leMaxLeftLeMaxRight (l := 6) hG (leMaxLeftLeMaxRight (l := 5) hG logLeMul logLeNatAbs) (addMemLeMaxLeft (l := 5) hG linearIndependentInProof_56 l1))
  have hPowEqBy_729 : ((8 * E * d ^ 2 + 1 : ℕ) : ℝ) ≤ G' g := by
    exact_mod_cast liftInProof_26 hJImpl (addMemLeMaxLeft (l := 11) hG (leMaxLeftLeMaxRight (l := 10) hG (leMaxLeftLeMaxRight (l := 9) hG argumentInProof_5 lE)
      (derivIdealSheafIteratePowLeLeMax (l := 3) hG ld l2Impl)) l1)
  have hLiftIdentity_5 := liftInProof_26 hJImpl (leMaxLeftLeMaxRight (l := 31) hG
    (addMemLeMaxLeft (l := 7) hG hDegreeCarrierEqBy l1) hCardDegreeCarrier)
  have hLa_4 : (0 : ℝ) ≤ G' g := by linarith
  have h₁ : (1 : ℝ) ≤ G' g * 1 := by linarith
  have h₂ : (1 : ℝ) ≤ G' g * (r₀ / (4 * (|C₀| + 1))) := by
    rw [hAbsOfNonnegIdentity, hr₀, div_div, mul_one_div, le_div_iff₀ (by positivity), one_mul]
    push_cast at hCardEqBy_155
    have := mul_le_mul_of_nonneg_left hCardEqMaxLe (by positivity : (0 : ℝ) ≤ 4 * g)
    linarith
  have h₃ : (1 : ℝ) ≤ G' g * (1 / (8 * E * d ^ 2 + 1)) := by
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hPowEqBy_729
  have h₄ : (1 : ℝ) ≤ G' g *
      (ρ' / (((∑ _q : β ⊕ Bool ⊕ DegreeCarrier σ κ × DegreeCarrier σ κ, G (g + 2) : ℕ) : ℝ) + 1)) := by
    generalize ∑ _q : β ⊕ Bool ⊕ DegreeCarrier σ κ × DegreeCarrier σ κ, G (g + 2) = S at hLiftIdentity_5 ⊢
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    have h4 : ((S + 1 : ℝ)) * G (d + card (ArithmeticCarrier_2 α β (DegreeCarrier σ κ)) +
        card (β ⊕ Bool ⊕ DegreeCarrier σ κ × DegreeCarrier σ κ) + n + (d + 1) + k') ≤ G' g := by
      exact_mod_cast hLiftIdentity_5
    have := mul_le_mul_of_nonneg_right h4 hPosOfMulPosRightIdentity_3.le
    have := mul_le_mul_of_nonneg_left hWideArithmeticCarrier (by positivity : (0 : ℝ) ≤ S + 1)
    linarith
  obtain ⟨ρ, hρ⟩ : ∃ x : ℝ, x = min (min 1 (r₀ / (4 * (|C₀| + 1))))
      (min (1 / (8 * E * d ^ 2 + 1))
        (ρ' / (((∑ _q : β ⊕ Bool ⊕ DegreeCarrier σ κ × DegreeCarrier σ κ, G (g + 2) : ℕ) : ℝ) + 1))) := ⟨_, rfl⟩
  have hDominantModulusEqLtOfLeOfNe : 0 < ρ := by
    rw [hρ]
    refine lt_min (lt_min one_pos (div_pos hLtMaxOfLtRightIdentity (by positivity))) (lt_min (by positivity) (div_pos hPosOfMulPosRightIdentity_3
      (by positivity)))
  refine ⟨ρ, ?_, ?_⟩
  · rw [hρ]
    exact oneLeMin_2 hLa_4 (oneLeMin_2 hLa_4 h₁ h₂) (oneLeMin_2 hLa_4 h₃ h₄)
  have hDenIdentity_3 := wideAlgebra_3 finrankFinrankPos hP γ α β σ den num e u n k d a a' κ E r₀ hn hLtMaxOfLtRightIdentity (G g) c₀ k₀ k' C₀ ρ' ρ
    (fun _ => G (g + 2)) Γ hN₀ hLogBound_45 hDegreeCarrierEqLeMaxLeft hLa_3 (by subst monicInProof_36 hSumMemRange hT hK₁; exact ⟨hΓ, hk'.ge⟩) hPosOfMulPosRightIdentity_3 hLamBound_4 hDominantModulusEqLtOfLeOfNe
    (hρ ▸ (min_le_left _ _).trans (min_le_left _ _)) (hρ ▸ (min_le_left _ _).trans (min_le_right _ _))
    (hρ ▸ (min_le_right _ _).trans (min_le_left _ _)) (hρ ▸ (min_le_right _ _).trans (min_le_right _ _))
  intro F _ _ hd J γ' c z τ M hIP hγ' hbig hkill
  obtain ⟨H, hH, hhom, hcoImpl, logHeightLeFinrank⟩ := hDenIdentity_3 F hd J γ' c z τ M hIP hγ' hbig hkill
  have hJ0Impl : 0 ≤ J := by
    have h1 := hIP.discr
    have h2 := (finrankFinrankPos F).1
    exact (pos_of_mul_pos_right (lt_of_lt_of_le one_pos (h2.trans h1)) hDominantModulusEqLtOfLeOfNe.le).le
  exact ⟨H, hH, hhom, fun i => (hcoImpl i).trans (mul_le_mul_of_nonneg_right hr₀r hJ0Impl), logHeightLeFinrank⟩

end Arithmetic.Variants.LogDerivativeLemmas.MatrixDetNumberFieldCondition

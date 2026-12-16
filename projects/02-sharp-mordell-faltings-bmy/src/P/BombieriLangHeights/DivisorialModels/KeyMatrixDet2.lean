module
public import P.BombieriLangHeights.ExplicitTowerBounds.DerivIdealSheafIteratePowLe
import P.BombieriLangHeights.DivisorialModels.AlgOfSize
import P.BombieriLangHeights.DivisorialModels.KeyMatrixDet
import P.BombieriLangHeights.DivisorialModels.HPdimTHcard

@[expose] public section

noncomputable section
namespace Arithmetic.TowerFactorials
open AbcStatement NumberField MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.CompleteVarieties Arithmetic.DivisorialModels Real
open Arithmetic.ExplicitHeights.LiftLangCondition (algOfSize pointEq algebraMapInProof_2)

namespace LiftCondition_47

variable {a : ℕ} {G : ℕ → ℕ}

theorem valuationStrictBound_21 {s : ℕ} {N : ℕ+} {E : ℝ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {F : Type} [Field F]
    [NumberField F] {z : PointImpl P.K F} (hz : IsSmoothIsSaturatedCondition s N E P T z) (w : FinitePlace F)
    (hw : Place.bound (.inr w) N = 1) : ∃ O : ValuationSubring P.K, (∀ q : ℚ, (q : P.K) ∈ O) ∧
      ∀ x, AlgOfSize s (P.x ∘ T) x → (w (z.val x) ≤ 1 → x ∈ O) ∧ (w (z.val x) < 1 → O.valuation x < 1) := by
  let A : Set P.K := {x | AlgOfSize s (P.x ∘ T) x ∧ w (z.val x) ≤ 1}
  let B : Set P.K := {x | AlgOfSize s (P.x ∘ T) x ∧ w (z.val x) < 1}
  have key : ¬ ∀ O : ValuationSubring P.K, ArithmeticCondition_2 O (fun x : A => (x : P.K)) → ∃ b ∈ B, 1 ≤ O.valuation b := by
    intro h
    obtain ⟨b, hb, hb1⟩ := hz.transfer A B (fun x hx => hx.elim (fun h => h.1) (fun h => h.1)) h (.inr w)
      (fun x hx => hx.2)
    rw [hw, one_mul] at hb1
    exact absurd hb.2 (not_lt.mpr hb1)
  push_neg at key
  obtain ⟨O, placeCondition_9, hOB⟩ := key
  exact ⟨O, placeCondition_9.1, fun x hx => ⟨fun h => placeCondition_9.2 ⟨x, hx, h⟩, fun h => hOB x ⟨hx, h⟩⟩⟩

theorem valuationIff_95 (hG : lamInProof a G) {s h : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : IsTranscendenceBasisCondition a P T)
    {F : Type} [Field F] [NumberField F] {z : PointImpl P.K F} (hz : AlgOfSizeCondition s (P.x ∘ T) z) (w : FinitePlace F)
    {O : ValuationSubring P.K}
    (hO : ∀ x, AlgOfSize s (P.x ∘ T) x → (w (z.val x) ≤ 1 → x ∈ O) ∧ (w (z.val x) < 1 → O.valuation x < 1))
    (hs : G h ≤ s) {x : P.K} (hx : AlgOfSize h (P.x ∘ T) x) :
    (x ∈ O ↔ w (z.val x) ≤ 1) ∧ (O.valuation x < 1 ↔ w (z.val x) < 1) := by
  have hFInProof_3 : h ≤ G h := by have := hG.add_memInProof h; omega
  have hxs : AlgOfSize s (P.x ∘ T) x := algOfSize (hFInProof_3.trans hs) hx
  have hxi : AlgOfSize s (P.x ∘ T) x⁻¹ :=
    algOfSize hs (hG.algOfSizeNatAbs ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩ h x x hx hx).2.2.2.1
  have hxA : x ∈ z.A := hz x hxs
  have hHstop : x⁻¹ ∈ z.A := hz _ hxi
  have hinv : x ≠ 0 → w (z.val x⁻¹) = (w (z.val x))⁻¹ := by
    intro h0
    have h1 : z.val x * z.val x⁻¹ = 1 := by rw [← algebraMapInProof_2 z hxA hHstop, mul_inv_cancel₀ h0, LiftCondition_108.valuationEqOne]
    rw [eq_inv_of_mul_eq_one_right h1, map_inv₀]
  have hDetDistinct : w (z.val 0) = 0 := by rw [LiftCondition_108.valueEqZero_2, map_zero]
  refine ⟨⟨fun hxO => ?_, (hO x hxs).1⟩, ⟨fun hvImpl => ?_, (hO x hxs).2⟩⟩
  · by_contra hgt
    push_neg at hgt
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [hDetDistinct] at hgt
      exact absurd hgt (by norm_num)
    have hlt : w (z.val x⁻¹) < 1 := by
      rw [hinv h0]
      exact inv_lt_one_of_one_lt₀ hgt
    exact LiftCondition_108.mulLeOfLeOneLeftValuation O h0 ((O.valuation_le_one_iff x).mpr hxO) ((hO _ hxi).2 hlt)
  · by_contra hgeImpl
    push_neg at hgeImpl
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [hDetDistinct] at hgeImpl
      exact absurd hgeImpl (by norm_num)
    have hle : w (z.val x⁻¹) ≤ 1 := by
      rw [hinv h0]
      exact inv_le_one_of_one_le₀ hgeImpl
    exact LiftCondition_108.mulLeOfLeOneLeftValuation O (inv_ne_zero h0) ((O.valuation_le_one_iff _).mpr ((hO _ hxi).1 hle))
      (by rwa [inv_inv])

theorem valuationIff_55 (hG : lamInProof a G) {s h : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : IsTranscendenceBasisCondition a P T)
    {F : Type} [Field F] [NumberField F] {z : PointImpl P.K F} (hz : AlgOfSizeCondition s (P.x ∘ T) z) (w : FinitePlace F)
    {O : ValuationSubring P.K}
    (hO : ∀ x, AlgOfSize s (P.x ∘ T) x → (w (z.val x) ≤ 1 → x ∈ O) ∧ (w (z.val x) < 1 → O.valuation x < 1))
    (hs : G h ≤ s) {x : P.K} (hx : AlgOfSize h (P.x ∘ T) x) : O.valuation x = 1 ↔ w (z.val x) = 1 := by
  obtain ⟨hm, hl⟩ := valuationIff_95 hG hT hz w hO hs hx
  constructor
  · intro h1
    exact le_antisymm (hm.mp ((O.valuation_le_one_iff x).mp h1.le)) (not_lt.mp fun h => (hl.mpr h).ne h1)
  · intro h1
    exact le_antisymm ((O.valuation_le_one_iff x).mpr (hm.mpr h1.le)) (not_lt.mp fun h => (hl.mp h).ne h1)

theorem oneLeMatrixDet (hG : lamInProof a G) (hUInclusion : PairValuationSubringCondition_2 a G) {s k : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hT : IsTranscendenceBasisCondition a P T) {e r : ℕ} {t : Fin r → P.K} {b : P.K} (hreg : AlgOfSizeValuationSubringCondition k P T e t b)
    {F : Type} [Field F] [NumberField F] {z : PointImpl P.K F} (hz : AlgOfSizeCondition s (P.x ∘ T) z) (w : FinitePlace F)
    {O : ValuationSubring P.K} (setInProof_6 : ∀ q : ℚ, (q : P.K) ∈ O)
    (hO : ∀ x, AlgOfSize s (P.x ∘ T) x → (w (z.val x) ≤ 1 → x ∈ O) ∧ (w (z.val x) < 1 → O.valuation x < 1))
    (hs : G^[8] k ≤ s) (ht : ∀ j, w (z.val (t j)) ≤ 1) {v : Fin P.n → P.K} (hvImpl : OrthonormalCondition k P T v)
    (hv1 : ∀ l, w (z.val (v l)) = 1) :
    1 ≤ w (z.val b) * w (z.val (P.matrixDet v)) ^ e ∨ ∃ v', OrthonormalCondition (G k) P T v' ∧
      (∀ l, w (z.val (v' l)) = 1) ∧
        exp (Place.logNorm (.inr w)) * w (z.val (P.matrixDet v)) ≤ w (z.val (P.matrixDet v')) := by
  have hupImpl : ∀ i, i ≤ 8 → G^[i] k ≤ s := fun i hi => (hG.powBoundInProof_6 hi le_rfl).trans hs
  have hsh : ∀ i, i ≤ 7 → G (G^[i] k) ≤ s := fun i hi => by
    rw [← Function.iterate_succ_apply' G i k]
    exact hupImpl (i + 1) (by omega)
  have hA : ∀ i, i ≤ 8 → ∀ x, AlgOfSize (G^[i] k) (P.x ∘ T) x → x ∈ z.A :=
    fun i hi x hx => hz x (algOfSize (hupImpl i hi) hx)
  have hiff : ∀ i, i ≤ 7 → ∀ x, AlgOfSize (G^[i] k) (P.x ∘ T) x →
      (x ∈ O ↔ w (z.val x) ≤ 1) ∧ (O.valuation x < 1 ↔ w (z.val x) < 1) :=
    fun i hi x hx => valuationIff_95 hG hT hz w hO (hsh i hi) hx
  have hunit : ∀ i, i ≤ 7 → ∀ x, AlgOfSize (G^[i] k) (P.x ∘ T) x → (O.valuation x = 1 ↔ w (z.val x) = 1) :=
    fun i hi x hx => valuationIff_55 hG hT hz w hO (hsh i hi) hx
  have hD : HeightBounds.ArithmeticEffectiveFormCondition P T := hreg.2.1
  have hb : AlgOfSize k (P.x ∘ T) b := hreg.2.2.2.2.2.1
  have ht' : ∀ j, AlgOfSize k (P.x ∘ T) (t j) := hreg.2.2.2.2.1
  have hHt'sIdentity : ArithmeticCondition_2 O t := ⟨setInProof_6, fun j => ((hiff 0 (by norm_num) _ (ht' j)).1).mpr (ht j)⟩
  have elimInrSubfield : ∀ l, O.valuation (v l) = 1 := fun l => (hunit 0 (by norm_num) _ (hvImpl.1 l)).mpr (hv1 l)
  have hJImpl : AlgOfSize (G^[4] k) (P.x ∘ T) (P.matrixDet v) := hG.algOfSizeGen hT hD hvImpl.1
  rcases hUInclusion k P T e r t b O v hT hreg hHt'sIdentity hvImpl elimInrSubfield with hbig | ⟨v', hv', hHv, hlt⟩
  · left
    have hc : AlgOfSize (G^[5] k) (P.x ∘ T) (b * P.matrixDet v ^ e) := by
      have hw' : ∀ l, AlgOfSize (G^[4] k) (P.x ∘ T) (![b, P.matrixDet v] l) := by
        intro l
        fin_cases l
        · exact algOfSize (hG.bLePow 4 k) hb
        · exact hJImpl
      have hmonImpl : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) =
          monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
        rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
      have hq : aeval ![b, P.matrixDet v] (1 : MvPolynomial (Fin 2) ℤ) * (b * P.matrixDet v ^ e) =
          aeval ![b, P.matrixDet v] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
        simp
      have hcard : Fintype.card (Fin 2) ≤ (a + 2) ^ 2 := by
        rw [Fintype.card_fin]
        exact le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ a + 2 by omega) 2)
      rw [Function.iterate_succ_apply']
      refine (hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1).quot _ (Fin 2) _ _ hcard hw'
        ⟨X 0 * X 1 ^ e, 1, LiftLiftConditionCondition_2.boundedDegree_33 _ hmonImpl ?_,
          LiftLiftConditionCondition_2.boundedDegree_33 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X_pow]
      have := hG.addLeMax 4 k
      have := hreg.2.2.2.1
      omega
    have h1 : 1 ≤ w (z.val (b * P.matrixDet v ^ e)) :=
      not_lt.mp fun finsuppSingle_53 => not_lt.mpr hbig (((hiff 5 (by norm_num) _ hc).2).mpr finsuppSingle_53)
    have hMem_21 := hA 0 (by norm_num) b hb
    have hJA := hA 4 (by norm_num) _ hJImpl
    rwa [algebraMapInProof_2 z hMem_21 (z.A.pow_mem hJA e), LiftLiftConditionCondition_2.valuationEqUnder z hJA, map_mul, map_pow] at h1
  · right
    have hJ' : AlgOfSize (G^[5] k) (P.x ∘ T) (P.matrixDet v') := by
      rw [Function.iterate_succ_apply]
      exact hG.algOfSizeGen hT hD hv'.1
    have hTripleAtLengthIdentity : P.matrixDet v' ≠ 0 := hv'.2
    have am := hG.algOfSizeNatAbs ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
    set q := P.matrixDet v / P.matrixDet v' with hq
    have hAlgOfSizeEqBy_18 : AlgOfSize (G^[7] k) (P.x ∘ T) q := by
      have hinv : AlgOfSize (G^[6] k) (P.x ∘ T) (P.matrixDet v')⁻¹ := by
        rw [Function.iterate_succ_apply']
        exact (am _ _ _ hJ' hJ').2.2.2.1
      have hAlgOfSizeIdentity_5 : AlgOfSize (G^[6] k) (P.x ∘ T) (P.matrixDet v) :=
        algOfSize (hG.powBoundInProof_6 (by norm_num) le_rfl) hJImpl
      rw [hq, div_eq_mul_inv, Function.iterate_succ_apply']
      exact (am _ _ _ hAlgOfSizeIdentity_5 hinv).2.1
    have polynomialAeval_26 : O.valuation q < 1 := by
      by_contra hgeImpl
      push_neg at hgeImpl
      have h2 : O.valuation (P.matrixDet v') ≤ O.valuation q * O.valuation (P.matrixDet v') :=
        le_mul_of_one_le_left' hgeImpl
      rw [← map_mul, hq, div_mul_cancel₀ _ hTripleAtLengthIdentity] at h2
      exact not_lt.mpr h2 hlt
    have hwq : w (z.val q) < 1 := ((hiff 7 le_rfl _ hAlgOfSizeEqBy_18).2).mp polynomialAeval_26
    have hvalImpl : z.val (P.matrixDet v) = z.val q * z.val (P.matrixDet v') := by
      rw [← algebraMapInProof_2 z (hA 7 (by norm_num) _ hAlgOfSizeEqBy_18) (hA 5 (by norm_num) _ hJ'), hq, div_mul_cancel₀ _ hTripleAtLengthIdentity]
    refine ⟨v', hv', fun l => (hunit 1 (by norm_num) _ (hv'.1 l)).mp (hHv l), ?_⟩
    have hN := LiftLiftConditionCondition_2.idealLeOne_4 w hwq
    have hpos : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      have := NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
      exact_mod_cast Nat.zero_lt_one.trans this
    rw [show Place.logNorm (Sum.inr w : Place F) = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) from rfl,
      Real.exp_log hpos, hvalImpl, map_mul, ← mul_assoc]
    exact mul_le_of_le_one_left (apply_nonneg w _) hN

end LiftCondition_47

open LiftCondition_47 in
theorem keyMatrixDet : TowerFactorials.LiftCondition_47 := by
  intro a G G' hS hUInclusion g L s N E P T e r t b u hT hreg hu hs F _ _ z w hz hw ht hu1
  have hG := hS.1
  obtain ⟨O, setInProof_6, hO⟩ := valuationStrictBound_21 hz w hw
  have key : ∀ j ≤ L, ∃ u', OrthonormalCondition (G^[j] g) P T u' ∧ (∀ l, w (z.val (u' l)) = 1) ∧
      (1 ≤ w (z.val b) * w (z.val (P.matrixDet u')) ^ e ∨
        exp (j * Place.logNorm (.inr w)) * w (z.val (P.matrixDet u)) ≤ w (z.val (P.matrixDet u'))) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨u, hu, hu1, Or.inr (by simp)⟩
    | succ j ih =>
      intro hj
      obtain ⟨v, hvImpl, hv1, aMemB⟩ := ih (by omega)
      have hmono : G^[j] g ≤ G^[j + 1] g := hG.powBoundInProof_6 (by omega) le_rfl
      rcases aMemB with hstop | hValueNonneg_35
      · exact ⟨v, Arithmetic.DivisorialModels.LiftCondition_47.maximalIdealInProof_2 hmono hvImpl, hv1, Or.inl hstop⟩
      · have hGj : G (G^[j] g) = G^[j + 1] g := (Function.iterate_succ_apply' G j g).symm
        have h8Impl : G^[8] (G^[j] g) ≤ s := by
          rw [← Function.iterate_add_apply]
          exact (hS.powLeSize (by omega : 8 + j ≤ 99 * L) g).trans hs
        rcases oneLeMatrixDet hG hUInclusion hT (Arithmetic.DivisorialModels.LiftCondition_47.boundedDegree_81 (hG.bLePow j g) hreg) hz.specIdentity
          w setInProof_6 hO h8Impl ht hvImpl hv1 with hstop | ⟨v', hv', hHv, hstopHv⟩
        · exact ⟨v, Arithmetic.DivisorialModels.LiftCondition_47.maximalIdealInProof_2 hmono hvImpl, hv1, Or.inl hstop⟩
        · refine ⟨v', hGj ▸ hv', hHv, Or.inr ?_⟩
          calc exp (((j + 1 : ℕ) : ℝ) * Place.logNorm (.inr w)) * w (z.val (P.matrixDet u))
              = exp (Place.logNorm (.inr w)) *
                  (exp ((j : ℝ) * Place.logNorm (.inr w)) * w (z.val (P.matrixDet u))) := by
                rw [← mul_assoc, ← Real.exp_add]
                congr 2
                push_cast
                ring
            _ ≤ exp (Place.logNorm (.inr w)) * w (z.val (P.matrixDet v)) :=
                mul_le_mul_of_nonneg_left hValueNonneg_35 (exp_pos _).le
            _ ≤ w (z.val (P.matrixDet v')) := hstopHv
  obtain ⟨u', hu', hAlgOfSizeIdentity_2, aMemB⟩ := key L le_rfl
  exact ⟨u', Arithmetic.DivisorialModels.LiftCondition_47.maximalIdealInProof_2 ((hS.powLeSize (by omega : L ≤ 99 * L) g).trans hs) hu',
    hAlgOfSizeIdentity_2, aMemB⟩

end Arithmetic.TowerFactorials

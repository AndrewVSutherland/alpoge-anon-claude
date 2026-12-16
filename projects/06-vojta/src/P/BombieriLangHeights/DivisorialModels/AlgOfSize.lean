module
public import P.BombieriLangHeights.DivisorialModels.LiftSchemeSettingCondition
import P.VarietiesOverNumberFields.PlacesAndVarieties.NormIdentityNormNonneg
import P.BombieriLangHeights.DivisorialModels.LogNonneg
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.BombieriLangHeights.DivisorialModels.AlgOfSizeMatrixDet

@[expose] public section

noncomputable section
namespace Arithmetic.DivisorialModels
open AbcStatement NumberField MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties
open Arithmetic.ExplicitHeights.LiftLangCondition (algOfSize pointEq algebraMapInProof_2 boundedDegree_9)

namespace LiftLiftConditionCondition_2

theorem boundEqOne_2 {F : Type} [Field F] [NumberField F] (w : Place F) {a c : ℕ} (h : a ≤ c)
    (hc : w.bound (factorial c) = 1) : w.bound (factorial a) = 1 := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : factorial c = factorial a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (normIdentityNormNonneg F).2.1 w
  rw [he, (hl (factorial a) ⟨m, hm0⟩).2.1] at hc
  have h1 := (hl (factorial a) 1).1
  have h2 := (hl ⟨m, hm0⟩ 1).1
  exact le_antisymm (by nlinarith) h1

theorem valuationEqUnder {K F : Type} [Field K] [Field F] (z : PointImpl K F) {a : K} (ha : a ∈ z.A) (k : ℕ) :
    z.val (a ^ k) = z.val a ^ k := by
  rw [pointEq z ha, pointEq z (z.A.pow_mem ha k), ← map_pow]
  exact congrArg z.φ (Subtype.ext (by simp))

theorem idealLeOne_4 {F : Type} [Field F] [NumberField F] (v : FinitePlace F) {x : F} (h : v x < 1) :
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) * v x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have hN : (1 : NNReal) < (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) :=
    NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal
  have hvalImpl : v.maximalIdeal.valuation F x ≠ 0 := by simpa using hx
  have key : v x = (((Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) ^ (WithZero.unzero hvalImpl).toAdd : NNReal) : ℝ) := by
    rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ hvalImpl]
  set k := (WithZero.unzero hvalImpl).toAdd
  set N : NNReal := (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) with hXIdentity_2
  have hN' : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ) = (N : ℝ) := by simp [hXIdentity_2]
  rw [key, hN']
  rw [key] at h
  have h' : N ^ k < 1 := by exact_mod_cast h
  have hk : k < 0 := by
    by_contra hk
    push_neg at hk
    exact absurd h' (not_lt.mpr (one_le_zpow₀ hN.le hk))
  have hle : N * N ^ k ≤ 1 := by
    rw [← zpow_one_add₀ (ne_of_gt (zero_lt_one.trans hN))]
    exact zpow_le_one_of_nonpos₀ hN.le (by omega)
  exact_mod_cast hle

theorem maximalIdealInProof_2 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {u : Fin P.n → P.K} (h : g ≤ g')
    (hu : OrthonormalCondition g P T u) : OrthonormalCondition g' P T u :=
  ⟨fun l => algOfSize h (hu.1 l), hu.2⟩

theorem boundedDegree_33 {σ : Type} {g : ℕ} {p : MvPolynomial σ ℤ} (m : σ →₀ ℕ) (hp : p = monomial m 1)
    (hd : p.totalDegree ≤ g) : Bounded g p := by
  classical
  refine ⟨hd, ?_⟩
  rw [hp, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl]
  simpa using Nat.one_le_two_pow

end LiftLiftConditionCondition_2

open LiftLiftConditionCondition_2 in
theorem algOfSize_17 : LiftLiftConditionCondition_2 := by
  intro G G' liftInProof_39 hL depInProof_133 hUInclusion g L P T e s t b u hQ _ hreg hu F _ _ z w hz hw htwImpl hu1
  subst hQ
  have hG := liftInProof_39.1
  have hP : AlgebraicIndependentAlgOfSize g P T := hreg.1
  have hT : HeightBounds.ArithmeticEffectiveFormCondition P T := hreg.2.1
  have he : e ≤ g := hreg.2.2.2.1
  have ht : ∀ j, AlgOfSize g (P.x ∘ T) (t j) := hreg.2.2.2.2.1
  have hb : AlgOfSize g (P.x ∘ T) b := hreg.2.2.2.2.2.1
  have hn : P.n ≤ g := LangCondition_3.gBound_2 hP
  let E : FieldCharZeroCharZeroQuotData := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  set g₂ := G^[6] g
  have hupImpl : ∀ i, i ≤ 6 → G^[i] g ≤ g₂ := fun i hi => hG.powLeSize hi le_rfl
  have heightLeFinrank : ∀ i, i ≤ 6 → ∀ x, AlgOfSize (G^[i] g) (P.x ∘ T) x → AlgOfSize g₂ E.y x :=
    fun i hi x hx => algOfSize (hupImpl i hi) hx
  have hHmonoIdentity_4 : G g₂ ≤ G' g := liftInProof_39.le (i := 7) (Function.iterate_succ_apply' G 6 g).ge (by norm_num)
  have hA : ∀ i, i ≤ 6 → ∀ x, AlgOfSize (G^[i] g) (P.x ∘ T) x → x ∈ z.A :=
    fun i hi x hx => hz x (algOfSize (liftInProof_39.le (i := i) le_rfl (by omega)) hx)
  have hJImpl : AlgOfSize (G^[3] g) (P.x ∘ T) (P.matrixDet u) :=
    (LangCondition_3.algOfSizeMatrixDet hG hL hP hT hb hu.1).1
  have hc : AlgOfSize (G^[4] g) (P.x ∘ T) (b * P.matrixDet u ^ e) := by
    have hw' : ∀ l, AlgOfSize (G^[3] g) E.y (![b, P.matrixDet u] l) := by
      intro l
      fin_cases l
      · exact algOfSize (hG.bLePow 3 g) hb
      · exact hJImpl
    have hmonImpl : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) =
        monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
      rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    have hq : aeval ![b, P.matrixDet u] (1 : MvPolynomial (Fin 2) ℤ) * (b * P.matrixDet u ^ e) =
        aeval ![b, P.matrixDet u] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
      simp
    rw [Function.iterate_succ_apply']
    refine (hL.2.1 E (G^[3] g) (Fin 2)).1 _ _ hw' ⟨X 0 * X 1 ^ e, 1, boundedDegree_33 _ hmonImpl ?_,
      boundedDegree_33 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X_pow]
    have := hG.addLeMax 3 g
    omega
  obtain ⟨O, hCard_14, hO⟩ := depInProof_133 E g₂ F z w (show Fintype.card (Fin P.n) ≤ g₂ by simpa using hn.trans (hupImpl 0 (by norm_num)))
    (fun f hf => hz f (algOfSize hHmonoIdentity_4 hf)) (boundEqOne_2 _ hHmonoIdentity_4 hw)
  have hunit : ∀ x, AlgOfSize g₂ E.y x → w (z.val x) = 1 → O.valuation x = 1 := by
    intro x hx h1
    obtain ⟨hm, hl⟩ := hO x hx
    exact le_antisymm ((O.valuation_le_one_iff x).mpr (hm.mpr h1.le)) (not_lt.mp fun h => (hl.mp h).ne h1)
  have hPowerSeriesDistinct : ∀ x, AlgOfSize g₂ E.y x → O.valuation x = 1 → w (z.val x) = 1 := by
    intro x hx h1
    obtain ⟨hm, hl⟩ := hO x hx
    exact le_antisymm (hm.mp ((O.valuation_le_one_iff x).mp h1.le)) (not_lt.mp fun h => (hl.mpr h).ne h1)
  have hHt'sIdentity : ArithmeticCondition_2 O t := ⟨hCard_14, fun j => (hO (t j) (heightLeFinrank 0 (by norm_num) _ (ht j))).1.mpr (htwImpl j)⟩
  rcases hUInclusion g P T e s t b O u hreg hHt'sIdentity hu fun l => hunit _ (heightLeFinrank 0 (by norm_num) _ (hu.1 l)) (hu1 l) with
    hbig | ⟨u', hu', hAlgOfSizeIdentity_2, hlt⟩
  ·
    refine ⟨u, maximalIdealInProof_2 (liftInProof_39.le (i := 0) le_rfl (by norm_num)) hu, hu1, Or.inl ?_⟩
    have h1 : 1 ≤ w (z.val (b * P.matrixDet u ^ e)) :=
      not_lt.mp fun h => not_lt.mpr hbig ((hO _ (heightLeFinrank 4 (by norm_num) _ hc)).2.mpr h)
    have hMem_21 := hA 0 (by norm_num) b hb
    have hJA := hA 3 (by norm_num) _ hJImpl
    rwa [algebraMapInProof_2 z hMem_21 (z.A.pow_mem hJA e), valuationEqUnder z hJA, map_mul, map_pow] at h1
  ·
    have hJ' : AlgOfSize (G^[4] g) (P.x ∘ T) (P.matrixDet u') :=
      (LangCondition_3.algOfSizeMatrixDet hG hL (boundedDegree_9 (hG.bLePow 1 g) hP) hT
        (algOfSize (hG.bLePow 1 g) hb) hu'.1).1
    have hTripleAtLengthIdentity : P.matrixDet u' ≠ 0 := hu'.2
    set q := P.matrixDet u / P.matrixDet u' with hq
    have hAlgOfSizeEqBy_18 : AlgOfSize (G^[6] g) (P.x ∘ T) q := by
      have hinv : AlgOfSize (G^[5] g) E.y (P.matrixDet u')⁻¹ := by
        rw [Function.iterate_succ_apply']
        exact (hL.1 E (G^[4] g) _ _ hJ' hJ').2.2.2.1
      have isCMCondition_4 : AlgOfSize (G^[5] g) E.y (P.matrixDet u) := algOfSize (hG.powLeSize (by norm_num) le_rfl) hJImpl
      rw [hq, div_eq_mul_inv, Function.iterate_succ_apply']
      exact (hL.1 E (G^[5] g) _ _ isCMCondition_4 hinv).2.1
    have polynomialAeval_26 : O.valuation q < 1 := by
      by_contra h
      push_neg at h
      have h2 : O.valuation (P.matrixDet u') ≤ O.valuation q * O.valuation (P.matrixDet u') :=
        le_mul_of_one_le_left' h
      rw [← map_mul, hq, div_mul_cancel₀ _ hTripleAtLengthIdentity] at h2
      exact not_lt.mpr h2 hlt
    have hwq : w (z.val q) < 1 := ((hO q (heightLeFinrank 6 le_rfl _ hAlgOfSizeEqBy_18)).2).mp polynomialAeval_26
    have hvalImpl : z.val (P.matrixDet u) = z.val q * z.val (P.matrixDet u') := by
      rw [← algebraMapInProof_2 z (hA 6 le_rfl _ hAlgOfSizeEqBy_18) (hA 4 (by norm_num) _ hJ'), hq, div_mul_cancel₀ _ hTripleAtLengthIdentity]
    refine ⟨u', maximalIdealInProof_2 (liftInProof_39.le (i := 1) le_rfl (by norm_num)) hu',
      fun l => hPowerSeriesDistinct _ (heightLeFinrank 1 (by norm_num) _ (hu'.1 l)) (hAlgOfSizeIdentity_2 l), Or.inr ?_⟩
    have hN := idealLeOne_4 w hwq
    have hpos : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      have := NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
      exact_mod_cast Nat.zero_lt_one.trans this
    rw [show Place.logNorm (Sum.inr w : Place F) = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) from rfl,
      Nat.cast_one, one_mul, Real.exp_log hpos, hvalImpl, map_mul, ← mul_assoc]
    exact mul_le_of_le_one_left (apply_nonneg w _) hN

end Arithmetic.DivisorialModels

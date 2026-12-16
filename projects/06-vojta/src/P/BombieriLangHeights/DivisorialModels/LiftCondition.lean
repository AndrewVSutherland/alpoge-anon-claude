module
public import P.BombieriLangHeights.DivisorialModels.LiftSchemeSettingCondition
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.BombieriLangHeights.DivisorialModels.LogNonneg
import P.BombieriLangHeights.DivisorialModels.AlgOfSizeMatrixDet
import P.BombieriLangHeights.DivisorialModels.Shift

@[expose] public section

noncomputable section
namespace Arithmetic.DivisorialModels
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
open Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Arithmetic.ExplicitHeights
open Arithmetic.ExplicitHeights.LiftLangCondition (algOfSize)

namespace LiftCondition_32

theorem pairIdentity_4 (P : Pair) (u : Fin P.n → P.K) : P.matrixDet u = arithmeticEqMvPolynomial P.aevalEqPolynomial u / ∏ i, u i := by
  unfold Pair.matrixDet arithmeticEqMvPolynomial
  rw [div_eq_mul_inv, ← Finset.prod_inv_distrib, mul_comm, ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp [div_eq_inv_mul]

theorem valuationIdentity_89 (P : Pair) (O : ValuationSubring P.K) {u : Fin P.n → P.K}
    (hu : ∀ l, O.valuation (u l) = 1) : O.valuation (P.matrixDet u) = O.valuation (arithmeticEqMvPolynomial P.aevalEqPolynomial u) := by
  rw [pairIdentity_4, map_div₀, map_prod]
  simp [hu]

theorem oMembership_4 {K : Type} [Field K] [CharZero K] {n : ℕ} (O : ValuationSubring K) (D : Fin n → Derivation ℚ K K)
    {u : Fin n → K} (hD : ∀ j, ∀ x ∈ O, D j x ∈ O) (hu : ∀ l, u l ∈ O) : arithmeticEqMvPolynomial D u ∈ O := by
  let M : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ⟨D j (u i), hD j _ (hu i)⟩
  have h : arithmeticEqMvPolynomial D u = O.subtype M.det := by
    rw [RingHom.map_det]
    rfl
  rw [h]
  exact M.det.2

theorem huInProof_2 {K : Type} [Field K] [CharZero K] {n g g' : ℕ} {z : Fin n → K} (h : g ≤ g') (hz : IndexMatrixCondition g z) :
    IndexMatrixCondition g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hi, hn.trans h, s, hs.trans h, w, fun l => algOfSize h (hw l), hgen⟩

theorem langConditionGBound {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : AlgebraicIndependentAlgOfSize g P T) :
    IndexMatrixCondition (g + 1) (P.x ∘ T) :=
  ⟨h.2.1, (LangCondition_3.gBound_2 h).trans (Nat.le_succ g), P.M + 1, by have := h.1; omega, P.x,
    fun b => algOfSize (Nat.le_succ g) (h.2.2.1 b), P.hIntermediateFieldEqTop⟩

theorem boundedDegree_33 {σ : Type} {g : ℕ} {p : MvPolynomial σ ℤ} (m : σ →₀ ℕ) (hp : p = monomial m 1)
    (hd : p.totalDegree ≤ g) : Bounded g p := by
  classical
  refine ⟨hd, ?_⟩
  rw [hp, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl]
  simpa using Nat.one_le_two_pow

end LiftCondition_32

open LiftCondition_32 in
theorem liftCondition_43 : LiftCondition_32 := by
  intro hcomapEq G G' hG hS hRb hSt g P T e s t b O u hR hHt'sIdentity hu hunit
  obtain ⟨logHeightInProof_8, finrankInProof_22, -, he, ht, hb, hb0Impl, hreg⟩ := hR
  obtain ⟨hHu'v, hJ0Impl⟩ := hu
  have hgood := hG.1
  have hupImpl : ∀ i, g ≤ G^[i] g := fun i => hgood.bLePow i g
  have hg1 : ∀ i, 1 ≤ i → g + 1 ≤ G^[i] g := fun i hi => by have := hgood.addLeMax i g; omega
  have hn : P.n ≤ g := LangCondition_3.gBound_2 logHeightInProof_8
  let E := LiftLangCondition_3.indepInProof_4 P T logHeightInProof_8.2.1
  have hcard : Fintype.card E.τ = P.n := Fintype.card_fin _
  have hMapZeroDistinct_2 : arithmeticEqMvPolynomial P.aevalEqPolynomial u ≠ 0 := fun h => hJ0Impl (by rw [pairIdentity_4, h, zero_div])
  obtain ⟨hind, D, hDd, hchain⟩ := (hcomapEq P.K P.n P.aevalEqPolynomial u).2 hMapZeroDistinct_2
  have hupd := (hcomapEq P.K P.n D u).1 hDd
  obtain ⟨hHu_4, htrImpl⟩ := hRb (g + 1) P.K P.n (P.x ∘ T) u (langConditionGBound logHeightInProof_8) hind
    fun l => algOfSize (Nat.le_succ g) (hHu'v l)
  have hconst : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize (G g) (P.x ∘ T) (m : P.K) :=
    fun m hm => (hS.1 E g b b hb hb).2.2.2.2.2 m hm
  have hfam : ∀ l, E.FamImpl (G g) fun i => P.aevalEqPolynomial l (E.y i) := by
    intro l
    refine ⟨by rw [hcard]; exact hn.trans (hgood.valuationStrictBound_2 g).le, by rw [hcard]; exact hn.trans (hgood.valuationStrictBound_2 g).le,
      fun i => ?_⟩
    change AlgOfSize (G g) (P.x ∘ T) (P.aevalEqPolynomial l (P.x (T i)))
    rw [finrankInProof_22 i l]
    split_ifs
    · simpa using hconst 1 (by simp [Nat.one_le_two_pow])
    · simpa using hconst 0 (by simp)
  have hJImpl : AlgOfSize (G^[3] g) (P.x ∘ T) (arithmeticEqMvPolynomial P.aevalEqPolynomial u) :=
    (hS.2.1 E (G (G g)) (Fin P.n)).2 (Matrix.of fun i j => P.aevalEqPolynomial j (u i))
      (by rw [Fintype.card_fin]; exact hn.trans (hupImpl 2))
      fun i l => hS.2.2.2.2.2.2.2.1 E (G g) (P.aevalEqPolynomial l) (u i) (hfam l) (algOfSize (hgood.valuationStrictBound_2 g).le (hHu'v i))
  have hc : AlgOfSize (G^[4] g) (P.x ∘ T) (b * arithmeticEqMvPolynomial P.aevalEqPolynomial u ^ e) := by
    have hw : ∀ l, AlgOfSize (G^[3] g) E.y (![b, arithmeticEqMvPolynomial P.aevalEqPolynomial u] l) := by
      intro l
      fin_cases l
      · exact algOfSize (hupImpl 3) hb
      · exact hJImpl
    have hmonImpl : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) = monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
      rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    have hq : aeval ![b, arithmeticEqMvPolynomial P.aevalEqPolynomial u] (1 : MvPolynomial (Fin 2) ℤ) * (b * arithmeticEqMvPolynomial P.aevalEqPolynomial u ^ e) =
        aeval ![b, arithmeticEqMvPolynomial P.aevalEqPolynomial u] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
      simp
    rw [Function.iterate_succ_apply']
    refine (hS.2.1 E (G^[3] g) (Fin 2)).1 _ _ hw ⟨X 0 * X 1 ^ e, 1, boundedDegree_33 _ hmonImpl ?_,
      boundedDegree_33 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X_pow]
    have := hgood.addLeMax 3 g
    omega
  have hPowEqPowBound_13 : G (g + 1) ≤ G^[5] g :=
    (hgood.1 (hg1 4 (by norm_num))).trans_eq (Function.iterate_succ_apply' G 4 g).symm
  have hcu : AlgOfSize (G^[5] g) u (b * arithmeticEqMvPolynomial P.aevalEqPolynomial u ^ e) := by
    rw [Function.iterate_succ_apply']
    exact (htrImpl (G^[4] g) (hg1 4 (by norm_num)) _).1 hc
  have htu : ∀ j, AlgOfSize (G^[5] g) u (t j) := fun j =>
    algOfSize hPowEqPowBound_13 ((htrImpl (g + 1) le_rfl (t j)).1 (algOfSize (Nat.le_succ g) (ht j)))
  by_cases hcaseImpl : ∃ x ∈ O, AlgOfSize (G (G^[5] g)) u x ∧ ∃ j, D j x ∉ O
  ·
    obtain ⟨x, hxO, hxs, j, hxj⟩ := hcaseImpl
    right
    have hxb : AlgOfSize (G^[7] g) (P.x ∘ T) x := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (htrImpl _ ((hg1 6 (by norm_num)).trans_eq (Function.iterate_succ_apply' G 5 g)) x).2 hxs
    obtain ⟨y, hy1, hyDImpl, hysImpl⟩ : ∃ y, O.valuation y = 1 ∧ D j y = D j x ∧ AlgOfSize (G^[9] g) (P.x ∘ T) y := by
      by_cases hx1 : O.valuation x = 1
      · exact ⟨x, hx1, rfl, algOfSize (hgood.powLeSize (by norm_num) le_rfl) hxb⟩
      · have hValuationEqLtOfLeOfNe : O.valuation x < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff x).2 hxO) hx1
        have hA := hS.1 E (G^[7] g) x x hxb hxb
        have h1 : AlgOfSize (G^[8] g) (P.x ∘ T) (1 : P.K) := by
          rw [Function.iterate_succ_apply']
          have h1Impl := hA.2.2.2.2.2 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
          rw [Int.cast_one] at h1Impl
          exact h1Impl
        refine ⟨1 + x, Valuation.map_one_add_of_lt _ hValuationEqLtOfLeOfNe, by simp, ?_⟩
        rw [Function.iterate_succ_apply']
        exact (hS.1 E (G^[8] g) 1 x h1 (algOfSize (hgood.powLeSize (by norm_num) le_rfl) hxb)).1
    have hPowerSeriesDistinct : ∀ l, O.valuation (Function.update u j y l) = 1 := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using hy1
      · simpa [hl] using hunit l
    have hUpdateEqMul : arithmeticEqMvPolynomial P.aevalEqPolynomial (Function.update u j y) = D j x * arithmeticEqMvPolynomial P.aevalEqPolynomial u := by
      rw [hchain (Function.update u j y), hupd j y, hyDImpl]
    have hDx : 1 < O.valuation (D j x) := by
      rw [← not_le, O.valuation_le_one_iff]
      exact hxj
    have hlt : O.valuation (P.matrixDet u) < O.valuation (P.matrixDet (Function.update u j y)) := by
      rw [valuationIdentity_89 P O hunit, valuationIdentity_89 P O hPowerSeriesDistinct, hUpdateEqMul, map_mul]
      have hpos : 0 < O.valuation (arithmeticEqMvPolynomial P.aevalEqPolynomial u) := by
        rw [zero_lt_iff]
        exact (Valuation.ne_zero_iff _).2 hMapZeroDistinct_2
      simpa using mul_lt_mul_of_pos_right hDx hpos
    refine ⟨Function.update u j y, ⟨fun l => ?_, fun h0 => ?_⟩, hPowerSeriesDistinct, hlt⟩
    · rcases eq_or_ne l j with rfl | hl
      · simpa using algOfSize (hG.le le_rfl (by norm_num : 9 ≤ 99)) hysImpl
      · simpa [hl] using algOfSize (hG.le (hupImpl 0) (by norm_num)) (hHu'v l)
    · rw [h0, map_zero] at hlt
      exact absurd hlt (not_lt.2 zero_le')
  ·
    push_neg at hcaseImpl
    by_cases hvImpl : 1 ≤ O.valuation (b * P.matrixDet u ^ e)
    · exact Or.inl hvImpl
    exfalso
    push_neg at hvImpl
    have hvc : O.valuation (b * arithmeticEqMvPolynomial P.aevalEqPolynomial u ^ e) < 1 := by
      rwa [map_mul, map_pow, ← valuationIdentity_89 P O hunit, ← map_pow, ← map_mul]
    have hOu : ArithmeticCondition_2 O u := ⟨hHt'sIdentity.1, fun l => (O.valuation_le_one_iff _).1 (hunit l).le⟩
    obtain ⟨O', hdivImpl, hKaehlerDifferentialEqBy, hdom⟩ := hSt (G^[5] g) P.K O P.n u D (b * arithmeticEqMvPolynomial P.aevalEqPolynomial u ^ e)
      (huInProof_2 hPowEqPowBound_13 hHu_4) hDd hOu (mul_ne_zero hb0Impl (pow_ne_zero _ hMapZeroDistinct_2)) hcu hvc hcaseImpl
    have hArithmeticConditionIdentity : ArithmeticCondition_2 O' t := ⟨fun q => by simpa using hdivImpl.1 q, fun j => (hdom _ (htu j)).1 (hHt'sIdentity.2 j)⟩
    obtain ⟨u', hAlgOfSizeIdentity_2, hu'v⟩ := hreg O' hdivImpl hArithmeticConditionIdentity
    have hc' := (hdom _ hcu).2 hvc
    have hValuationEqValuationLeOneIff : O'.valuation (arithmeticEqMvPolynomial D u') ≤ 1 :=
      (O'.valuation_le_one_iff _).2 (oMembership_4 O' D hKaehlerDifferentialEqBy fun l => (O'.valuation_le_one_iff _).1 (hAlgOfSizeIdentity_2 l).le)
    have heq : O'.valuation (b * P.matrixDet u' ^ e) =
        O'.valuation (b * arithmeticEqMvPolynomial P.aevalEqPolynomial u ^ e) * O'.valuation (arithmeticEqMvPolynomial D u') ^ e := by
      rw [map_mul, map_pow, valuationIdentity_89 P O' hAlgOfSizeIdentity_2, hchain u', map_mul, map_mul, map_pow, mul_pow]
      ac_rfl
    have hlt : O'.valuation (b * P.matrixDet u' ^ e) < 1 := by
      rw [heq]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' hValuationEqValuationLeOneIff e)) hc'
    exact absurd hu'v (not_le.2 hlt)


end Arithmetic.DivisorialModels

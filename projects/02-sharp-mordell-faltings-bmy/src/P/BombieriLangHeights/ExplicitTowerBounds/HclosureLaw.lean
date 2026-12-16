module
public import P.BombieriLangHeights.ExplicitTowerBounds.DerivIdealSheafIteratePowLe
import P.BombieriLangHeights.DivisorialModels.LiftCondition

@[expose] public section

noncomputable section
namespace Arithmetic.TowerFactorials
open AbcStatement NumberField MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Arithmetic.DivisorialModels
open Arithmetic.ExplicitHeights Arithmetic.ExplicitHeights.LiftLangCondition

namespace LiftConditionCondition_9

theorem normIdentity_49 (hPL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (w : Place F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  have hl := (hPL F).1 w
  induction e with
  | zero =>
    have h1 : w.norm 1 * w.norm 1 = w.norm 1 * 1 := by rw [← (hl 1 1).1, mul_one, mul_one]
    have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (((hl 1 1).2.2.2.1).1 h)
    rw [pow_zero, pow_zero]
    exact mul_left_cancel₀ h0 h1
  | succ e ih => rw [pow_succ, pow_succ, (hl _ _).1, ih]

theorem powIdentity_699 {K F : Type} [Field K] [Field F] (z : PointImpl K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A)
    (e : ℕ) : z.val (b * a ^ e) = z.val b * z.val a ^ e := by
  rw [algebraMapInProof_2 z hb (z.A.pow_mem ha e), pointEq z (z.A.pow_mem ha e), pointEq z ha]
  congr 1
  exact map_pow z.φ ⟨a, ha⟩ e

end LiftConditionCondition_9

open LiftConditionCondition_9 Arithmetic.DivisorialModels.LiftCondition_32 in
theorem hclosureLaw : TowerFactorials.LiftConditionCondition_9 := by
  intro hPL a G G' hG hLF g s N E P T e r n t b hclosureImpl coeEvalRingHom hs F _ _ z w hz ht
  obtain ⟨-, finrankInProof_22, he, hHnorm_6, hHnorm_10, -, -⟩ := id coeEvalRingHom
  have hT := hG.1
  have law := hT.field P.K P.n (P.x ∘ T) hclosureImpl.1 hclosureImpl.2.1
  have hgs : ∀ i ≤ 99, G^[i] g ≤ s := fun i hi => (hG.le hi le_rfl).trans hs
  have hL : ∀ u, OrthonormalCondition (G g) P T u → AlgOfSize (G^[5] g) (P.x ∘ T) (P.matrixDet u) :=
    fun u hu => hT.algOfSizeGen hclosureImpl finrankInProof_22 hu.1
  have hprodImpl : ∀ u i, OrthonormalCondition (G g) P T u → AlgOfSize (G^[6] g) (P.x ∘ T) (b i * P.matrixDet u ^ e) := by
    intro u i hu
    have hw : ∀ l, AlgOfSize (G^[5] g) (P.x ∘ T) (![b i, P.matrixDet u] l) := by
      intro l
      fin_cases l
      · exact algOfSize (hT.bLePow 5 g) (hHnorm_10 i)
      · exact hL u hu
    have hmonImpl : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) = monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
      rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    have hq : aeval ![b i, P.matrixDet u] (1 : MvPolynomial (Fin 2) ℤ) * (b i * P.matrixDet u ^ e) =
        aeval ![b i, P.matrixDet u] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
      simp
    have hcard : Fintype.card (Fin 2) ≤ (a + 2) ^ 2 := by
      rw [Fintype.card_fin]
      exact le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ a + 2) 2)
    rw [Function.iterate_succ_apply']
    refine law.quot (G^[5] g) (Fin 2) _ _ hcard hw ⟨X 0 * X 1 ^ e, 1, boundedDegree_33 _ hmonImpl ?_,
      boundedDegree_33 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X_pow]
    have := hT.addLeMax 5 g
    omega
  let A : Set P.K := Set.range t
  let B : Set P.K := {c | ∃ u i, OrthonormalCondition (G g) P T u ∧ c = b i * P.matrixDet u ^ e}
  have hAB : ∀ x ∈ A ∪ B, AlgOfSize s (P.x ∘ T) x := by
    rintro x (⟨j, rfl⟩ | ⟨u, i, hu, rfl⟩)
    · exact algOfSize (hgs 0 (by norm_num)) (hHnorm_6 j)
    · exact algOfSize (hgs 6 (by norm_num)) (hprodImpl u i hu)
  have hvalImpl : ∀ O : ValuationSubring P.K, ArithmeticCondition_2 O (fun x : A => (x : P.K)) → ∃ c ∈ B, 1 ≤ O.valuation c := by
    intro O hO
    obtain ⟨u, i, hu, hle⟩ := hLF g P T e r n t b hclosureImpl coeEvalRingHom O ⟨hO.1, fun j => hO.2 ⟨t j, j, rfl⟩⟩
    exact ⟨_, ⟨u, i, hu, rfl⟩, hle⟩
  obtain ⟨c, ⟨u, i, hu, rfl⟩, hc⟩ := hz.transfer A B hAB hvalImpl w (by rintro x ⟨j, rfl⟩; exact ht j)
  have hMem_21 : b i ∈ z.A := hz.specIdentity _ (algOfSize (hgs 0 (by norm_num)) (hHnorm_10 i))
  have locInProof_63 : P.matrixDet u ∈ z.A := hz.specIdentity _ (algOfSize (hgs 5 (by norm_num)) (hL u hu))
  have hnorm := (hPL F).1 w
  rw [powIdentity_699 z locInProof_63 hMem_21, (hnorm _ _).1, normIdentity_49 hPL w] at hc
  have hIndexNeSubgroup : z.val (P.matrixDet u) ≠ 0 := by
    intro h0
    have hSumUnivSixIdentity : G (G^[5] g) ≤ s := by
      rw [← Function.iterate_succ_apply' G 5 g]
      exact hgs 6 (by norm_num)
    have h1 := hT.valuationNeZero hclosureImpl.1.1 hSumUnivSixIdentity hz.specIdentity (hL u hu) hu.2
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have complexInProof_10 : z.val (b i) ≠ 0 := by
    intro h0
    rw [h0, (hnorm 0 0).2.2.2.1.2 rfl, zero_mul, mul_zero] at hc
    exact absurd hc (by norm_num)
  exact ⟨u, i, ⟨fun l => algOfSize (hgs 1 (by norm_num)) (hu.1 l), hu.2⟩, complexInProof_10, hIndexNeSubgroup, hc⟩

end Arithmetic.TowerFactorials

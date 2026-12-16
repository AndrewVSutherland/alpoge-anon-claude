module
public import P.BombieriLangHeights.DivisorialModels.LiftSchemeSettingCondition
import P.VarietiesOverNumberFields.PlacesAndVarieties.NormIdentityNormNonneg
import P.BombieriLangHeights.DivisorialModels.LogNonneg
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.DivisorialModels
open AbcStatement NumberField MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties
open Arithmetic.ExplicitHeights.LiftLangCondition (algOfSize pointEq algebraMapInProof_2)

namespace LiftCondition_108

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

theorem valuationEqOne {K F : Type} [Field K] [Field F] (z : PointImpl K F) : z.val 1 = 1 := by
  rw [pointEq z z.A.one_mem]
  exact map_one z.φ

theorem valueEqZero_2 {K F : Type} [Field K] [Field F] (z : PointImpl K F) : z.val 0 = 0 := by
  rw [pointEq z z.A.zero_mem]
  exact map_zero z.φ

theorem mulLeOfLeOneLeftValuation {K : Type} [Field K] (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h1 : O.valuation x ≤ 1) (h2 : O.valuation x⁻¹ < 1) : False := by
  have h := (mul_le_of_le_one_left' h1 : O.valuation x * O.valuation x⁻¹ ≤ O.valuation x⁻¹)
  rw [← map_mul, mul_inv_cancel₀ hx, map_one] at h
  exact lt_irrefl _ (h.trans_lt h2)

end LiftCondition_108

open LiftCondition_108 in
theorem hPdimTHcard : LiftCondition_108 := by
  classical
  intro G G' liftInProof_39 hL hC hPdimT E g F _ _ z w hcard hz hw
  have hG := liftInProof_39.1
  set g₀ := G g
  have hAevalIff : g ≤ g₀ := hG.bLePow 1 g
  have hLeRflIdentity_47 : g₀ ≤ G' g := liftInProof_39.le (i := 1) le_rfl (by norm_num)
  have hτ : Fintype.card E.τ ≤ g₀ := hcard.trans hAevalIff
  obtain ⟨hSfLeMul, hSc⟩ := hC E g₀ hτ
  let S : Set E.K := {f | AlgOfSize g₀ E.y f}
  have : Fintype S := hSfLeMul.fintype
  have hcardS : Fintype.card S ≤ G g₀ := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact hSc
  set g₁ := G^[2] g
  have hLeRflIdentity_5 : G g₀ ≤ g₁ := le_rfl
  have hBoundInProof_12 : g₀ ≤ g₁ := hG.bLePow 1 g₀
  have hLeRflIdentity_29 : g₁ ≤ G' g := liftInProof_39.le (i := 2) le_rfl (by norm_num)
  have hPowEqIterateSuccApply : G g₁ ≤ G' g := liftInProof_39.le (i := 3) (Function.iterate_succ_apply' G 2 g).ge (by norm_num)
  let α := {f : S // w (z.val f) ≤ 1}
  let β := {f : S // w (z.val f) < 1}
  let a : α → E.K := fun f => f.1.1
  let b : β → E.K := fun f => f.1.1
  have hFa : E.FamImpl g₁ a :=
    ⟨hτ.trans hBoundInProof_12, (Fintype.card_subtype_le _).trans (hcardS.trans hLeRflIdentity_5), fun f => algOfSize hBoundInProof_12 f.1.2⟩
  have modelInProof_49 : E.FamImpl g₁ b :=
    ⟨hτ.trans hBoundInProof_12, (Fintype.card_subtype_le _).trans (hcardS.trans hLeRflIdentity_5), fun f => algOfSize hBoundInProof_12 f.1.2⟩
  have hgen : AlgOfSizeCondition (G g₁) E.y z := fun f hf => hz f (algOfSize hPowEqIterateSuccApply hf)
  have hw₁ : Place.bound (.inr w) (factorial g₁) = 1 := boundEqOne_2 _ hLeRflIdentity_29 hw
  have hw₂ : Place.bound (.inr w) (factorial (G g₁)) = 1 := boundEqOne_2 _ hPowEqIterateSuccApply hw
  obtain ⟨O, hMulActionIdentity, hOb⟩ : ∃ O : ValuationSubring E.K, ArithmeticCondition_2 O a ∧ ∀ j, O.valuation (b j) < 1 := by
    by_contra hno
    push_neg at hno
    obtain ⟨j, hj⟩ := hPdimT E g₁ α β a b hFa modelInProof_49 hno F z (.inr w) hgen fun i => by
      rw [hw₁]
      exact i.2
    rw [hw₂, one_mul] at hj
    exact not_lt.mpr hj j.2
  refine ⟨O, hMulActionIdentity.1, fun x hx => ?_⟩
  have hx₀ : AlgOfSize g₀ E.y x := algOfSize hAevalIff hx
  have hxi : AlgOfSize g₀ E.y x⁻¹ := (hL.1 E g x x hx hx).2.2.2.1
  have hxA : x ∈ z.A := hz x (algOfSize hLeRflIdentity_47 hx₀)
  have hHstop : x⁻¹ ∈ z.A := hz _ (algOfSize hLeRflIdentity_47 hxi)
  have hinv : x ≠ 0 → w (z.val x⁻¹) = (w (z.val x))⁻¹ := by
    intro h0
    have h1 : z.val x * z.val x⁻¹ = 1 := by rw [← algebraMapInProof_2 z hxA hHstop, mul_inv_cancel₀ h0, valuationEqOne]
    rw [eq_inv_of_mul_eq_one_right h1, map_inv₀]
  have hDetDistinct : w (z.val 0) = 0 := by rw [valueEqZero_2, map_zero]
  have isAlgebraicInProof_2 : w (z.val x) ≤ 1 → x ∈ O := fun h => hMulActionIdentity.2 ⟨⟨x, hx₀⟩, h⟩
  have hBotIdentity : w (z.val x) < 1 → O.valuation x < 1 := fun h => hOb ⟨⟨x, hx₀⟩, h⟩
  have hBoundInProof_11 : w (z.val x⁻¹) ≤ 1 → x⁻¹ ∈ O := fun h => hMulActionIdentity.2 ⟨⟨x⁻¹, hxi⟩, h⟩
  have hValuationIdentity_36 : w (z.val x⁻¹) < 1 → O.valuation x⁻¹ < 1 := fun h => hOb ⟨⟨x⁻¹, hxi⟩, h⟩
  refine ⟨⟨fun hxO => ?_, isAlgebraicInProof_2⟩, ⟨fun hvImpl => ?_, hBotIdentity⟩⟩
  · by_contra hgt
    push_neg at hgt
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [hDetDistinct] at hgt
      exact absurd hgt (by norm_num)
    have hlt : w (z.val x⁻¹) < 1 := by
      rw [hinv h0]
      exact inv_lt_one_of_one_lt₀ hgt
    exact mulLeOfLeOneLeftValuation O h0 ((O.valuation_le_one_iff x).mpr hxO) (hValuationIdentity_36 hlt)
  · by_contra hgeImpl
    push_neg at hgeImpl
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [hDetDistinct] at hgeImpl
      exact absurd hgeImpl (by norm_num)
    have hle : w (z.val x⁻¹) ≤ 1 := by
      rw [hinv h0]
      exact inv_le_one_of_one_le₀ hgeImpl
    exact mulLeOfLeOneLeftValuation O (inv_ne_zero h0) ((O.valuation_le_one_iff _).mpr (hBoundInProof_11 hle)) (by rwa [inv_inv])

end Arithmetic.DivisorialModels

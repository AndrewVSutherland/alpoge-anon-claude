module
public import P.BombieriLangHeights.ExplicitTowerBounds.DerivIdealSheafIteratePowLe
public import P.BombieriLangHeights.ExplicitTowerBounds.ArithmeticCondition
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
public import P.BombieriLangHeights.DivisorialModels.TrailingCoeffUpdateApply

@[expose] public section

noncomputable section
namespace Arithmetic.TowerFactorials
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.CompleteVarieties Arithmetic.DivisorialModels Arithmetic.ExplicitHeights.LiftLangCondition

namespace ArithmeticAbelianHeightsCondition_19

theorem trailingCoeffInProof {a g g' : ℕ} {K : Type} [Field K] [CharZero K] {n : ℕ} {z : Fin n → K} (h : g ≤ g')
    (hz : IsTranscendenceBasisAlgOfSize a g z) : IsTranscendenceBasisAlgOfSize a g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hi, hn, s, hs, w, fun l => algOfSize h (hw l), hgen⟩

end ArithmeticAbelianHeightsCondition_19

open Arithmetic.DivisorialModels.ArithmeticAbelianHeightsCondition_19 in
theorem hcomapEqHspan : ArithmeticAbelianHeightsCondition_19 := by
  intro modMonomialInProof hcomapEq a G G' stepsInProof hcomapEqHspan_2 hSA g K _ _ O n z D c hspanImpl hD hz hc hcs hcvImpl hstar
  have hG : lamInProof a G := stepsInProof.1
  obtain ⟨H, hH0, boundedDegree_138, hHe⟩ := hcs
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = optionEquivLeft ℤ (Fin n) H := ⟨_, rfl⟩
  have hAevalGtElim : Q ≠ 0 := by
    rw [hQ]
    exact fun h => hH0 ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hopt, -⟩ := boundedDegree_2 (Fin n) (Fin n) g g 0 0
  have hExpEqBy_31 : Bounded g Q.trailingCoeff := hQ ▸ (hopt H boundedDegree_138).2 _
  have hc0 : Q.trailingCoeff ≠ 0 := mt Polynomial.trailingCoeff_eq_zero.mp hAevalGtElim
  have hTrailingCoeff_2 := valuationLtOne_94 hz hc hcvImpl (hQ ▸ (aevalEqOptionEquivLeft_3 z c H).symm.trans hHe)
  obtain ⟨p, i, hpb, -, hpvImpl, hpu⟩ := modMonomialInProof K O n g z Q.trailingCoeff hz hc0 hExpEqBy_31 hTrailingCoeff_2
  obtain ⟨-, -, -, -, -, -, -, -, hpd, -⟩ := boundedDegree_2 (Fin n) (Fin n) (g * g + g) (g * g + g) p 0
  obtain ⟨z', hz'⟩ : ∃ z', z' = Function.update z i (aeval z p) := ⟨_, rfl⟩
  have hjacImpl : arithmeticEqMvPolynomial D z' = aeval z (pderiv i p) := by rw [hz', (hcomapEq K n D z).1 hD i, aevalIdentity_42 hD]
  have hValuationIdentity_43 : O.valuation (arithmeticEqMvPolynomial D z') = 1 := hjacImpl ▸ hpu
  have hMapZeroDistinct_2 : arithmeticEqMvPolynomial D z' ≠ 0 := fun h => by rw [h, map_zero] at hValuationIdentity_43; exact zero_ne_one hValuationIdentity_43
  obtain ⟨hHDHchain_2, D', hD', hchain⟩ := (hcomapEq K n D z').2 hMapZeroDistinct_2
  obtain ⟨g₁, hg₁⟩ : ∃ g₁, g₁ = 2 * (g * g + g) + 3 := ⟨_, rfl⟩
  have hHmonoIdentity : g₁ ≤ G g := by
    have h4 : 4 * (g * g + g + g + 1) ≤ G g :=
      hG.addLeMax_3 (i := 0) (show g ≤ a + g by omega) (show g ≤ a + g by omega)
    omega
  have hLeRflIdentity_29 : g₁ ≤ G' g := hHmonoIdentity.trans (show G^[1] g ≤ G' g from stepsInProof.le (by norm_num) le_rfl)
  have hbig : G (G (G g₁)) ≤ G' g :=
    (hG.mono (hG.mono (hG.mono hHmonoIdentity))).trans (show G^[4] g ≤ G' g from stepsInProof.le (by norm_num) le_rfl)
  have hpz : AlgOfSize g₁ z (aeval z p) := algOfSize (by omega) (algOfSizeAeval_3 z hpb)
  have hDistStrictBound : AlgOfSize g₁ z (aeval z (pderiv i p)) := algOfSize (by omega) (algOfSizeAeval_3 z (hpd hpb i))
  have hcoord : ∀ l, AlgOfSize g₁ z (z l) := fun l => algOfSize (by omega) (algOfSize_16 z l)
  have hAlgOfSizeEqBy_14 : ∀ l, AlgOfSize g₁ z (z' l) := by
    intro l
    rcases eq_or_ne l i with rfl | hl
    · simpa [hz'] using hpz
    · simpa [hz', Function.update_apply, hl] using hcoord l
  have hSuccIdentity_2 : ∀ l, z' l ∈ O := by
    intro l
    rcases eq_or_ne l i with rfl | hl
    · simpa [hz'] using aevalMemAdjoin hz p
    · simpa [hz', Function.update_apply, hl] using hz.2 l
  obtain ⟨hspan', hreImpl⟩ := hcomapEqHspan_2 g₁ K n z z' (ArithmeticAbelianHeightsCondition_19.trailingCoeffInProof (by omega) hspanImpl) hHDHchain_2 hAlgOfSizeEqBy_14
  have hstar' : ∀ x ∈ O, AlgOfSize (G (G g₁)) z' x → ∀ j, D' j x ∈ O := by
    intro x hx hxs j
    have hxz : AlgOfSize (G (G (G g₁))) z x := (hreImpl (G (G g₁)) (hG.bLePow 2 g₁) x).2 hxs
    have hNormLeX : ∀ l, Function.update z' j x l ∈ O ∧ AlgOfSize (G' g) z (Function.update z' j x l) := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using ⟨hx, algOfSize hbig hxz⟩
      · simpa [Function.update_apply, hl] using ⟨hSuccIdentity_2 l, algOfSize hLeRflIdentity_29 (hAlgOfSizeEqBy_14 l)⟩
    have hmem : arithmeticEqMvPolynomial D (Function.update z' j x) ∈ O := oMembership_4 D fun l k => hstar _ (hNormLeX l).1 (hNormLeX l).2 k
    have hinv : (arithmeticEqMvPolynomial D z')⁻¹ ∈ O := (O.valuation_le_one_iff _).mp (by rw [map_inv₀, hValuationIdentity_43, inv_one])
    have h3 : D' j x = arithmeticEqMvPolynomial D (Function.update z' j x) * (arithmeticEqMvPolynomial D z')⁻¹ := by
      rw [← (hcomapEq K n D' z').1 hD' j x, hchain, mul_inv_cancel_right₀ hMapZeroDistinct_2]
    rw [h3]
    exact mul_mem hmem hinv
  have hValuationEqHz : O.valuation (z' i) < 1 := by simpa [hz'] using hpvImpl
  obtain ⟨O', hdivImpl, hstab, hdom⟩ := hSA (G g₁) K O n z' D' i hspan' hD' ⟨hz.1, hSuccIdentity_2⟩ hValuationEqHz hstar'
  have hto : ∀ x, AlgOfSize g₁ z x → AlgOfSize (G g₁) z' x := fun x hx => (hreImpl g₁ le_rfl x).1 hx
  refine ⟨O', hdivImpl, fun j x hx => ?_, fun x hx => hdom x (hto x (algOfSize (by omega) hx))⟩
  have hHcoordIdentity : ∀ l, z l ∈ O' := fun l => (hdom (z l) (hto _ (hcoord l))).1 (hz.2 l)
  have hNormLeX : ∀ l, Function.update z j x l ∈ O' := by
    intro l
    rcases eq_or_ne l j with rfl | hl
    · simpa using hx
    · simpa [Function.update_apply, hl] using hHcoordIdentity l
  have hmem : arithmeticEqMvPolynomial D' (Function.update z j x) ∈ O' := oMembership_4 D' fun l k => hstab k _ (hNormLeX l)
  have hTrailingCoeff : arithmeticEqMvPolynomial D z' ∈ O' := by rw [hjacImpl]; exact (hdom _ (hto _ hDistStrictBound)).1 (aevalMemAdjoin hz _)
  rw [← (hcomapEq K n D z).1 hD j x, hchain]
  exact mul_mem hmem hTrailingCoeff

end Arithmetic.TowerFactorials

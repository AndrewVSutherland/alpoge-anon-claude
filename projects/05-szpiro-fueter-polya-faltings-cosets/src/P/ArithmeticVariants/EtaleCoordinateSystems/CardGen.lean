module
public import P.ArithmeticVariants.EtaleCoordinateSystems.LiftConditionCondition
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.StrictDerivationTheory
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
open Fintype (card)

namespace DerivationFamCondition_2

theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, MvPolynomialBoundedDegreeCondition.boundedDegree h hb, he⟩

theorem valueEqZero_2 {K F : Type} [Field K] [Field F] (z : PointImpl K F) : z.val 0 = 0 := by
  simp only [PointImpl.val, z.A.zero_mem, ↓reduceDIte]
  exact map_zero z.φ

theorem valuationEqOne {K F : Type} [Field K] [Field F] (z : PointImpl K F) : z.val 1 = 1 := by
  simp only [PointImpl.val, z.A.one_mem, ↓reduceDIte]
  exact map_one z.φ

theorem algebraMapInProof_2 {K F : Type} [Field K] [Field F] (z : PointImpl K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  simp only [PointImpl.val, ha, hb, z.A.mul_mem ha hb, ↓reduceDIte]
  rw [← map_mul]
  rfl

theorem eqOrNeInvZeroEq {K F : Type} [Field K] [Field F] (z : PointImpl K F) {a : K} (ha : a ∈ z.A) (hi : a⁻¹ ∈ z.A)
    (h0 : z.val a ≠ 0) : z.val a⁻¹ = (z.val a)⁻¹ := by
  have ha0 : a ≠ 0 := fun h => h0 (by rw [h, valueEqZero_2])
  have h1 : z.val a * z.val a⁻¹ = 1 := by rw [← algebraMapInProof_2 z ha hi, mul_inv_cancel₀ ha0, valuationEqOne]
  exact eq_inv_of_mul_eq_one_right h1

end DerivationFamCondition_2

open DerivationFamCondition_2 in
theorem cardGen : ValuationConditionCondition_42 := by
  intro finrankInProof_28 G hG _ systemInProof_10 reflInProof_10 E g s γ _ c D τ₀ hc hs hD isSymmInProof_32 F _ z w hz hz₀
  have hDerivativeIdentity_2 : g ≤ G g := (hG.valuationStrictBound_2 g).le
  have hτ : card E.τ ≤ G g := hc.1.trans hDerivativeIdentity_2
  let S : Set E.K := {f | f ∈ gen c ∧ AlgOfSize (G g) E.y f}
  have hfin : S.Finite := (systemInProof_10 E (G g) hτ).1.subset fun f hf => hf.2
  have : Fintype S := hfin.fintype
  have hle : G^[4] (G g) ≤ G^[12] g := by
    rw [← Function.iterate_succ_apply]
    exact hG.powLeSize (by norm_num) le_rfl
  have hmem : ∀ σ : Fin s → E.K, (∀ a, AlgOfSize (G g) E.y (σ a)) →
      matrixDet_2 D σ ∈ z.A ∧ (matrixDet_2 D σ)⁻¹ ∈ z.A := by
    intro σ hσ
    have h := reflInProof_10 E (G g) s D σ hτ (hs.trans hDerivativeIdentity_2) (fun a i => algOfSize hDerivativeIdentity_2 (hD a i)) hσ
    exact ⟨hz _ (algOfSize hle h.1), hz _ (algOfSize hle h.2)⟩
  let j : (Fin s → S) → F := fun σ => z.val (matrixDet_2 D (Subtype.val ∘ σ))
  let τ₁ : Fin s → S := fun a => ⟨τ₀ a, isSymmInProof_32 a⟩
  have hj : j ≠ 0 := fun h => hz₀ (congrFun h τ₁)
  obtain ⟨σ, algebraMapInProof_146, hσ⟩ := finrankInProof_28 F S w s (fun f => z.val f.1) j hj
  refine ⟨Subtype.val ∘ σ, fun a => (σ a).2, fun h => algebraMapInProof_146 ?_, algebraMapInProof_146, ?_⟩
  · change z.val (matrixDet_2 D (Subtype.val ∘ σ)) = 0
    rw [h, valueEqZero_2]
  intro b f hf hfsImpl
  let f₁ : S := ⟨f, hf, hfsImpl⟩
  have hupd : Function.update (Subtype.val ∘ σ) b f = Subtype.val ∘ Function.update σ b f₁ :=
    (Function.comp_update Subtype.val σ b f₁).symm
  have hm₁ := hmem (Subtype.val ∘ Function.update σ b f₁) fun a => (Function.update σ b f₁ a).2.2
  have hm₀ := hmem (Subtype.val ∘ σ) fun a => (σ a).2.2
  have hvalImpl : z.val (matrixDetUpdate D (Subtype.val ∘ σ) b f) = j (Function.update σ b f₁) * (j σ)⁻¹ := by
    rw [matrixDetUpdate, hupd, div_eq_mul_inv, algebraMapInProof_2 z hm₁.1 hm₀.2, eqOrNeInvZeroEq z hm₀.1 hm₀.2 algebraMapInProof_146]
  have hpos : 0 < w (j σ) := w.pos algebraMapInProof_146
  rw [hvalImpl, map_mul, map_inv₀, ← div_eq_mul_inv]
  exact ⟨(div_le_one hpos).2 (hσ b f₁).1, fun h1 h2 => (div_lt_one hpos).2 ((hσ b f₁).2 h1 h2)⟩

end Arithmetic.Variants.LogDerivativeLemmas.StrictDerivationTheory

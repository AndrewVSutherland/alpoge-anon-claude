import P.NumberFieldHouses.GaussianGeometryEstimates.ArithmeticAllDegreesFormCondition

open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Arithmetic.AllDegreesForm.GaussianGeometryEstimates

namespace PrimesSubCondition_13

theorem toRealBound_2 {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞) (he : e ≠ ∞) :
    a.toReal ≤ b.toReal + c.toReal + e.toReal := by
  rw [← ENNReal.toReal_add hb hc]
  exact ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he

theorem relNeTop {A₀ : ArithmeticGaussianGeometry} {F : Type} [Field F] [NumberField F] (B : NumberFieldPrimesPlaceDegData A₀ F)
    (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U V : B.M.Sub Unit) :
    (B.pl ℓ).T.rel (B.grpOver ℓ U) (B.grpOver ℓ V ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (RelAddEdistTheory.relBound _ _ le_sup_right)
  rw [B.hADistinct ℓ a U ha]
  exact ENNReal.ofReal_ne_top

end PrimesSubCondition_13

open PrimesSubCondition_13 in
theorem hUUnfoldMap : SubSummableCondition → PrimesSubCondition_13 := by
  intro h A ℓ a U U' V ha hU hU'
  unfold NumberFieldPrimesPlaceDegData.relToReal_2 NumberFieldPrimesPlaceDegData.relGrpOver_2
  exact toRealBound_2 (AddNeTopToRealLeAddTheory.relBound_23 _ _ _ _)
    (relNeTop A.B ℓ ha U V) (relNeTop A.B ℓ ha U' V) ((h A U U' hU hU').1 ℓ)

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData

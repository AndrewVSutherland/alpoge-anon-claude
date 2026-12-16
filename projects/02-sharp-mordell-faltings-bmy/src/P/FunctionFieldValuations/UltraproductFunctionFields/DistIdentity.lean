import P.FunctionFieldValuations.UltraproductFunctionFields.Isomorphic2

noncomputable section
namespace Arithmetic.FunctionFieldValuations.SubringMapsCondition
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open SmoothCurve SmoothCurve.NodalFamilyLemmas SmoothCurve.FamilyHeightBounds
open FunctionFieldLtIffNeTheory

namespace PresentationCrossTheory

theorem distIdentity_20 {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K] {C : SmoothCurve K} (i : C.X ⟶ X) (x : C.Point)
    {O : ValuationSubring C.field} (hO : O.toSubring = localRing x.valuationLtOne_4) {n' : ℕ} {s : Fin n' → X.functionField}
    {a : Fin n' → K} {A A₀ : Fin n' → C.field} (ha : IsImage (x.1 ≫ i) s a) (h₀ : IsImage (specFunctionField C.X ≫ i) s A₀)
    (c : C.field) (hc : ∀ j, A₀ j = c * A j) : InlConditionLamCondition O A a := by
  obtain ⟨a0, u, hu⟩ := ha
  have ex : ∀ j, ∃ α : C.field, Value (specFunctionField C.X ≫ i) (u * s j) α ∧ Value x.1 α (a j) := fun j => by
    have e : comapAlgebraMap (x.1 ≫ i) = i x.valuationLtOne_4 := Scheme.Hom.comp_apply _ _ _
    have m : u * s j ∈ localRing (i x.valuationLtOne_4) := e ▸ zModIff (q := x.1 ≫ i) (hu j)
    obtain ⟨α, h1, -, -, h2⟩ := (locInProof_2.restrictInProof_6 C.X X i).2 x.valuationLtOne_4 _ m
    exact ⟨α, h1, (h2 K x.1 _ rfl).1 (hu j)⟩
  choose α hα hvImpl using ex
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 a0
  have n : α j₀ ≠ 0 := ((evalIff_8 (hvImpl j₀)).1 hj).1
  obtain ⟨l, hl⟩ := (locInProof_2.restrictInProof_60 X C.field n' _ s).2 A₀ α h₀ ⟨Function.ne_iff.2 ⟨j₀, n⟩, u, hα⟩
  refine ⟨a0, l.1 * c, fun j => ?_⟩
  have e : l.1 * c * A j = α j := by rw [hl, mul_assoc, ← hc, Pi.smul_apply, Units.smul_def, smul_eq_mul]
  rw [e]
  exact ((locInProof_2.evalEqZero_6 K C _ O hO).1 _).1 (((locInProof_2.restrictInProof_5 K C).2.2 x _ _).1 (hvImpl j))

theorem resultantIffRoots {K L : Type} [Field K] [Field L] [Algebra K L] {Φ : WeilFamily} {d : Derivation K L L} (S : NumberFieldCloseLogHeightSetupData Φ d) :
    (∃ A₀ c, IsImage S.q Φ.s A₀ ∧ ∀ i, A₀ i = c * S.A i) ∧ ∃ B₀ c, IsImage S.q Φ.r B₀ ∧ ∀ j, B₀ j = c * S.B j := by
  obtain ⟨f, hf, e, he, euImpl⟩ := S.smooth
  obtain ⟨u, hs, hr⟩ := Φ.presentation (comapAlgebraMap S.q)
  obtain ⟨α, hα, i₀, hi⟩ := fieldIdentity hs
  obtain ⟨β, hβ, j₀, hj⟩ := fieldIdentity hr
  obtain ⟨f', hf'⟩ := ex hf
  obtain ⟨e', heImpl⟩ := ex euImpl.2.1
  have isUnitDet_2 := ((filterUpwardsMemNhds locInProof_2 Φ.toPointedFamily).2.2 _).2.2 S.off
  obtain ⟨g', hg'⟩ := ex isUnitDet_2.2.1
  have e0 := (evalIff_8 heImpl).2 euImpl
  have g0Impl := (evalIff_8 hg').2 isUnitDet_2
  have key : ∀ i j, S.A i * ((e' * g') ^ Φ.k * β j) = d f' ^ Φ.k * α i * S.B j := fun i j => by
    refine S.cross u f _ f' _ _ i j he hf' (hα i) ?_
    convert mul (pow (mul heImpl hg') Φ.k) (hβ j) using 1
    have := isUnitDet_2.1
    simp only [PointedFamily.valuationBound_8, mul_pow, div_pow]
    field_simp
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.1 S.hANeZero
  replace hi₁ : S.A i₁ ≠ 0 := hi₁
  have n : d f' ^ Φ.k * α i₁ * S.B j₀ ≠ 0 :=
    key i₁ j₀ ▸ mul_ne_zero hi₁ (mul_ne_zero (pow_ne_zero _ (mul_ne_zero e0 g0Impl)) hj)
  have n1 := left_ne_zero_of_mul (left_ne_zero_of_mul n)
  have n2Impl := right_ne_zero_of_mul n
  refine ⟨⟨α, (e' * g') ^ Φ.k * β j₀ / (d f' ^ Φ.k * S.B j₀), ⟨Function.ne_iff.2 ⟨i₀, hi⟩, u, hα⟩, fun i => ?_⟩,
    β, d f' ^ Φ.k * α i₁ / (S.A i₁ * (e' * g') ^ Φ.k), ⟨Function.ne_iff.2 ⟨j₀, hj⟩, _, hβ⟩, fun j => ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero n1 n2Impl)]
    linear_combination (key i j₀).symm
  · rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hi₁ (pow_ne_zero _ (mul_ne_zero e0 g0Impl)))]
    linear_combination key i₁ j

end PresentationCrossTheory
open PresentationCrossTheory

theorem distIdentity_96 (_h : ValuationDataValuationData_2) : CharZeroPointCondition_8 := by
  intro Φ K _ _ φ x d S O a b hq hO ha hb
  obtain ⟨⟨A₀, c, h1, h2⟩, B₀, c', h3, h4⟩ := resultantIffRoots S
  rw [hq] at h1 h3
  exact ⟨distIdentity_20 φ.i x hO ha h1 c h2, distIdentity_20 φ.i x hO hb h3 c' h4⟩

end Arithmetic.FunctionFieldValuations.SubringMapsCondition

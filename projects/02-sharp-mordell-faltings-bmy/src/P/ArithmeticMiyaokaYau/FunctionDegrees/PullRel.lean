import P.ArithmeticMiyaokaYau.FunctionDegrees.NotAlgebraMap
noncomputable section
namespace Arithmetic.EffectiveFormImpl.PullRelTheory
open MvPolynomial FunctionFieldCurves

abbrev Z {K : Type} [Field K] [Algebra ℂ K] (u v : K) : Prop := ∃ P : PlaceImpl ℂ K, P.oneLeFinrank 1 u ∧ P.oneLeFinrank 1 v

theorem denumerableIdentityGt {Γ : EtaleCoordinates} {W V : Γ.P → Type} {a : ∀ π, Γ.X π → W π → ℂ} (h : ComapDistinctCondition Γ W a)
    (f : ∀ π, V π → W π) : ComapDistinctCondition Γ V fun π x v => a π x (f π v) :=
  ComapDistinctCondition.intro fun _ ρ j => h.denumerableIdentity ρ fun π => f _ (j π)

theorem submoduleGt_40 (dl : PureEtaleCoordinatesSubmoduleData) (tendstoGtCoeff : GraphEtaleCoordinatesSubmoduleData) (rel : CoprimeCoeffConditionCondition) (kl : ModelConditionSubmonoidEndLamParData) {Γ : EtaleCoordinates}
    {C : ∀ π, Γ.X π → FieldAlgTopParData} {u v : ∀ π x, (C π x).K} (hc : submonoidEnd Γ C) (hu : LamToNatCondition Γ C u)
    (hvImpl : LamToNatCondition Γ C v) : submoduleInProof_43 Γ fun π x => Z (u π x) (v π x) := by
  obtain ⟨euImpl, hPull_14, heuImpl⟩ := hu.1
  obtain ⟨ev, hPull_19, logHeightLeFinrank⟩ := hvImpl.1
  have explicitBounds_8 : lamInProof fun π => euImpl π + ev π + 1 := (hPull_14.add hPull_19).add (.const 1)
  refine submoduleInProof_43.congr (R := fun π x => ∀ y : ℕ × ℕ → ℂ,
      aeval ![u π x, v π x] (mNePolynomial (euImpl π + ev π + 1) y) = 0 → y (0, 0) = 0) ?_ fun π x =>
    (rel (C π x).K (u π x) (v π x) _ (by have := heuImpl π x; omega) (by have := logHeightLeFinrank π x; omega)).1
  refine dl.encodeInProof_3 fun Γ' ρ a ha => dl.imp ?_ ?_
  · exact kl.eq (hc.pull ρ) (kl.mNePolynomial (hc.pull ρ) (explicitBounds_8.comp ρ.powDvdIdeal) (hu.pull ρ) (hvImpl.pull ρ) ha)
      (kl.zero (hc.pull ρ))
  · exact tendstoGtCoeff.eq (ha.denumerableIdentity (Hom.reflImpl Γ') fun _ => ((0, 0) : ℕ × ℕ)) tendstoGtCoeff.zero

end Arithmetic.EffectiveFormImpl.PullRelTheory

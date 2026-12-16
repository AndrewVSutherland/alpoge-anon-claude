import P.MilnorWoodMethod.HolomorphicFormNorms.SliceIdentitySliceInclusion

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.FormsL2Norm
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space)

theorem mvPolynomialNeBijOn (fl : SubalgebraCoeffConditionCondition) (fn : IsAlgClosedAlgebraMapCondition) {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A}
    (hA : OrderEncardCondition A γ) (hk : 0 < k) (hφ : CoeffCondition_2 k φ.1) (hf : CoeffCondition_2 (k + 1) f.1) (hn : IsIntegrallyClosed A)
    {B : Type} {U : SpaceMvPolynomialIsCoveringMapOnData B 1} {u : B → ComputableIrreducibleCondition k d} {T : SpaceMvPolynomialIsCoveringMapOnData (B × ℂ × ℂ) 2} {x : B} (hx : x ∈ U.Ω)
    (hu : existsMvPolynomialAeval_2 (u x).1 φ f = 0) (hp : ∀ z, T.p z = ![U.p z.1 0, z.2.1])
    (mvPowerSeriesPderiv : T.Ω = {z | z.1 ∈ U.Ω ∧ MvPolynomial.eval (T.p z) T.Δ ≠ 0 ∧ ((u z.1).F z.2.1).IsRoot z.2.2})
    (hs : ∀ z ∈ T.Ω, ((u z.1).F z.2.1).Separable) : ∃ w : B × ℂ × ℂ → A →ₐ[ℂ] ℂ,
      (∀ z ∈ (mvPolynomialAeval_12 U T Prod.fst x).Ω, w z φ = z.2.1 ∧ w z f = z.2.2) ∧
      ∀ t, MvPolynomial.eval t (mvPolynomialAeval_12 U T Prod.fst x).Δ ≠ 0 →
        BijOn w ((mvPolynomialAeval_12 U T Prod.fst x).detLogIff t) (pts φ (t 0)) := by
  obtain ⟨-, v, -, -, hvImpl, -⟩ := fn A γ k d φ f (u x) hA hk hφ hf hu hn
  have hF := ((fl A γ k φ f hA hk hφ hf).2.2.2 d (u x) hu).2
  have hw : ∀ z ∈ (mvPolynomialAeval_12 U T Prod.fst x).Ω, v z.2 φ = z.2.1 ∧ v z.2 f = z.2.2 := by
    rintro z ⟨hz, rfl⟩
    exact hvImpl z.2 ⟨mem_univ _, hs z hz, (mvPowerSeriesPderiv.subset hz).2.2⟩
  have hSLeUniv : ∀ t z, z ∈ (mvPolynomialAeval_12 U T Prod.fst x).detLogIff t ↔ z ∈ (mvPolynomialAeval_12 U T Prod.fst x).Ω ∧ z.2.1 = t 0 := fun t z => by
    simp [SpaceMvPolynomialIsCoveringMapOnData.detLogIff, mvPolynomialAeval_12, hp, funext_iff, Fin.forall_fin_one]
  refine ⟨fun z => v z.2, hw, fun t ht => ⟨fun z hz => ?_, fun z hz z' hz' h => ?_, fun w hw' => ?_⟩⟩
  · exact (hw z hz.1).1.trans ((hSLeUniv t z).1 hz).2
  · refine Prod.ext (hz.1.2.trans hz'.1.2.symm) (Prod.ext ?_ ?_)
    · rw [((hSLeUniv t z).1 hz).2, ((hSLeUniv t z').1 hz').2]
    · rw [← (hw z hz.1).2, ← (hw z' hz'.1).2]
      exact congrArg (· f) h
  · have hmem : ∀ y, ((u x).F (t 0)).IsRoot y → (x, t 0, y) ∈ T.Ω := fun y hy =>
      mvPowerSeriesPderiv.superset ⟨hx, by rwa [hp, ← mvPolynomialIdentity_319 U T Prod.fst], hy⟩
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root ((u x).F (t 0))
      (natDegree_pos_iff_degree_pos.1 (hk.trans_eq (hF (t 0)).2.1.symm)).ne'
    have hb := (hF (t 0)).2.2 (hs (x, t 0, y) (hmem y hy))
    have hz : (x, t 0, w f) ∈ (mvPolynomialAeval_12 U T Prod.fst x).Ω :=
      ⟨hmem _ (by simpa using (mem_rootSet.1 (hb.mapsTo hw')).2), rfl⟩
    exact ⟨_, (hSLeUniv t _).2 ⟨hz, rfl⟩, hb.injOn (hw _ hz).1 hw' (hw _ hz).2⟩

end Arithmetic.MilnorWood.FormsL2Norm

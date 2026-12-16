import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

section opensAlgebraicGeometry
open AlgebraicGeometry

theorem valuationEqOne_204 {K : Type} [Field K] (W : ValuationSubring K) {s : K}
    (hs : s ≠ 0) (h1 : s ∈ W) (h2 : s⁻¹ ∈ W) : W.valuation s = 1 := by
  have hu : IsUnit (⟨s, h1⟩ : W) :=
    ⟨⟨⟨s, h1⟩, ⟨s⁻¹, h2⟩, Subtype.ext (mul_inv_cancel₀ hs),
      Subtype.ext (inv_mul_cancel₀ hs)⟩, rfl⟩
  exact (W.valuation_eq_one_iff _).1 hu

theorem genericPointMemU_2 {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {X : Scheme.{0}} [IsIntegral X] (e : X.functionField ≃+* K) {U : X.Opens} {B : Subalgebra R K}
    (hB : (B : Set K) = e '' specialisesLeLogHeight U) : genericPoint X ∈ U := by
  have h1 : (1 : K) ∈ (B : Set K) := B.one_mem
  rw [hB] at h1
  obtain ⟨f, ⟨h, _, _⟩, _⟩ := h1
  exact h

theorem comapInclusion {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {X : Scheme.{0}} [IsIntegral X] (e : X.functionField ≃+* K) {U : X.Opens} {B : Subalgebra R K}
    (hB : (B : Set K) = e '' specialisesLeLogHeight U) (W : ValuationSubring K) (hBMemW : (B : Set K) ⊆ W) :
    specialisesLeLogHeight U ⊆ (W.comap e.toRingHom : Set X.functionField) := by
  intro f hf
  rw [SetLike.mem_coe, ValuationSubring.mem_comap]
  exact hBMemW (hB ▸ ⟨f, hf, rfl⟩)

end opensAlgebraicGeometry

theorem opensAlgebraicGeometry : ArithmeticCondition_15 := by
  intro hC hS hE R K _ _ _ X _ t _ _ e he
  refine ⟨{c | ∃ U : X.Opens, AlgebraicGeometry.IsAffineOpen U ∧
    (c.1 : Set K) = e '' specialisesLeLogHeight U ∧ CommGroupTopologicalSpaceOpenData c.1 c.2}, ⟨?_, ?_, ?_⟩⟩
  · rintro c ⟨U, -, -, h⟩
    exact h
  · intro W hW
    have hO : ∀ a, constants t a ∈ W.comap e.toRingHom := fun a => by
      rw [ValuationSubring.mem_comap]
      show e (constants t a) ∈ W
      rw [he]
      exact hW a
    obtain ⟨x, hx, -⟩ := hC R X t _ hO
    obtain ⟨U, B, z, hxU, hU, hB, hc⟩ := hE R K X t e he x
    refine ⟨(B, z), ⟨U, hU, hB, hc⟩, ?_⟩
    intro b hb
    have hb' : b ∈ e '' specialisesLeLogHeight U := hB ▸ hb
    obtain ⟨f, hf, rfl⟩ := hb'
    have hgen := genericPointMemU_2 e hB
    have hfx : f ∈ localRing x := ((hS R X t U hgen).2.1 f).1 hf x hxU
    exact ValuationSubring.mem_comap.1 (hx.1 hfx)
  · rintro W c ⟨U, hU, hB, -⟩ c' ⟨U', hU', hB', -⟩ hcWImpl hBlowdownMembership b hb
    have g := genericPointMemU_2 e hB
    have g' := genericPointMemU_2 e hB'
    have hsU := comapInclusion e hB W hcWImpl
    have hComapInclusionIdentity := comapInclusion e hB' W hBlowdownMembership
    have hO : ∀ a, constants t a ∈ W.comap e.toRingHom := fun a =>
      hsU ((hS R X t U g).1 a)
    obtain ⟨x, hxU, hx⟩ := ((hS R X t U g).2.2 hU).2 _ hsU
    obtain ⟨x', hxUImpl, hx'⟩ := ((hS R X t U' g').2.2 hU').2 _ hComapInclusionIdentity
    have hxx : x' = x := (hC R X t _ hO).unique hx' hx
    subst hxx
    have hb' : b ∈ e '' specialisesLeLogHeight U' := hB' ▸ hb
    obtain ⟨f, hf, rfl⟩ := hb'
    have hfx : f ∈ localRing x' := ((hS R X t U' g').2.1 f).1 hf x' hxUImpl
    obtain ⟨s, hs, hs0, hsi, hsfImpl⟩ := ((hS R X t U g).2.2 hU).1 x' hxU f hfx
    have uniformPoints : e s ∈ (c.1 : Set K) := hB ▸ ⟨s, hs, rfl⟩
    have hMulIdentity_131 : e (s * f) ∈ (c.1 : Set K) := hB ▸ ⟨s * f, hsfImpl, rfl⟩
    refine ⟨e s, uniformPoints, ?_, by rw [← map_mul]; exact hMulIdentity_131⟩
    refine valuationEqOne_204 W (by simpa using hs0) (hcWImpl uniformPoints) ?_
    rw [← map_inv₀]
    exact ValuationSubring.mem_comap.1 (hx'.1 hsi)

end Arithmetic.SmoothCurve

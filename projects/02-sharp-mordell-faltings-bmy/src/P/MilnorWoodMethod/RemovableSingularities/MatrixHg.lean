import P.MilnorWoodMethod.RemovableSingularities.NotIndepUniv
import P.MilnorWoodMethod.RemovableSingularities.PolynomialNeZero

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

namespace MetricENNRealTheory_2

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n}

private theorem mvPolynomialDistinct_24 (sh : FderivMvPolynomialCondition) (hU : U.IsConnectedCondition) {f : Fin n → X → ℂ} {h g : X → ℂ}
    (hf : ∀ i, U.OpensDifferentiableAtToMulData (f i)) (hh : U.OpensDifferentiableAtToMulData h) (hg : U.OpensDifferentiableAtToMulData g) (hg₀ : ∃ x ∈ U.Ω, g x ≠ 0) (hi : U.Indep f h)
    {q : MvPolynomial (Fin n) ℂ} (hq : q ≠ 0) :
    ∃ x ∈ U.Ω, h x ≠ 0 ∧ g x ≠ 0 ∧ MvPolynomial.eval (fun i => f i x / h x) q ≠ 0 := by
  obtain ⟨-, -, -, -, -, hc, hd, -⟩ := sh n X U hU.1
  obtain ⟨x, hx, hhx, evalDerivative_2⟩ := hi q hq
  have h1 : ContinuousWithinAt (fun y => MvPolynomial.eval (fun i => f i y / h y) q) U.Ω x :=
    (differentiableGtMvPolynomial q).continuous.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_pi.2 fun i => (hc _ (hf i) x hx).div (hc _ hh x hx) hhx)
  have h2 := eventually_nhdsWithin_iff.1 (((hc _ hh x hx).eventually (isOpen_ne.mem_nhds hhx)).and
    (h1.eventually (isOpen_ne.mem_nhds evalDerivative_2)))
  obtain ⟨y, hy, hy'⟩ :=
    ((mem_closure_iff_frequently.1 ((hd hU.2.isPreconnected g hg hg₀).1 hx)).and_eventually h2).exists
  exact ⟨y, hy.1, (hy' hy.1).1, hy.2, (hy' hy.1).2⟩

end MetricENNRealTheory_2

open MetricENNRealTheory_2 in
theorem matrixHg : AlgebraicDualCondition_2 := by
  intro sh matrixInProof_6 n X _ U h hU hh
  refine ⟨fun f hf => notIndepUniv sh matrixInProof_6 hU hh hf, fun f g g' hf hi hg hg' hg₀ => ?_⟩
  have hDepPos_3 := notIndepUniv sh matrixInProof_6 hU (mulGt_5 hh hg')
    (f := Fin.cons (fun x => g x * h x) fun i x => f i x * g' x)
    (Fin.cases (mulGt_5 hg hh) fun i => mulGt_5 (hf i) hg')
  simp only [SpaceMvPolynomialIsCoveringMapOnData.Indep, not_forall, not_exists, not_and, not_not] at hDepPos_3
  obtain ⟨Q, hQ, hz⟩ := hDepPos_3
  obtain ⟨P, hP, y, hy⟩ := polynomialNeZero (Y := {x // x ∈ U.Ω ∧ h x ≠ 0 ∧ g' x ≠ 0})
    (fun y i => f i y / h y) (fun y => g y / g' y) (fun q hq => by
      obtain ⟨x, hx, h1, h2, h3⟩ := mvPolynomialDistinct_24 sh hU (fun i => (hf i).1) hh.1 hg'.1 hg₀ hi hq
      exact ⟨⟨x, hx, h1, h2⟩, h3⟩) hQ (by
      rintro ⟨x, hx, h1, h2⟩
      refine Eq.trans (congrArg (MvPolynomial.eval · Q) (funext fun i => ?_)) (hz x hx (mul_ne_zero h1 h2))
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]
        field_simp
      · simp only [Fin.cons_succ]
        field_simp)
  exact ⟨P, fun x hx h1 h2 => hP ⟨x, hx, h1, h2⟩, y, y.2.1, y.2.2.1, y.2.2.2, hy⟩

end Arithmetic.MilnorWood.BranchedCoverAnalysis

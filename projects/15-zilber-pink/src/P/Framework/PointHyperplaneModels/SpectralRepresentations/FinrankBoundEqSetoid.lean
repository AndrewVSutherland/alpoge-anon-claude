module

public import P.Framework.PointHyperplaneModels.ModelAxioms.IsPointHyperplaneModel

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}

theorem onePointIdentity : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_eq.2 ⟨.refl (Option (ZMod p))⟩).trans (by rw [Fintype.card_option, ZMod.card])

theorem sDistinct_2 (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  by_cases h : s = OnePoint.infty
  · exact ⟨(0 : ZMod p), (1 : ZMod p), by simp [h], by simp [h], by simp⟩
  by_cases h' : s = (0 : ZMod p)
  · exact ⟨OnePoint.infty, (1 : ZMod p), h, by simp [h'], by simp⟩
  exact ⟨OnePoint.infty, (0 : ZMod p), h, h', by simp⟩

theorem Action.distIdentity_132 {G : Type} [Group G] (a : Action G M) (g : G) (x y : M.F) :
    dist (a.smul g x) (a.smul g y) = dist x y := (isometryCone_2 _ _).dist_eq x y

namespace PointHyperplaneModel
variable {X Y : PointHyperplaneModel a}
theorem setoidIdentity_6 (X : PointHyperplaneModel a) (g : eventuallyFixingGL p) (s) :
    a.smul g (X.pointFiltration s) = (1 / 2 : ℝ≥0) • (X.F (g.1 (pointVector s)) ⊞₂ X.H (toLinearMapOnePoint g (pointCovector s))) := by
  rw [toLinearMapOnePoint, ← X.smul_F g _ (valueNeZero_5 s), ← X.smul_H g _ (linearMapZeroApply s)]
  simp only [pointFiltration, Action.smul, coneIdentity_2, coneIdentity]

theorem setoidIdentity_21 (s s' : OnePoint (ZMod p)) :
    ∃ g : eventuallyFixingGL p, ∀ X : PointHyperplaneModel a, a.smul g (X.pointFiltration s) = X.pointFiltration s' := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := sDistinct_2 s
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := sDistinct_2 s'
  obtain ⟨g, -, π, hs, -, -, -, -, hg⟩ := eventuallyFixingGL.finsuppLapplyIdentity_6 h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨⟨r, hr, hvImpl⟩, r', hr', hf⟩ := hg s
  exact ⟨g, fun X => by rw [setoidIdentity_6, pointFiltration, hvImpl, hf, X.F_smul r _ hr, X.H_smul r' _ hr', hs]⟩

theorem distIdentity_45 (X Y : PointHyperplaneModel a) (s s') :
    dist (X.pointFiltration s) (Y.pointFiltration s) = dist (X.pointFiltration s') (Y.pointFiltration s') := by
  obtain ⟨g, hg⟩ := setoidIdentity_21 (a := a) s s'
  rw [← hg X, ← hg Y, Action.distIdentity_132]

theorem setoidEqPow (X : PointHyperplaneModel a) (s) : radius (X.pointFiltration s) ^ 2 = radius (X.f 0) ^ 2 / 2 := by
  classical simpa [matrixEqPow, pairing] using (topConstSmul X).matrixIdentity_87 s s

theorem setoidIdentity_4 (X : PointHyperplaneModel a) (s s') : radius (X.pointFiltration s) = radius (X.pointFiltration s') := by
  rw [← pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero, setoidEqPow, setoidEqPow]

theorem Compatible.matrixIdentity_115 (h : Compatible X Y) (s) : conePairing (X.pointFiltration s) (Y.pointFiltration s) = pairing X Y / 2 := by
  classical simpa using h.matrixIdentity_87 s s

theorem Compatible.matrixEqZero_12 (h : Compatible X Y) (h0 : pairing X Y = 0) (s t) :
    conePairing (X.pointFiltration s) (Y.pointFiltration t) = 0 := by classical simp [h.matrixIdentity_87 s t, h0]

theorem powIdentity_82 (X : PointHyperplaneModel a) : radius X.V ^ 2 = 2 * radius (X.f 0) ^ 2 := by
  rw [V, powEqMatrix, X.conePairing_F_F_eq_zero, X.powIdentity_12 (valueNeZero_3 1)]; ring

theorem matrixEqZero_28 (X : PointHyperplaneModel a) (s) : conePairing (X.pointFiltration s) ((1 / 2 : ℝ≥0) • X.V) = 0 := by
  have h := powEqMatrix (X.pointFiltration s) ((1 / 2 : ℝ≥0) • X.V)
  rw [(X.setoidIdentity_2 s).1, X.powIdentity_12 (valueNeZero_5 s), setoidEqPow, valuationIdentity_3, mul_pow, powIdentity_82] at h
  push_cast at h; linarith

theorem distBound_115 (X Y : PointHyperplaneModel a) (s) :
    dist (X.pointFiltration s) (Y.pointFiltration s) ≤ (dist (X.f 0) (Y.f 0) + dist (X.h 0) (Y.h 0)) / 2 := by
  have h1 : dist (X.f 1) (Y.f 1) = dist (X.f 0) (Y.f 0) := by
    rw [← Action.distIdentity_132 a (subgroupZMod_5 p 0 1) (X.f 0), X.smul_F _ _ (valueNeZero_3 0), Y.smul_F _ _ (valueNeZero_3 0)]
    simp [subgroupZMod_5]
  have h := distBound (X.f 1) (X.h 0) (Y.f 1) (Y.h 0)
  rw [distIdentity_45 X Y s OnePoint.infty]
  show dist ((1 / 2 : ℝ≥0) • (X.f 1 ⊞₂ X.h 0)) ((1 / 2 : ℝ≥0) • (Y.f 1 ⊞₂ Y.h 0)) ≤ _
  rw [RadialMetricAction.distIdentity]; push_cast; linarith

theorem finrankBoundEqSetoid (ι : ℕ ↪ ℕ) :
    ∃ g : eventuallyFixingGL p, ∀ (X : PointHyperplaneModel a) s, (X.finrankBound ι).pointFiltration s = a.smul g (X.pointFiltration s) := by
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity ![e p (ι 0), e p (ι 1)] ![coordFunctional p (ι 0), coordFunctional p (ι 1)]
    (fun i => by fin_cases i <;> exact eventuallyGtAtTopMono _)
    fun i j => by fin_cases i <;> fin_cases j <;> simp
  simp [Fin.forall_fin_two] at hg
  refine ⟨g, fun X s => ?_⟩
  have hvImpl : g.1 (pointVector s) = zMod_14 ι (pointVector s) := by
    cases s using OnePoint.rec <;> simp [pointVector, hg]
  have hf : toLinearMapOnePoint g (pointCovector s) = finsuppLcomapDomain ι (pointCovector s) := by
    cases s using OnePoint.rec with
    | infty => exact hg.1.2.trans (finsuppLapplyIdentity ι 0).symm
    | coe c =>
      change c • toLinearMapOnePoint g (coordFunctional p 0) - toLinearMapOnePoint g (coordFunctional p 1) =
        c • finsuppLcomapDomain ι (coordFunctional p 0) - finsuppLcomapDomain ι (coordFunctional p 1)
      simp [hg]
  rw [setoidIdentity_6, hvImpl, hf]; rfl

end PointHyperplaneModel

end ArithmeticProofFramework.ResidueGeometry

module

public import P.Framework.PointHyperplaneModels.ModelConstruction.Approx
import P.Framework.PointHyperplaneModels.ModelConstruction.TEqZero
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingSrcTheory
open RadialMetricAction IsCompleteCAT0
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteMassSubmoduleSystem.{0} K}
  {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
open PointHyperplaneModel PerfectRingInfiniteTheory
theorem matrixNonneg_11 {L : Type*} [CompleteRankLattice L] {x y : L2Filtration L} (hx : x.firstMoment = 0)
    (h : ∀ t, 0 ≤ conePairing (L2Filtration.ofLatticeElement (y.step t)) x) : 0 ≤ conePairing y x := by
  rw [L2Filtration.integrableEqStep]
  exact integral_nonneg fun t => by simpa [hx] using h t
theorem existsSmulEqMean (Q : SubDegLowFlagData a) (i : SubAppZModLeComapData a b) :
    ∃ Q' : SubDegLowFlagData b, ∀ v, Q'.F v = i.linearMapIff (Q.F v) :=
  ⟨⟨fun v => i.linearMapIff (Q.F v), fun g d hd => by rw [← i.zModEq, Q.subgroupZMod_4 g d hd],
    fun c d hc => congrArg i.linearMapIff (Q.smulEq c d hc), (coneIdentity_5 _ _ _).trans Q.mean,
    (matrixIdentity_20 _ _ _ _).trans Q.hMatrixEqZero, by simp only [SubAppZModLeComapData.linearMapIff, ← coneIdentity, Q.addIdentity_9]⟩, fun _ => rfl⟩
theorem existsDerivationIdentityForallFinTwo_2 {v : FpSpace p} {ψ : FpDual p} (hvImpl : coordFunctional p 1 v = 0) (hψ : IsNonzeroFinitelySupported p ψ)
    (h : ψ v = 1) :
    ∃ g : eventuallyFixingGL p, g.1 (e p 0) = v ∧ toLinearMapOnePoint g (coordFunctional p 0) = ψ ∧ toLinearMapOnePoint g (coordFunctional p 1) = coordFunctional p 1 := by
  set u := e p 1 - ψ (e p 1) • v
  have h₁ : coordFunctional p 1 u = 1 := by
    rw [map_sub, map_smul, hvImpl, _root_.smul_zero, sub_zero]
    simp [e, coordFunctional]
  have h₀ : ψ u = 0 := by simp [u, h]
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity ![v, u] ![ψ, coordFunctional p 1]
    (Fin.forall_fin_two.2 ⟨hψ, eventuallyGtAtTopMono 1⟩) (by simp [Fin.forall_fin_two, h, h₀, h₁, hvImpl])
  exact ⟨g, (hg 0).1, (hg 0).2, (hg 1).2⟩
theorem actionSmulEq (X : PointHyperplaneModel a) {z : M.F}
    (hz : ∀ g, toLinearMapOnePoint g (coordFunctional p 1) = coordFunctional p 1 → a.smul g z = z)
    (h : X.IsBalancedAt 0 z) {v ψ} (hvImpl : coordFunctional p 1 v = 0) (hψ : IsNonzeroFinitelySupported p ψ) (h' : ψ v ≠ 0) :
    L2Filtration.PairingsCancelOnSteps (X.F v) (X.H ψ) z := by
  obtain ⟨g, hg₀, hg₁, hg⟩ :=
    existsDerivationIdentityForallFinTwo_2 hvImpl (hψ.smul (inv_ne_zero h')) (inv_mul_cancel₀ h')
  rw [← X.H_smul _ ψ (inv_ne_zero h'), ← hg₁, ← hg₀, ← X.smul_F g _ (valueNeZero_3 0),
    ← X.smul_H g _ (eventuallyGtAtTopMono 0), ← hz g hg]
  exact (coneInProof_4 (a.hom g) (a.rank_hom_app g Unit)).2 h
theorem subgroupZModEq_2 (Q : SubDegLowFlagData a) (g : eventuallyFixingGL p) (hg : toLinearMapOnePoint g (coordFunctional p 1) = coordFunctional p 1) :
    (a.comp (rankLeMinpoly p)).smul g (Q.F (e p 1)) = Q.F (e p 1) := by
  rw [Action.subAppEq, Q.subgroupZMod_4 _ _ (valueNeZero_3 1), ← injectiveMonoIdentity, injectiveMonoIdentity_2 g (eventuallyGtAtTopMono 1), hg]

end ArithmeticProofFramework.ResidueGeometry.PerfectRingSrcTheory

module

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ExistsSubfieldOnePoint

public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MatrixIdentity

import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction

variable {p : ℕ} [Fact p.Prime]

theorem cardInProof_25 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {Ξ hyInProof_2 : M.F} (powerSeriesCoeff_13 : L2Filtration.IsOpposite Ξ hyInProof_2)
    (C : Finset (OnePoint (ZMod p))) {x y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ C, L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (y v)) (h : ∀ v ∈ C, IsAsymptotic Ξ (x v) (y v)) (s) :
    radius (fibZMod p C x s) ≤ radius (fibZMod p C y s) ∧
      (radius (fibZMod p C y s) ≤ radius (fibZMod p C x s) → 3 ≤ C.card → s ∉ C →
        IsAsymptotic Ξ (fibZMod p C x s) (fibZMod p C y s)) := by
  obtain ⟨N, d, _, hd, hcomm⟩ := existsSubfieldOnePoint Ξ
  have hgx : fibZMod p C (fun v => d.mapFiltration (x v)) s = fibZMod p C (fun v => d.mapFiltration (y v)) s :=
    memMapInvFunEq (fun v hvImpl => dist_eq_zero.mp ((distIdentity_28 hd _ _).symm.trans (h v hvImpl))) s
  have hfy := hcomm C y s (matrixIdentity_174 powerSeriesCoeff_13 hy s).le
  have hny : radius (fibZMod p C (fun v => d.mapFiltration (x v)) s) = radius (fibZMod p C y s) := by
    rw [hgx, ← hfy, FiniteMassSubmoduleSystem.LaxHom.matrixIdentityEq_3]
  refine ⟨(smulContLe p _ _ _ d _).trans hny.le, fun heq h3 hs => ?_⟩
  have hfx : d.mapFiltration (fibZMod p C x s) = fibZMod p C (fun v => d.mapFiltration (x v)) s :=
    distCardLeAntisymmGt p _ _ d (by rwa [Finset.card_map]) (by simpa using hs) (hny.le.trans heq)
  unfold IsAsymptotic
  rw [distIdentity_28 hd, hfx, hgx, ← hfy, dist_self]

end ArithmeticProofFramework.ResidueGeometry

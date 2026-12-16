module

public import P.ResidueBoxFamilies.RampProfiles.FamZMod
public import P.ResidueBoxFamilies.FamilyClosenessBounds.SmulIdentity
public import P.ResidueBoxFamilies.BoxPlaceSplittings.RestrictLeM
public import P.ResidueBoxFamilies.FamilyClosenessBounds.UnivCard
public import P.Framework.PrimePowerFiltrations.EquivariantRules.ShiftProj
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.TsubSelfDifNegTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem distBound_86 (x x' : w.A.M.F) : radius x ≤ dist x x' + radius x' := by
  rw [← ResidueFamilyEstimates.NeZeroMeasureTheoryTheory.distIdentity_91 x, ← ResidueFamilyEstimates.NeZeroMeasureTheoryTheory.distIdentity_91 x']
  exact dist_triangle _ _ _

theorem valueNonpos_30 {Γ : Type} [Fintype Γ] (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) :
    radius (aevalEqRange w.A.toGaussianGeometry (1 / 2) ((1 / 2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X)) ≤ 0 := by
  have key := CoefficientNets.YTsubAddCancelOfLeTheory.univCard_2 (w := w) (1 / 2) (1 / 2) (by norm_num) le_rfl
    (aevalIff : FamImpl w Γ) X hX
  have e1 : (univCard (1 / 2) (distDistBound (1 / 2) id (aevalIff : FamImpl w Γ))).Y X =
      aevalEqRange w.A.toGaussianGeometry (1 / 2) ((1 / 2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X) := by
    show aevalEqRange w.A.toGaussianGeometry (1 / 2) ((0 : w.A.M.F) ⊞₂ (1 / 2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry fun o => id (X o)) = _
    rw [ArithmeticProofFramework.RadialMetricAction.xIdentity]
    rfl
  have e2 : radius ((distDistBound (1 / 2 - 1 / 2) id (aevalIff : FamImpl w Γ)).Y X) ≤ 0 := by
    show radius ((0 : w.A.M.F) ⊞₂ (1 / 2 - 1 / 2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry fun o => id (X o)) ≤ 0
    rw [ArithmeticProofFramework.RadialMetricAction.xIdentity, tsub_self, valuationIdentity_3]
    simp
  rw [e1] at key
  have h3 := distBound_86 (aevalEqRange w.A.toGaussianGeometry (1 / 2) ((1 / 2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X))
    ((distDistBound (1 / 2 - 1 / 2) id (aevalIff : FamImpl w Γ)).Y X)
  linarith

theorem famZModNonpos (V : MixedSampleSpace → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : IsUniformLocal V) :
    radius ((ResidueFamilyEstimates.famZMod_4 (1 / 2) q' (aevalIff : FamImpl w (∀ α, ZMod (q α)))).Y V) ≤ 0 := by
  have hP : IsUniformLocal (pairVariables (fun o => (V o).1) (fun o => (V o).2)) := hV
  obtain ⟨hZImpl, hX', hI⟩ := indepIff.1 hP
  set u : w.A.M.F := (1 / 2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).2) with hu
  have hfix : IsFixedByStabilizer (fun o => (V o).2) u := by
    have h := submoduleMatrixGt_6 (1 / 2) id (aevalIff : FamImpl w (∀ α, ZMod (q' α))) (fun o => (V o).2) hX'
    simpa only [aevalIff, ArithmeticProofFramework.RadialMetricAction.xIdentity, id] using h
  have spanUniv_33 : u.firstMoment = 0 := by
    have h := valueEqZero_289 (1 / 2) id (aevalIff : FamImpl w (∀ α, ZMod (q' α))) (fun o => (V o).2) hX'
    simpa only [aevalIff, ArithmeticProofFramework.RadialMetricAction.xIdentity, id] using h
  have hinj : Function.Injective fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => (a.1, a.2) :=
    fun a b h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hDistGtToNNReal : (toExtLeMatrix 2 Prod.fst Prod.snd (famZMod_7 (1 / 2) q' (aevalIff : FamImpl w (∀ α, ZMod (q α))))).Y V =
      (0 : w.A.M.F) ⊞₂ u :=
    hZSubmoduleMatrixEq 2 hinj _ V hV hI (ResidueFamilyEstimates.InvLeInvMulLtMulTheory.submoduleMatrix_12 _) hfix valueEqZero_85 spanUniv_33 rfl
  have hCutEqMin : (ResidueFamilyEstimates.famZMod_4 (1 / 2) q' (aevalIff : FamImpl w (∀ α, ZMod (q α)))).Y V =
      aevalEqRange w.A.toGaussianGeometry (1 / 2) ((1 / 2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1) ⊞₂ u) := by
    show aevalEqRange w.A.toGaussianGeometry (1 / 2) ((toExtLeMatrix 2 Prod.fst Prod.snd
      (famZMod_7 (1 / 2) q' (aevalIff : FamImpl w (∀ α, ZMod (q α))))).Y V ⊞₂
        (1 / 2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry fun o => (V o).1) = _
    rw [hDistGtToNNReal, ArithmeticProofFramework.RadialMetricAction.xIdentity, ArithmeticProofFramework.RadialMetricAction.boxMidIdentityEq]
  rw [hCutEqMin, lamSubmoduleIdentity hZImpl hI hfix le_rfl, tsub_self]
  refine (ResidueFamilyEstimates.InvLeInvMulLtMulTheory.spanLeCard _ _).trans ?_
  rw [valuationIdentity_3]
  have := valueNonpos_30 (w := w) (fun o => (V o).2) hX'
  simp only [NNReal.coe_zero, zero_mul, zero_add]
  exact this

theorem submoduleBound_58 (y : FamImpl w (∀ α, ZMod (q α))) : submoduleInProof_46 (ResidueFamilyEstimates.famZMod_4 (1 / 2) q' y) ≤ submoduleInProof_46 y := by
  by_cases hex : ∃ V : MixedSampleSpace → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)), IsUniformLocal V
  · obtain ⟨V, hV⟩ := hex
    have hN : CondSuccCondition y (aevalIff : FamImpl w (∀ α, ZMod (q α))) (submoduleInProof_46 y) := by
      intro X hX
      change dist (y.Y X) 0 ≤ submoduleInProof_46 y
      rw [ResidueFamilyEstimates.NeZeroMeasureTheoryTheory.distIdentity_91, submoduleIdentity_5 y X hX]
    have hS := ResidueFamilyEstimates.CondSuccCondition.famZMod_4 (1 / 2) (q' := q') hN V hV
    rw [submoduleIdentity_5 _ V hV]
    have h1 := distBound_86 ((ResidueFamilyEstimates.famZMod_4 (1 / 2) q' y).Y V)
      ((ResidueFamilyEstimates.famZMod_4 (1 / 2) q' (aevalIff : FamImpl w (∀ α, ZMod (q α)))).Y V)
    have h2 := famZModNonpos (w := w) (q := q) (q' := q') V hV
    linarith
  · have h0 : submoduleInProof_46 (ResidueFamilyEstimates.famZMod_4 (1 / 2) q' y) = 0 := by
      unfold submoduleInProof_46
      rw [dif_neg hex]
    have h1 : 0 ≤ submoduleInProof_46 y := by
      unfold submoduleInProof_46
      split_ifs
      · exact valueNonneg _
      · exact le_rfl
    rw [h0]
    exact h1

end ArtinLSeries.RampProfiles.TsubSelfDifNegTheory

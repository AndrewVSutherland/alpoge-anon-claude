module

public import P.GaloisPrimeEstimates.ProjectiveLineWindows.IsAdmissibleWindow
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.WeightedProjectiveModel
export _root_.ArithmeticProofFramework.ResidueGeometry.WeightedProjectiveModel (F H rank_app φ)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.WeightedProjectiveModel
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (FamElimInrDepNilData entropyFiltration ConeClosedIsClosedConeData SmulBoxClosedConeData IsFixedByStabilizer Indep)
export _root_.ArithmeticProofFramework.ResidueGeometry (MixedSampleSpace mixedRenamingGroup IsUniformLocal isClosedIdentity_2 isometrySmulLipschitzWithEq valueEqZero_4)
export _root_.ArithmeticProofFramework.ResidueGeometry (rangeConditionOnePointEq appRangeCondition sumIdentity_6 distBound_8 onePointEmbedding moveVar)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
export _root_.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData (lamInProof_4 topInProof)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime]

abbrev ResidueGaussianGeometry (p : ℕ) [Fact p.Prime] := GaussianGeometry (AlgebraicClosure (ZMod p))

namespace DupNamespaceIsDenseTheory

variable {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F}

theorem distBound_81 (z z' : OnePoint (ZMod p) → M.F) (s) :
    dist (fibZMod p N z s) (fibZMod p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  refine (distBound_8 p _ _ _ _).trans (le_of_eq ?_)
  rw [Finset.sum_map]
  simp only [Function.leftInverse_invFun (onePointEmbedding p).injective _]

theorem memMapInvFunEq (h : ∀ v ∈ N, z v = z' v) (s) : fibZMod p N z s = fibZMod p N z' s := by
  refine rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hvImpl
  simp only [Function.leftInverse_invFun (onePointEmbedding p).injective w, h w hw]

theorem cardIdentity_18 {n n' : M.F} (hn : L2Filtration.IsOpposite n n') (hk : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps n n' (z v))
    (c : ℝ≥0) (s) :
    fibZMod p N (fun v => z v ⊞₂ c • n) s = fibZMod p N z s ⊞₂ ((N.card : ℝ≥0) * c) • n := by
  have hk' : ∀ v ∈ N.map (onePointEmbedding (K := PrimeFieldClosure p) p),
      L2Filtration.PairingsCancelOnSteps n n' (z (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) := by
    rintro _ hvImpl; obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hvImpl
    simpa [Function.leftInverse_invFun (onePointEmbedding p).injective w] using hk w hw
  unfold fibZMod
  rw [sumIdentity_6 p _ _ _ hn hk' fun _ => c]
  simp [Finset.sum_const, Finset.card_map, nsmul_eq_mul]

end DupNamespaceIsDenseTheory

open DupNamespaceIsDenseTheory

variable {W : ResidueGaussianGeometry p}

theorem actSubmoduleGt (g : mixedRenamingGroup) (N) (z : OnePoint (ZMod p) → W.M.F) (s) :
    g • fibZMod p N z s = fibZMod p N (fun v => g • z v) s :=
  (appRangeCondition _ _ _ _ (W.act.hom g) (W.rank_act g Unit)).symm

theorem submoduleSubmoduleMatrixMem (S : Set mixedRenamingGroup) : ConeClosedIsClosedConeData {y : W.M.F | ∀ g ∈ S, g • y = y} :=
  ⟨(isClosedIdentity_2 S).1, (isClosedIdentity_2 S).2, fun N z s hz g hg => by
    rw [actSubmoduleGt]; exact DupNamespaceIsDenseTheory.memMapInvFunEq N (fun v hvImpl => hz v hvImpl g hg) s⟩

theorem submoduleMatrix_36 {Γ : Type} (Z : MixedSampleSpace → Γ) : ConeClosedIsClosedConeData {y : W.M.F | IsFixedByStabilizer Z y} :=
  submoduleSubmoduleMatrixMem {g | moveVar g Z = Z}

theorem cardIdentity_24 [W.IsDense] {Γ Δ : Type} [Fintype Γ] {T : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hT : IsUniformLocal T)
    (h : Indep T Z) (N) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, IsFixedByStabilizer Z (y v)) (c : ℝ≥0) (s) :
    fibZMod p N (fun v => y v ⊞₂ c • entropyFiltration W T) s = fibZMod p N y s ⊞₂ ((N.card : ℝ≥0) * c) • entropyFiltration W T := by
  obtain ⟨B, hB, hoff⟩ := hT.rangeIdentity h
  rw [← hB.top (W := W)]
  exact DupNamespaceIsDenseTheory.cardIdentity_18 N (FamElimInrDepNilData.topInProof B) (fun v hvImpl => FamElimInrDepNilData.lamInProof_4 ((hy v hvImpl).existsMvPolynomialAeval hoff)) c s

theorem DupNamespaceIsDenseTheory.tendstoGtAtTop_15 (g : ℕ → mixedRenamingGroup) :
    SmulBoxClosedConeData {q : W.M.F × W.M.F | Tendsto (fun n => g n • q.1) atTop (𝓝 q.2)} := by
  refine ⟨?_, fun c x x' h => ?_, fun x x' y y' hx hy => ?_, ?_, fun N z z' s h => ?_⟩
  · simpa only [Set.mem_ofPred_eq, valueEqZero_4] using tendsto_const_nhds
  · simp only [Set.mem_ofPred_eq, smul_comm _ c x] at h ⊢
    exact ((RadialMetricAction.continuousGe.comp (continuous_const.prodMk continuous_id)).tendsto x').comp h
  · rw [Set.mem_ofPred_eq, tendsto_iff_dist_tendsto_zero] at hx hy ⊢
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (by simpa using hx.add hy)
    rw [isometrySmulLipschitzWithEq]; exact RadialMetricAction.distBound _ _ _ _
  · refine isClosed_of_closure_subset fun q hq => Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨q', hq', hd⟩ := Metric.mem_closure_iff.1 hq (ε / 3) (by positivity)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hq' (ε / 3) (by positivity)
    refine ⟨K, fun n hn => ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hd
    have := dist_triangle4 (g n • q.1) (g n • q'.1) q'.2 q.2
    rw [_root_.dist_smul, dist_comm q'.2] at this
    linarith [hd.1, hd.2, hK n hn]
  · simp only [Set.mem_ofPred_eq] at h ⊢
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa using tendsto_finsetSum N fun v hvImpl => tendsto_iff_dist_tendsto_zero.1 (h v hvImpl))
    rw [actSubmoduleGt]; exact DupNamespaceIsDenseTheory.distBound_81 N _ _ s

namespace WeightedProjectiveModel
open _root_.ArithmeticProofFramework.ResidueGeometry.WeightedProjectiveModel

variable (B : WeightedProjectiveModel p W.M) (g : mixedRenamingGroup)

theorem actApp_3 (ι : Type) [Fintype ι] (S : B.M₀.Sub ι) :
    FiniteMassSubmoduleSystem.rank (M := W.M) (((W.act.hom g).comp B.φ).app ι S) = FiniteMassSubmoduleSystem.rank S :=
  (W.rank_act g ι _).trans (B.rank_app ι S)

def move : WeightedProjectiveModel p W.M := { B with φ := (W.act.hom g).comp B.φ, rank_app := B.actApp_3 g }

theorem moveIdentity_6 (γ d) : (B.move g).F γ d = g • B.F γ d := by
  unfold WeightedProjectiveModel.F; split_ifs; exacts [rfl, (valueEqZero_4 g).symm]

theorem moveIdentity_9 (γ φ) : (B.move g).H γ φ = g • B.H γ φ := by
  unfold WeightedProjectiveModel.H; split_ifs; exacts [rfl, (valueEqZero_4 g).symm]

end WeightedProjectiveModel

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry

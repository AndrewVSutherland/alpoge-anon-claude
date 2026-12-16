module
public import P.LogMeasureWeights.ConePointAverages.CardIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.Subgroup
public import P.GaloisReductionEstimates.LiftingModels.EqvPiFinTwoEquiv
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (η : MonotoneCharZeroCondition p W.M) (s : OnePoint (PrimeFieldClosure p))

theorem submonoidEndIdentity_3 {g : mixedRenamingGroup} (hg : ∀ s', g • η.ringHomBound s' = η.ringHomBound s') (z : W.M.F) :
    submonoidEnd.isIntegralToSubring s (g • z) η = submonoidEnd.isIntegralToSubring s z η := by
  have hη : η.hom (W.act.hom g) (W.rank_act g Unit) = η :=
    submonoidEnd.submonoidEndStepEq _ _ fun s' => by rw [submonoidEnd.appIdentity_5]; exact hg s'
  conv_lhs => rw [← hη]
  exact submonoidEnd.monotoneZeroLeOneEq η s z (W.act.hom g) (W.rank_act g Unit)

theorem continuousInProof_8 : Continuous fun z : W.M.F => submonoidEnd.isIntegralToSubring s z η := by
  refine LipschitzWith.continuous (K := (radius η).toNNReal) (LipschitzWith.of_dist_le_mul fun z z' => ?_)
  have h1 := submonoidEnd.subLeDist η s z z'
  have h2 := submonoidEnd.subLeDist η s z' z
  rw [dist_comm z' z] at h2
  rw [Real.dist_eq, abs_le, Real.coe_toNNReal _ (show (0 : ℝ) ≤ radius η from dist_nonneg)]
  constructor <;> linarith

theorem submonoidEndBound_4 {Δ : Type} {T : MixedSampleSpace → Δ} {I : Finset MixedAlphabetIndex} (hT : DependsOn T (I : Set MixedAlphabetIndex)) {u : W.M.F}
    (hu : RenamingDisjointCondition I u) (hinv : ∀ g : mixedRenamingGroup, moveVar g T = T → submonoidEnd.isIntegralToSubring s (g • u) η = submonoidEnd.isIntegralToSubring s u η) :
    submonoidEnd.isIntegralToSubring s u η ≤ submonoidEnd.isIntegralToSubring s (projFixedByStabilizer T u) η := by
  refine DependsOnIndATheory.aMembership_9 (I₀ := ∅) (Finset.disjoint_empty_right _) hT hu
    (A := {w | submonoidEnd.isIntegralToSubring s u η ≤ submonoidEnd.isIntegralToSubring s w η}) ⟨isClosed_le continuous_const (continuousInProof_8 η s), ?_, ⟨u, show submonoidEnd.isIntegralToSubring s u η ≤ submonoidEnd.isIntegralToSubring s u η from le_rfl⟩⟩ ?_
  · intro x hx y hy t ht
    have hx' : submonoidEnd.isIntegralToSubring s u η ≤ submonoidEnd.isIntegralToSubring s x η := hx
    have hy' : submonoidEnd.isIntegralToSubring s u η ≤ submonoidEnd.isIntegralToSubring s y η := hy
    refine le_trans ?_ (submonoidEnd.leOfTendstoOfTendstoConstMul η s x y t ht)
    nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hx'), mul_nonneg ht.1 (sub_nonneg.2 hy')]
  · intro g J hg _ _
    exact le_of_eq (hinv g hg).symm

end ZeroFreeHalfPlane.Cone

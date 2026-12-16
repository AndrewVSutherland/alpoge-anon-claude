module
public import P.GaloisReductionEstimates.RationalPointHeights.BoundedDegreeMembership
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition
public import P.GaloisReductionEstimates.RationalPointHeights.ModelCondition
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.GaussianModelRealization.PartitionPaths.Coord
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import P.GaloisReductionEstimates.RationalPointHeights.SuppIntegralIdentity
public import P.GaloisReductionEstimates.RationalPointHeights.MatrixNonneg
public import P.GaloisReductionEstimates.RationalPointHeights.MonoSubsetUnionLeft
public import P.Framework.PrimePowerFiltrations.EquivariantRules.Right
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.MetricSpaceCountablePolynomialDep
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

open Classical in
theorem matrixNonneg_17 {algebraMapInProof : ℝ} {m0 : ℕ} (hL : ModelCondition h algebraMapInProof m0) {Γ Δ : Type} {W₀ : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ}
    (hW : Loc W₀) (hZImpl : Loc Z) (conjInProof_6 : Indep W₀ Z) (ν : h.CharZeroInjectiveCondition) {P₁ P₂ : Finset (valuationSubringInProof L)}
    (hdisj : Disjoint P₁ P₂) (hsupp : ν.supp = P₁ ∪ P₂) (t : valuationSubringInProof L → h.W.M.F)
    (hn : ∀ p ∈ ν.supp, ν.n p = (h.surjectiveIffValuation p).isUnitIffEval (t p))
    (ht : ∀ p ∈ ν.supp, IsPolarToInvariants (t p) ∧ QuantitativeCondition h (t p) ∧ IsFixedByStabilizer W₀ (t p))
    {F' : h.W.M.F} {a ρ : ℝ≥0} (hP₂ : ∀ p ∈ P₂, t p = a • F') (hValueEqZero_36 : F'.firstMoment = 0) (matrixCondition_98 : IsPolarToInvariants F')
    (submoduleMatrix_223 : IsFixedByStabilizer W₀ F') {Λ : ℝ} (hΛ : radius F' ≤ Λ)
    {y ŷ S : h.W.M.F} {R B B₁ E U κ : ℝ} (hy : h.IsRat y R B) (hyf : SubmoduleMatrixSubmoduleSize_2 y) (hDistLeE_2 : dist y ŷ ≤ E)
    (matrixCondition_97 : IsPolarToInvariants ŷ) (hValueEqZero_46 : ŷ.firstMoment = 0) (submoduleMatrix_224 : IsFixedByStabilizer W₀ ŷ) (hU : h.suppLog ν y ≤ U)
    (hCsubN : IsPolarToInvariants S) (hS0 : S.firstMoment = 0) (hSLeZ : IsFixedByStabilizer Z S)
    (hIsRatBound : ∃ S₁ : h.W.M.F, h.IsRat S₁ R B ∧ SubmoduleMatrixSubmoduleSize_2 S₁ ∧ dist S₁ S ≤ κ)
    (hFa : ∃ f : h.W.M.F, h.IsRat f R B₁ ∧ SubmoduleMatrixSubmoduleSize_2 f ∧ dist f (ρ • F') ≤ κ)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hE : 0 ≤ E) (hκ : 0 < κ) (hOneStrictBound_3 : κ ≤ 1) (hρ : 0 < ρ) :
    0 ≤ U + B₁ + ∑ p ∈ P₁, h.logCard p * (h.surjectiveIffValuation p).b (ŷ ⊞₂ S) (ν.n p) +
      ∑ p ∈ P₂, h.logCard p * (a * (conePairing (ŷ ⊞₂ S) F' + radius (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) +
      100 * algebraMapInProof ^ 3 * R * Real.log (100 * algebraMapInProof * R * (B + B₁ + 3) / κ) ^ 2 +
      10 * algebraMapInProof * (E + κ) * h.suppLog_2 ν := by
  obtain ⟨g, I₀, J₀, hIJ, dependsOnInProof_14, dependsOnInProof_16⟩ := DependsOnIndATheory.pairwiseGtDisjoint conjInProof_6
  have sqrtLog_7 : ∀ x : h.W.M.F, radius (g • x) = radius x := fun x => by
    unfold radius
    conv_lhs => rw [← valueEqZero_4 g]
    exact _root_.dist_smul g x 0
  have logHeightLeNum : ∀ {x : h.W.M.F} {R' B' : ℝ}, h.IsRat x R' B' →
      h.IsRat (g • x) R' B' ∧ SubmoduleMatrixSubmoduleSize_2 (g • x) := fun hx =>
    ⟨isRatInProof_8 h hx g, Ext.RangeStepCondition.monoSubsetUnionLeft (isRatInProof_8 h hx g).fin⟩
  have hptImpl : ∀ p ∈ ν.supp, IsPolarToInvariants (g • t p) ∧ QuantitativeCondition h (g • t p) ∧ IsFixedByStabilizer (moveVar g W₀) (g • t p) := by
    intro p hp
    obtain ⟨h1, ⟨x, hx, hxu⟩, h3⟩ := ht p hp
    refine ⟨h1.g g, ⟨x.move g.1, hx.move g.2, ?_⟩, h3.smul g⟩
    rw [← hxu]
    exact (moveIdentity_2 (W := h.W) g hx).symm
  have hToBlocksIdentity_2 : ∀ p ∈ P₂, g • t p = a • (g • F') := fun p hp => by
    rw [hP₂ p hp, smul_comm]
  have hIsRatEqBy_2 : ∃ S₁ : h.W.M.F, h.IsRat S₁ R B ∧ SubmoduleMatrixSubmoduleSize_2 S₁ ∧ dist S₁ (g • S) ≤ κ := by
    obtain ⟨S₁, h1, -, h3⟩ := hIsRatBound
    exact ⟨g • S₁, (logHeightLeNum h1).1, (logHeightLeNum h1).2, by rw [_root_.dist_smul]; exact h3⟩
  have hMonoIdentity_13 : ∃ f : h.W.M.F, h.IsRat f R B₁ ∧ SubmoduleMatrixSubmoduleSize_2 f ∧ dist f (ρ • (g • F')) ≤ κ := by
    obtain ⟨f, h1, -, h3⟩ := hFa
    exact ⟨g • f, (logHeightLeNum h1).1, (logHeightLeNum h1).2, by rw [← smul_comm, _root_.dist_smul]; exact h3⟩
  have key := matrixNonneg_18 h hL (hW.locInProof g) (hZImpl.locInProof g) (conjInProof_6.locInProof g) dependsOnInProof_14 dependsOnInProof_16 hIJ (suppIntegralIdentity_2 h ν t g)
    hdisj hsupp (fun p => g • t p) (fun p _ => rfl) hptImpl hToBlocksIdentity_2 ((actIndEq g F').2.trans hValueEqZero_36) (matrixCondition_98.g g)
    (submoduleMatrix_223.smul g) ((sqrtLog_7 F').trans_le hΛ) (logHeightLeNum hy).1 (logHeightLeNum hy).2 ((_root_.dist_smul g y ŷ).trans_le hDistLeE_2)
    (matrixCondition_97.g g) ((actIndEq g ŷ).2.trans hValueEqZero_46) (submoduleMatrix_224.smul g) ((suppLogIdentity_3 h ν t hn g hy.fin).trans_le hU)
    (hCsubN.g g) ((actIndEq g S).2.trans hS0) (hSLeZ.smul g) hIsRatEqBy_2 hMonoIdentity_13 hR hB hB₁ hE hκ hOneStrictBound_3 hρ
  have e1 : ∀ p ∈ P₁, h.logCard p * (h.surjectiveIffValuation p).b (g • ŷ ⊞₂ g • S) ((suppIntegralIdentity_2 h ν t g).n p) =
      h.logCard p * (h.surjectiveIffValuation p).b (ŷ ⊞₂ S) (ν.n p) := by
    intro p hp
    have hp' : p ∈ ν.supp := by rw [hsupp]; exact Finset.mem_union_left _ hp
    rw [← isometrySmulLipschitzWithEq]
    show _ * (h.surjectiveIffValuation p).b (g • (ŷ ⊞₂ S)) ((h.surjectiveIffValuation p).isUnitIffEval (g • t p)) = _
    rw [moveSubgroupZModEq, hn p hp']
  have e2 : ∀ p ∈ P₂, h.logCard p * (a * (conePairing (g • ŷ ⊞₂ g • S) (g • F') + radius (g • ŷ ⊞₂ g • S) ^ 2 / (2 * ρ))) =
      h.logCard p * (a * (conePairing (ŷ ⊞₂ S) F' + radius (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) := by
    intro p _
    rw [← isometrySmulLipschitzWithEq, matrixIdentity_11, sqrtLog_7]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, sumCongrDistEq h ν t hn g] at key
  exact key

end ZeroFreeHalfPlane.Field.QuantitativeImpl.MetricSpaceCountablePolynomialDep

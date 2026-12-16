module
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.IsAlgebraic
public import P.Framework.GaussianModelRealization.PartitionPaths.DisjointEqMove
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MoveAct
public import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.FinsumEqSumOfFintypeExtTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace HyyExistsDistLtTheory

theorem memRestrictTotalDegree {R : Type} [CommRing R] {M : SubmoduleSystem R} {U V : Set (M.Sub Unit)} (hUV : U ⊆ V) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : SubmoduleSystem.GeneratedBy U ι S) : SubmoduleSystem.GeneratedBy V ι S := by
  induction hS with
  | gen hU => exact .gen (hUV hU)
  | bot ι => exact .bot ι
  | inf _ _ ha hb => exact .inf ha hb
  | sup _ _ ha hb => exact .sup ha hb
  | map t _ ha => exact .map t ha
  | comap t _ hb => exact .comap t hb

theorem submoduleSystemApp {R : Type} [CommRing R] {M N : SubmoduleSystem R} (φ : M.Hom N) {U : Set (M.Sub Unit)}
    {V : Set (N.Sub Unit)} (hUV : ∀ S ∈ U, φ.app Unit S ∈ V) {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : SubmoduleSystem.GeneratedBy U ι S) : SubmoduleSystem.GeneratedBy V ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact .gen (hUV _ hU)
  | bot ι => rw [map_bot]; exact .bot ι
  | inf _ _ ha hb => rw [map_inf]; exact .inf ha hb
  | sup _ _ ha hb => rw [map_sup]; exact .sup ha hb
  | map t _ ha => rw [φ.app_map]; exact .map t ha
  | comap t _ hb => rw [φ.app_comap]; exact .comap t hb

end HyyExistsDistLtTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem distLtSubmoduleSystem (y : h.W.M.F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset MixedAlphabetIndex) (y' : h.W.M.F), dist y y' < ε ∧ h.RangeStepCondition y' ∧
      ∀ a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration h.W.F I) Unit (y'.step a) := by
  classical
  have hD := L2Filtration.denseMembership (L := h.W.M.Sub Unit) (𝒟 := {S | h.W.IsStepGenerated S})
    (SubmoduleSystem.GeneratedBy.gen h.W.subMembership_2) (SubmoduleSystem.GeneratedBy.bot Unit) (fun _ ha _ hb => SubmoduleSystem.GeneratedBy.sup ha hb)
    (fun a ε hε => by
      obtain ⟨b, hb, hd⟩ := h.dense Unit a ε hε
      exact ⟨b, hb, hd⟩)
  obtain ⟨y', ⟨hfin, hw⟩, hd⟩ := hD.exists_dist_lt y hε
  haveI := hfin.fintype
  have hon : ∀ S : Set.range y'.step, ∃ I, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration h.W.F I) Unit S.1 := fun S => by
    obtain ⟨a, ha⟩ := S.2
    exact existsSubmoduleSystem (W := h.W) (ha ▸ hw a)
  choose J hJImpl using hon
  refine ⟨Finset.univ.biUnion J, y', hd, ⟨hfin, hw⟩, fun a => ?_⟩
  exact HyyExistsDistLtTheory.memRestrictTotalDegree
    (moveSubset (Finset.subset_biUnion_of_mem J (Finset.mem_univ ⟨y'.step a, a, rfl⟩)))
    (hJImpl ⟨y'.step a, a, rfl⟩)

theorem matrixEqCard_7
    (hip : ∀ (I J : Finset MixedAlphabetIndex), Disjoint I J → ∀ (y u : h.W.M.F), h.RangeStepCondition y → h.RangeStepCondition u →
      (∀ a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration h.W.F I) Unit (y.step a)) →
      (∀ a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration h.W.F J) Unit (u.step a)) →
      ∑ᶠ σ : L ≃ₐ[ℚ] L, conePairing y (h.isAlgebraicInProof_6 σ u) = Fintype.card h.D * y.firstMoment * u.firstMoment)
    (p : h.W.M.F) (hp : IsRenamingInvariant p) (y : h.W.M.F) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, conePairing y (h.isAlgebraicInProof_6 σ p) = Fintype.card h.D * y.firstMoment * p.firstMoment := by
  classical
  let Φ : h.W.M.F × h.W.M.F → ℝ := fun q =>
    ∑ σ : L ≃ₐ[ℚ] L, conePairing q.1 (h.isAlgebraicInProof_6 σ q.2) - Fintype.card h.D * q.1.firstMoment * q.2.firstMoment
  have hΦ : Continuous Φ := by
    refine (continuous_finset_sum _ fun σ _ => ?_).sub ?_
    · exact RadialMetricAction.continuousGtMatrix.comp
        (continuous_fst.prodMk ((Isometry.of_dist_eq (h.distIdentity_74 σ)).continuous.comp continuous_snd))
    · exact (continuous_const.mul (L2Filtration.continuousInProof_7.comp continuous_fst)).mul
        (L2Filtration.continuousInProof_7.comp continuous_snd)
  have hmem : (y, p) ∈ closure (Φ ⁻¹' {0}) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨I, y', hyy', hSubmoduleMatrixIdentity_19, hHyy_3⟩ := distLtSubmoduleSystem h y hε
    obtain ⟨J, q, hpq, hCardIdentity_5, realInProof_60⟩ := distLtSubmoduleSystem h p hε
    obtain ⟨I', g, hdisj, -, hf, ho⟩ := ArithmeticProofFramework.KerMkEqBijectiveOfFiniteTheory.disjointEqMove (I ∪ J)
    have hSubmoduleSystemIdentity_4 : ∀ a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration h.W.F I') Unit ((g • q).step a) := fun a => by
      rw [stepEqAct_2]
      exact HyyExistsDistLtTheory.submoduleSystemApp _ (fun S hS => actMembership hf ho hS)
        (HyyExistsDistLtTheory.memRestrictTotalDegree (moveSubset Finset.subset_union_right) (realInProof_60 a))
    have huF : h.RangeStepCondition (g • q) := by
      refine ⟨(hCardIdentity_5.1.image ((h.W.act.hom g).app Unit)).subset ?_, fun a => ?_⟩
      · rintro _ ⟨a, rfl⟩
        exact ⟨q.step a, ⟨a, rfl⟩, (stepEqAct_2 g q a).symm⟩
      · rw [stepEqAct_2]
        exact (hCardIdentity_5.2 a).arithmeticActionImpl g
    have disjointInProof_23 : Disjoint I I' := Finset.disjoint_of_subset_left Finset.subset_union_left hdisj
    have hz := hip I I' disjointInProof_23 y' (g • q) hSubmoduleMatrixIdentity_19 huF hHyy_3 hSubmoduleSystemIdentity_4
    rw [finsum_eq_sum_of_fintype] at hz
    refine ⟨(y', g • q), ?_, ?_⟩
    · simp only [Φ, Set.mem_preimage, Set.mem_singleton_iff]
      rw [hz]
      ring
    · have hpu : dist p (g • q) = dist p q := by
        conv_lhs => rw [← hp g]
        exact dist_smul g p q
      rw [Prod.dist_eq]
      exact max_lt hyy' (hpu ▸ hpq)
  rw [(isClosed_singleton.preimage hΦ).closure_eq] at hmem
  simp only [Φ, Set.mem_preimage, Set.mem_singleton_iff] at hmem
  rw [finsum_eq_sum_of_fintype]
  linarith

end ZeroFreeHalfPlane.Field.FinsumEqSumOfFintypeExtTheory

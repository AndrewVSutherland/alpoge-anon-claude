import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ICondition
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2
import P.GaussianGeometryMethod.LiftsAndGenerators.MulBound
import P.GaussianGeometryMethod.LiftsAndGenerators.HeightTransferCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E
open ArithmeticProofFramework.ResidueGeometry (pairVariables submoduleSize)

theorem submoduleSize_2 {Γ : Type} {E : MixedSampleSpace → Γ} {I : Finset MixedAlphabetIndex} (h : DependsOn E (I : Set MixedAlphabetIndex)) : ResidueGeometry.IsDeterminedBy E (submoduleSize I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩

theorem DifferentiableOnIccCondition.zIdentity_2 {Γ : Type} {E : MixedSampleSpace → Γ} {I : Finset MixedAlphabetIndex} {g : subgroupEquiv} (k : DifferentiableOnIccCondition I g) (h : DependsOn E (I : Set MixedAlphabetIndex)) :
    moveVar g E = E := funext fun ω => submoduleSize_2 h _ _ (congrFun k ω)

theorem DifferentiableOnIccCondition.mono {I I' : Finset MixedAlphabetIndex} {g : subgroupEquiv} (k : DifferentiableOnIccCondition I g) (h : I' ⊆ I) : DifferentiableOnIccCondition I' g :=
  k.zIdentity_2 ((ResidueGeometry.ExportDependsOnTheory.dependsOnSubmoduleSize I').mono (Finset.coe_subset.2 h))

theorem DifferentiableOnIccCondition.mul {I : Finset MixedAlphabetIndex} {g h : subgroupEquiv} (k : DifferentiableOnIccCondition I g) (k' : DifferentiableOnIccCondition I h) : DifferentiableOnIccCondition I (g * h) :=
  (congrArg (moveVar g) k').trans k

theorem DifferentiableOnIccCondition.fderivIdentity {I : Finset MixedAlphabetIndex} {g : subgroupEquiv} (k : DifferentiableOnIccCondition I g) : DifferentiableOnIccCondition I g⁻¹ :=
  (congrArg (moveVar g⁻¹) k).symm.trans (funext fun ω => congrArg (submoduleSize I) (g.1.symm_apply_apply ω))

theorem depInd : SubmoduleSubgroupEquivCondition_10 := by
  intro Γ E I K K' g hI hK dep elimNeZero ind
  have derivationAddSubmonoid := ResidueGeometry.ExportDependsOnTheory.dependsOnSubmoduleSize I
  have keep : DifferentiableOnIccCondition I g := ResidueGeometry.Renaming.zIdentity_2 (ResidueGeometry.EquivPermCondition.renaming elimNeZero).1 hI.symm derivationAddSubmonoid
  have existsMatrixFull : Indep (moveVar g E) (submoduleSize I) := keep ▸ ind.locInProof g
  have both : DependsOn (pairVariables (moveVar g E) (submoduleSize I)) ((I ∪ K' : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := fun _ _ e =>
    Prod.ext (elimNeZero.dependsOnInProof_4 hI dep e) (derivationAddSubmonoid fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
  have matrixInProof_15 := ResidueGeometry.indepInProof (ResidueGeometry.ExportDependsOnTheory.dependsOnSubmoduleSize K) both
    (Finset.disjoint_union_right.2 ⟨(hI.mono_right Finset.subset_union_left).symm, hK.symm⟩)
  refine ⟨keep, (matrixInProof_15.elimInProof existsMatrixFull).2.mono (fun _ _ e => e) fun _ _ e => funext fun n => ?_⟩
  rcases Finset.mem_union.1 n.2 with h | h
  exacts [congrFun (congrArg Prod.snd e) ⟨n, h⟩, congrFun (congrArg Prod.fst e) ⟨n, h⟩]

theorem existsDisjointRenaming : NeZeroSubmoduleCondition_13 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hVarArithmeticVar, -⟩ := arithmeticElimInr
  intro σ _ _ q _ V I I' E₀ p ratFunc_84 disjointInProof_23 distInProof_12
  obtain ⟨⟨J, hJImpl⟩, -⟩ := distInProof_12.1
  obtain ⟨g, K, hK, hex⟩ := ResidueGeometry.existsDisjoint (J \ I') (I ∪ I')
  have hAevalIdentity_4 := (ResidueGeometry.EquivPermCondition.renaming hex).1
  have hdisj : Disjoint (J \ I' ∪ K) I' := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    rcases Finset.mem_union.1 hx with hx | hx
    · exact (Finset.mem_sdiff.1 hx).2 hx'
    · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_right _ hx'))
  have hfix : submoduleInProof_21 g V = V := funext fun α => ResidueGeometry.Renaming.zIdentity_2 hAevalIdentity_4 hdisj (ratFunc_84 α)
  have submoduleZMod_124 := hVarArithmeticVar q V E₀ p distInProof_12 (fun α => ⟨I', ratFunc_84 α⟩) g
  rw [hfix] at submoduleZMod_124
  have hJ' : DependsOn (fun ω α => E₀ α ω) (((J ∩ I' ∪ J \ I' : Finset MixedAlphabetIndex)) : Set MixedAlphabetIndex) := by
    have e : J ∩ I' ∪ J \ I' = J := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [e]; exact hJImpl
  have hJdImpl : Disjoint (J ∩ I') (J \ I' ∪ K) := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    have hMemInterIdentity := (Finset.mem_inter.1 hx).2
    rcases Finset.mem_union.1 hx' with hx' | hx'
    · exact (Finset.mem_sdiff.1 hx').2 hMemInterIdentity
    · exact hK hx' (Finset.mem_union_right _ (Finset.mem_union_right _ hMemInterIdentity))
  have hDepPos_3 : DependsOn (fun ω α => moveVar g (E₀ α) ω) (((J ∩ I' ∪ K : Finset MixedAlphabetIndex)) : Set MixedAlphabetIndex) :=
    ResidueGeometry.EquivPermCondition.dependsOnInProof_4 hex hJdImpl hJ'
  refine ⟨fun α => moveVar g (E₀ α), J ∩ I' ∪ K, submoduleZMod_124, ?_, fun α ω ω' e => congrFun (hDepPos_3 e) α⟩
  rw [Finset.disjoint_left] at hK disjointInProof_23 ⊢
  intro x hxI hx
  rcases Finset.mem_union.1 hx with hx | hx
  · exact disjointInProof_23 hxI (Finset.mem_inter.1 hx).2
  · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))

private theorem isometryDistEqEq_3 {K : Type} [Field K] (W : GaussianGeometry K) (g : subgroupEquiv) (z : W.M.F) :
    radius (W.actFiltration g z).shiftByNegFirstMoment = radius z.shiftByNegFirstMoment := by
  have e : (W.actFiltration g z).shiftByNegFirstMoment = W.actFiltration g z.shiftByNegFirstMoment := by rw [L2Filtration.shiftByNegFirstMoment, W.subgroupEquivMatrixEq]; rfl
  rw [e, RadialMetricAction.radius, RadialMetricAction.radius, ← (W.isometryInProof_2 g).dist_eq z.shiftByNegFirstMoment 0, W.existsFilter]

private theorem distLeMul_52 {K : Type} [Field K] (W : GaussianGeometry K) (g : subgroupEquiv) (z : W.M.F) :
    dist z (W.actFiltration g z) ≤ 2 * radius z.shiftByNegFirstMoment := by
  have e : dist z (W.actFiltration g z) = dist z.shiftByNegFirstMoment (W.actFiltration g z.shiftByNegFirstMoment) := by
    rw [← L2Filtration.distIdentity_17 z (W.actFiltration g z) (-z.firstMoment)]
    rfl
  have e0 : dist 0 (W.actFiltration g z.shiftByNegFirstMoment) = radius z.shiftByNegFirstMoment := by
    rw [← W.existsFilter g, (W.isometryInProof_2 g).dist_eq, dist_comm]
    rfl
  rw [e]
  calc dist z.shiftByNegFirstMoment (W.actFiltration g z.shiftByNegFirstMoment) ≤ dist z.shiftByNegFirstMoment 0 + dist 0 (W.actFiltration g z.shiftByNegFirstMoment) := dist_triangle _ _ _
    _ = 2 * radius z.shiftByNegFirstMoment := by rw [e0, two_mul]; rfl

private theorem resIdentity_32 {A : SubmoduleMaskElimMaskData} (P : A.PrImpl) (y : A.M.F) :
    radius (A.resInProof P y).shiftByNegFirstMoment = radius y.shiftByNegFirstMoment := by
  change radius ((A.resInProof P y).shift (-(A.resInProof P y).firstMoment)) = radius (y.shift (-y.firstMoment))
  rw [SubmoduleMaskElimMaskData.resIdentity_2, ← SubmoduleMaskElimMaskData.resIdentity_9, SubmoduleMaskElimMaskData.resIdentity_3]

theorem levelFree : HeightTransferCondition_56 := by
  intro algebraMapGt A n S 𝒜 _ _ F I₀ I g y e p m m' levelInProof free
  refine (algebraMapGt S).mono ((algebraMapGt S).and levelInProof free) le_rfl fun P _ ⟨hx, E, hE, Γ, V, hV, fix⟩ => ?_
  obtain ⟨x, hfix, hd⟩ := hx E hE
  have hr : A.resInProof P (g • y) = g • A.resInProof P y := SubmoduleMaskElimMaskData.resIdentity_5 P g y
  have hd' : dist (g • A.resInProof P y) (g • x) ≤ e := by rwa [_root_.dist_smul]
  refine ⟨Γ, V, g • x, hV, fun h k e => ?_, fun h _ _ => ?_, hr ▸ hd'⟩
  · have := hfix (g⁻¹ * h * g) fun α =>
      (congrArg (moveVar g⁻¹) (fix h k e α)).trans (funext fun ω => congrArg (E α) (g.1.symm_apply_apply ω))
    rwa [mul_smul, mul_smul, inv_smul_eq_iff] at this
  · have hz : dist (g • A.resInProof P y) (h • g • A.resInProof P y) ≤ _ := distLeMul_52 (A.finrankBound P) h (g • A.resInProof P y)
    have hc : radius (g • A.resInProof P y).shiftByNegFirstMoment = radius y.shiftByNegFirstMoment := (isometryDistEqEq_3 (A.finrankBound P) g (A.resInProof P y)).trans (resIdentity_32 P y)
    have h₁ := dist_triangle4 (g • x) (g • A.resInProof P y) (h • g • A.resInProof P y) (h • g • x)
    have h₂ : dist (h • g • A.resInProof P y) (h • g • x) ≤ e := by rwa [_root_.dist_smul]
    rw [dist_comm] at hd'
    linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

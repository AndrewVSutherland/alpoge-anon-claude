module

public import P.WittLinearExtension.ModuleRealization.LamZModCondition
public import P.Framework.GaussianModelRealization.PartitionPaths.EquivPerm
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.FinrankIdentityLowRange
public import P.ResidueGeometry.FiltrationSystems.SubmoduleSubfield
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.StableGL
public import P.ResidueGeometry.GroupActionModules.FrangeAct
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.ResidueGeometry.GroupActionModules.Low
public import P.Framework.GaussianModelRealization.PartitionPaths.Coord
public import P.Framework.GaussianModelRealization.PartitionPaths.RenamingGroup
public import P.ResidueGeometry.FiltrationSystems.SubmoduleZMod
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.GaussianGeometryIsDense
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.ResidueGeometry.FiltrationSystems.ElimInr

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization
open ArtinLSeries.WittLinearExtension ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace LamZModCondition

variable {p m : ℕ}

theorem sumIdentity_231 (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) (u : A → VectorModPow p m) :
    isHomogeneousIdentity ι (∑ k, c k • u k) = fun ω => ∑ k, c k * isHomogeneousIdentity ι (u k) ω := by
  funext ω
  let L : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) :=
    { toFun := fun a => isHomogeneousIdentity ι a ω
      map_add' := fun a b => congrFun (ResidueGeometry.formEqSym ι a b) ω
      map_smul' := fun r a => congrFun (ResidueGeometry.mulEqMvPolynomial ι r a) ω }
  change L (∑ k, c k • u k) = ∑ k, c k * L (u k)
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

theorem matrixNeZero_5 {A : Type} [Fintype A] (k : A) : matrixInProof_57 A k ≠ 0 := by
  simp [matrixInProof_57]

theorem sumIdentity_190 {A : Type} [Fintype A] (j : A ↪ ℕ) (c : A → ZMod (p ^ (m + 1))) (k : A) :
    (∑ k', c k' • basisVec (j k') : VectorModPow p m) (j k) = c k := by
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, basisVec, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right fun e => hb (j.injective e))
    (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left rfl]

theorem sumEqZero_3 {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) :
    (∑ k, c k • basisVec (matrixInProof_57 A k) : VectorModPow p m) 0 = 0 := by
  simp [Finsupp.finsetSum_apply, fun k => (matrixNeZero_5 k).symm]

theorem submoduleEqSubmoduleSubfield {a b : ℕ} (u : VectorModPow p m) (h : b ≠ a) : (submoduleInProof_42 a u).1 (basisVec b) = basisVec b := by
  rw [submoduleEqErase]
  simp [h]

theorem uIdentity_15 {a : ℕ} {u : VectorModPow p m} (h : u a = 1) : (submoduleInProof_42 a u).1 (basisVec a) = u := by
  rw [submoduleEqErase]
  conv_rhs => rw [← Finsupp.single_add_erase a u, h]
  simp

theorem submoduleMemMapEq_2 (a : ℕ) (u : VectorModPow p m) : valuationStrictBound (submoduleInProof_42 a u) (hyp 1 a) = hyp 1 a := by
  ext w
  simp only [valuationStrictBound, Submodule.mem_map, subgroupZModIff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((submoduleInProof_42 a u).1 x) a = 0
    rw [submoduleEqErase]
    simp [hx]
  · intro hw
    exact ⟨w, hw, by change (submoduleInProof_42 a u).1 w = w; rw [submoduleEqErase, hw, zero_smul, add_zero]⟩

theorem submoduleMemMapEq {a : ℕ} {u : VectorModPow p m} (ha : a ≠ 0) (hu : u 0 = 0) :
    valuationStrictBound (submoduleInProof_42 a u) (hyp 1 0) = hyp 1 0 := by
  ext w
  simp only [valuationStrictBound, Submodule.mem_map, subgroupZModIff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((submoduleInProof_42 a u).1 x) 0 = 0
    rw [submoduleEqErase]
    simp [hx, hu, Finsupp.erase_ne (Ne.symm ha)]
  · intro hw
    refine ⟨(submoduleInProof_42 a (-u)).1 w, ?_, ?_⟩
    · rw [submoduleEqErase]
      simp [hw, hu, Finsupp.erase_ne (Ne.symm ha)]
    · change (submoduleInProof_42 a u).1 ((submoduleInProof_42 a (-u)).1 w) = w
      rw [submoduleEqErase, submoduleEqErase]
      simp

variable [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}

theorem lamEqAdd (S : PrimePowerFiltrationSystem D) {γ : ℝ → ℝ≥0} (hγ : IsWindowRangeWeight p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {u : VectorModPow p m} (hu : SubgroupZModFinrankIdentityCondition u) :
    S.wittVectorLow γ lam ι (aevalIdentity_2 u) = S.G γ (m + 1) (m + 1) (isHomogeneousIdentity ι u) := by
  rw [show aevalIdentity_2 u = isHomogeneousMemAlgebraMap u (m + 1) from (addEqSpan u).symm, S.lamEqWittVector (submoduleFgSpanSingleton _ _), S.wittVectorEqAdd hγ hu le_rfl]

end LamZModCondition

open LamZModCondition in
theorem moveComapBound : LamZModCondition := by
  intro namesEmbedding move comapBound dataInProof_13 hz _ p _ _ W _ D S U lam m hU hI ok R ι A _ _ i l c hc
  set v : VectorModPow p m := ∑ k, c k • basisVec (i k) with hValuationPolynomial
  set v' : VectorModPow p m := ∑ k, c k • basisVec (matrixInProof_57 A k) with submoduleSubfieldMatrix_2
  have hvImpl : v (i l) = 1 := by rw [hValuationPolynomial, sumIdentity_190, hc]
  have hv' : v' (matrixInProof_57 A l) = 1 := by rw [submoduleSubfieldMatrix_2, sumIdentity_190, hc]
  have extend_apply : ∀ k, Function.extend (matrixInProof_57 A) (fun k => ι (i k)) id (matrixInProof_57 A k) = ι (i k) :=
    fun k => (matrixInProof_57 A).injective.extend_apply _ _ k
  have inj : Set.InjOn (fun n : MixedAlphabetIndex => (n.1, Function.extend (matrixInProof_57 A) (fun k => ι (i k)) id n.2))
      ↑(Finset.univ.image fun k => ResidueGeometry.coordIndex (p ^ (m + 1)) (matrixInProof_57 A k)) := by
    intro n hn n' hn' e
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hn hn'
    obtain ⟨k, rfl⟩ := hn
    obtain ⟨k', rfl⟩ := hn'
    have e2 := congrArg Prod.snd e
    simp only [ResidueGeometry.coordIndex, extend_apply] at e2
    rw [i.injective (ι.injective e2)]
  obtain ⟨σ, T, hσ1, hyyInProof, cardInProof_130⟩ := RenamingMemFinsetImageTheory.nIdentity_7 _ _ inj fun _ _ => rfl
  have hMatrixEqPow : ∀ k, σ (ResidueGeometry.coordIndex (p ^ (m + 1)) (matrixInProof_57 A k)) = ResidueGeometry.coordIndex (p ^ (m + 1)) (ι (i k)) := fun k => by
    rw [hyyInProof _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    exact Prod.ext rfl (extend_apply k)
  obtain ⟨h₀, hAevalIdentity_4, happ, homogeneousComponentMemMove⟩ := renamingEqValuationBound σ
    (fun n => show (σ n).1 + 2 = n.1 + 2 by rw [hσ1]) T cardInProof_130
  let h : ResidueGeometry.mixedRenamingGroup := ⟨h₀, ⟨T, hAevalIdentity_4⟩⟩
  have hvar : ∀ k, ResidueGeometry.moveVar h (isHomogeneousIdentity (Function.Embedding.refl ℕ) (basisVec (matrixInProof_57 A k) : VectorModPow p m)) = isHomogeneousIdentity ι (basisVec (i k)) := by
    intro k
    funext ω
    simp only [isHomogeneousIdentity, basisVec, ResidueGeometry.finsuppEqCoord, ResidueGeometry.moveVar, Function.comp_apply, ResidueGeometry.coordVar,
      Function.Embedding.refl_apply]
    rw [← hMatrixEqPow k, ← happ (h₀.symm ω)]
    simp
  have hform : ResidueGeometry.moveVar h (isHomogeneousIdentity (Function.Embedding.refl ℕ) v') = isHomogeneousIdentity ι v := by
    rw [submoduleSubfieldMatrix_2, hValuationPolynomial, sumIdentity_231, sumIdentity_231]
    funext ω
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hvar k]
    rfl
  set g : stableGLModPow p m := submoduleInProof_42 (matrixInProof_57 A l) v'
  have hg0 : g.1 (basisVec 0) = basisVec 0 := submoduleEqSubmoduleSubfield v' (matrixNeZero_5 l).symm
  have hg1 : valuationStrictBound g (hyp 1 0) = hyp 1 0 := submoduleMemMapEq (matrixNeZero_5 l) (by rw [submoduleSubfieldMatrix_2]; exact sumEqZero_3 c)
  have hZImpl : ∀ k, ResidueGeometry.moveVar h (isHomogeneousIdentity (Function.Embedding.refl ℕ) (g.1 (basisVec (matrixInProof_57 A k)))) =
      Function.update (fun k => isHomogeneousIdentity ι (basisVec (i k) : VectorModPow p m)) l (isHomogeneousIdentity ι v) k := by
    intro k
    by_cases hk : k = l
    · subst hk
      rw [uIdentity_15 hv', Function.update_self, hform]
    · rw [submoduleEqSubmoduleSubfield v' ((matrixInProof_57 A).injective.ne hk), Function.update_of_ne hk, hvar k]
  have hZu : ResidueGeometry.IsUniformLocal (fun ω α => Function.update (fun k => isHomogeneousIdentity ι (basisVec (i k) : VectorModPow p m)) l (isHomogeneousIdentity ι v) α ω) := by
    have := (ResidueGeometry.RenamingSupportSingleSubsetTheory.coordGtLocGt (Function.Embedding.refl ℕ) g (matrixInProof_57 A)).locInProof h
    convert this using 1
    funext ω α
    rw [← hZImpl α]
    rfl
  refine ⟨factorialMatrixMatrix R h g (matrixInProof_57 A l), ⟨comapBound p W D S U lam m hU hI ok R _ h g l hZu hg0 hg1 hZImpl,
    dataInProof_13 namesEmbedding move p W D S U lam m hU hI ok R _ h g l hZu hg0 hg1 hZImpl⟩, ?_, ?_⟩
  · change h • isHomogeneousInProof R.hφ (R.X.a g • (R.X.nlImpl (matrixInProof_57 A l)).up) = _
    rw [SubfieldActSubgroupZModModulesData.aevalIdentityIdentity_2, R.X.zModSubfieldEq g (.inl (Submodule.fg_span_singleton _)), aevalIdentity_2, spanIdentity_21, Set.image_singleton,
      uIdentity_15 hv', R.val _ (.inl (Submodule.fg_span_singleton _)), lamEqAdd S ok.pf lam _ (isUnitOneDFunLike hv'),
      lamEqAdd S ok.pf lam _ (isUnitOneDFunLike hvImpl), (S.eqvReflSubmoduleMatrix ok.pf le_rfl).eqv h _ (lowDependsOn (isUnitOneDFunLike hv')), hform]
  · change h • isHomogeneousInProof R.hφ (R.X.a g • (R.X.nlImpl (matrixInProof_57 A l)).totalDegreeIffEval) = _
    have hneg : h • ResidueGeometry.negCoordinateFiltration W {elimBind p m (Function.Embedding.refl ℕ) (matrixInProof_57 A l)} =
        ResidueGeometry.negCoordinateFiltration W {elimBind p m ι (i l)} := by
      have e := ResidueGeometry.FamElimInrDepNilData.subIdentityBackEq (W := W) (B := ⟨h, {elimBind p m (Function.Embedding.refl ℕ) (matrixInProof_57 A l)}⟩)
        (B' := ResidueGeometry.FamElimInrDepNilData.cardLeMul {elimBind p m ι (i l)}) (by
          show SamplePartition.move h₀ (outsidePartition _) = SamplePartition.move (1 : Equiv.Perm MixedSampleSpace) (outsidePartition _)
          rw [(homogeneousComponentMemMove _).2, Finset.image_singleton, SamplePartition.tagIdentity_3]
          exact congrArg (fun n => outsidePartition ({n} : Finset MixedAlphabetIndex)) (hMatrixEqPow l))
      simpa [ResidueGeometry.FamElimInrDepNilData.existsCharZeroIsAlgClosed, ResidueGeometry.FamElimInrDepNilData.cardLeMul] using e
    rw [SubfieldActSubgroupZModModulesData.submoduleIdentityPowBoundEq, R.X.zModSubfieldEq g (.inr (filterUpwardsEventuallyNeAtTop 1 _)), submoduleMemMapEq_2, R.val _ (.inr (filterUpwardsEventuallyNeAtTop 1 _)),
      (hz p W D S U lam m (Function.Embedding.refl ℕ) (matrixInProof_57 A l) hU hI ok).1,
      (hz p W D S U lam m ι (i l) hU hI ok).1, ResidueGeometry.isometrySmulLipschitzWithEq, smul_comm h lam,
      (S.lamInProof_15 ok.pf lam (m + 1)).eqv h _ (lowDependsOn submoduleSubfield_7), hvar l, hneg]

end ArtinLSeries.WittLinearExtension.ModuleRealization

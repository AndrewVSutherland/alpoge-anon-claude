module

public import P.WittLinearExtension.ModuleRealization.LamZModCondition
public import P.Framework.GaussianModelRealization.PartitionPaths.EquivPerm
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.FinrankIdentityLowRange
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.ResidueGeometry.GroupActionModules.FrangeAct
public import P.ResidueGeometry.GroupActionModules.Low
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.StableGL
public import P.ResidueGeometry.FiltrationSystems.ElimInr
public import P.Framework.GaussianModelRealization.PartitionPaths.Coord
public import P.Framework.GaussianModelRealization.PartitionPaths.RenamingGroup
public import P.Framework.GaussianModelRealization.PartitionPaths.Renaming

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization
open ArtinLSeries.WittLinearExtension ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace LamSubmoduleCondition_5

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W}

theorem gamIdentity_24 {S : PrimePowerFiltrationSystem D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : LamSubfieldGamLamData S U lam m) (h : subgroupEquiv) (a : ℕ) :
    (factorialMatrixMatrix R h 1 a).up = h • S.wittVectorLow (gam U) lam (Function.Embedding.refl ℕ) (aevalIdentity_2 (basisVec a : VectorModPow p m)) := by
  have one : isHomogeneousInProof (R.X.act.coneStep 1) (R.X.nlImpl a).up = (R.X.nlImpl a).up := L2Filtration.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inl (Submodule.fg_span_singleton _)), ← SubfieldActSubgroupZModModulesData.aevalIdentityIdentity_2, ← one]
  exact L2Filtration.ext (funext fun _ => rfl)

theorem gamIdentity_20 {S : PrimePowerFiltrationSystem D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : LamSubfieldGamLamData S U lam m) (h : subgroupEquiv) (a : ℕ) :
    (factorialMatrixMatrix R h 1 a).totalDegreeIffEval = h • S.wittVectorLow (gam U) lam (Function.Embedding.refl ℕ) (hyp (1 : stableGLModPow p m) a) := by
  have one : isHomogeneousInProof (R.X.act.coneStep 1) (R.X.nlImpl a).totalDegreeIffEval = (R.X.nlImpl a).totalDegreeIffEval := L2Filtration.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inr (filterUpwardsEventuallyNeAtTop 1 a)), ← SubfieldActSubgroupZModModulesData.submoduleIdentityPowBoundEq, ← one]
  exact L2Filtration.ext (funext fun _ => rfl)

theorem elimBindLam [W.IsDense] (S : PrimePowerFiltrationSystem D) {γ : ℝ → ℝ≥0} (hγ : IsWindowRangeWeight p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (m a : ℕ) :
    ResidueGeometry.RenamingDisjointCondition {elimBind p m ι a} (S.wittVectorLow γ lam ι (aevalIdentity_2 (basisVec a : VectorModPow p m))) := by
  rw [S.lamEqWittVector (Submodule.fg_span_singleton _)]
  refine (S.matrixConditionEqBot hγ (Submodule.fg_span_singleton _)).2.1.renamingZIdentity fun ω ω' e => funext fun v => ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 v.2
  show isHomogeneousIdentity ι v.1 ω = isHomogeneousIdentity ι v.1 ω'
  rw [← hc, isHomogeneousIdentity, ResidueGeometry.mulEqMvPolynomial]
  exact congrArg (c * ·) (dependsOnSubmoduleSubfield (Finset.mem_singleton_self _) e)

theorem subringInvSmulSmul {X : Type} [MulAction ResidueGeometry.mixedRenamingGroup X] {y : X} {n : MixedAlphabetIndex} (hy : ResidueGeometry.RenamingDisjointCondition {n} y)
    (σ : Equiv.Perm MixedAlphabetIndex) (g : ResidueGeometry.mixedRenamingGroup)
    (hg : ∀ I : Finset MixedAlphabetIndex, SamplePartition.move g.1 (coordinatePartition I) = coordinatePartition (I.image σ) ∧
      SamplePartition.move g.1 (outsidePartition I) = outsidePartition (I.image σ)) :
    ResidueGeometry.RenamingDisjointCondition {σ n} (g • y) := by
  have hB : (ResidueGeometry.FamElimInrDepNilData.mk g {n}).subringInProof_3 (g • y) := by
    show ResidueGeometry.RenamingDisjointCondition {n} (g⁻¹ • g • y)
    rwa [inv_smul_smul]
  have := (ResidueGeometry.FamElimInrDepNilData.subringIff_2 (B := ⟨g, {n}⟩) (B' := ResidueGeometry.FamElimInrDepNilData.cardLeMul {σ n}) ?_ ?_ (g • y)).1 hB
  · simpa [ResidueGeometry.FamElimInrDepNilData.subringInProof_3, ResidueGeometry.FamElimInrDepNilData.cardLeMul] using this
  · show SamplePartition.move g.1 (coordinatePartition {n}) = SamplePartition.move (1 : ResidueGeometry.mixedRenamingGroup).1 (coordinatePartition {σ n})
    rw [(hg _).1, Finset.image_singleton]
    rfl
  · show SamplePartition.move g.1 (outsidePartition {n}) = SamplePartition.move (1 : ResidueGeometry.mixedRenamingGroup).1 (outsidePartition {σ n})
    rw [(hg _).2, Finset.image_singleton]
    rfl

end LamSubmoduleCondition_5

open LamSubmoduleCondition_5 in
theorem zModIdeal : LamSubmoduleCondition_5 := by
  intro cs zMod_10 idealInProof_2 tm hz _ p _ _ W _ D S U lam m hU hUI ok R A B _ _ _ _ Z Z' hZImpl hZ'
  let ι := Function.Embedding.refl ℕ
  let E : ℕ → ResidueGeometry.MixedSampleSpace → ZMod (p ^ (m + 1)) := fun l => isHomogeneousIdentity ι (basisVec l : VectorModPow p m)
  obtain ⟨I, hI⟩ := (actInProof_4 m Z).2
  obtain ⟨I', hI'⟩ := (actInProof_4 m Z').2
  set M := (I ∪ I').sup (fun n : MixedAlphabetIndex => n.2) + Fintype.card A + 1 with hM
  let F : B → ℕ := fun b => M + Fintype.equivFin B b
  have signIdentity : ∀ b, ResidueGeometry.coordIndex (p ^ (m + 1)) (F b) ∉ I ∪ I' := fun b hb => by
    have := Finset.le_sup (f := fun n : MixedAlphabetIndex => n.2) hb
    simp only [ResidueGeometry.coordIndex, F] at this
    omega
  let t : A ⊕ B → ℕ := Sum.elim (matrixInProof_57 A) F
  have fEqZero_4 : Function.Injective t := by
    have low : ∀ x, matrixInProof_57 A x ≤ Fintype.card A := fun x => (Fintype.equivFin A x).isLt
    rintro (x | x) (y | y) e
    · exact congrArg Sum.inl ((matrixInProof_57 A).injective e)
    · have := low x
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · have := low y
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · simp only [t, Sum.elim_inr, F] at e
      exact congrArg Sum.inr ((Fintype.equivFin B).injective (Fin.ext (by omega)))
  set c := matrixInProof_57 (A ⊕ B)
  let τ : ℕ → ℕ := fun l => if h : ∃ k, c k = l then t h.choose else l
  have hτ : ∀ k, τ (c k) = t k := fun k => by
    have ex : ∃ k', c k' = c k := ⟨k, rfl⟩
    simp only [τ, ex, ↓reduceDIte]
    exact congrArg t (c.injective ex.choose_spec)
  let f : MixedAlphabetIndex → MixedAlphabetIndex := fun n => (n.1, τ n.2)
  let I₀ : Finset MixedAlphabetIndex := Finset.univ.image fun k => ResidueGeometry.coordIndex (p ^ (m + 1)) (c k)
  have inj : Set.InjOn f I₀ := by
    intro n₁ h₁ n₂ h₂ e
    obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨k₂, -, rfl⟩ := Finset.mem_image.1 h₂
    have : t k₁ = t k₂ := by
      rw [← hτ, ← hτ]
      exact congrArg Prod.snd e
    rw [fEqZero_4 this]
  obtain ⟨σ, S₀, keep, hSetoidEqMove, fix⟩ := RenamingMemFinsetImageTheory.nIdentity_7 I₀ f inj fun _ _ => rfl
  have hσ : ∀ k, σ (ResidueGeometry.coordIndex (p ^ (m + 1)) (c k)) = ResidueGeometry.coordIndex (p ^ (m + 1)) (t k) := fun k => by
    rw [hSetoidEqMove _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    show (_, τ (c k)) = _
    rw [hτ]
    rfl
  obtain ⟨g₀, hg₀, act, atTopAlgebraMap⟩ := renamingEqValuationBound σ
    (fun n => by show (σ n).1 + 2 = n.1 + 2; rw [keep]) S₀ fix
  let π : ResidueGeometry.mixedRenamingGroup := ⟨g₀, S₀, hg₀⟩
  have hπ : ∀ k, ResidueGeometry.moveVar π (E (c k)) = E (t k) := fun k => by
    funext ω
    show isHomogeneousIdentity ι (basisVec (c k)) (g₀.symm ω) = isHomogeneousIdentity ι (basisVec (t k)) ω
    simp only [isHomogeneousIdentity, basisVec, ResidueGeometry.finsuppEqCoord]
    show (((g₀.symm ω (ResidueGeometry.coordIndex (p ^ (m + 1)) (c k))) : ℕ) : ZMod (p ^ (m + 1))) = ((ω (ResidueGeometry.coordIndex (p ^ (m + 1)) (t k)) : ℕ) : ZMod (p ^ (m + 1)))
    have := act (g₀.symm ω) (ResidueGeometry.coordIndex (p ^ (m + 1)) (c k))
    rw [Equiv.apply_symm_apply, hσ] at this
    rw [this]
  let V : B → ResidueGeometry.MixedSampleSpace → ZMod (p ^ (m + 1)) := fun b => E (F b)
  have hJSubsetUnion : ∀ {J : Finset MixedAlphabetIndex} {g : ResidueGeometry.mixedRenamingGroup}, Renaming g.1 J → J ⊆ I ∪ I' →
      ∀ b, ResidueGeometry.moveVar g (V b) = V b := fun hJImpl sub b =>
    ResidueGeometry.Renaming.zIdentity_2 hJImpl (Finset.disjoint_singleton_right.2 fun h => signIdentity b (sub h))
      (dependsOnSubmoduleSubfield (Finset.mem_singleton_self _))
  have carry : ∀ (Y : A → ResidueGeometry.MixedSampleSpace → ZMod (p ^ (m + 1))), ResidueGeometry.IsUniformLocal (fun ω α => Y α ω) →
      (∀ b, ResidueGeometry.moveVar (actInProof_4 m Y) (V b) = V b) →
      ∀ k, ResidueGeometry.moveVar (actInProof_4 m Y * π) (E (c k)) = Sum.elim Y V k := by
    intro Y hY hc k
    show ResidueGeometry.moveVar (actInProof_4 m Y) (ResidueGeometry.moveVar π (E (c k))) = _
    rw [hπ]
    cases k with
    | inl x => exact cs p m Y hY x
    | inr b => exact hc b
  have valuationIdentity_2 : ∀ (Y : A → ResidueGeometry.MixedSampleSpace → ZMod (p ^ (m + 1))), ResidueGeometry.IsUniformLocal (fun ω α => Y α ω) →
      (∀ b, ResidueGeometry.moveVar (actInProof_4 m Y) (V b) = V b) → ResidueGeometry.IsUniformLocal (fun ω α => Sum.elim Y V α ω) := by
    intro Y hY hc
    have := (ResidueGeometry.RenamingSupportSingleSubsetTheory.coordGtLocGt ι (1 : stableGLModPow p m) c).locInProof (actInProof_4 m Y * π)
    convert this using 1
    funext ω α
    exact (congrFun (carry Y hY hc α) ω).symm
  have level : ∀ (Y : A → ResidueGeometry.MixedSampleSpace → ZMod (p ^ (m + 1))) (hY : ResidueGeometry.IsUniformLocal (fun ω α => Y α ω))
      (hc : ∀ b, ResidueGeometry.moveVar (actInProof_4 m Y) (V b) = V b) (b : B),
      MatrixSubfieldCondition (S.gramEqDet (gam U) (m + 1)) (actSpan R) (Sum.elim Y V) (.inr b)
        (factorialMatrixMatrix R (actInProof_4 m Y * π) 1 (c (.inr b))) := fun Y hY hc b =>
    ⟨idealInProof_2 p W D S U lam m hU hUI ok R (Sum.elim Y V) (actInProof_4 m Y * π) 1 (.inr b) (valuationIdentity_2 Y hY hc) rfl (nIdentity_2 _)
             (carry Y hY hc),
      tm cs zMod_10 p W D S U lam m hU hUI ok R (Sum.elim Y V) (actInProof_4 m Y * π) 1 (.inr b) (valuationIdentity_2 Y hY hc) rfl (nIdentity_2 _)
        (carry Y hY hc)⟩
  have hV := hJSubsetUnion hI Finset.subset_union_left
  have hV' := hJSubsetUnion hI' Finset.subset_union_right
  refine ⟨V, valuationIdentity_2 Z hZImpl hV, valuationIdentity_2 Z' hZ' hV', fun b => ⟨_, level Z hZImpl hV b, ?_⟩⟩
  convert level Z' hZ' hV' b using 1
  have move : ∀ {J : Finset MixedAlphabetIndex} {g : ResidueGeometry.mixedRenamingGroup}, Renaming g.1 J → J ⊆ I ∪ I' → ∀ {y : W.M.F},
      ResidueGeometry.RenamingDisjointCondition {ResidueGeometry.coordIndex (p ^ (m + 1)) (c (.inr b))} y → (g * π) • y = π • y := by
    intro J g hJImpl sub y hy
    rw [mul_smul]
    refine subringInvSmulSmul hy σ π atTopAlgebraMap g J hJImpl (Finset.disjoint_singleton_left.2 fun h => signIdentity b (sub ?_))
    rw [hσ] at h
    exact h
  have up := elimBindLam S ok.pf lam ι m (c (.inr b))
  have totalDegreeIffEval := (hz p W D S U lam m ι (c (.inr b)) hU hUI ok).2
  refine MatrixZModCondition.ext ?_ ?_
  · rw [gamIdentity_24, gamIdentity_24, move hI Finset.subset_union_left up, move hI' Finset.subset_union_right up]
  · rw [gamIdentity_20, gamIdentity_20, move hI Finset.subset_union_left totalDegreeIffEval, move hI' Finset.subset_union_right totalDegreeIffEval]

end ArtinLSeries.WittLinearExtension.ModuleRealization

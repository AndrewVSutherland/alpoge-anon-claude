import P.ResidueGeometry.ModuleRealizations.LamZModCondition

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open Arithmetic.AllDegreesForm ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace LamSubmoduleCondition_6

theorem spanInProof_4 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (N : MatrixZModCondition M) {σ : Type} (s : Finset σ)
    (u : σ → M.F)
    (hu : ∀ α ∈ s, N.DifferentiableOnIccCondition (u α)) : N.DifferentiableOnIccCondition (ResidueGeometry.boxSum s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.DifferentiableOnIccCondition (u α)) → N.DifferentiableOnIccCondition ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.topInProof.smulStep N.topInProof.constSmul 0
    | cons a l ih =>
      intro hl
      exact N.topInProof.stepInProof (hl a (List.mem_cons_self ..))
          (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

theorem finsuppSingle_23 {p m : ℕ} (a c : ℕ) (i : ℕ) :
    ConstantHAbcStatementCondition (Finsupp.single a 1) (isHomogeneousMemAlgebraMap (basisVec c : VectorModPow p m) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_)
      (le_iSup (fun d => isHomogeneousMemAlgebraMap (basisVec c : VectorModPow p m) i ⊓ subringInProof_44 p m _ d)
    ((Finsupp.single a 1 : ℕ →₀ ℤ) c))) (iSup_le fun _ => inf_le_left)
  refine Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ ?_))
  exact Finsupp.single_mem_supported _ _ rfl

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Dg : PrimeDigitModel W} [W.IsDense] (S : PrimePowerFiltrationSystem Dg) {U : Set ℝ}
  {lam : ℝ≥0}
  (ok : SubringLamCondition p (gam U) lam)
include ok

private theorem gamIdentity_5 {m : ℕ} (ι : ℕ ↪ ℕ) (g : ResidueGeometry.mixedRenamingGroup) {a : VectorModPow p m}
    (ha : SubgroupZModFinrankIdentityCondition a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.wittVectorLow (gam U) lam ι (isHomogeneousMemAlgebraMap a i) =
        S.G (gam U) (m + 1) i (moveVar g (isHomogeneousIdentity ι a)) := by
  rw [S.lamEqWittVector (submoduleFgSpanSingleton a i), S.wittVectorEqAdd ok.pf ha hi, (S.eqvReflSubmoduleMatrix ok.pf hi).eqv g _ (lowDependsOn ha)]

end LamSubmoduleCondition_6

open LamSubmoduleCondition_6 in
theorem lamSpan : LamSubmoduleCondition_6 := by
  intro p _ _ W _ D S U lam m _ _ ok R A _ _ Z h g l _ _ _ hAevalIdentity_4 a
  refine spanInProof_4 _ _ _ fun k _ => spanInProof_4 _ _ _ fun j _ =>
      (factorialMatrixMatrix R h g (matrixInProof_57 A l)).topInProof.smulStep ?_ _
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  have e : S.G (gam U) (m + 1) ((j : ℕ) + 1) (Z k) = FiniteMassSubmoduleSystem.mapFiltration _ ((R.hφ.comp (W.rank_act h)) Unit)
      (R.X.act.linearMapIff g (R.X.ζ (isHomogeneousMemAlgebraMap (basisVec (matrixInProof_57 A k)) ((j : ℕ) + 1)))) := by
    rw [← hAevalIdentity_4 k, ← gamIdentity_5 S ok _ h (finrankIdentity_4 g _) hj, ← R.val _ (.inl (submoduleFgSpanSingleton _ _)),
      R.X.zMod_5 g _ (.inl (submoduleFgSpanSingleton _ _)), spanIdentityImageSingletonEq]
    rfl
  rw [e]
  refine (ResidueGeometry.coneInProof_4 _ _).2 ((ResidueGeometry.coneInProof_4 _ _).2 ?_)
  exact R.X.powBoundInProof_24 (.inl (submoduleFgSpanSingleton _ _)) (finsuppSingle_23 _ _ _)

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open Arithmetic.AllDegreesForm ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace LamSubmoduleCondition_5

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W}

theorem gamIdentity_24 {S : PrimePowerFiltrationSystem D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : LamSubfieldGamLamData S U lam m) (h : subgroupEquiv)
    (a : ℕ) :
    (factorialMatrixMatrix R h 1 a).up = h • S.wittVectorLow (gam U) lam (Function.Embedding.refl ℕ)
        (aevalIdentity_2 (basisVec a : VectorModPow p m)) := by
  have one : isHomogeneousInProof (R.X.act.coneStep 1) (R.X.nlImpl a).up = (R.X.nlImpl a).up :=
      L2Filtration.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inl (Submodule.fg_span_singleton _)), ← SubfieldActSubgroupZModModulesData.aevalIdentityIdentity_2, ← one]
  exact L2Filtration.ext (funext fun _ => rfl)

theorem gamIdentity_20 {S : PrimePowerFiltrationSystem D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : LamSubfieldGamLamData S U lam m) (h : subgroupEquiv)
    (a : ℕ) :
    (factorialMatrixMatrix R h 1 a).totalDegreeIffEval = h • S.wittVectorLow (gam U) lam (Function.Embedding.refl ℕ)
        (hyp (1 : stableGLModPow p m) a) := by
  have one : isHomogeneousInProof (R.X.act.coneStep 1) (R.X.nlImpl a).totalDegreeIffEval = (R.X.nlImpl a).totalDegreeIffEval :=
      L2Filtration.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inr (filterUpwardsEventuallyNeAtTop 1 a)), ← SubfieldActSubgroupZModModulesData.submoduleIdentityPowBoundEq, ← one]
  exact L2Filtration.ext (funext fun _ => rfl)

theorem elimBindLam [W.IsDense] (S : PrimePowerFiltrationSystem D) {γ : ℝ → ℝ≥0} (hγ : IsWindowRangeWeight p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ)
    (m a : ℕ) :
    ResidueGeometry.RenamingDisjointCondition {elimBind p m ι a} (S.wittVectorLow γ lam ι (aevalIdentity_2 (basisVec a : VectorModPow p m))) := by
  rw [S.lamEqWittVector (Submodule.fg_span_singleton _)]
  refine (S.matrixConditionEqBot hγ (Submodule.fg_span_singleton _)).2.1.renamingZIdentity fun ω ω' e =>
      funext fun v => ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 v.2
  show isHomogeneousIdentity ι v.1 ω = isHomogeneousIdentity ι v.1 ω'
  rw [← hc, isHomogeneousIdentity, ResidueGeometry.mulEqMvPolynomial]
  exact congrArg (c * ·) (dependsOnSubmoduleSubfield (Finset.mem_singleton_self _) e)

theorem subringInvSmulSmul {X : Type} [MulAction ResidueGeometry.mixedRenamingGroup X] {y : X} {n : MixedAlphabetIndex}
    (hy : ResidueGeometry.RenamingDisjointCondition {n} y)
    (σ : Equiv.Perm MixedAlphabetIndex) (g : ResidueGeometry.mixedRenamingGroup)
    (hg : ∀ I : Finset MixedAlphabetIndex, SamplePartition.move g.1 (coordinatePartition I) = coordinatePartition (I.image σ) ∧
      SamplePartition.move g.1 (outsidePartition I) = outsidePartition (I.image σ)) :
    ResidueGeometry.RenamingDisjointCondition {σ n} (g • y) := by
  have hB : (ResidueGeometry.FamElimInrDepNilData.mk g {n}).subringInProof_3 (g • y) := by
    show ResidueGeometry.RenamingDisjointCondition {n} (g⁻¹ • g • y)
    rwa [inv_smul_smul]
  have := (ResidueGeometry.FamElimInrDepNilData.subringIff_2 (B := ⟨g, {n}⟩) (B' := ResidueGeometry.FamElimInrDepNilData.cardLeMul {σ n}) ?_ ?_
      (g • y)).1 hB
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
  have hσ : ∀ k, σ (ResidueGeometry.coordIndex (p ^ (m + 1)) (c k)) = ResidueGeometry.coordIndex (p ^ (m + 1)) (t k) :=
      fun k => by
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
    show (((g₀.symm ω (ResidueGeometry.coordIndex (p ^ (m + 1)) (c k))) : ℕ) : ZMod (p ^ (m + 1))) =
        ((ω (ResidueGeometry.coordIndex (p ^ (m + 1)) (t k)) : ℕ) : ZMod (p ^ (m + 1)))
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
      (∀ b, ResidueGeometry.moveVar (actInProof_4 m Y) (V b) = V b) →
          ResidueGeometry.IsUniformLocal (fun ω α => Sum.elim Y V α ω) := by
    intro Y hY hc
    have := (ResidueGeometry.RenamingSupportSingleSubsetTheory.coordGtLocGt ι (1 : stableGLModPow p m) c).locInProof (actInProof_4 m Y * π)
    convert this using 1
    funext ω α
    exact (congrFun (carry Y hY hc α) ω).symm
  have level : ∀ (Y : A → ResidueGeometry.MixedSampleSpace → ZMod (p ^ (m + 1)))
      (hY : ResidueGeometry.IsUniformLocal (fun ω α => Y α ω))
      (hc : ∀ b, ResidueGeometry.moveVar (actInProof_4 m Y) (V b) = V b) (b : B),
      MatrixSubfieldCondition (S.gramEqDet (gam U) (m + 1)) (actSpan R) (Sum.elim Y V) (.inr b)
        (factorialMatrixMatrix R (actInProof_4 m Y * π) 1 (c (.inr b))) := fun Y hY hc b =>
    ⟨idealInProof_2 p W D S U lam m hU hUI ok R (Sum.elim Y V) (actInProof_4 m Y * π) 1 (.inr b) (valuationIdentity_2 Y hY hc) rfl
             (nIdentity_2 _)
             (carry Y hY hc),
      tm cs zMod_10 p W D S U lam m hU hUI ok R (Sum.elim Y V) (actInProof_4 m Y * π) 1 (.inr b)
          (valuationIdentity_2 Y hY hc) rfl (nIdentity_2 _)
        (carry Y hY hc)⟩
  have hV := hJSubsetUnion hI Finset.subset_union_left
  have hV' := hJSubsetUnion hI' Finset.subset_union_right
  refine ⟨V, valuationIdentity_2 Z hZImpl hV, valuationIdentity_2 Z' hZ' hV', fun b => ⟨_, level Z hZImpl hV b, ?_⟩⟩
  convert level Z' hZ' hV' b using 1
  have move : ∀ {J : Finset MixedAlphabetIndex} {g : ResidueGeometry.mixedRenamingGroup}, Renaming g.1 J → J ⊆ I ∪ I' → ∀ {y : W.M.F},
      ResidueGeometry.RenamingDisjointCondition {ResidueGeometry.coordIndex (p ^ (m + 1)) (c (.inr b))} y → (g * π) • y = π • y := by
    intro J g hJImpl sub y hy
    rw [mul_smul]
    refine subringInvSmulSmul hy σ π atTopAlgebraMap g J hJImpl
        (Finset.disjoint_singleton_left.2 fun h => signIdentity b (sub ?_))
    rw [hσ] at h
    exact h
  have up := elimBindLam S ok.pf lam ι m (c (.inr b))
  have totalDegreeIffEval := (hz p W D S U lam m ι (c (.inr b)) hU hUI ok).2
  refine MatrixZModCondition.ext ?_ ?_
  · rw [gamIdentity_24, gamIdentity_24, move hI Finset.subset_union_left up,
        move hI' Finset.subset_union_right up]
  · rw [gamIdentity_20, gamIdentity_20, move hI Finset.subset_union_left totalDegreeIffEval,
        move hI' Finset.subset_union_right totalDegreeIffEval]

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open Arithmetic.AllDegreesForm ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace LamZModCondition

variable {p m : ℕ}

theorem sumIdentity_231 (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1)))
    (u : A → VectorModPow p m) :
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
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, basisVec, Finsupp.single_apply, smul_eq_mul,
      mul_ite, mul_one,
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

theorem lamEqAdd (S : PrimePowerFiltrationSystem D) {γ : ℝ → ℝ≥0} (hγ : IsWindowRangeWeight p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {u : VectorModPow p m}
    (hu : SubgroupZModFinrankIdentityCondition u) :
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
  have extend_apply : ∀ k, Function.extend (matrixInProof_57 A) (fun k => ι (i k)) id (matrixInProof_57 A k) =
      ι (i k) :=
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
  have hMatrixEqPow : ∀ k, σ (ResidueGeometry.coordIndex (p ^ (m + 1)) (matrixInProof_57 A k)) =
      ResidueGeometry.coordIndex (p ^ (m + 1)) (ι (i k)) := fun k => by
    rw [hyyInProof _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    exact Prod.ext rfl (extend_apply k)
  obtain ⟨h₀, hAevalIdentity_4, happ, homogeneousComponentMemMove⟩ := renamingEqValuationBound σ
    (fun n => show (σ n).1 + 2 = n.1 + 2 by rw [hσ1]) T cardInProof_130
  let h : ResidueGeometry.mixedRenamingGroup := ⟨h₀, ⟨T, hAevalIdentity_4⟩⟩
  have hvar : ∀ k, ResidueGeometry.moveVar h (isHomogeneousIdentity (Function.Embedding.refl ℕ) (basisVec (matrixInProof_57 A k) : VectorModPow p m)) =
      isHomogeneousIdentity ι (basisVec (i k)) := by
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
  have hg1 : valuationStrictBound g (hyp 1 0) = hyp 1 0 :=
      submoduleMemMapEq (matrixNeZero_5 l) (by rw [submoduleSubfieldMatrix_2]; exact sumEqZero_3 c)
  have hZImpl : ∀ k, ResidueGeometry.moveVar h (isHomogeneousIdentity (Function.Embedding.refl ℕ) (g.1 (basisVec (matrixInProof_57 A k)))) =
      Function.update (fun k => isHomogeneousIdentity ι (basisVec (i k) : VectorModPow p m)) l (isHomogeneousIdentity ι v) k := by
    intro k
    by_cases hk : k = l
    · subst hk
      rw [uIdentity_15 hv', Function.update_self, hform]
    · rw [submoduleEqSubmoduleSubfield v' ((matrixInProof_57 A).injective.ne hk), Function.update_of_ne hk, hvar k]
  have hZu : ResidueGeometry.IsUniformLocal (fun ω α => Function.update (fun k => isHomogeneousIdentity ι (basisVec (i k) : VectorModPow p m)) l
      (isHomogeneousIdentity ι v) α ω) := by
    have := (ResidueGeometry.RenamingSupportSingleSubsetTheory.coordGtLocGt (Function.Embedding.refl ℕ) g (matrixInProof_57 A)).locInProof h
    convert this using 1
    funext ω α
    rw [← hZImpl α]
    rfl
  refine ⟨factorialMatrixMatrix R h g (matrixInProof_57 A l), ⟨comapBound p W D S U lam m hU hI ok R _ h g l hZu hg0 hg1 hZImpl,
    dataInProof_13 namesEmbedding move p W D S U lam m hU hI ok R _ h g l hZu hg0 hg1 hZImpl⟩, ?_, ?_⟩
  · change h • isHomogeneousInProof R.hφ (R.X.a g • (R.X.nlImpl (matrixInProof_57 A l)).up) = _
    rw [SubfieldActSubgroupZModModulesData.aevalIdentityIdentity_2, R.X.zModSubfieldEq g (.inl (Submodule.fg_span_singleton _)), aevalIdentity_2, spanIdentity_21,
        Set.image_singleton,
      uIdentity_15 hv', R.val _ (.inl (Submodule.fg_span_singleton _)),
          lamEqAdd S ok.pf lam _ (isUnitOneDFunLike hv'),
      lamEqAdd S ok.pf lam _ (isUnitOneDFunLike hvImpl),
          (S.eqvReflSubmoduleMatrix ok.pf le_rfl).eqv h _ (lowDependsOn (isUnitOneDFunLike hv')), hform]
  · change h • isHomogeneousInProof R.hφ (R.X.a g • (R.X.nlImpl (matrixInProof_57 A l)).totalDegreeIffEval) = _
    have hneg : h • ResidueGeometry.negCoordinateFiltration W {elimBind p m (Function.Embedding.refl ℕ) (matrixInProof_57 A l)} =
        ResidueGeometry.negCoordinateFiltration W {elimBind p m ι (i l)} := by
      have e := ResidueGeometry.FamElimInrDepNilData.subIdentityBackEq (W := W)
          (B := ⟨h, {elimBind p m (Function.Embedding.refl ℕ) (matrixInProof_57 A l)}⟩)
        (B' := ResidueGeometry.FamElimInrDepNilData.cardLeMul {elimBind p m ι (i l)}) (by
          show SamplePartition.move h₀ (outsidePartition _) = SamplePartition.move (1 : Equiv.Perm MixedSampleSpace) (outsidePartition _)
          rw [(homogeneousComponentMemMove _).2, Finset.image_singleton, SamplePartition.tagIdentity_3]
          exact congrArg (fun n => outsidePartition ({n} : Finset MixedAlphabetIndex)) (hMatrixEqPow l))
      simpa [ResidueGeometry.FamElimInrDepNilData.existsCharZeroIsAlgClosed, ResidueGeometry.FamElimInrDepNilData.cardLeMul] using e
    rw [SubfieldActSubgroupZModModulesData.submoduleIdentityPowBoundEq, R.X.zModSubfieldEq g (.inr (filterUpwardsEventuallyNeAtTop 1 _)), submoduleMemMapEq_2,
        R.val _ (.inr (filterUpwardsEventuallyNeAtTop 1 _)),
      (hz p W D S U lam m (Function.Embedding.refl ℕ) (matrixInProof_57 A l) hU hI ok).1,
      (hz p W D S U lam m ι (i l) hU hI ok).1, ResidueGeometry.isometrySmulLipschitzWithEq, smul_comm h lam,
      (S.lamInProof_15 ok.pf lam (m + 1)).eqv h _ (lowDependsOn submoduleSubfield_7), hvar l, hneg]

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end

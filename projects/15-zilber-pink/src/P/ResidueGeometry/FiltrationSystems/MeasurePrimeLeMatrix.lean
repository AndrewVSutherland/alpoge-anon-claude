module
public import P.ResidueGeometry.FiltrationSystems.WittVectorIdentity
public import P.Framework.PrimePowerFiltrations.LiftingModels.SubmoduleZModEqMatrix
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistBound
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.FinrankIdentityLowRange

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.IioEqRangeMapValEmbeddingUnivTheory
open RadialMetricAction ResidueGeometry SupportSingleSubsetIsDenseTheory
variable {p m : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  {ι : ℕ ↪ ℕ} {d : ℕ} {N C C' : subringInProof_5 p m}

theorem lowEqAdd (d : ℕ) : low p m d = wittVector_3 (1 : stableGLModPow p m) fun _ : Fin d => m + 1 := by
  rw [low, Finsupp.supported_eq_span_single, wittVector_3]
  simp only [addEqSpan, ← Submodule.span_range_eq_iSup]
  exact congrArg _ (Set.ext fun a => ⟨fun ⟨i, hi, e⟩ => ⟨⟨i, hi⟩, e⟩, fun ⟨l, e⟩ => ⟨l, l.2, e⟩⟩)

theorem lowBound_3 {d d' : ℕ} (h : d ≤ d') : low p m d ≤ low p m d' := by
  exact Finsupp.supported_mono (Set.Iio_subset_Iio h)

theorem disjointLow (d : ℕ) : Disjoint (low p m d) (.span _ {basisVec d}) := by
  refine Submodule.disjoint_def.2 fun x hx hx' => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx'
  simpa [basisVec] using (Finsupp.mem_supported' _ _).1 hx d (lt_irrefl d)

omit [Fact p.Prime] in
private theorem lowEqSpan_3 (d : ℕ) : low p m (d + 1) = .span _ {basisVec d} ⊔ low p m d := by
  rw [low, low, Finsupp.supported_eq_span_single, Finsupp.supported_eq_span_single,
    ← Submodule.span_insert, ← Set.image_insert_eq]
  congr 2
  ext l
  simp [le_iff_lt_or_eq, or_comm]

theorem lowEqSpan (h : basisVec d ∈ C) : C ⊓ low p m (d + 1) = .span _ {basisVec d} ⊔ C ⊓ low p m d := by
  rw [lowEqSpan_3, inf_comm, sup_inf_assoc_of_le _ ((Submodule.span_singleton_le_iff_mem _ _).2 h),
    inf_comm]

theorem lowIdentity_10 (h : ∀ l, d ≤ l → basisVec l ∈ C) (h' : ∀ l, d ≤ l → basisVec l ∈ C') :
    (C ⊔ C') ⊓ low p m d = C ⊓ low p m d ⊔ C' ⊓ low p m d := by
  have e : C ⊔ C' = C ⊓ low p m d ⊔ C' ⊓ low p m d ⊔ signIdentity 1 d := by
    conv_lhs => rw [cEqLow h, cEqLow h']
    rw [sup_sup_sup_comm, sup_idem]
  rw [e, sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right),
    (isComplLow d).symm.inf_eq_bot, sup_bot_eq]

theorem botIdentity_24 (h : N.FG) (C : subringInProof_5 p m) : logbToAddSubgroup N C = logbToAddSubgroup N ⊥ - logbToAddSubgroup (N ⊓ C) ⊥ := by
  have e := nIdentity_11 (N'' := ⊥) bot_le (inf_le_left : N ⊓ C ≤ N) (.inl h)
  rw [addSubgroupInfRelIndexLeftEq] at e
  linarith

theorem topEqLow (h : ∀ l, d ≤ l → basisVec l ∈ C) :
    logbToAddSubgroup ⊤ C = logbToAddSubgroup (low p m d) ⊥ - logbToAddSubgroup (C ⊓ low p m d) ⊥ := by
  have le : signIdentity 1 d ≤ C := Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl)
  have top : (⊤ : subringInProof_5 p m) = low p m d ⊔ C :=
    le_antisymm ((isComplLow d).sup_eq_top.ge.trans (sup_le_sup_left le _)) le_top
  rw [top, submoduleSupToAddSubgroupEq, botIdentity_24 (lowInProof d), inf_comm (low p m d)]

theorem measurePrimeEqLam (hγ : IsWindowRangeWeight p γ) (le : ∀ μ, γ μ ≤ lam) :
    weightInner p γ γ + weightInner p γ (lam • indicatorPrime p - γ) = lam * weightMass p γ := by
  rw [← measurePrimeIdentity hγ.1 ((filterIndicatorPrime.smul lam).intermediateFieldGt hγ.1.1).1 hγ.1, weightInner, weightMass,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ windowRange p
  · simp [indicatorPrime, hμ, add_tsub_cancel_of_le (le μ), mul_comm]
  · simp [hγ.2 μ hμ]

theorem submoduleZModSubmoduleSubfield (l : ℕ) : IsUniformLocal (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) := by
  exact RenamingSupportSingleSubsetTheory.memSingletonSelfSubgroupZMod ι 1 l

theorem submoduleSubfieldGt (s : Finset ℕ) : MutuallyIndependent fun l : s => isHomogeneousIdentity ι (basisVec l : VectorModPow p m) := by
  exact (iffCardSubmoduleIndep.1 (RenamingSupportSingleSubsetTheory.embeddingSubtypeGt ι 1 s)).2

theorem submoduleMatrixSubmoduleSize_2 {l : ℕ} (h : l < d) {y : W.M.F} (hy : IsFixedByStabilizer (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) y) :
    IsFixedByStabilizer (submoduleSize (coordIndices (p ^ (m + 1)) ι d)) y := by
  refine hy.mono (UnionSdiffOfSubsetDisjointSdiffTheory.submoduleSize_7 (dependsOnRangeImage ι ?_))
  exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 h))

theorem rangeImageIdentity (q d : ℕ) : coordIndices q ι (d + 1) = coordIndices q ι d ∪ imageInjective q ι {d} := by
  rw [coordIndices, coordIndices, imageInjective, Finset.range_add_one, Finset.image_insert, Finset.image_singleton,
    Finset.insert_eq, Finset.union_comm]

theorem disjointRangeImage (q d : ℕ) : Disjoint (coordIndices q ι d) (imageInjective q ι {d}) := by
  exact disjointImageInjective (Finset.disjoint_singleton_right.2 (by simp))

theorem indepSubmoduleSubfield (d : ℕ) : Indep (isHomogeneousIdentity ι (basisVec d : VectorModPow p m)) (submoduleSize (coordIndices (p ^ (m + 1)) ι d)) := by
  exact indepInProof (dependsOnImageInjective ι Finsupp.support_single_subset) (dependsOnSubmoduleSize _)
    (disjointRangeImage _ d).symm

theorem submoduleSubfieldEqSubmoduleSize (d : ℕ) : entropyFiltration W (isHomogeneousIdentity ι (basisVec d : VectorModPow p m)) = entropyFiltration W (submoduleSize (imageInjective (p ^ (m + 1)) ι {d})) := by
  rw [show isHomogeneousIdentity ι (basisVec d : VectorModPow p m) = coordVar _ (ι d) from finsuppEqCoord ι d,
    ← (coordInProof (logHeightLeLog p m) (ι d)).top, topEqSubmoduleSize_2, imageInjective, Finset.image_singleton]

variable [W.IsDense]

theorem elimStepConditionEq {I : Finset MixedAlphabetIndex} {x y : W.M.F} (hx : RenamingDisjointCondition I x) (hy : RenamingDisjointCondition I y)
    (c : ℝ≥0) :
    x ⊞₂ (y ⊞₂ c • negCoordinateFiltration W I) = x ⊞₂ y ⊞₂ c • negCoordinateFiltration W I := by
  exact (RadialMetricAction.IdealIndRenameBindData.elimInProof (valueEqZero_12 (spanRangeEqZero I) c) ((submoduleSize_6 hx).stepCondition c)
    ((submoduleSize_6 hy).stepCondition c)).symm

theorem matrixConditionSpan_2 {x : ℕ → W.M.F} (hx : ∀ l, IsPolarToInvariants (x l) ∧ IsFixedByStabilizer (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) (x l))
    (d : ℕ) :
    IsPolarToInvariants (boxSum (Finset.range d) x) ∧ IsFixedByStabilizer (submoduleSize (coordIndices (p ^ (m + 1)) ι d)) (boxSum (Finset.range d) x) := by
  exact ⟨(matrixConditionEqMatrix_2 (Z := fun l => isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) (submoduleSubfieldGt _)
    fun l _ => matrixConditionSubmodule (hx l).1 (hx l).2).1,
    (submoduleMatrixIsClosed _).1.spanInProof fun l hl => submoduleMatrixSubmoduleSize_2 (Finset.mem_range.1 hl) (hx l).2⟩

variable (S : PrimePowerFiltrationSystem D) (hγ : IsWindowRangeWeight p γ)
include hγ

theorem submoduleMatrixSubmoduleSize (h : N ≤ low p m d) : IsFixedByStabilizer (submoduleSize (coordIndices (p ^ (m + 1)) ι d)) (S.wittVector_4 γ ι N) := by
  refine (S.matrixConditionEqBot hγ (leLowIff (lowInProof d) h)).2.1.mono (UnionSdiffOfSubsetDisjointSdiffTheory.submoduleSize_7
    fun _ _ agree => funext fun a => dependsOnRangeImage ι (fun l hl => ?_) agree)
  exact Finset.mem_range.2 ((Finsupp.mem_supported _ _).1 (h a.2) hl)

theorem rangeImageWittVector (h : N ≤ low p m d) : RenamingDisjointCondition (coordIndices (p ^ (m + 1)) ι d) (S.wittVector_4 γ ι N) := by
  exact (submoduleMatrixSubmoduleSize S hγ h).renamingZIdentity (dependsOnSubmoduleSize _)

private theorem coneEqEval {n : ℕ} {E : MixedSampleSpace → ZMod (p ^ n)} (lam : ℝ≥0) :
    Cone (S.rangeEqTop n E) (S.co γ lam n E) := by
  rw [PrimePowerFiltrationSystem.co, ← S.addIdentityFilterEq_2]
  exact (Cone.gen (.inl ⟨_, n, (filterIndicatorPrime.smul lam).intermediateFieldGt hγ.1.1, le_rfl, rfl⟩)).box
    (.smul lam (.gen (.inr (.inl rfl))))

omit hγ in
private theorem boxInProof_27 {n : ℕ} {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) {x y : W.M.F}
    (hx : Cone (S.rangeEqTop n E) x) (hy : Cone (S.rangeEqTop n E) y) : SubmoduleTopMatrixConditionFixData E x y :=
  have f := (S.coneMatrixCondition hE).2
  ⟨(f _ hx).1, (f _ hy).1, (f _ (hx.box hy)).1, (f _ hx).2, (f _ hy).2⟩

theorem coneInProof_11 {n : ℕ} {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) :
    IsPolarToInvariants (S.G γ n n E) ∧ IsFixedByStabilizer E (S.G γ n n E) := by
  exact (S.coneMatrixCondition hE).2 _ (.gen (.inl ⟨γ, n, hγ, le_rfl, rfl⟩))

theorem coneLam {n : ℕ} {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) (lam : ℝ≥0) :
    IsPolarToInvariants (S.co γ lam n E) ∧ IsFixedByStabilizer E (S.co γ lam n E) := by
  exact (S.coneMatrixCondition hE).2 _ (coneEqEval S hγ lam)

theorem lamInProof_25 (le : ∀ μ, γ μ ≤ lam) {n : ℕ} {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) :
    SubmoduleTopMatrixConditionFixData E (S.G γ n n E) (S.co γ lam n E) := by
  exact boxInProof_27 S hE (.gen (.inl ⟨γ, n, hγ, le_rfl, rfl⟩)) (coneEqEval S hγ lam)

theorem wittVectorEqSpan (d : ℕ) : S.wittVector_4 γ ι (low p m d) =
    boxSum (Finset.range d) fun l => S.G γ (m + 1) (m + 1) (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) := by
  have flat : FixCondition (Finset.univ.map (Fin.valEmbedding (n := d)))
      fun l => S.G γ (m + 1) (m + 1) (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) :=
    flatMem (submoduleSubfieldGt _) fun l _ => coneInProof_11 S hγ (submoduleZModSubmoduleSubfield l)
  rw [lowEqAdd, S.wittVectorIdentity_6 hγ fun _ => le_rfl, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ,
    flat.map]
  rfl

theorem wittVectorEqSubmoduleSubfield (h : N ≤ low p m d) :
    S.wittVector_4 γ ι (.span _ {basisVec d} ⊔ N) = S.G γ (m + 1) (m + 1) (isHomogeneousIdentity ι (basisVec d : VectorModPow p m)) ⊞₂ S.wittVector_4 γ ι N := by
  have mod := S.wittVectorIdentity_15 (ι := ι) hγ (Submodule.fg_span_singleton (basisVec d : VectorModPow p m))
    (leLowIff (lowInProof d) h)
  rw [((disjointLow d).symm.mono_right h).eq_bot, S.wittVectorEqZero hγ, boxEqTop, ← addEqSpan,
    S.wittVectorEqAdd hγ (a := (basisVec d : VectorModPow p m)) (finrankIdentity_4 1 d) le_rfl, addEqSpan] at mod
  exact mod.symm

theorem wittVectorEqLam (le : ∀ μ, γ μ ≤ lam) (d : ℕ) :
    S.wittVector_4 γ ι (low p m d) ⊞₂
        boxSum (Finset.range d) (fun l => S.co γ lam (m + 1) (isHomogeneousIdentity ι (basisVec l : VectorModPow p m))) =
      lam • entropyFiltration W (submoduleSize (coordIndices (p ^ (m + 1)) ι d)) := by
  rw [wittVectorEqSpan S hγ, (matrixConditionEqMatrix_2 (submoduleSubfieldGt _) fun l _ => lamInProof_25 S hγ le (submoduleZModSubmoduleSubfield l)).2.2,
    submoduleSizeEqSpan ι (submoduleEqElim d), spanIdentity_3]
  exact SupportSingleSubsetIsDenseTheory.spanIdentity fun l _ => S.lamIdentity_10 hγ le (submoduleZModSubmoduleSubfield l)

theorem measurePrimeLeMatrix (h : N ≤ low p m d) : weightInner p γ (lam • indicatorPrime p - γ) * logbToAddSubgroup N ⊥ ≤
    conePairing (S.wittVector_4 γ ι N) (boxSum (Finset.range d) fun l => S.co γ lam (m + 1) (isHomogeneousIdentity ι (basisVec l : VectorModPow p m))) := by
  have co : IsWindowRangeWeight p (lam • indicatorPrime p - γ) := (filterIndicatorPrime.smul lam).intermediateFieldGt hγ.1.1
  have hRangeIdentity_9 := fun l (_ : l ∈ Finset.range d) => boxInProof_27 S (submoduleZModSubmoduleSubfield (ι := ι) (m := m) l)
    (.gen (.inl ⟨_, _, co, le_rfl, rfl⟩)) (.smul lam (.gen (.inr (.inl rfl))))
  simp only [PrimePowerFiltrationSystem.co, ← S.addIdentityFilterEq_2]
  rw [← (matrixConditionEqMatrix_2 (submoduleSubfieldGt _) hRangeIdentity_9).2.2, ← wittVectorEqSpan S co]
  refine le_trans ?_ (matrixBound _ _ _)
  rw [S.matrixEqBot_2 hγ co h]
  linarith [S.matrixNonneg_23 (ι := ι) hγ (leLowIff (lowInProof d) h)
    ⟨_, (submoduleMatrixIsClosed _).1.spanInProof fun l hl => submoduleMatrixSubmoduleSize_2 (Finset.mem_range.1 hl) (hRangeIdentity_9 l hl).fix'⟩]

end ArithmeticProofFramework.PrimePowerModules.IioEqRangeMapValEmbeddingUnivTheory

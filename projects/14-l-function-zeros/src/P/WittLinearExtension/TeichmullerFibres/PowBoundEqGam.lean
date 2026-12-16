module
public import P.WittLinearExtension.TeichmullerFibres.SubgroupSubGt2
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.WittLinearExtension.TeichmullerFibres.LamGamCondition
public import P.WittLinearExtension.TeichmullerFibres.Matrix

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsDenseLamTheory.TsubMulSingleMemSupportedTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction Matrix ArtinLSeries.WittLinearExtension ArtinLSeries.ProjectiveLineCones

section memToList

variable {p : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)}

private theorem topInProof_55 (N : MatrixZModCondition Ω) : N.DifferentiableOnIccCondition 0 := (N.topInProof.sEqStep 0).2 (by simp)

private theorem eqOrNeTop_3 {N : MatrixZModCondition Ω} {D : ℕ} {c : ℝ} {y : Ω.F} (h : N.TorCondition p D c y) (hc : 0 ≤ c) (a : ℝ≥0) :
    N.TorCondition p D (a * c) (a • y) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using MatrixZModCondition.TorCondition.zeroDivStab (N := N) (p := p) (D := D) (topInProof_55 N)
  · intro f hf hper b
    have h1 := h f hf hper (b / a)
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have e : (b - (a : ℝ) * c / (p : ℝ) ^ D) / a = b / a - c / (p : ℝ) ^ D := by
      field_simp
    rw [L2Filtration.stepBoundInProof ha, L2Filtration.stepBoundInProof ha, e]
    exact h1

private theorem maxMonoGt_2 {N : MatrixZModCondition Ω} {ι : Type} {y : ℕ → ι → Ω.F} (h : AtTopOfForallCondition N p y) (a : ℝ≥0) :
    AtTopOfForallCondition N p fun D i => a • y D i := by
  obtain ⟨c, hc⟩ := h
  exact ⟨a * max c 0, hc.mono fun D hD i => eqOrNeTop_3 ((hD i).mono (le_max_left _ _)) (le_max_right _ _) a⟩

private theorem spanGt_11 {N : MatrixZModCondition Ω} {σ : Type} (s : Finset σ) (u : σ → Ω.F)
    (hu : ∀ i, AtTopOfForallCondition N p fun _ (_ : Unit) => u i) : AtTopOfForallCondition N p fun _ (_ : Unit) => boxSum s u := by
  unfold boxSum
  generalize s.toList = l
  induction l with
  | nil => exact AtTopOfForallCondition.zeroDivStab fun _ _ => topInProof_55 _
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (hu i).box ih

private theorem coneEqSpan_2 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {φ : Ω.toSubmoduleSystem.Hom M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ) {σ : Type}
    (s : Finset σ) (u : σ → Ω.F) :
    FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (boxSum s u) = boxSum s fun i => FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (u i) := by
  unfold boxSum
  generalize s.toList = l
  induction l with
  | nil => simp [FiniteMassSubmoduleSystem.coneEqZero]
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, FiniteMassSubmoduleSystem.coneIdentity, ih]

private theorem sumIdentity_794 {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} (s : Finset σ) (t : σ → ZMod q)
    (a : σ → ℕ →₀ ZMod q) (ω : MixedSampleSpace) :
    ResidueGeometry.linearForm q ι (∑ i ∈ s, t i • a i) ω = ∑ i ∈ s, t i * ResidueGeometry.linearForm q ι (a i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ResidueGeometry.linearForm]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ResidueGeometry.formEqSym, ResidueGeometry.mulEqMvPolynomial]
    simp only [ih]

private def submoduleSubfield_47 (p r m : ℕ) (α : Fin (r + 1)) : VectorModPow p m :=
  ∑ l : Fin (r + 1), matrixInProof_53 r (1 : ZMod (p ^ (m + 1))) α l • (basisVec (l : ℕ) : VectorModPow p m)

private theorem submoduleSubfieldEqOne (r m : ℕ) (α : Fin (r + 1)) : submoduleSubfield_47 p r m α (α : ℕ) = 1 := by
  unfold submoduleSubfield_47
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single α]
  · simp [matrixInProof_53, basisVec]
  · intro b _ hb
    have hb' : (b : ℕ) ≠ α := fun h => hb (Fin.ext h)
    simp [basisVec, Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ α) h

private theorem submoduleSubfield_46 (r m : ℕ) (α : Fin (r + 1)) : SubgroupZModFinrankIdentityCondition (submoduleSubfield_47 p r m α) := by
  rw [iffLinearIndependentUniqueIffVal]
  intro h
  have h1 := congrArg (fun b => b (α : ℕ)) h
  simp only [reduceModP, Finsupp.mapRange_apply, submoduleSubfieldEqOne, Finsupp.coe_zero, Pi.zero_apply] at h1
  simp [digitAt] at h1

private theorem aevalIdentityEqSubmoduleSubfield_3 (ι : ℕ ↪ ℕ) (r m : ℕ) (α : Fin (r + 1)) :
    (fun ω => aevalIdentity_6 ((1 : ℤ) : ZMod (p ^ (m + 1))) (fun l : Fin (r + 1) => isHomogeneousIdentity ι (basisVec (l : ℕ) : VectorModPow p m) ω) α) =
      isHomogeneousIdentity ι (submoduleSubfield_47 p r m α) := by
  funext ω
  simp only [isHomogeneousIdentity, submoduleSubfield_47, sumIdentity_794, aevalIdentity_6, Matrix.mulVec, dotProduct, Int.cast_one]

private theorem gamIdentity_49 {r : ℕ} {U : Set ℝ} (hUI : U ⊆ windowRange p) (c : Fin (r + 1) → ℕ → ℝ≥0)
    (α : Fin (r + 1)) (j : ℕ) :
    ZeroFreeHalfPlane.aevalEqRange p (gam_2 c U α j - gam_2 c U α (j + 1)) = (c α j - c α (j + 1)) • gam U := by
  funext μ
  simp only [ZeroFreeHalfPlane.aevalEqRange, gam_2, Set.indicator, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · exact (tsub_mul _ _ _).symm
  · have hμ : μ ∉ U := fun h' => h (hUI h')
    simp [ArithmeticProofFramework.PrimePowerModules.gam, hμ]


private theorem spanInProof_15 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (N : MatrixZModCondition M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.DifferentiableOnIccCondition (u α)) : N.DifferentiableOnIccCondition (boxSum s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.DifferentiableOnIccCondition (u α)) → N.DifferentiableOnIccCondition ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.topInProof.smulStep N.topInProof.constSmul 0
    | cons a l ih =>
      intro hl
      exact N.topInProof.stepInProof (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

private def finsuppSingle_49 (r : ℕ) : ℕ →₀ ℤ := (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)

private theorem finsuppSingleEqR_2 (r : ℕ) (l : Fin (r + 1)) : finsuppSingle_49 r (l : ℕ) = r := by
  unfold finsuppSingle_49
  rw [Finsupp.smul_apply, Finsupp.finset_sum_apply, Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    have hb' : (b : ℕ) ≠ l := fun h => hb (Fin.ext h)
    simp [Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ l) h

private theorem submoduleSubfieldMemSubring_5 (r m : ℕ) (α : Fin (r + 1)) : submoduleSubfield_47 p r m α ∈ subringInProof_44 p m (finsuppSingle_49 r) (r : ℤ) := by
  unfold submoduleSubfield_47 subringInProof_44
  refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
  exact Finsupp.single_mem_supported _ _ (finsuppSingleEqR_2 r l)

private theorem finsuppSingleSubmoduleSubfield_2 (r m : ℕ) (α : Fin (r + 1)) (i : ℕ) :
    ConstantHAbcStatementCondition (finsuppSingle_49 r) (isHomogeneousMemAlgebraMap (submoduleSubfield_47 p r m α) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => isHomogeneousMemAlgebraMap (submoduleSubfield_47 p r m α) i ⊓ subringInProof_44 p m _ d)
    (r : ℤ))) (iSup_le fun _ => inf_le_left)
  exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ (submoduleSubfieldMemSubring_5 r m α)))

end memToList

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {X : SubfieldActSubgroupZModModulesData m Ω (weightInner p (gam U) (gam U))}
  {φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ)

theorem powBoundEqGam (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) (hX : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : AntitoneCondition (m + 1) c) :
    ∃ y : Ω.F, (X.powBoundInProof_16 ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).DifferentiableOnIccCondition y ∧
      isHomogeneousInProof hφ y = coneAevalIdentity S (m + 1) (gam_2 c U) (fun ω α => isHomogeneousIdentity ι (basisVec (α : ℕ) : VectorModPow p m) ω) 1 := by
  classical
  have hγ : IsWindowRangeWeight p (gam U) := filterGam hU.measurableSet hUI
  refine ⟨boxSum Finset.univ fun α : Fin (r + 1) => boxSum (Finset.range (m + 1)) fun j =>
      (c α j - c α (j + 1)) • X.ζ (isHomogeneousMemAlgebraMap (submoduleSubfield_47 p r m α) (j + 1)), ?_, ?_⟩
  · exact spanInProof_15 _ _ _ fun α _ => spanInProof_15 _ _ _ fun j _ =>
      (X.powBoundInProof_16 _).topInProof.smulStep (X.powBoundInProof_24 (.inl (submoduleFgSpanSingleton _ _)) (finsuppSingleSubmoduleSubfield_2 r m α (j + 1))) _
  · show FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) _ = _
    rw [coneEqSpan_2]
    unfold coneAevalIdentity ZeroFreeHalfPlane.Cone.lNeCard
    congr 1
    funext α
    rw [coneEqSpan_2]
    unfold ZeroFreeHalfPlane.spanRange boxSum
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' : j + 1 ≤ m + 1 := Nat.succ_le_of_lt (Finset.mem_range.1 (Finset.mem_toList.1 hj))
    have hN : (isHomogeneousMemAlgebraMap (submoduleSubfield_47 p r m α) (j + 1)).FG := Submodule.fg_span_singleton _
    have hu : SubgroupZModFinrankIdentityCondition (submoduleSubfield_47 p r m α) := submoduleSubfield_46 r m α
    have hE := aevalIdentityEqSubmoduleSubfield_3 (p := p) ι r m α
    rw [FiniteMassSubmoduleSystem.coneIdentity_2, hX (isHomogeneousMemAlgebraMap (submoduleSubfield_47 p r m α) (j + 1)) (Or.inl hN), S.lamEqWittVector hN, S.wittVectorEqAdd hγ hu hj',
      gamIdentity_49 hUI, ← S.powIdentity_10 hγ _ hj' (lowDependsOn (ι := ι) hu)]
    exact congrArg (S.G _ (m + 1) (j + 1)) hE.symm

end ArtinLSeries.ProjectiveLineCones.IsDenseLamTheory.TsubMulSingleMemSupportedTheory_2

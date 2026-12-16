module
public import P.WittLinearExtension.TeichmullerFibres.PowBoundFinsuppSingle

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.TsubMulSingleMemSupportedTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction Matrix ArtinLSeries.WittLinearExtension ArtinLSeries.ProjectiveLineCones

section ClsPrimesCondition

variable {p : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)}

private theorem matrixEqOne_108 {R : Type*} [CommRing R] (r : ℕ) : matrixInProof_53 r (0 : R) = 1 := by
  ext i l
  simp only [matrixInProof_53, Matrix.one_apply]
  split_ifs with h
  · subst h
    simp
  · rcases lt_or_gt_of_ne (fun e : (l : ℕ) = i => h (Fin.ext e.symm)) with hl | hl
    · simp [Nat.choose_eq_zero_of_lt hl]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hl)]

private theorem aevalIdentityEqX_2 {n r : ℕ} (x : Fin (r + 1) → ZMod (p ^ n)) :
    aevalIdentity_6 ((0 : ℤ) : ZMod (p ^ n)) x = x := by
  simp [aevalIdentity_6, matrixEqOne_108]

private theorem lIdentity_21 (r : ℕ) (l : Fin (r + 1)) : finsuppSingle_19 r (l : ℕ) = l := by
  unfold finsuppSingle_19
  rw [Finsupp.finset_sum_apply, Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    have hb' : (b : ℕ) ≠ l := fun h => hb (Fin.ext h)
    simp [Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ l) h

private theorem submoduleSubfieldMemSubring_4 (r m : ℕ) (α : Fin (r + 1)) :
    (basisVec (α : ℕ) : VectorModPow p m) ∈ subringInProof_44 p m (-finsuppSingle_19 r) (-(α : ℤ)) := by
  unfold subringInProof_44
  simp only [basisVec]
  refine Finsupp.single_mem_supported _ _ ?_
  show (-finsuppSingle_19 r) (α : ℕ) = -(α : ℤ)
  rw [Finsupp.neg_apply, lIdentity_21]

private theorem submoduleSubfield_50 (r m : ℕ) (α : Fin (r + 1)) (i : ℕ) :
    ConstantHAbcStatementCondition (-finsuppSingle_19 r) (isHomogeneousMemAlgebraMap (basisVec (α : ℕ) : VectorModPow p m) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => isHomogeneousMemAlgebraMap (basisVec (α : ℕ) : VectorModPow p m) i ⊓ subringInProof_44 p m _ d)
    (-(α : ℤ)))) (iSup_le fun _ => inf_le_left)
  exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ (submoduleSubfieldMemSubring_4 r m α)))

private theorem submoduleSubfield_7 (m : ℕ) (a : ℕ) : SubgroupZModFinrankIdentityCondition (basisVec a : VectorModPow p m) := by
  rw [iffLinearIndependentUniqueIffVal]
  intro h
  have h1 := congrArg (fun b => b a) h
  simp [reduceModP, basisVec, digitAt] at h1

private theorem spanInProof_16 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (N : MatrixZModCondition M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.DifferentiableOnIccCondition (u α)) : N.DifferentiableOnIccCondition (boxSum s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.DifferentiableOnIccCondition (u α)) → N.DifferentiableOnIccCondition ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.topInProof.smulStep N.topInProof.constSmul 0
    | cons a l ih =>
      intro hl
      exact N.topInProof.stepInProof (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

private theorem coneEqSpan_6 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {φ : Ω.toSubmoduleSystem.Hom M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ) {σ : Type}
    (s : Finset σ) (u : σ → Ω.F) :
    FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (boxSum s u) = boxSum s fun i => FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (u i) := by
  unfold boxSum
  generalize s.toList = l
  induction l with
  | nil => simp [FiniteMassSubmoduleSystem.coneEqZero]
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, FiniteMassSubmoduleSystem.coneIdentity, ih]

private theorem gamIdentity_46 {r : ℕ} {U : Set ℝ} (hUI : U ⊆ windowRange p) (c : Fin (r + 1) → ℕ → ℝ≥0)
    (α : Fin (r + 1)) (j : ℕ) :
    ZeroFreeHalfPlane.aevalEqRange p (gam_2 c U α j - gam_2 c U α (j + 1)) = (c α j - c α (j + 1)) • gam U := by
  funext μ
  simp only [ZeroFreeHalfPlane.aevalEqRange, gam_2, Set.indicator, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · exact (tsub_mul _ _ _).symm
  · have hμ : μ ∉ U := fun h' => h (hUI h')
    simp [ArithmeticProofFramework.PrimePowerModules.gam, hμ]

end ClsPrimesCondition

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {X : SubfieldActSubgroupZModModulesData m Ω (weightInner p (gam U) (gam U))}
  {φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ)

theorem gamEncodeBound_2 (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam)
    (hX : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N)
    {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : AntitoneCondition (m + 1) y) :
    L2Filtration.PairingsCancelOnSteps (powBoundFinsuppSingle hφ (X := X) r).up (powBoundFinsuppSingle hφ (X := X) r).totalDegreeIffEval
      (coneAevalIdentity S (m + 1) (gam_2 y U) (fun ω α => encodeBound ι r α ω) 0) := by
  classical
  have hγ : IsWindowRangeWeight p (gam U) := filterGam hU.measurableSet hUI
  have edgeInProof_6 : (X.powBoundInProof_16 (-finsuppSingle_19 r)).DifferentiableOnIccCondition (boxSum Finset.univ fun α : Fin (r + 1) =>
      boxSum (Finset.range (m + 1)) fun j => (y α j - y α (j + 1)) • X.ζ (isHomogeneousMemAlgebraMap (basisVec (α : ℕ) : VectorModPow p m) (j + 1))) :=
    spanInProof_16 _ _ _ fun α _ => spanInProof_16 _ _ _ fun j _ =>
      (X.powBoundInProof_16 _).topInProof.smulStep (X.powBoundInProof_24 (.inl (submoduleFgSpanSingleton _ _)) (submoduleSubfield_50 r m α (j + 1))) _
  have himgImpl : FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (boxSum Finset.univ fun α : Fin (r + 1) =>
      boxSum (Finset.range (m + 1)) fun j => (y α j - y α (j + 1)) • X.ζ (isHomogeneousMemAlgebraMap (basisVec (α : ℕ) : VectorModPow p m) (j + 1))) =
      coneAevalIdentity S (m + 1) (gam_2 y U) (fun ω α => encodeBound ι r α ω) 0 := by
    rw [coneEqSpan_6]
    unfold coneAevalIdentity ZeroFreeHalfPlane.Cone.lNeCard
    congr 1
    funext α
    rw [coneEqSpan_6]
    unfold ZeroFreeHalfPlane.spanRange boxSum
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' : j + 1 ≤ m + 1 := Nat.succ_le_of_lt (Finset.mem_range.1 (Finset.mem_toList.1 hj))
    have hN : (isHomogeneousMemAlgebraMap (basisVec (α : ℕ) : VectorModPow p m) (j + 1)).FG := Submodule.fg_span_singleton _
    have hu : SubgroupZModFinrankIdentityCondition (basisVec (α : ℕ) : VectorModPow p m) := submoduleSubfield_7 m _
    have hE : (fun ω => aevalIdentity_6 ((0 : ℤ) : ZMod (p ^ (m + 1))) (fun l : Fin (r + 1) => encodeBound ι r l ω) α) =
        isHomogeneousIdentity ι (basisVec (α : ℕ) : VectorModPow p m) := by
      funext ω
      rw [aevalIdentityEqX_2]
      rfl
    rw [FiniteMassSubmoduleSystem.coneIdentity_2, hX (isHomogeneousMemAlgebraMap (basisVec (α : ℕ) : VectorModPow p m) (j + 1)) (Or.inl hN), S.lamEqWittVector hN, S.wittVectorEqAdd hγ hu hj',
      gamIdentity_46 hUI, ← S.powIdentity_10 hγ _ hj' (lowDependsOn (ι := ι) hu)]
    exact congrArg (S.G _ (m + 1) (j + 1)) hE.symm
  rw [← himgImpl]
  exact (ResidueGeometry.coneInProof_4 φ (hφ Unit)).2 edgeInProof_6

end ArtinLSeries.ProjectiveLineCones.TsubMulSingleMemSupportedTheory

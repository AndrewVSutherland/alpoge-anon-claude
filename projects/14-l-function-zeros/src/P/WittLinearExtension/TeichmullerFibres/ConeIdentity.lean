module
public import P.WittLinearExtension.TeichmullerFibres.SubgroupSubGt2
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.WittLinearExtension.TeichmullerFibres.LamGamCondition
public import P.WittLinearExtension.TeichmullerFibres.Matrix
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner
public import P.Framework.PrimePowerFiltrations.LiftingModels.OnePointZMod
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ComapSubmodule2
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.LowLam
public import P.ResidueGeometry.FiltrationSystems.WittVector
public import P.ResidueGeometry.FiltrationSystems.MatrixConditionGtFinsuppSingle
public import P.ResidueGeometry.FiltrationSystems.ElimInr

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section

namespace ArtinLSeries.ProjectiveLineCones.ValNeOfNeSelfMemRangeSuccTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction

variable {p m : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem addEqSpan (v : VectorModPow p m) : ArithmeticProofFramework.PrimePowerModules.isHomogeneousMemAlgebraMap v (m + 1) = aevalIdentity_2 v := by
  unfold ArithmeticProofFramework.PrimePowerModules.isHomogeneousMemAlgebraMap
  simp

omit [Fact p.Prime] in
theorem botIdentity_11 (v : VectorModPow p m) : ArithmeticProofFramework.PrimePowerModules.isHomogeneousMemAlgebraMap v 0 = ⊥ := by
  unfold ArithmeticProofFramework.PrimePowerModules.isHomogeneousMemAlgebraMap
  have h : ((p : ZMod (p ^ (m + 1)))) ^ (m + 1) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  simp [h]

omit [Fact p.Prime] in
theorem subgroupZModAevalIdentity (l : ℕ) : ArithmeticCondition (1 : stableGLModPow p m) (aevalIdentity_2 (basisVec l : VectorModPow p m)) := by
  refine ⟨l + 1, fun i => if (i : ℕ) = l then m + 1 else 0, fun i => by dsimp only; split_ifs <;> omega, Or.inl ?_⟩
  unfold wittVector_3
  apply le_antisymm
  · refine le_iSup_of_le ⟨l, by omega⟩ ?_
    simp [IsDenseAtTopTheory.finrankLeTotalDegree, addEqSpan]
  · refine iSup_le fun i => ?_
    by_cases h : (i : ℕ) = l
    · simp [h, IsDenseAtTopTheory.finrankLeTotalDegree, addEqSpan]
    · simp [h, botIdentity_11]

theorem aevalIdentityEqZ {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) : aevalIdentity_6 (0 : R) Z = Z := by
  funext i
  simp only [aevalIdentity_6, matrixInProof_53, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hli
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hli) with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt h)]
  · simp

theorem matrixEqZero_37 {X : Type*} [MetricSpace X] [RadialMetricAction X] (z : X) : conePairing z (0 : X) = 0 := by
  simp [conePairing, radius]

theorem finsuppEqSum_22 {r : ℕ} (b : Fin (r + 1) → ℕ) (l : ℕ) :
    (∑ i : Fin (r + 1), Finsupp.single (i : ℕ) (b i : ℤ)) l =
      ∑ i : Fin (r + 1), if (i : ℕ) = l then (b i : ℤ) else 0 := by
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem spanIdentity_16 {R : Type} [CommRing R] {M N : FiniteMassSubmoduleSystem.{0} R} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (h : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) {σ : Type} (s : Finset σ)
    (u : σ → M.F) : FiniteMassSubmoduleSystem.mapFiltration φ h (boxSum s u) = boxSum s fun l => FiniteMassSubmoduleSystem.mapFiltration φ h (u l) := by
  unfold boxSum
  induction s.toList with
  | nil => simp [FiniteMassSubmoduleSystem.coneEqZero]
  | cons l L ih => simp [FiniteMassSubmoduleSystem.coneIdentity, ih]

end ArtinLSeries.ProjectiveLineCones.ValNeOfNeSelfMemRangeSuccTheory

namespace ArtinLSeries.ProjectiveLineCones.IsDenseLamTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction Matrix ArtinLSeries.WittLinearExtension ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {X : SubfieldActSubgroupZModModulesData m Ω (weightInner p (gam U) (gam U))}
  {φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ)

theorem coneIdentity_17 (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) (hX : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N) (b : Fin (r + 1) → ℕ) :
    coneAevalIdentity S (m + 1) (fun i => b i • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U)) (fun ω α => isHomogeneousIdentity ι (basisVec (α : ℕ) : VectorModPow p m) ω) 0 =
      FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.powBoundInProof_16 (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (b l : ℤ))).up := by
  classical
  have hpf : IsWindowRangeWeight p (gam U) := ok.pf
  have spanInProof_19 := S.coneLam_2 ok (ι := ι) (1 : stableGLModPow p m)
  have hmem : ∀ (c : ℝ≥0) (l : ℕ), c • S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec l : VectorModPow p m)) ∈
      {y | Cone (S.wittVectorLow (gam U) lam ι '' {N | ArithmeticCondition (1 : stableGLModPow p m) N}) y} := fun c l =>
    Cone.smul c (Cone.gen ⟨_, ValNeOfNeSelfMemRangeSuccTheory.subgroupZModAevalIdentity l, rfl⟩)
  have hSumEqZero : ∀ α : Fin (r + 1), ZeroFreeHalfPlane.spanRange S (m + 1) (b α • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U))
      (fun ω => isHomogeneousIdentity ι (basisVec (α : ℕ) : VectorModPow p m) ω) = ((b α : ℕ) : ℝ≥0) • S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec (α : ℕ) : VectorModPow p m)) := by
    intro α
    have hE : IsUniformLocal (fun ω => isHomogeneousIdentity ι (basisVec (α : ℕ) : VectorModPow p m) ω) := submoduleZModSubmoduleSubfield
    have htop : S.G (ZeroFreeHalfPlane.aevalEqRange p ((b α • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U)) m -
        (b α • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U)) (m + 1))) (m + 1) (m + 1) (fun ω => isHomogeneousIdentity ι (basisVec (α : ℕ) : VectorModPow p m) ω) =
        ((b α : ℕ) : ℝ≥0) • S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec (α : ℕ) : VectorModPow p m)) := by
      have e1 : ZeroFreeHalfPlane.aevalEqRange p ((b α • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U)) m -
          (b α • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U)) (m + 1)) = ((b α : ℕ) : ℝ≥0) • gam U := by
        funext μ
        by_cases hμ : μ ∈ U
        · simp [ZeroFreeHalfPlane.aevalEqRange, ZeroFreeHalfPlane.Cone.coneInProof_2, Set.indicator_of_mem (hUI hμ), nsmul_eq_mul]
        · have h0 : gam U μ = 0 := Set.indicator_of_notMem hμ _
          simp [ZeroFreeHalfPlane.aevalEqRange, ZeroFreeHalfPlane.Cone.coneInProof_2, Set.indicator_apply, h0]
      rw [e1, S.powIdentity_10 hpf _ le_rfl hE, ← S.wittVectorEqAdd hpf submoduleSubfield_7 le_rfl, ValNeOfNeSelfMemRangeSuccTheory.addEqSpan,
        S.lamEqWittVector (Submodule.fg_span_singleton _)]
    unfold ZeroFreeHalfPlane.spanRange
    rw [spanInProof_19.spanIdentity_9 (a := m) (Finset.self_mem_range_succ m) (by rw [htop]; exact hmem _ _)
      (fun j hj hjm => ?_)]
    · exact htop
    · have hj' : j < m := by
        have := Finset.mem_range.1 hj
        omega
      have e0 : ZeroFreeHalfPlane.aevalEqRange p ((b α • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U)) j -
          (b α • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U)) (j + 1)) = (0 : ℝ≥0) • gam U := by
        funext μ
        simp [ZeroFreeHalfPlane.aevalEqRange, ZeroFreeHalfPlane.Cone.coneInProof_2, hj', hj'.le, show j + 1 < m + 1 by omega]
      rw [e0, S.powIdentity_10 hpf _ (by omega) hE, RadialMetricAction.zero_smul']
  have hL : coneAevalIdentity S (m + 1) (fun i => b i • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U))
      (fun ω α => isHomogeneousIdentity ι (basisVec (α : ℕ) : VectorModPow p m) ω) 0 =
      boxSum Finset.univ fun α : Fin (r + 1) => ((b α : ℕ) : ℝ≥0) • S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec (α : ℕ) : VectorModPow p m)) := by
    unfold coneAevalIdentity ZeroFreeHalfPlane.Cone.lNeCard
    simp only [Int.cast_zero, ValNeOfNeSelfMemRangeSuccTheory.aevalIdentityEqZ]
    exact congrArg _ (funext hSumEqZero)
  set k : ℕ →₀ ℤ := ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (b l : ℤ) with hLogHeight_12
  have hk : ∀ l, 0 ≤ k l := by
    intro l
    rw [hLogHeight_12, ValNeOfNeSelfMemRangeSuccTheory.finsuppEqSum_22]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have hR : FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.powBoundInProof_16 k).up =
      boxSum k.support fun l => ((k l).toNat : ℝ≥0) • S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec l : VectorModPow p m)) := by
    rw [powBoundEqSpan X hk, ValNeOfNeSelfMemRangeSuccTheory.spanIdentity_16]
    refine spanIdentity fun l _ => ?_
    rw [FiniteMassSubmoduleSystem.coneIdentity_2, hX _ (Or.inl (Submodule.fg_span_singleton _))]
  rw [hL, hR]
  refine spanInProof_19.ext (spanInProof_19.spanMembership fun α _ => hmem _ _) (spanInProof_19.spanMembership fun l _ => hmem _ _) fun z hz => ?_
  rw [spanInProof_19.matrixBound_2 hz fun α _ => hmem _ _, spanInProof_19.matrixBound_2 hz fun l _ => hmem _ _]
  have hkv : ∀ l, k l = if h : l < r + 1 then (b ⟨l, h⟩ : ℤ) else 0 := by
    intro l
    rw [hLogHeight_12, ValNeOfNeSelfMemRangeSuccTheory.finsuppEqSum_22]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨l, h⟩]
      · simp
      · intro i _ hi
        rw [if_neg]
        intro e
        exact hi (Fin.ext e)
      · simp
    · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
  have hsub : k.support ⊆ Finset.range (r + 1) := by
    intro l hl
    rw [Finsupp.mem_support_iff, hkv] at hl
    rw [Finset.mem_range]
    by_contra h
    exact hl (dif_neg h)
  rw [Finset.sum_subset hsub ?_, Finset.sum_range]
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [hkv, dif_pos α.isLt]
    simp
  · intro l _ hl
    rw [Finsupp.notMem_support_iff.1 hl]
    simp [RadialMetricAction.zero_smul', ValNeOfNeSelfMemRangeSuccTheory.matrixEqZero_37]

end ArtinLSeries.ProjectiveLineCones.IsDenseLamTheory

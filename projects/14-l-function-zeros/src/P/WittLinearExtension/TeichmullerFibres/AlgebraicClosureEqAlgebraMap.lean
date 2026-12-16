module
public import P.WittLinearExtension.TeichmullerFibres.SubfieldDistinct
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule
public import P.WittLinearExtension.TeichmullerFibres.LamGamCondition
public import P.WittLinearExtension.TeichmullerFibres.HyPos
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixEqZero
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
public import P.ResidueGeometry.GroupActionModules.TorEraseNe

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.TorStepTheory.MvPolynomialArithmeticCondition
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {N : MatrixZModCondition M}

theorem aEqB_139 {a b K : ℝ} (h : ∀ D : ℕ, |a - b| ≤ K / (p : ℝ) ^ D) : a = b := by
  have lim := ArtinLSeries.WittLinearExtension.PrimeSubfieldCondition_2.tendstoPeriodic p K
  have h0 : |a - b| ≤ 0 := ge_of_tendsto' lim h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

theorem subgroupMatrixIdentityEq {L : Type*} [CompleteRankLattice L] (e : subgroupInProof_17 L) (x : L2Filtration L) : radius (e • x) = radius x := by
  have h := subgroupInProof_17.matrixIdentity_9 e x x
  rw [matrixEqPow, matrixEqPow] at h
  exact (pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1 h

theorem algebraicClosureEqAlgebraMap (aevalIdentityEqZero_2 : ∀ a, N.up.rankMeasure {a} = 0) (hNu : N.up.firstMoment = 0) (hNdImpl : N.totalDegreeIffEval.firstMoment = 0)
    {y : M.F} {A : ℝ} (htop : ∀ a, a < -A → y.step a = ⊤) (hbot : ∀ a, A < a → y.step a = ⊥)
    {C : ℝ≥0} (hCPos : 0 < C)
    (valuationAlgebraMap_5 : ∀ s : (PrimeFieldClosure p)ˣ, (s : PrimeFieldClosure p) ≠ 1 → ∀ D : ℕ,
      ArithmeticProofFramework.PrimePowerModules.CondSuccCondition ((submoduleInProof_34 p (ArithmeticProofFramework.PrimePowerModules.onePointZMod_3 p) (ArithmeticProofFramework.PrimePowerModules.onePointZMod_8 N.up (C⁻¹ • y) N.totalDegreeIffEval)).ringHomBound ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
        (subgroupSub (N.tor p D (ArtinLSeries.WittLinearExtension.adjoinRoot D s))⁻¹ • C⁻¹ • y) (3 / (p : ℝ) ^ D)) :
    radius (submoduleInProof_34 p (ArithmeticProofFramework.PrimePowerModules.onePointZMod_3 p) (ArithmeticProofFramework.PrimePowerModules.onePointZMod_8 N.up (C⁻¹ • y) N.totalDegreeIffEval)) = radius (C⁻¹ • y) ∧
      conePairing (submonoidEnd.coeffEqSupport _ N.up) (submoduleInProof_34 p (ArithmeticProofFramework.PrimePowerModules.onePointZMod_3 p) (ArithmeticProofFramework.PrimePowerModules.onePointZMod_8 N.up (C⁻¹ • y) N.totalDegreeIffEval)) = conePairing N.up (C⁻¹ • y) ∧
      conePairing (submonoidEnd.coeffEqSupport _ N.totalDegreeIffEval) (submoduleInProof_34 p (ArithmeticProofFramework.PrimePowerModules.onePointZMod_3 p) (ArithmeticProofFramework.PrimePowerModules.onePointZMod_8 N.up (C⁻¹ • y) N.totalDegreeIffEval)) = conePairing N.totalDegreeIffEval (C⁻¹ • y) := by
  classical
  set w : M.F := C⁻¹ • y with hw
  set h := submoduleInProof_34 p (ArithmeticProofFramework.PrimePowerModules.onePointZMod_3 p) (ArithmeticProofFramework.PrimePowerModules.onePointZMod_8 N.up w N.totalDegreeIffEval) with hh
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpD : ∀ D : ℕ, (0 : ℝ) < (p : ℝ) ^ D := fun D => pow_pos (by linarith) D
  obtain ⟨m, -, hdist⟩ : ∃ m : ℝ, 0 ≤ m ∧ ∀ s : (PrimeFieldClosure p)ˣ, (s : PrimeFieldClosure p) ≠ 1 → ∀ D : ℕ,
      dist (h.ringHomBound ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) (subgroupSub (N.tor p D (ArtinLSeries.WittLinearExtension.adjoinRoot D s))⁻¹ • w)
        ≤ 3 / (p : ℝ) ^ D * m :=
    ⟨_, Real.sqrt_nonneg _, fun s hs D =>
      ArtinLSeries.WittLinearExtension.PrimeSubfieldCondition_2.distBound_35 (div_nonneg (by norm_num) (hpD D).le) (valuationAlgebraMap_5 s hs D)⟩
  have key : ∀ s : (PrimeFieldClosure p)ˣ, (s : PrimeFieldClosure p) ≠ 1 → ∀ z : M.F, N.DifferentiableOnIccCondition z →
      conePairing z (h.ringHomBound ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) = conePairing z w := by
    intro s hs z hz
    refine aEqB_139 (p := p) (K := radius z * 3 * m) fun D => ?_
    have h1 := matrixLeDist_2 z (h.ringHomBound ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
      (subgroupSub (N.tor p D (ArtinLSeries.WittLinearExtension.adjoinRoot D s))⁻¹ • w)
    have h2 : conePairing z (subgroupSub (N.tor p D (ArtinLSeries.WittLinearExtension.adjoinRoot D s))⁻¹ • w) = conePairing z w := by
      have := subgroupInProof_17.matrixIdentity_9 (subgroupSub (N.tor p D (ArtinLSeries.WittLinearExtension.adjoinRoot D s))⁻¹) z w
      rwa [DisjointEraseApplyTheory.torEqY_2 hz] at this
    rw [h2] at h1
    calc |conePairing z (h.ringHomBound ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) - conePairing z w|
        ≤ radius z * dist (h.ringHomBound ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
          (subgroupSub (N.tor p D (ArtinLSeries.WittLinearExtension.adjoinRoot D s))⁻¹ • w) := h1
      _ ≤ radius z * (3 / (p : ℝ) ^ D * m) := mul_le_mul_of_nonneg_left (hdist s hs D) (valueNonneg z)
      _ = radius z * 3 * m / (p : ℝ) ^ D := by ring
  have sqrtLog_7 : radius h = radius w := by
    obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (PrimeFieldClosure p))
    have hk0Impl : k ≠ 0 := fun e => hk (by simp [e])
    have hk1Impl : k ≠ 1 := fun e => hk (by simp [e])
    have hs : ((Units.mk0 k hk0Impl : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p) ≠ 1 := by rw [Units.val_mk0]; exact hk1Impl
    refine aEqB_139 (p := p) (K := 3 * m) fun D => ?_
    rw [← submonoidEnd.matrixIdentityMatrixEq h (((Units.mk0 k hk0Impl : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)),
      ← subgroupMatrixIdentityEq (subgroupSub (N.tor p D (ArtinLSeries.WittLinearExtension.adjoinRoot D (Units.mk0 k hk0Impl)))⁻¹) w]
    calc _ ≤ dist _ _ := abs_dist_sub_le _ _ 0
      _ ≤ 3 / (p : ℝ) ^ D * m := hdist _ hs D
      _ = 3 * m / (p : ℝ) ^ D := by ring
  haveI : Infinite (OnePoint (PrimeFieldClosure p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hip : ∀ z : M.F, N.DifferentiableOnIccCondition z → conePairing (submonoidEnd.coeffEqSupport _ z) h = conePairing z w := by
    intro z hz
    have hfin : ({OnePoint.infty, ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))} :
        Set (OnePoint (PrimeFieldClosure p))).Finite := Set.toFinite _
    have hT := submonoidEnd.tendstoGtMatrix (submonoidEnd.coeffEqSupport _ z) h
    refine (tendsto_nhds_unique hT (tendsto_const_nhds.congr' ?_))
    · filter_upwards [hfin.compl_mem_cofinite] with s hs
      induction s using OnePoint.rec with
      | infty => simp at hs
      | coe k =>
        have hk0Impl : k ≠ 0 := by rintro rfl; simp at hs
        have hk1Impl : k ≠ 1 := by rintro rfl; simp at hs
        have hs1 : ((Units.mk0 k hk0Impl : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p) ≠ 1 := by rw [Units.val_mk0]; exact hk1Impl
        have := key (Units.mk0 k hk0Impl) hs1 z hz
        rw [Units.val_mk0] at this
        rw [submonoidEnd.zIdentity_3]
        exact this.symm
  exact ⟨sqrtLog_7, hip N.up (L2Filtration.IsOpposite.constSmul N.topInProof), hip N.totalDegreeIffEval (L2Filtration.IsOpposite.constSmulConst N.topInProof)⟩

end ArtinLSeries.ProjectiveLineCones.TorStepTheory.MvPolynomialArithmeticCondition

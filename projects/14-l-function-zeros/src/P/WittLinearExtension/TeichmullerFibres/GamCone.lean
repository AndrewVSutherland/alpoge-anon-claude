module
public import P.WittLinearExtension.TeichmullerFibres.FibSubfieldOnePointTeichmullerData
public import P.WittLinearExtension.TeichmullerFibres.LamMin
public import P.WittLinearExtension.TeichmullerFibres.GamSum
public import P.WittLinearExtension.TeichmullerFibres.Matrix3
public import P.WittLinearExtension.TeichmullerFibres.GamIdentity
public import P.WittLinearExtension.TeichmullerFibres.GamAntitoneCondition
public import P.WittLinearExtension.TeichmullerFibres.MatrixEqConeRev
public import P.Framework.SubmoduleSystems.CAT0Geometry.PowEqMatrix

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms Matrix ArtinLSeries.WittLinearExtension ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {X : SubfieldActSubgroupZModModulesData m Ω (weightInner p (gam U) (gam U))}
  {φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ) {ξ : SubmoduleZModCarrier W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

private theorem encodeBoundGt_3 : IsUniformLocal (fun ω α => encodeBound (p := p) (m := m) ι r α ω) := by
  have h := matrixZModZModGt (p := p) (m := m) (ι := ι) (1 : stableGLModPow p m) (r + 1)
  simpa [encodeBound, ResidueGeometry.column] using h

private theorem coneEqGam_2 (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • ZeroFreeHalfPlane.Cone.coneInProof_2 n (gam U)) =
      gam_2 (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [gam_2, ZeroFreeHalfPlane.Cone.coneInProof_2, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

private theorem antitoneConditionGt (k : Fin (r + 1) → ℕ) (n : ℕ) :
    AntitoneCondition n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

private theorem addGtCone_2 (n : ℕ) (U : Set ℝ) :
    CastSuccSuccCondition_3 p (fun i : Fin (r + 1) => (i : ℕ) • ZeroFreeHalfPlane.Cone.coneInProof_2 n (gam U)) := by
  intro i j μ _
  simp only [Pi.smul_apply, Fin.coe_castSucc, Fin.val_succ]
  exact nsmul_le_nsmul_left zero_le (Nat.le_succ _)

theorem gamCone (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) (hξ : LamGamCondition S U lam m ξ)
    (hX : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N) (hc : AntitoneCondition (m + 1) c)
    {η : MonotoneCharZeroCondition p W.M} (hη : FibSubfieldOnePointTeichmullerData S ι hφ (X := X) (U := U) ξ c η) (hfc : UnivFilterCondition_2 p (gam_2 c U)) :
    η.ringHomEqSupport ≤ matrixZModRange p (m + 1) (gam_2 c U) ∧
    (∀ x : ℝ≥0, x ≤ 1 → x * coneInProof_3 p (m + 1) (coneInProof_6 r (m + 1) (gam U)) (gam_2 c U) ≤
      submonoidEnd.isIntegralToSubring OnePoint.infty (x • coneRev_2 S (m + 1) (coneInProof_6 r (m + 1) (gam U)) (fun ω α => encodeBound (m := m) ι r α ω)) η) ∧
    (∀ y, AntitoneCondition (m + 1) y → UnivFilterCondition_2 p (gam_2 y U) → CastSuccSuccCondition_2 p (gam U) (gam_2 y U) →
      coneInProof_3 p (m + 1) (gam_2 y U) (gam_2 c U) ≤ submonoidEnd.isIntegralToSubring OnePoint.infty (coneRev_2 S (m + 1) (gam_2 y U) (fun ω α => encodeBound (m := m) ι r α ω)) η) ∧
    ∀ y, AntitoneCondition (m + 1) y → UnivFilterCondition_2 p (gam_2 y U) → ∀ v : SpecAlgebraicClosureCarrier,
      conePairing (submonoidEnd.coeffEqSupport _ (coneRev S (m + 1) (gam_2 y U) (fun ω α => encodeBound (m := m) ι r α ω) v)) η = coneRev_3 p (m + 1) (gam_2 y U) (gam_2 c U) := by
  classical
  have hZImpl : IsUniformLocal (fun ω α => encodeBound (p := p) (m := m) ι r α ω) := encodeBoundGt_3 ι
  have measurableSetInProof_34 : MeasurableSet U := hU.measurableSet
  have ha : MeasurableConditionCondition (m + 1) (gam_2 c U) := MeasureTheoryBigOperatorsTheory.gam_7 hc measurableSetInProof_34 hUI
  have hConeEqBy_3 : MeasurableConditionCondition (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U)) := by
    rw [coneEqGam_2 (fun i : Fin (r + 1) => (i : ℕ)) (m + 1) U]
    exact MeasureTheoryBigOperatorsTheory.gam_7 (antitoneConditionGt _ _) measurableSetInProof_34 hUI
  have hdn : conePairing (powBoundFinsuppSingle hφ (X := X) r).totalDegreeIffEval (gamEncodeBound (U := U) (m := m) S ι c) =
      coneInProof_3 p (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U)) (gam_2 c U) := by
    rw [(coneGam_2 S ι hφ hU hUI ok hX).1, gamEncodeBound, ← unfoldAevalIdentityEq S hConeEqBy_3 (addGtCone_2 (m + 1) U) hZImpl 1]
    exact matrixIdentity_32 S hConeEqBy_3 ha hZImpl (some 1)
  have hupImpl := IsOpenIsDenseTheory_2.matrixInProof_509 S ι hφ hU hUI ok hX hc hfc
  have hdegImpl := IsOpenIsDenseTheory_2.gamIdentity_31 (r := r) measurableSetInProof_34 hUI hc
  refine ⟨?_, ?_, IsOpenIsDenseTheory_2.gamAntitoneCondition_2 S ι hφ hU hUI ok hξ hX hc hη hfc, ?_⟩
  · have := hη.dg
    linarith
  · intro x hx
    have hcon : submonoidEnd.isIntegralToSubring OnePoint.infty (coneRev_2 S (m + 1) (coneInProof_6 r (m + 1) (gam U))
        (fun ω α => encodeBound (m := m) ι r α ω)) η = coneInProof_3 p (m + 1) (coneInProof_6 r (m + 1) (gam U)) (gam_2 c U) := by
      rw [← (coneGam_2 S ι hφ hU hUI ok hX).2, hη.hSubmonoidEndEqMatrix, hupImpl, neg_neg]
    have h1 := submonoidEnd.leOfTendstoOfTendstoConstMul η OnePoint.infty 0 (coneRev_2 S (m + 1) (coneInProof_6 r (m + 1) (gam U))
      (fun ω α => encodeBound (m := m) ι r α ω)) (x : ℝ) ⟨x.2, by exact_mod_cast hx⟩
    dsimp only at h1
    rw [submonoidEnd.valueEqZero_29, ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory.zeroSmulOneSmulEq _ hx, hcon] at h1
    simpa using h1
  · intro y hy hfy v
    haveI : Infinite (OnePoint (PrimeFieldClosure p)) := Infinite.of_injective _ OnePoint.coe_injective
    have key : ∀ t : PrimeFieldClosure p, t ≠ 0 → t ≠ 1 → t ≠ ((v.getD 0 : ℤ) : PrimeFieldClosure p) →
        conePairing (coneRev S (m + 1) (gam_2 y U) (fun ω α => encodeBound (m := m) ι r α ω) v) (η.ringHomBound (t : OnePoint (PrimeFieldClosure p))) =
          coneRev_3 p (m + 1) (gam_2 y U) (gam_2 c U) := by
      intro t ht0Impl ht1Impl htv
      have hf := hη.fib (Units.mk0 t ht0Impl) (by simpa using ht1Impl)
      simp only [Units.val_mk0] at hf
      rw [hf]
      cases v with
      | none => exact IsOpenIsDenseTheory_2.matrixEqConeRev_2 (Z := encodeBound (m := m) ι r) S hU hUI ok hξ hc hfc hy hfy hZImpl _
      | some k =>
        simp only [Option.getD_some] at htv
        refine matrixEqConeRev (Z := encodeBound (m := m) ι r) S hU hUI ok hξ hc hfc hy hfy hZImpl ?_
        apply WittVector.isUnit_of_coeff_zero_ne_zero
        have h0 : (WittVector.teichmuller p t - ((k : ℤ) : WittVector p (PrimeFieldClosure p))).coeff 0 = t - (k : PrimeFieldClosure p) := by
          change WittVector.constantCoeff (WittVector.teichmuller p t - ((k : ℤ) : WittVector p (PrimeFieldClosure p))) = _
          rw [map_sub, map_intCast]
          change (WittVector.teichmuller p t).coeff 0 - _ = _
          rw [WittVector.teichmuller_coeff_zero]
        rw [h0]
        exact sub_ne_zero.2 htv
    have hfin : ({OnePoint.infty, ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)),
        (((v.getD 0 : ℤ) : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))} : Set (OnePoint (PrimeFieldClosure p))).Finite := by
      simp
    have logHeightLeFinrank : ∀ᶠ s in cofinite,
        conePairing (coneRev S (m + 1) (gam_2 y U) (fun ω α => encodeBound (m := m) ι r α ω) v) (η.ringHomBound s) =
          coneRev_3 p (m + 1) (gam_2 y U) (gam_2 c U) := by
      refine Filter.eventually_cofinite.2 (hfin.subset ?_)
      intro s hs
      induction s using OnePoint.rec with
      | infty => simp
      | coe t =>
        by_contra hF
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, OnePoint.coe_ne_infty, false_or,
          OnePoint.coe_injective.eq_iff, not_or] at hF
        exact hs (key t hF.1 hF.2.1 hF.2.2)
    have hlim := submonoidEnd.tendstoGtMatrix (submonoidEnd.coeffEqSupport _ (coneRev S (m + 1) (gam_2 y U) (fun ω α => encodeBound (m := m) ι r α ω) v)) η
    simp only [submonoidEnd.zIdentity_3] at hlim
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (logHeightLeFinrank.mono fun s h => h.symm))

end ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory

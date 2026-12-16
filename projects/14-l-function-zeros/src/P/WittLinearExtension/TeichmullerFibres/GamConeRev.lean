module
public import P.WittLinearExtension.TeichmullerFibres.FibSubfieldOnePointTeichmullerData
public import P.WittLinearExtension.TeichmullerFibres.AntitoneConditionGam
public import P.WittLinearExtension.TeichmullerFibres.GamCone
public import P.WittLinearExtension.TeichmullerFibres.LocEncodeBound
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.WittLinearExtension.TeichmullerFibres.MatrixZMod
public import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv
public import P.WittLinearExtension.TeichmullerFibres.GamSum
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixIdentity
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.ConeEqv2
public import P.Framework.SubmoduleSystems.CAT0Geometry.PowEqMatrix
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import P.Framework.PrimePowerFiltrations.LiftingModels.OnePointZMod
import P.ResidueGeometry.FiltrationSystems.SubmoduleZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms Matrix ArtinLSeries.WittLinearExtension ArtinLSeries.ProjectiveLineCones

namespace SmulSomeEqIteMkOfDetNeZeroTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n r : ℕ}

omit [W.IsDense] in
theorem subfieldIdentity_34 (v : ℤ) : SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p (some v) = ((v : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  show ((algebraMap (ZMod p) (PrimeFieldClosure p) (v : ZMod p) : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = _
  rw [map_intCast]

omit [W.IsDense] in
theorem onePointIdentity_34 : SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p none = (OnePoint.infty : OnePoint (PrimeFieldClosure p)) := rfl

omit [W.IsDense] in
theorem onePointEqSubfield [DecidableEq (PrimeFieldClosure p)] (v s : PrimeFieldClosure p) :
    subfieldInProof_39 v • (s : OnePoint (PrimeFieldClosure p)) = ((s + v : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  rw [OnePoint.smul_some_eq_ite]
  simp [subfieldInProof_39, Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem aevalIdentityIdentity_130 {R : Type*} [CommRing R] (v : R) (y : Fin (r + 1) → R) : aevalIdentity_6 (0 : R) (aevalIdentity_6 v y) = aevalIdentity_6 v y := by
  simp only [aevalIdentity_6, Matrix.mulVec_mulVec, matrixIdentity_46, zero_add]

variable {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

omit [W.IsDense] in
theorem aevalIdentityIdentity_113 (a : FinSignTypeAttributeData r) (v : ℤ) :
    coneAevalIdentity S n a (fun ω => aevalIdentity_6 (v : ZMod (p ^ n)) (Z ω)) 0 = coneAevalIdentity S n a Z v := by
  unfold coneAevalIdentity
  congr 1
  funext ω
  rw [Int.cast_zero, aevalIdentityIdentity_130]

theorem unfoldConeEq {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (hZImpl : IsUniformLocal Z) (t : ℝ≥0) (v : ℤ) :
    coneAevalIdentity S n (t • a) Z v = t • coneAevalIdentity S n a Z v := by
  unfold coneAevalIdentity
  exact ZeroFreeHalfPlane.Cone.coreIdentityConeEq S ha t (PrimeCharPCondition_5.aevalIdentityGt hZImpl _)

theorem coneRevIdentity_9 {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (hZImpl : IsUniformLocal Z) (t : ℝ≥0) :
    coneRev_2 S n (t • a) Z = t • coneRev_2 S n a Z := by
  unfold coneRev_2
  exact ZeroFreeHalfPlane.Cone.coreIdentityConeEq S (fun i => ha (Fin.rev i)) t hZImpl

theorem locIdentity_37 {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (hZImpl : IsUniformLocal Z) (g : mixedRenamingGroup) (v : ℤ) :
    g • coneAevalIdentity S n a Z v = coneAevalIdentity S n a (moveVar g Z) v := by
  unfold coneAevalIdentity
  rw [(ZeroFreeHalfPlane.Cone.spanIdentityEqv S ha).eqv g _ (PrimeCharPCondition_5.aevalIdentityGt hZImpl _)]
  rfl

omit [W.IsDense] in
theorem submonoidEndIdentity_24 (g : mixedRenamingGroup) (η : MonotoneCharZeroCondition p W.M) (s : OnePoint (PrimeFieldClosure p)) :
    (submonoidEnd.hom (W.act.hom g) (W.rank_act g Unit) η).ringHomBound s = g • η.ringHomBound s := by
  rw [submonoidEnd.appIdentity_5]
  rfl

omit [W.IsDense] in
theorem submonoidEndIdentity_28 (g : mixedRenamingGroup) (η : MonotoneCharZeroCondition p W.M) (s : OnePoint (PrimeFieldClosure p)) (z : W.M.F) :
    submonoidEnd.isIntegralToSubring s (g • z) (submonoidEnd.hom (W.act.hom g) (W.rank_act g Unit) η) = submonoidEnd.isIntegralToSubring s z η :=
  submonoidEnd.monotoneZeroLeOneEq η s z (W.act.hom g) (W.rank_act g Unit)

omit [W.IsDense] in
theorem zIdentity_19 {η : MonotoneCharZeroCondition p W.M} {s : OnePoint (PrimeFieldClosure p)} {z : W.M.F} {t : ℝ≥0} (ht : 0 < t)
    (hz : radius z ^ 2 = radius η ^ 2) (h : (t : ℝ) * radius z ^ 2 ≤ submonoidEnd.isIntegralToSubring s (t • z) η) : η.ringHomBound s = z := by
  have h2 := submonoidEnd.matrixBound_3 η s (t • z)
  rw [matrixIdentity_4] at h2
  have h3 : radius z ^ 2 ≤ conePairing z (η.ringHomBound s) :=
    le_of_mul_le_mul_left (h.trans h2) (by exact_mod_cast ht)
  apply RadialMetricAction.ZeroSmulMetricSpaceTheory.xEqY
  rw [submonoidEnd.matrixIdentityMatrixEq, ← hz, matrixIdentity]
  linarith

end SmulSomeEqIteMkOfDetNeZeroTheory

open SmulSomeEqIteMkOfDetNeZeroTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {X : SubfieldActSubgroupZModModulesData m Ω (weightInner p (gam U) (gam U))}
  {φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ) {ξ : SubmoduleZModCarrier W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem gamConeRev (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) (hξ : LamGamCondition S U lam m ξ)
    (hX : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N) (hc : AntitoneCondition (m + 1) c)
    {η : MonotoneCharZeroCondition p W.M} (hη : FibSubfieldOnePointTeichmullerData S ι hφ (X := X) (U := U) ξ c η) (hic : CastSuccSuccCondition p (gam_2 c U)) :
    (∀ v : SpecAlgebraicClosureCarrier, η.ringHomBound (SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p v) = coneRev S (m + 1) (gam_2 c U) (fun ω α => encodeBound (m := m) ι r α ω) v) ∧
    ∀ (v : ℤ) y, AntitoneCondition (m + 1) y → CastSuccSuccCondition_2 p (gam U) (gam_2 y U) →
      coneInProof_3 p (m + 1) (gam_2 y U) (gam_2 c U) ≤
        submonoidEnd.isIntegralToSubring (SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p (some v)) (coneAevalIdentity S (m + 1) (gam_2 y U) (fun ω α => encodeBound (m := m) ι r α ω) v) η := by
  classical
  obtain ⟨hContradiction_2, -, sqrtLog_7, -, -, -⟩ := antitoneConditionGam S ι hφ hU hUI ok hξ hX hc hη
  obtain ⟨-, -, hGamCone, -⟩ := gamCone S ι hφ hU hUI ok hξ hX hc hη hic.1
  have hZImpl : IsUniformLocal fun ω (α : Fin (r + 1)) => encodeBound (p := p) (m := m) ι r α ω := by
    have h := matrixZModZModGt (ι := ι) (1 : stableGLModPow p m) (r + 1)
    have e : (fun ω (l : Fin (r + 1)) => isHomogeneousIdentity ι (ResidueGeometry.column (1 : stableGLModPow p m) l) ω) =
        fun ω α => encodeBound (p := p) (m := m) ι r α ω := by
      funext ω l
      simp only [encodeBound]
      rw [IsDenseAtTopTheory.finrankLeTotalDegree]
    rwa [e] at h
  set Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ (m + 1)) := fun ω α => encodeBound (m := m) ι r α ω with spaceInProof_38
  have hT : MeasurableConditionCondition (m + 1) (gam_2 c U) := MeasureTheoryBigOperatorsTheory.gam_7 hc hU.measurableSet hUI
  set C : ℝ≥0 := ∑ i, c i 0 with hC
  set t : ℝ≥0 := (1 + C)⁻¹ with ht
  have hcomapImpl : (1 + C) ≠ 0 := by positivity
  have ht0Impl : 0 < t := by rw [ht]; exact inv_pos.2 (pos_iff_ne_zero.2 hcomapImpl)
  have hle : ∀ i j, t * c i j ≤ 1 := by
    intro i j
    calc t * c i j ≤ t * (1 + C) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc c i j ≤ c i 0 := hc.1 i (Nat.zero_le j)
            _ ≤ C := Finset.single_le_sum (f := fun i => c i 0) (fun _ _ => by positivity) (Finset.mem_univ i)
            _ ≤ 1 + C := le_add_self
      _ = 1 := by rw [ht]; exact inv_mul_cancel₀ hcomapImpl
  have htsImpl : AntitoneCondition (m + 1) (t • c) :=
    ⟨fun i a b hab => by simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hc.1 i hab) (by positivity),
      fun i j hj => by simp only [Pi.smul_apply, smul_eq_mul, hc.2 i j hj, mul_zero]⟩
  have hGamIdentity_14 : gam_2 (t • c) U = t • gam_2 c U := by
    funext i j
    simp only [gam_2, Pi.smul_apply, smul_eq_mul, smul_smul]
  have hGamEqBy_7 : CastSuccSuccCondition_2 p (gam U) (gam_2 (t • c) U) := by
    intro i j μ _
    simp only [gam_2, Pi.smul_apply, smul_eq_mul]
    calc t * c i.castSucc j * gam U μ ≤ 1 * gam U μ := mul_le_mul_of_nonneg_right (hle _ _) (by positivity)
      _ = gam U μ := one_mul _
      _ ≤ t * c i.succ j * gam U μ + gam U μ := le_add_self
  have tendstoFilter_6 : MeasurableConditionCondition (m + 1) (t • gam_2 c U) := hGamIdentity_14 ▸ MeasureTheoryBigOperatorsTheory.gam_7 htsImpl hU.measurableSet hUI
  have hSummableEqBy : η.ringHomBound ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = coneAevalIdentity S (m + 1) (gam_2 c U) Z 0 := by
    have hnz : radius (coneAevalIdentity S (m + 1) (gam_2 c U) Z 0) ^ 2 = radius η ^ 2 := by
      rw [sqrtLog_7, ← matrixEqPow]
      exact matrixIdentity_32 S hT hT hZImpl (some 0)
    refine zIdentity_19 ht0Impl hnz ?_
    have h := hContradiction_2 (t • c) htsImpl hGamEqBy_7
    have e : conePairing (coneAevalIdentity S (m + 1) (t • gam_2 c U) Z 0) (coneAevalIdentity S (m + 1) (gam_2 c U) Z 0) =
        coneInProof_3 p (m + 1) (t • gam_2 c U) (gam_2 c U) := matrixIdentity_32 S tendstoFilter_6 hT hZImpl (some 0)
    rw [hGamIdentity_14, ← e, unfoldConeEq S hT hZImpl, matrixIdentity_4, matrixEqPow] at h
    exact h
  have hOnePointEqConeRev : η.ringHomBound OnePoint.infty = coneRev_2 S (m + 1) (gam_2 c U) Z := by
    have hnz : radius (coneRev_2 S (m + 1) (gam_2 c U) Z) ^ 2 = radius η ^ 2 := by
      rw [sqrtLog_7, ← matrixEqPow]
      exact matrixIdentity_32 S hT hT hZImpl none
    refine zIdentity_19 ht0Impl hnz ?_
    have hf : UnivFilterCondition_2 p (gam_2 (t • c) U) := by
      rw [hGamIdentity_14]
      intro i j μ hμ
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hic.1 i j μ hμ) (by positivity)
    have h := hGamCone (t • c) htsImpl hf hGamEqBy_7
    have e : conePairing (coneRev_2 S (m + 1) (t • gam_2 c U) Z) (coneRev_2 S (m + 1) (gam_2 c U) Z) =
        coneInProof_3 p (m + 1) (t • gam_2 c U) (gam_2 c U) := matrixIdentity_32 S tendstoFilter_6 hT hZImpl none
    rw [hGamIdentity_14, ← e, coneRevIdentity_9 S hT hZImpl, matrixIdentity_4, matrixEqPow] at h
    exact h
  have htrImpl : ∀ v : ℤ, ∃ g : mixedRenamingGroup, moveVar g Z = fun ω => aevalIdentity_6 (v : ZMod (p ^ (m + 1))) (Z ω) :=
    fun v => LevelLift.algebraicNumbersEqConj hZImpl (PrimeCharPCondition_5.aevalIdentityGt hZImpl _)
  have hSubfieldEqGam : ∀ v : ℤ, η.ringHomBound ((v : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = coneAevalIdentity S (m + 1) (gam_2 c U) Z v := by
    intro v
    obtain ⟨g, hg⟩ := htrImpl v
    have algebraMapInProof_147 := locEncodeBound S ι hφ hic hU hUI ok hξ hX hc hη hg
    have e1 : η.ringHomBound ((v : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) =
        (submonoidEnd.algebraMapInProof_7 (subfieldInProof_39 (v : PrimeFieldClosure p)) η).ringHomBound ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
      rw [submonoidEnd.algebraMapEqAdd, onePointEqSubfield, zero_add]
    rw [e1, ← algebraMapInProof_147, submonoidEndIdentity_24, hSummableEqBy, locIdentity_37 S hT hZImpl, hg, aevalIdentityIdentity_113]
  refine ⟨fun v => ?_, fun v y hy hgy => ?_⟩
  · cases v with
    | none => rw [onePointIdentity_34]; exact hOnePointEqConeRev
    | some v => rw [subfieldIdentity_34]; exact hSubfieldEqGam v
  · obtain ⟨g, hg⟩ := htrImpl v
    have algebraMapInProof_147 := locEncodeBound S ι hφ hic hU hUI ok hξ hX hc hη hg
    have submoduleMatrix_214 : MeasurableConditionCondition (m + 1) (gam_2 y U) := MeasureTheoryBigOperatorsTheory.gam_7 hy hU.measurableSet hUI
    have ez : coneAevalIdentity S (m + 1) (gam_2 y U) Z v = g • coneAevalIdentity S (m + 1) (gam_2 y U) Z 0 := by
      rw [locIdentity_37 S submoduleMatrix_214 hZImpl, hg, aevalIdentityIdentity_113]
    have e2 : submonoidEnd.isIntegralToSubring ((v : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (g • coneAevalIdentity S (m + 1) (gam_2 y U) Z 0) η =
        submonoidEnd.isIntegralToSubring ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (g • coneAevalIdentity S (m + 1) (gam_2 y U) Z 0)
          (submonoidEnd.algebraMapInProof_7 (subfieldInProof_39 (v : PrimeFieldClosure p)) η) := by
      rw [(submonoidEnd.matrixIdentity_137 (ξ := η) (η := η) (s := ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
        (z := g • coneAevalIdentity S (m + 1) (gam_2 y U) Z 0) (subfieldInProof_39 (v : PrimeFieldClosure p))).2.2, onePointEqSubfield, zero_add]
    rw [subfieldIdentity_34, ez, e2, ← algebraMapInProof_147, submonoidEndIdentity_28]
    exact hContradiction_2 y hy hgy

end ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory

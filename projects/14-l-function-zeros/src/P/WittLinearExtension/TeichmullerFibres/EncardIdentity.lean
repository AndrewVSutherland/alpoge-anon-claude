module
public import P.WittLinearExtension.TeichmullerFibres.FibSubfieldOnePointTeichmullerData
public import P.WittLinearExtension.TeichmullerFibres.GamSum
public import P.WittLinearExtension.TeichmullerFibres.GamEncodeBound
public import P.WittLinearExtension.TeichmullerFibres.SubMembershipCondition
import P.Framework.PrimePowerFiltrations.LiftingModels.OnePointZMod
import P.LogMeasureWeights.WeightFamilyBounds.RangeToNNReal

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory.EventuallyCofiniteCofiniteTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms Matrix ArtinLSeries.WittLinearExtension ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {X : SubfieldActSubgroupZModModulesData m Ω (weightInner p (gam U) (gam U))}
  {φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ) {ξ : SubmoduleZModCarrier W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

private theorem addGtEncodeBound : IsUniformLocal fun ω (α : Fin (r + 1)) => encodeBound (p := p) (m := m) ι r α ω := by
  have h := matrixZModZModGt (ι := ι) (1 : stableGLModPow p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => isHomogeneousIdentity ι (ResidueGeometry.column (1 : stableGLModPow p m) l) ω) =
      fun ω α => encodeBound (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [encodeBound]
    rw [IsDenseAtTopTheory.finrankLeTotalDegree]
  rwa [e] at h

omit [NeZero p] in
private theorem filterCofinite_3 {P : OnePoint (PrimeFieldClosure p) → Prop}
    (h : ∀ s : (PrimeFieldClosure p)ˣ, (s : PrimeFieldClosure p) ≠ 1 → P ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) : ∀ᶠ s in Filter.cofinite, P s := by
  rw [Filter.eventually_cofinite]
  refine (Set.toFinite ({OnePoint.infty, ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))} :
    Set (OnePoint (PrimeFieldClosure p)))).subset ?_
  intro s hs
  induction s using OnePoint.rec with
  | infty => simp
  | coe t =>
    by_cases h0 : t = 0
    · simp [h0]
    by_cases h1 : t = 1
    · simp [h1]
    exact absurd (h (Units.mk0 t h0) h1) hs

private theorem coneEqGam_3 (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • ZeroFreeHalfPlane.Cone.coneInProof_2 n (gam U)) =
      gam_2 (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [gam_2, ZeroFreeHalfPlane.Cone.coneInProof_2, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

private theorem antitoneConditionGt_2 (k : Fin (r + 1) → ℕ) (n : ℕ) :
    AntitoneCondition n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

private theorem addGtCone (n : ℕ) (U : Set ℝ) :
    CastSuccSuccCondition_3 p (fun i : Fin (r + 1) => (i : ℕ) • ZeroFreeHalfPlane.Cone.coneInProof_2 n (gam U)) := by
  intro i j μ _
  simp only [Pi.smul_apply, Fin.coe_castSucc, Fin.val_succ]
  exact nsmul_le_nsmul_left zero_le (Nat.le_succ _)

private theorem coneIdentity_73 {n : ℕ} {a b b' : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (hb : MeasurableConditionCondition n b)
    (hb' : MeasurableConditionCondition n b') : coneInProof_3 p n (b + b') a = coneInProof_3 p n b a + coneInProof_3 p n b' a := by
  unfold coneInProof_3
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => ZeroFreeHalfPlane.addIdentity_166 (hb i) (hb' i) (ha i)

theorem encardIdentity (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) (hξ : LamGamCondition S U lam m ξ)
    (hX : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N) (hc : AntitoneCondition (m + 1) c)
    {η : MonotoneCharZeroCondition p W.M} (hη : FibSubfieldOnePointTeichmullerData S ι hφ (X := X) (U := U) ξ c η) :
    ∀ y, AntitoneCondition (m + 1) y → CastSuccSuccCondition_2 p (gam U) (gam_2 y U) →
      coneInProof_3 p (m + 1) (gam_2 y U) (gam_2 c U) ≤
        submonoidEnd.isIntegralToSubring ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (coneAevalIdentity S (m + 1) (gam_2 y U) (fun ω α => encodeBound (m := m) ι r α ω) 0) η := by
  classical
  intro y hy hgy
  have hZImpl : IsUniformLocal fun ω (α : Fin (r + 1)) => encodeBound (p := p) (m := m) ι r α ω := addGtEncodeBound ι
  have measurableSetInProof_34 : MeasurableSet U := hU.measurableSet
  have hk : AntitoneCondition (m + 1) (fun (i : Fin (r + 1)) (j : ℕ) => if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) := antitoneConditionGt_2 (fun i : Fin (r + 1) => (i : ℕ)) (m + 1)
  have hiTImpl : (fun i : Fin (r + 1) => (i : ℕ) • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U)) = gam_2 (fun (i : Fin (r + 1)) (j : ℕ) => if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U := coneEqGam_3 (fun i : Fin (r + 1) => (i : ℕ)) (m + 1) U
  have hy2 : AntitoneCondition (m + 1) (fun (i : Fin (r + 1)) (j : ℕ) => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) := by
    refine ⟨fun i => (hy.1 i).add (hk.1 i), fun i j hj => ?_⟩
    simp [hy.2 i j hj, not_lt.2 hj]
  have hsum : gam_2 (fun (i : Fin (r + 1)) (j : ℕ) => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U = (gam_2 y U + (fun i : Fin (r + 1) => (i : ℕ) • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U))) := by
    rw [hiTImpl]
    funext i j μ
    simp only [gam_2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp [add_mul]
  have submoduleMatrix_214 : MeasurableConditionCondition (m + 1) (gam_2 y U) := MeasureTheoryBigOperatorsTheory.gam_7 hy measurableSetInProof_34 hUI
  have isPreconnectedInProof_12 : MeasurableConditionCondition (m + 1) (gam_2 c U) := MeasureTheoryBigOperatorsTheory.gam_7 hc measurableSetInProof_34 hUI
  have hTi : MeasurableConditionCondition (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U)) := by
    rw [hiTImpl]
    exact MeasureTheoryBigOperatorsTheory.gam_7 hk measurableSetInProof_34 hUI
  have hTs : MeasurableConditionCondition (m + 1) (gam_2 y U + (fun i : Fin (r + 1) => (i : ℕ) • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U))) := by
    rw [← hsum]
    exact MeasureTheoryBigOperatorsTheory.gam_7 hy2 measurableSetInProof_34 hUI
  have hGamEqBy_4 : CastSuccSuccCondition_3 p (gam_2 (fun (i : Fin (r + 1)) (j : ℕ) => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U) := by
    intro i j μ hμ
    have hg := hgy i j μ hμ
    simp only [gam_2, Pi.smul_apply, smul_eq_mul] at hg ⊢
    split_ifs with hj
    · rw [← NNReal.coe_le_coe] at hg ⊢
      push_cast [Fin.coe_castSucc, Fin.val_succ] at hg ⊢
      nlinarith [hg]
    · simp [hy.2 _ j (not_lt.1 hj)]
  have hHjIdentity : CastSuccSuccCondition_3 p (gam_2 y U + (fun i : Fin (r + 1) => (i : ℕ) • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U))) := by
    rw [← hsum]
    exact hGamEqBy_4
  have hGamGtEncodeBound : coneAevalIdentity S (m + 1) (gam_2 y U + (fun i : Fin (r + 1) => (i : ℕ) • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U))) (fun ω α => encodeBound (m := m) ι r α ω) 0 =
      coneAevalIdentity S (m + 1) (gam_2 y U) (fun ω α => encodeBound (m := m) ι r α ω) 0 ⊞₂ coneAevalIdentity S (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U)) (fun ω α => encodeBound (m := m) ι r α ω) 0 :=
    addIdentity_40 S submoduleMatrix_214 hTi hZImpl (some 0)
  have hTotalDegreeIdentity_7 := (coneGam_2 S ι hφ (r := r) hU hUI ok hX).1
  have edgeInProof_6 := TsubMulSingleMemSupportedTheory.gamEncodeBound_2 S ι hφ hU hUI ok hX hy
  have hY0Impl : (powBoundFinsuppSingle hφ (X := X) r).up ⊞₂ coneAevalIdentity S (m + 1) (gam_2 y U + (fun i : Fin (r + 1) => (i : ℕ) • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U))) (fun ω α => encodeBound (m := m) ι r α ω) 0 =
      coneAevalIdentity S (m + 1) (gam_2 y U) (fun ω α => encodeBound (m := m) ι r α ω) 0 := by
    have hcan := (powBoundFinsuppSingle hφ (X := X) r).topInProof.symm.xIdentity_4 edgeInProof_6.symm
    rw [hGamGtEncodeBound, ← hTotalDegreeIdentity_7, boxMidIdentityEq]
    exact hcan
  have hSubfieldDistinct_2 : ∀ s : (PrimeFieldClosure p)ˣ, (s : PrimeFieldClosure p) ≠ 1 →
      conePairing (coneAevalIdentity S (m + 1) (gam_2 y U + (fun i : Fin (r + 1) => (i : ℕ) • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U))) (fun ω α => encodeBound (m := m) ι r α ω) 0) (η.ringHomBound ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) =
        coneInProof_3 p (m + 1) (gam_2 y U + (fun i : Fin (r + 1) => (i : ℕ) • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U))) (gam_2 c U) := by
    intro s hs
    rw [hη.fib s hs, ← hsum]
    exact DetUpdateRowAddSmulSelfTsubAddTsubTheory.matrixEqCone_10 S hU hUI ok hξ hc hy2 hGamEqBy_4 hZImpl
      (s.isUnit.map (WittVector.teichmuller p)) 0
  have hlim := submonoidEnd.tendstoGtMatrix (submonoidEnd.coeffEqSupport _ (coneAevalIdentity S (m + 1) (gam_2 y U + (fun i : Fin (r + 1) => (i : ℕ) • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U))) (fun ω α => encodeBound (m := m) ι r α ω) 0)) η
  simp only [submonoidEnd.zIdentity_3] at hlim
  have logHeightLeFinrank : ∀ᶠ t in Filter.cofinite,
      conePairing (coneAevalIdentity S (m + 1) (gam_2 y U + (fun i : Fin (r + 1) => (i : ℕ) • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U))) (fun ω α => encodeBound (m := m) ι r α ω) 0) (η.ringHomBound t) = coneInProof_3 p (m + 1) (gam_2 y U + (fun i : Fin (r + 1) => (i : ℕ) • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U))) (gam_2 c U) :=
    filterCofinite_3 hSubfieldDistinct_2
  have hMatrixIdentity_19 : conePairing (submonoidEnd.coeffEqSupport _ (coneAevalIdentity S (m + 1) (gam_2 y U + (fun i : Fin (r + 1) => (i : ℕ) • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U))) (fun ω α => encodeBound (m := m) ι r α ω) 0)) η = coneInProof_3 p (m + 1) (gam_2 y U + (fun i : Fin (r + 1) => (i : ℕ) • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U))) (gam_2 c U) :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (logHeightLeFinrank.mono fun s h => h.symm))
  have hdn : conePairing (powBoundFinsuppSingle hφ (X := X) r).totalDegreeIffEval (gamEncodeBound (U := U) (m := m) S ι c) = coneInProof_3 p (m + 1) (fun i : Fin (r + 1) => (i : ℕ) • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U)) (gam_2 c U) := by
    rw [hTotalDegreeIdentity_7, gamEncodeBound, ← unfoldAevalIdentityEq S hTi (addGtCone (m + 1) U) hZImpl 1]
    exact matrixIdentity_32 S hTi isPreconnectedInProof_12 hZImpl (some 1)
  have hAddIdentity_116 := coneIdentity_73 (p := p) isPreconnectedInProof_12 submoduleMatrix_214 hTi
  have prodMulDistribHprod := submonoidEnd.addBound_8 η ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (powBoundFinsuppSingle hφ (X := X) r).up
    (coneAevalIdentity S (m + 1) (gam_2 y U + (fun i : Fin (r + 1) => (i : ℕ) • ZeroFreeHalfPlane.Cone.coneInProof_2 (m + 1) (gam U))) (fun ω α => encodeBound (m := m) ι r α ω) 0)
  rw [hY0Impl, hη.encardIdentity, hMatrixIdentity_19, hdn, hAddIdentity_116] at prodMulDistribHprod
  linarith

end ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory.EventuallyCofiniteCofiniteTheory

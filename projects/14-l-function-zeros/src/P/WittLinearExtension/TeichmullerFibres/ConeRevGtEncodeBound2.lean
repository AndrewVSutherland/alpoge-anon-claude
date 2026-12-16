module
public import P.WittLinearExtension.TeichmullerFibres.FibSubfieldOnePointTeichmullerData
import P.WittLinearExtension.TeichmullerFibres.Matrix3
import P.WittLinearExtension.TeichmullerFibres.SubmoduleGtEncodeBound
import P.WittLinearExtension.TeichmullerFibres.ConeRevGtEncodeBound3
import P.WittLinearExtension.TeichmullerFibres.ConeRevGtEncodeBound
import P.WittLinearExtension.TeichmullerFibres.GamSum
import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory_2.RevMeasurableSetTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms Matrix ArtinLSeries.WittLinearExtension ArtinLSeries.ProjectiveLineCones ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {X : SubfieldActSubgroupZModModulesData m Ω (weightInner p (gam U) (gam U))}
  {φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ) {ξ : SubmoduleZModCarrier W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

namespace RevPermApplyRevRevTheory_2

theorem encodeBoundGt : IsUniformLocal (fun ω α => encodeBound (p := p) (m := m) ι r α ω) := by
  have h := matrixZModZModGt (p := p) (m := m) (ι := ι) (1 : stableGLModPow p m) (r + 1)
  simpa [encodeBound, ResidueGeometry.column] using h

theorem coneEqGam_2 (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • ZeroFreeHalfPlane.Cone.coneInProof_2 n (gam U)) =
      gam_2 (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [gam_2, ZeroFreeHalfPlane.Cone.coneInProof_2, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

theorem antitoneConditionGt (k : Fin (r + 1) → ℕ) (n : ℕ) :
    AntitoneCondition n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

theorem coneGt_3 (k : Fin (r + 1) → ℕ) (n : ℕ) (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) :
    MeasurableConditionCondition n (fun i => k i • ZeroFreeHalfPlane.Cone.coneInProof_2 n (gam U)) := by
  rw [coneEqGam_2 k n U]
  exact MeasureTheoryBigOperatorsTheory.gam_7 (antitoneConditionGt _ _) hU hUI

theorem coneIdentity_82 (n k : ℕ) (a b : ℕ → ℝ → ℝ≥0) :
    ZeroFreeHalfPlane.Cone.cardEqT p n (k • a) b = (k : ℝ) * ZeroFreeHalfPlane.Cone.cardEqT p n a b := by
  unfold ZeroFreeHalfPlane.Cone.cardEqT
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold weightInner
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator, Pi.smul_apply, nsmul_eq_mul]
  split_ifs <;> push_cast <;> ring

theorem coneIdentity_90 (n : ℕ) (γ : ℝ → ℝ≥0) (a : FinSignTypeAttributeData r) :
    coneInProof_3 p n (submoduleInProof_86 r n γ) a = coneInProof_3 p n (coneInProof_6 r n γ) a + coneRev_3 p n (coneInProof_6 r n γ) a := by
  unfold coneRev_3 coneInProof_3
  rw [← Equiv.sum_comp Fin.revPerm (fun i => ZeroFreeHalfPlane.Cone.cardEqT p n (coneInProof_6 r n γ i) ((a ∘ Fin.rev) i)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := k.isLt
  have e : r - ((Fin.rev k : Fin (r + 1)) : ℕ) = (k : ℕ) := by
    rw [Fin.val_rev]
    omega
  simp only [Fin.revPerm_apply, Function.comp_apply, Fin.rev_rev, coneInProof_6, submoduleInProof_86, coneIdentity_82]
  rw [e, Nat.cast_sub (by omega : (k : ℕ) ≤ r)]
  ring

end RevPermApplyRevRevTheory_2

theorem coneRevGtEncodeBound_3 (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam)
    (hX : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N) (hc : AntitoneCondition (m + 1) c)
    (hfc : UnivFilterCondition_2 p (gam_2 c U)) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : AntitoneCondition (m + 1) y)
    (hfy : UnivFilterCondition_2 p (gam_2 y U)) (hgy : CastSuccSuccCondition_2 p (gam U) (gam_2 y U)) :
    ∃ w : W.M.F, coneRev_2 S (m + 1) (gam_2 y U) (fun ω α => encodeBound (m := m) ι r α ω) = (powBoundFinsuppSingle hφ (X := X) r).totalDegreeIffEval ⊞₂ w ∧
      (powBoundFinsuppSingle hφ (X := X) r).DifferentiableOnIccCondition w ∧
      coneInProof_3 p (m + 1) (gam_2 y U) (gam_2 c U) + conePairing (powBoundFinsuppSingle hφ (X := X) r).up (gamEncodeBound (U := U) (m := m) S ι c) ≤
        conePairing w (gamEncodeBound (U := U) (m := m) S ι c) := by
  classical
  set Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ (m + 1)) := fun ω α => encodeBound (p := p) (m := m) ι r α ω with spaceInProof_38
  obtain ⟨hsplit, edgeInProof_6⟩ := SumPiEquivProdPiMinLeMinRightTheory.coneRevGtEncodeBound S ι hφ hU hUI ok hX hy hfy
  have hfr := SumPiEquivProdPiMinLeMinRightTheory.coneRevGtEncodeBound_2 S ι hU hUI hy hfy hgy
  rw [hfr] at hsplit edgeInProof_6
  refine ⟨_, hsplit, edgeInProof_6, ?_⟩
  have hZImpl : IsUniformLocal Z := RevPermApplyRevRevTheory_2.encodeBoundGt ι
  have measurableSetInProof_34 : MeasurableSet U := hU.measurableSet
  have ha : MeasurableConditionCondition (m + 1) (gam_2 c U) := MeasureTheoryBigOperatorsTheory.gam_7 hc measurableSetInProof_34 hUI
  have submoduleMatrix_214 : MeasurableConditionCondition (m + 1) (gam_2 y U) := MeasureTheoryBigOperatorsTheory.gam_7 hy measurableSetInProof_34 hUI
  have hUT : MeasurableConditionCondition (m + 1) (coneInProof_6 r (m + 1) (gam U)) :=
    RevPermApplyRevRevTheory_2.coneGt_3 (fun i : Fin (r + 1) => r - (i : ℕ)) (m + 1) measurableSetInProof_34 hUI
  have hNormLeT_2 : MeasurableConditionCondition (m + 1) (submoduleInProof_86 r (m + 1) (gam U)) :=
    RevPermApplyRevRevTheory_2.coneGt_3 (fun _ : Fin (r + 1) => r) (m + 1) measurableSetInProof_34 hUI
  have hfU : UnivFilterCondition_2 p (coneInProof_6 r (m + 1) (gam U)) := by
    intro i j μ _
    simp only [coneInProof_6, Pi.smul_apply, Fin.val_succ, Fin.coe_castSucc]
    exact nsmul_le_nsmul_left zero_le (Nat.sub_le_sub_left (Nat.le_succ _) r)
  have hRev := RevPermApplyRevRevTheory.submoduleGtEncodeBound S ι hφ (r := r) hU hUI ok hX
  have hk := submoduleGtEncodeBound_2 S ι hφ hU hUI ok hX hc
  have hCone_12 := (hRev.sEqStep (gamEncodeBound (U := U) (m := m) S ι c)).1 hk.1
  have i1Impl := matrixBound (gamEncodeBound (U := U) (m := m) S ι c)
    (coneAevalIdentity S (m + 1) (gam_2 y U) Z 1 ⊞₂ coneAevalIdentity S (m + 1) (coneInProof_6 r (m + 1) (gam U)) Z 0)
    (FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.powBoundInProof_16 (-((r : ℤ) • finsuppSingle_17 r))).up)
  have i2Impl := matrixBound (gamEncodeBound (U := U) (m := m) S ι c) (coneAevalIdentity S (m + 1) (gam_2 y U) Z 1)
    (coneAevalIdentity S (m + 1) (coneInProof_6 r (m + 1) (gam U)) Z 0)
  have hLamIdentity : conePairing (coneAevalIdentity S (m + 1) (gam_2 y U) Z 1) (gamEncodeBound (U := U) (m := m) S ι c) =
      coneInProof_3 p (m + 1) (gam_2 y U) (gam_2 c U) := by
    have h := matrixIdentity_32 S submoduleMatrix_214 ha hZImpl (some 1)
    simpa [coneRev, gamEncodeBound] using h
  have hPowLeQ_3 : conePairing (coneAevalIdentity S (m + 1) (coneInProof_6 r (m + 1) (gam U)) Z 0) (gamEncodeBound (U := U) (m := m) S ι c) =
      coneRev_3 p (m + 1) (coneInProof_6 r (m + 1) (gam U)) (gam_2 c U) := by
    have h := matrixIdentity_401 S hUT ha hfU hfc hZImpl (u := some 1) (v := some 0)
      (by simp [SpecAlgebraicClosureCarrier.idealInclusion])
    simpa [coneRev, gamEncodeBound] using h
  have hVa : conePairing (coneAevalIdentity S (m + 1) (submoduleInProof_86 r (m + 1) (gam U)) Z 0) (gamEncodeBound (U := U) (m := m) S ι c) =
      coneInProof_3 p (m + 1) (submoduleInProof_86 r (m + 1) (gam U)) (gam_2 c U) := by
    have h0 := coneIdentity_7 S hNormLeT_2 (fun _ => rfl) hZImpl (some 0)
    have h1 := coneIdentity_7 S hNormLeT_2 (fun _ => rfl) hZImpl (some 1)
    have h := matrixIdentity_32 S hNormLeT_2 ha hZImpl (some 1)
    simp only [coneRev] at h0 h1 h
    rw [h0, ← h1]
    simpa [gamEncodeBound] using h
  have hgr := RevPermApplyRevRevTheory_2.coneIdentity_90 (p := p) (m + 1) (gam U) (gam_2 c U)
  have hupImpl := matrixInProof_509 S ι hφ hU hUI ok hX hc hfc
  rw [matrixIdentity] at hLamIdentity hPowLeQ_3 hVa
  rw [hupImpl, matrixIdentity]
  linarith

end ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory_2.RevMeasurableSetTheory

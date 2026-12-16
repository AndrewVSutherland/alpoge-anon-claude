module
public import P.WittLinearExtension.TeichmullerFibres.FibSubfieldOnePointTeichmullerData
public import P.WittLinearExtension.TeichmullerFibres.LamMin
public import P.WittLinearExtension.TeichmullerFibres.MatrixZMod
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import P.Framework.PrimePowerFiltrations.LiftingModels.OnePointZMod
import P.ResidueGeometry.FiltrationSystems.SubmoduleZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms Matrix ArtinLSeries.WittLinearExtension ArtinLSeries.ProjectiveLineCones

namespace LinearIndependentRowsOfIsUnitSmulTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {m r : ℕ} (ι : ℕ ↪ ℕ)

theorem indepIffMonoGt : IsUniformLocal fun ω (α : Fin (r + 1)) => encodeBound (p := p) (m := m) ι r α ω := by
  have h := matrixZModZModGt (ι := ι) (1 : stableGLModPow p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => isHomogeneousIdentity ι (ResidueGeometry.column (1 : stableGLModPow p m) l) ω) =
      fun ω α => encodeBound (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [encodeBound]
    rw [IsDenseAtTopTheory.finrankLeTotalDegree]
  rwa [e] at h

omit [NeZero p] in
theorem matrixInProof_691 (x : WittVectorSubfieldCarrier p) : OrthonormalCondition (matrixInProof_53 r x) := by
  have unit : IsUnit (WittVector.constantCoeff.mapMatrix (matrixInProof_53 r x)) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det, matrixEqOne_9, map_one]
    exact isUnit_one
  exact Matrix.linearIndependent_rows_of_isUnit unit

omit [NeZero p] in
theorem matrixIdentity_673 (v : ℤ) : (matrixInProof_53 r v).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) = matrixInProof_53 r (v : WittVectorSubfieldCarrier p) := by
  ext i l
  simp [matrixInProof_53, Matrix.map_apply]

omit [Fact p.Prime] [NeZero p] in
theorem aevalIdentityEqMatrix_3 {n : ℕ} (v : ℤ) (Z : Fin (r + 1) → ZMod (p ^ n)) (α : Fin (r + 1)) :
    aevalIdentity_6 (v : ZMod (p ^ n)) Z α = ∑ β, ((matrixInProof_53 r v α β : ℤ) : ZMod (p ^ n)) * Z β := by
  simp [aevalIdentity_6, Matrix.mulVec, dotProduct, matrixInProof_53]

omit [NeZero p] in
theorem wittVectorIdentity_104 (s : PrimeFieldClosure p) (v : ℤ) :
    (WittVector.teichmuller p s + ((v : ℤ) : WittVectorSubfieldCarrier p)).coeff 0 =
      (WittVector.teichmuller p (s + (v : PrimeFieldClosure p))).coeff 0 := by
  rw [WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
  congr 1
  exact map_intCast (WittVector.constantCoeff (p := p) (R := PrimeFieldClosure p)) v

omit [NeZero p] in
theorem subfieldIdentity_32 [DecidableEq (PrimeFieldClosure p)] (v s : PrimeFieldClosure p) :
    subfieldInProof_39 v • (s : OnePoint (PrimeFieldClosure p)) = ((s + v : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  rw [OnePoint.smul_some_eq_ite]
  simp [subfieldInProof_39, Matrix.GeneralLinearGroup.mkOfDetNeZero]

end LinearIndependentRowsOfIsUnitSmulTheory

open LinearIndependentRowsOfIsUnitSmulTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {X : SubfieldActSubgroupZModModulesData m Ω (weightInner p (gam U) (gam U))}
  {φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ) {ξ : SubmoduleZModCarrier W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

open Classical in
theorem locEncodeBound (hic : CastSuccSuccCondition p (gam_2 c U)) (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) (hξ : LamGamCondition S U lam m ξ)
    (hX : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N) (hc : AntitoneCondition (m + 1) c)
    {η : MonotoneCharZeroCondition p W.M} (hη : FibSubfieldOnePointTeichmullerData S ι hφ (X := X) (U := U) ξ c η) {g : mixedRenamingGroup} {v : ℤ}
    (hg : moveVar g (fun ω α => encodeBound (m := m) ι r α ω) = fun ω => aevalIdentity_6 (v : ZMod (p ^ (m + 1))) ((fun ω α => encodeBound (m := m) ι r α ω) ω)) :
    submonoidEnd.hom (W.act.hom g) (W.rank_act g Unit) η = submonoidEnd.algebraMapInProof_7 (subfieldInProof_39 (v : PrimeFieldClosure p)) η := by
  have hunif := indepIffMonoGt (p := p) (m := m) (r := r) ι
  have e : (fun ω α => ∑ β, ((matrixInProof_53 r v α β : ℤ) : ZMod (p ^ (m + 1))) * encodeBound (m := m) ι r β ω) =
      fun ω => aevalIdentity_6 (v : ZMod (p ^ (m + 1))) (fun α => encodeBound (m := m) ι r α ω) := by
    funext ω α
    rw [aevalIdentityEqMatrix_3]
  have hU2Impl : IsUniformLocal fun ω α => ∑ β, ((matrixInProof_53 r v α β : ℤ) : ZMod (p ^ (m + 1))) * encodeBound (m := m) ι r β ω := by
    rw [e]
    exact PrimeCharPCondition_5.aevalIdentityGt hunif _
  have hL : (fun α => moveVar g (encodeBound (m := m) ι r α)) =
      fun α ω => ∑ β, ((matrixInProof_53 r v α β : ℤ) : ZMod (p ^ (m + 1))) * encodeBound (m := m) ι r β ω := by
    funext α ω
    have h1 := congrFun (congrFun hg ω) α
    exact h1.trans (congrFun (congrFun e ω) α).symm
  have key : ∀ s : PrimeFieldClosure p, s ≠ 0 → s ≠ 1 → s + (v : PrimeFieldClosure p) ≠ 0 → s + (v : PrimeFieldClosure p) ≠ 1 →
      (submonoidEnd.hom (W.act.hom g) (W.rank_act g Unit) η).ringHomBound (s : OnePoint (PrimeFieldClosure p)) =
        (submonoidEnd.algebraMapInProof_7 (subfieldInProof_39 (v : PrimeFieldClosure p)) η).ringHomBound (s : OnePoint (PrimeFieldClosure p)) := by
    intro s h0 h1 h0Impl h1Impl
    rw [submonoidEnd.appIdentity_5, submonoidEnd.algebraMapEqAdd, subfieldIdentity_32]
    have e1 := hη.fib (Units.mk0 s h0) h1
    have e2 := hη.fib (Units.mk0 (s + (v : PrimeFieldClosure p)) h0Impl) h1Impl
    simp only [Units.val_mk0] at e1 e2
    rw [e1, e2]
    change g • ξ (encodeBound ι r) (matrixInProof_53 r (WittVector.teichmuller p s)) (evalEqZero_2 (m + 1) c) = _
    rw [hξ.2.zMod_5 _ _ _ _ hunif (matrixInProof_691 _), hL,
      hξ.2.pull (encodeBound ι r) (matrixInProof_53 r v) (matrixInProof_53 r (WittVector.teichmuller p s)) _ hunif hU2Impl (matrixInProof_691 _),
      matrixIdentity_673, matrixIdentity_46]
    exact matrixIdentity_349 S hU hUI ok hξ hc hic hunif (wittVectorIdentity_104 s v)
  haveI : Infinite (OnePoint (PrimeFieldClosure p)) := Infinite.of_injective _ OnePoint.coe_injective
  set hAlgebraMapEqIsLocalization := submonoidEnd.hom (W.act.hom g) (W.rank_act g Unit) η with hValueEqZero_25
  set finiteIndexInProof_36 := submonoidEnd.algebraMapInProof_7 (subfieldInProof_39 (v : PrimeFieldClosure p)) η with coreInProof_98
  have logHeightLeFinrank : ∀ᶠ s in Filter.cofinite, hAlgebraMapEqIsLocalization.ringHomBound s = finiteIndexInProof_36.ringHomBound s := by
    rw [Filter.eventually_cofinite]
    refine (Set.toFinite ({OnePoint.infty, ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)),
      ((-(v : PrimeFieldClosure p) : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ((1 - (v : PrimeFieldClosure p) : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))} :
        Set (OnePoint (PrimeFieldClosure p)))).subset ?_
    intro s hs
    induction s using OnePoint.rec with
    | infty => simp
    | coe t =>
      by_contra hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
      obtain ⟨-, n0, n1, n2Impl, toNNRealSubmodule⟩ := hmem
      refine hs (key t (fun h => n0 (by rw [h])) (fun h => n1 (by rw [h])) (fun h => n2Impl ?_) (fun h => toNNRealSubmodule ?_))
      · rw [eq_neg_of_add_eq_zero_left h]
      · rw [eq_sub_of_add_eq h]
  have h11Impl : conePairing hAlgebraMapEqIsLocalization finiteIndexInProof_36 = conePairing hAlgebraMapEqIsLocalization hAlgebraMapEqIsLocalization :=
    tendsto_nhds_unique (submonoidEnd.tendstoGtMatrix (ξ := hAlgebraMapEqIsLocalization) (η := finiteIndexInProof_36))
      ((submonoidEnd.tendstoGtMatrix (ξ := hAlgebraMapEqIsLocalization) (η := hAlgebraMapEqIsLocalization)).congr' (logHeightLeFinrank.mono fun s hs => by
        show conePairing (hAlgebraMapEqIsLocalization.ringHomBound s) (hAlgebraMapEqIsLocalization.ringHomBound s) = conePairing (hAlgebraMapEqIsLocalization.ringHomBound s) (finiteIndexInProof_36.ringHomBound s)
        rw [hs]))
  have memComplSingletonIff_2 : conePairing hAlgebraMapEqIsLocalization finiteIndexInProof_36 = conePairing finiteIndexInProof_36 finiteIndexInProof_36 :=
    tendsto_nhds_unique (submonoidEnd.tendstoGtMatrix (ξ := hAlgebraMapEqIsLocalization) (η := finiteIndexInProof_36))
      ((submonoidEnd.tendstoGtMatrix (ξ := finiteIndexInProof_36) (η := finiteIndexInProof_36)).congr' (logHeightLeFinrank.mono fun s hs => by
        show conePairing (finiteIndexInProof_36.ringHomBound s) (finiteIndexInProof_36.ringHomBound s) = conePairing (hAlgebraMapEqIsLocalization.ringHomBound s) (finiteIndexInProof_36.ringHomBound s)
        rw [hs]))
  have hd : dist hAlgebraMapEqIsLocalization finiteIndexInProof_36 ^ 2 = 0 := by
    rw [integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow]
    linarith
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hd)

end ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory

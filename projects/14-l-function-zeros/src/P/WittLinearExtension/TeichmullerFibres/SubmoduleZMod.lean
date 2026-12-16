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

namespace LinearIndependentRowsOfIsUnitNegTheory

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

end LinearIndependentRowsOfIsUnitNegTheory

open LinearIndependentRowsOfIsUnitNegTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {X : SubfieldActSubgroupZModModulesData m Ω (weightInner p (gam U) (gam U))}
  {φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ) {ξ : SubmoduleZModCarrier W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

open Classical in
theorem submoduleZMod_98 (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) (hξ : LamGamCondition S U lam m ξ)
    (hX : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N)
    {a a' : Fin (r + 1) → ℕ → ℝ≥0} (ha : AntitoneCondition (m + 1) a) (ha' : AntitoneCondition (m + 1) a') (gam_16 : CastSuccSuccCondition p (gam_2 a' U))
    {η η' : MonotoneCharZeroCondition p W.M} (hη : FibSubfieldOnePointTeichmullerData S ι hφ (X := X) (U := U) ξ a η)
    (existsCongr : FibSubfieldOnePointTeichmullerData S ι hφ (X := X) (U := U) ξ a' η')
    {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ (m + 1))} (hZImpl : IsUniformLocal Z) {g g' : mixedRenamingGroup} {v₀ zMod_277 : ℤ}
    (hg : moveVar g (fun ω α => encodeBound (m := m) ι r α ω) = fun ω => aevalIdentity_6 (v₀ : ZMod (p ^ (m + 1))) (Z ω))
    (hg' : moveVar g' (fun ω α => encodeBound (m := m) ι r α ω) = fun ω => aevalIdentity_6 (zMod_277 : ZMod (p ^ (m + 1))) (Z ω)) :
    conePairing (submonoidEnd.algebraMapInProof_7 (subfieldInProof_39 (-(v₀ : PrimeFieldClosure p))) (submonoidEnd.hom (W.act.hom g) (W.rank_act g Unit) η))
             (submonoidEnd.algebraMapInProof_7 (subfieldInProof_39 (-(zMod_277 : PrimeFieldClosure p))) (submonoidEnd.hom (W.act.hom g') (W.rank_act g' Unit) η')) =
      coneInProof_3 p (m + 1) (gam_2 a U) (gam_2 a' U) := by
  have hunif := LinearIndependentRowsOfIsUnitNegTheory.indepIffMonoGt (p := p) (m := m) (r := r) ι
  have hZ' : IsUniformLocal fun ω α => (fun (α : Fin (r + 1)) ω => Z ω α) α ω := hZImpl
  have hU2Impl : ∀ v : ℤ, IsUniformLocal fun ω α => ∑ β, ((matrixInProof_53 r v α β : ℤ) : ZMod (p ^ (m + 1))) *
      (fun (α : Fin (r + 1)) ω => Z ω α) β ω := by
    intro v
    have e : (fun ω α => ∑ β, ((matrixInProof_53 r v α β : ℤ) : ZMod (p ^ (m + 1))) *
        (fun (α : Fin (r + 1)) ω => Z ω α) β ω) = fun ω => aevalIdentity_6 (v : ZMod (p ^ (m + 1))) (Z ω) := by
      funext ω α
      exact (LinearIndependentRowsOfIsUnitNegTheory.aevalIdentityEqMatrix_3 v (Z ω) α).symm
    rw [e]
    exact PrimeCharPCondition_5.aevalIdentityGt hZImpl _
  have key : ∀ {b : Fin (r + 1) → ℕ → ℝ≥0} {ζ : MonotoneCharZeroCondition p W.M}, FibSubfieldOnePointTeichmullerData S ι hφ (X := X) (U := U) ξ b ζ →
      ∀ {k : mixedRenamingGroup} {v : ℤ}, moveVar k (fun ω α => encodeBound (m := m) ι r α ω) =
        (fun ω => aevalIdentity_6 (v : ZMod (p ^ (m + 1))) (Z ω)) →
      ∀ t : PrimeFieldClosure p, t + -(v : PrimeFieldClosure p) ≠ 0 → t + -(v : PrimeFieldClosure p) ≠ 1 →
      (submonoidEnd.algebraMapInProof_7 (subfieldInProof_39 (-(v : PrimeFieldClosure p))) (submonoidEnd.hom (W.act.hom k) (W.rank_act k Unit) ζ)).ringHomBound (t : OnePoint (PrimeFieldClosure p)) =
        ξ (fun (α : Fin (r + 1)) ω => Z ω α)
          (matrixInProof_53 r (WittVector.teichmuller p (t + -(v : PrimeFieldClosure p)) + ((v : ℤ) : WittVectorSubfieldCarrier p))) (evalEqZero_2 (m + 1) b) := by
    intro b ζ hζ k v hk t hne0 hne1
    have hL : (fun α => moveVar k (encodeBound (m := m) ι r α)) =
        fun α ω => ∑ β, ((matrixInProof_53 r v α β : ℤ) : ZMod (p ^ (m + 1))) * (fun (α : Fin (r + 1)) ω => Z ω α) β ω := by
      funext α ω
      have h1 := congrFun (congrFun hk ω) α
      exact h1.trans (LinearIndependentRowsOfIsUnitNegTheory.aevalIdentityEqMatrix_3 v (Z ω) α)
    rw [submonoidEnd.algebraMapEqAdd, LinearIndependentRowsOfIsUnitNegTheory.subfieldIdentity_32, submonoidEnd.appIdentity_5]
    have e1 := hζ.fib (Units.mk0 (t + -(v : PrimeFieldClosure p)) hne0) hne1
    simp only [Units.val_mk0] at e1
    rw [e1]
    change k • ξ (encodeBound ι r) (matrixInProof_53 r (WittVector.teichmuller p (t + -(v : PrimeFieldClosure p)))) (evalEqZero_2 (m + 1) b) = _
    rw [hξ.2.zMod_5 _ _ _ _ hunif (LinearIndependentRowsOfIsUnitNegTheory.matrixInProof_691 _), hL,
      hξ.2.pull (fun (α : Fin (r + 1)) ω => Z ω α) (matrixInProof_53 r v)
        (matrixInProof_53 r (WittVector.teichmuller p (t + -(v : PrimeFieldClosure p)))) _ hZ' (hU2Impl v) (LinearIndependentRowsOfIsUnitNegTheory.matrixInProof_691 _),
      LinearIndependentRowsOfIsUnitNegTheory.matrixIdentity_673, matrixIdentity_46]
  haveI : Infinite (OnePoint (PrimeFieldClosure p)) := Infinite.of_injective _ OnePoint.coe_injective
  have logHeightLeFinrank : ∀ᶠ s in Filter.cofinite,
      conePairing ((submonoidEnd.algebraMapInProof_7 (subfieldInProof_39 (-(v₀ : PrimeFieldClosure p))) (submonoidEnd.hom (W.act.hom g) (W.rank_act g Unit) η)).ringHomBound s)
        ((submonoidEnd.algebraMapInProof_7 (subfieldInProof_39 (-(zMod_277 : PrimeFieldClosure p))) (submonoidEnd.hom (W.act.hom g') (W.rank_act g' Unit) η')).ringHomBound s) =
      coneInProof_3 p (m + 1) (gam_2 a U) (gam_2 a' U) := by
    rw [Filter.eventually_cofinite]
    refine (Set.toFinite ({OnePoint.infty, ((v₀ : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)),
      (((v₀ : PrimeFieldClosure p) + 1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ((zMod_277 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)),
      (((zMod_277 : PrimeFieldClosure p) + 1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))} : Set (OnePoint (PrimeFieldClosure p)))).subset ?_
    intro s hs
    induction s using OnePoint.rec with
    | infty => simp
    | coe t =>
      by_contra hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
      obtain ⟨-, n0, n1, n2Impl, toNNRealSubmodule⟩ := hmem
      apply hs
      have a0 : t + -(v₀ : PrimeFieldClosure p) ≠ 0 := fun h => n0 (by rw [show t = (v₀ : PrimeFieldClosure p) by linear_combination h])
      have a1 : t + -(v₀ : PrimeFieldClosure p) ≠ 1 := fun h => n1 (by rw [show t = (v₀ : PrimeFieldClosure p) + 1 by linear_combination h])
      have b0Impl : t + -(zMod_277 : PrimeFieldClosure p) ≠ 0 := fun h => n2Impl (by rw [show t = (zMod_277 : PrimeFieldClosure p) by linear_combination h])
      have b1Impl : t + -(zMod_277 : PrimeFieldClosure p) ≠ 1 := fun h => toNNRealSubmodule (by rw [show t = (zMod_277 : PrimeFieldClosure p) + 1 by linear_combination h])
      have hx : (WittVector.teichmuller p (t + -(zMod_277 : PrimeFieldClosure p)) + ((zMod_277 : ℤ) : WittVectorSubfieldCarrier p)).coeff 0 =
          (WittVector.teichmuller p (t + -(v₀ : PrimeFieldClosure p)) + ((v₀ : ℤ) : WittVectorSubfieldCarrier p)).coeff 0 := by
        rw [LinearIndependentRowsOfIsUnitNegTheory.wittVectorIdentity_104, LinearIndependentRowsOfIsUnitNegTheory.wittVectorIdentity_104, neg_add_cancel_right, neg_add_cancel_right]
      rw [key hη hg t a0 a1, key existsCongr hg' t b0Impl b1Impl, matrixIdentity_349 S hU hUI ok hξ ha' gam_16 hZ' hx]
      exact matrixEqCone_2 S hU hUI ok hξ ha ha' hZ' _
  refine tendsto_nhds_unique (submonoidEnd.tendstoGtMatrix _ _) ?_
  exact tendsto_const_nhds.congr' (logHeightLeFinrank.mono fun s hs => hs.symm)

end ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory

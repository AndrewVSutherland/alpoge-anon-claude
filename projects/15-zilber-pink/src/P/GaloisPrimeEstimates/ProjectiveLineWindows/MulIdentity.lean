module

public import P.GaloisPrimeEstimates.ProjectiveLineWindows.TowerConstants
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.TendstoNhdsUniqueHEGt

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsUniformLocal
export _root_.ArithmeticProofFramework.ResidueGeometry.IsUniformLocal (rangeIdentity)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsUniformLocal
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (singleLeSumZeroLeEq sumBound_5)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

section AevalIdentityDenseConditionCondition
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p] {k : ℕ} {c : Fin k → ℤ}

open Classical in
private def rangeBound (K : Type) [Field K] (c : Fin k → ℤ) : Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i : K) : OnePoint K)
open Classical in
private def onePointInfinite (c : Fin k → ℤ) (z : Fin k → M.F) (v : OnePoint K) : M.F :=
  if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0
private theorem rangeBoundIdentity_5 (z : Fin k → M.F) (s : ℤ) :
    hZImpl p c z s = frobeniusLimit p (rangeBound K c) (onePointInfinite c z) ((s : K) : OnePoint K) := rfl

omit [Infinite K] in
private theorem rangeBoundIffOnePoint {v : OnePoint K} :
    v ∈ rangeBound K c ↔ ∃ i, ((c i : K) : OnePoint K) = v := by simp [rangeBound]
variable (hc : Function.Injective fun i => (c i : K))
include hc
omit [Infinite K] in
private theorem onePointIdentity_32 (z : Fin k → M.F) (i : Fin k) :
    onePointInfinite c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ j, ((c j : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [onePointInfinite, dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg z (hc (OnePoint.coe_injective h.choose_spec))
omit [Infinite K] in
open Classical in
private theorem coeffEqRange {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ rangeBound K c, f v = ∑ i, f ((c i : K) : OnePoint K) :=
  Finset.sum_image fun _ _ _ _ h => hc (OnePoint.coe_injective h)
private theorem rangeBoundIdentity_6 {z : Fin k → M.F} {w : OnePoint K → M.F}
    (h : ∀ i, w ((c i : K) : OnePoint K) = z i) (s : ℤ) :
    hZImpl p c z s = frobeniusLimit p (rangeBound K c) w ((s : K) : OnePoint K) :=
  (rangeBoundIdentity_5 p z s).trans <| rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => by
    obtain ⟨i, rfl⟩ := rangeBoundIffOnePoint.1 hvImpl
    rw [onePointIdentity_32 hc, h]

theorem distBound_19 (z z' : Fin k → M.F) (s : ℤ) :
    dist (hZImpl p c z s) (hZImpl p c z' s) ≤ ∑ v, dist (z v) (z' v) := by
  rw [rangeBoundIdentity_5 p z s, rangeBoundIdentity_5 p z' s]
  exact (distBound_8 p _ _ _ _).trans_eq (by simp only [coeffEqRange hc, onePointIdentity_32 hc])

theorem sumBound_9 (z : Fin k → M.F) (s : ℤ) : radius (hZImpl p c z s) ≤ ∑ v, radius (z v) := by
  rw [rangeBoundIdentity_5 p z s]
  exact (sumBound_5 p _ _ _).trans_eq (by simp only [coeffEqRange hc, onePointIdentity_32 hc])

theorem appInProof {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ S : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit S) = FiniteMassSubmoduleSystem.rank S) (z : Fin k → M.F)
    (s : ℤ) : hZImpl p c (fun v => FiniteMassSubmoduleSystem.mapFiltration φ hφ (z v)) s = FiniteMassSubmoduleSystem.mapFiltration φ hφ (hZImpl p c z s) := by
  rw [rangeBoundIdentity_5 p z s, ← appRangeCondition]
  exact rangeBoundIdentity_6 p hc (fun i => congrArg (FiniteMassSubmoduleSystem.mapFiltration φ hφ) (onePointIdentity_32 hc z i)) s

theorem rangeBoundOnePointEq (hM : M.mass = 1) (D : BinaryForms.Data M k)
    (hg : ∀ v, D.g v = BinaryForms.toZeroMatrix ((c v : K) : OnePoint K)) (s : ℤ) :
    hZImpl p c D.z s = (D.h hM).fiber ((s : K), 1) :=
  singleLeSumZeroLeEq p _ _ _ D (fun i => ((c i : K) : OnePoint K)) (fun _ => rangeBoundIffOnePoint)
    (fun v => by simp [BinaryForms.Data.natDegreeNeEval, hg v, BinaryForms.toZeroMatrix, BinaryForms.homogeneousCoords]) fun v => (onePointIdentity_32 hc _ v).symm

theorem mulIdentity_245 {a a' : M.F} (h : L2Filtration.IsOpposite a a') {y : Fin k → M.F} (hy : ∀ v, L2Filtration.PairingsCancelOnSteps a a' (y v))
    (α : ℝ≥0) (s : ℤ) :
    hZImpl p c (fun v => y v ⊞₂ α • a) s = hZImpl p c y s ⊞₂ ((k : ℝ≥0) * α) • a := by
  have hk : ∀ v ∈ rangeBound K c, L2Filtration.PairingsCancelOnSteps a a' (onePointInfinite c y v) := fun v hvImpl => by
    obtain ⟨i, rfl⟩ := rangeBoundIffOnePoint.1 hvImpl
    rw [onePointIdentity_32 hc]; exact hy i
  refine (rangeBoundIdentity_6 p hc (w := fun v => onePointInfinite c y v ⊞₂ α • a) (fun i => by rw [onePointIdentity_32 hc])
    s).trans ((sumIdentity_6 p _ _ _ h hk fun _ => α).trans ?_)
  rw [coeffEqRange hc, ← rangeBoundIdentity_5]; simp

end AevalIdentityDenseConditionCondition

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Γ Δ : Type}
theorem appActGt {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p))) (g : mixedRenamingGroup)
    (z : Fin k → W.M.F) (s : ℤ) : g • hZImpl p c z s = hZImpl p c (fun v => g • z v) s :=
  (appInProof p hc (W.act.hom g) (W.rank_act g Unit) z s).symm

theorem injectiveAlgebraicClosure {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p))) {Z : MixedSampleSpace → Γ}
    {z : Fin k → W.M.F} (hz : ∀ v, IsFixedByStabilizer Z (z v)) (s : ℤ) : IsFixedByStabilizer Z (hZImpl p c z s) :=
  fun g hg => (appActGt hc g z s).trans (congrArg (hZImpl p c · s) (funext fun v => hz v g hg))

theorem injectiveGtAlgebraicClosure (hp : 7 ≤ p) :
    Function.Injective fun i => ((toNNRealSubmodule i : ℤ) : AlgebraicClosure (ZMod p)) := by
  intro i j h
  have hd := Int.natAbs_dvd_natAbs.2 ((CharP.intCast_eq_intCast _ p).1 h).dvd
  fin_cases i <;> fin_cases j <;> simp [toNNRealSubmodule] at hd ⊢ <;>
    (try have := Nat.le_of_dvd (by omega) hd) <;> omega

variable [W.IsDense]
theorem mulIdentity_104 [Fintype Γ] {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p))) {E : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ}
    (hE : IsUniformLocal E) (hi : Indep E Z) {y : Fin k → W.M.F} (hy : ∀ v, IsFixedByStabilizer Z (y v)) (α : ℝ≥0) (s : ℤ) :
    hZImpl p c (fun v => α • entropyFiltration W E ⊞₂ y v) s = ((k : ℝ≥0) * α) • entropyFiltration W E ⊞₂ hZImpl p c y s := by
  obtain ⟨B, hB, hBZ⟩ := IsUniformLocal.rangeIdentity hE hi
  have hk : ∀ v, L2Filtration.PairingsCancelOnSteps (B.top W) (B.existsCharZeroIsAlgClosed W) (y v) := fun v => FamElimInrDepNilData.lamInProof_4 ((hy v).existsMvPolynomialAeval hBZ)
  have hswap : (fun v => α • entropyFiltration W E ⊞₂ y v) = fun v => y v ⊞₂ α • B.top W :=
    funext fun v => by rw [hB.top, boxMidIdentityEq]
  rw [hswap, boxMidIdentityEq _ (hZImpl p c y s), ← hB.top]; exact mulIdentity_245 p hc B.topInProof hk α s

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry

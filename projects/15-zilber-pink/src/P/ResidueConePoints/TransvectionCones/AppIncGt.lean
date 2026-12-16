module
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.RenamingSubgroup
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.TowerConstants
import P.GaloisPrimeEstimates.ProjectiveLineWindows.MulIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

section Field
variable {K : Type} [Field K] {W : GaussianGeometry K} (c : Core W)

theorem succGt_2 (u : ℕ → c.W'.M.F) (N : ℕ) :
    c.evalEqZero_2 (ResidueGeometry.succBoxMem u N) = ResidueGeometry.succBoxMem (fun i => c.evalEqZero_2 (u i)) N := by
  induction N with
  | zero => exact c.valueEqZero_31
  | succ n ih =>
    show c.evalEqZero_2 (ResidueGeometry.succBoxMem u n ⊞₂ u n) = ResidueGeometry.succBoxMem (fun i => c.evalEqZero_2 (u i)) n ⊞₂ c.evalEqZero_2 (u n)
    rw [c.coneIdentityMatrixEq, ih]

theorem foldrIdentity_2 {σ : Type} (l : List σ) (u : σ → c.W'.M.F) :
    c.evalEqZero_2 ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => c.evalEqZero_2 (u i)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => exact c.valueEqZero_31
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [c.coneIdentityMatrixEq, ih]

theorem unfoldSuccGtGt (u : ℕ → c.W'.M.F) (N : ℕ) : c.evalEqZero_2 (ResidueGeometry.spanToList u N) = spanToList (fun i => c.evalEqZero_2 (u i)) N := by
  unfold ResidueGeometry.spanToList
  rw [c.isometryDistEqEq, succGt_2]

theorem spanIdentity_10 {σ : Type} (s : Finset σ) (u : σ → c.W'.M.F) : c.evalEqZero_2 (boxSum s u) = boxSum s fun i => c.evalEqZero_2 (u i) := foldrIdentity_2 c s.toList u

theorem liftIdentity_24 {S : Subgroup mixedRenamingGroup} {N : ℕ} (θ : Fin N → S) (u : c.W'.M.F) (i : ℕ) :
    c.evalEqZero_2 (Lift.liftInProof_7 θ u i) = Lift.liftInProof_7 θ (c.evalEqZero_2 u) i := by
  unfold Lift.liftInProof_7
  by_cases h : i < N <;> simp [h, c.submoduleLocEq]

theorem liftIdentity_28 (S : Subgroup mixedRenamingGroup) [Finite S] (u : c.W'.M.F) : c.evalEqZero_2 (Lift.projInProof S u) = Lift.projInProof S (c.evalEqZero_2 u) := by
  haveI : Fintype S := Fintype.ofFinite S
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * radius u ^ 2 / ε ^ 2)
  have inlInr : 0 < N := by
    have : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    exact_mod_cast this
  have h1 := Lift.distLePow S (u := u) (R := radius u) le_rfl inlInr
  have h2 := Lift.distLePow S (u := c.evalEqZero_2 u) (R := radius u) (le_of_eq (c.isometryDistEqEq_2 u u).2) inlInr
  have h3 := add_le_add h1 h2
  rw [← Finset.expect_add_distrib] at h3
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty h3
  have hm : c.evalEqZero_2 (ResidueGeometry.spanToList (Lift.liftInProof_7 θ u) N) = ResidueGeometry.spanToList (Lift.liftInProof_7 θ (c.evalEqZero_2 u)) N := by
    rw [unfoldSuccGtGt]
    congr 1
    funext i
    exact liftIdentity_24 c θ u i
  have hd : dist (c.evalEqZero_2 (Lift.projInProof S u)) (Lift.projInProof S (c.evalEqZero_2 u)) ≤
      dist (ResidueGeometry.spanToList (Lift.liftInProof_7 θ u) N) (Lift.projInProof S u) +
        dist (ResidueGeometry.spanToList (Lift.liftInProof_7 θ (c.evalEqZero_2 u)) N) (Lift.projInProof S (c.evalEqZero_2 u)) := by
    calc _ ≤ dist (c.evalEqZero_2 (Lift.projInProof S u)) (c.evalEqZero_2 (ResidueGeometry.spanToList (Lift.liftInProof_7 θ u) N)) +
          dist (c.evalEqZero_2 (ResidueGeometry.spanToList (Lift.liftInProof_7 θ u) N)) (Lift.projInProof S (c.evalEqZero_2 u)) := dist_triangle _ _ _
      _ = _ := by rw [c.isometryInProof.dist_eq, dist_comm, hm]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast inlInr
  have hb : 4 * radius u ^ 2 / N < ε ^ 2 := by
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ (by positivity)] at hN
    linarith
  have e : 4 * radius u ^ 2 / N = 2 * (radius u ^ 2 / N + radius u ^ 2 / N) := by ring
  set a := dist (ResidueGeometry.spanToList (Lift.liftInProof_7 θ u) N) (Lift.projInProof S u)
  set b := dist (ResidueGeometry.spanToList (Lift.liftInProof_7 θ (c.evalEqZero_2 u)) N) (Lift.projInProof S (c.evalEqZero_2 u))
  have ha : 0 ≤ a := dist_nonneg
  have hb' : 0 ≤ b := dist_nonneg
  have hab : a ^ 2 + b ^ 2 ≤ radius u ^ 2 / N + radius u ^ 2 / N := hθ
  have hsq : (a + b) ^ 2 < ε ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hle : a + b ≤ ε := by nlinarith
  linarith

theorem eqOfForallDistLeLiftEq {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) (u : c.W'.M.F) : c.evalEqZero_2 (projFixedByStabilizer Z u) = projFixedByStabilizer Z (c.evalEqZero_2 u) := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨I, h1, h2⟩ :=
    ((Lift.distBound_27 hZImpl u (half_pos hε)).and (Lift.distBound_27 hZImpl (c.evalEqZero_2 u) (half_pos hε))).exists
  haveI := Lift.subgroupInProof_26 Z I
  calc dist (c.evalEqZero_2 (projFixedByStabilizer Z u)) (projFixedByStabilizer Z (c.evalEqZero_2 u))
      ≤ dist (c.evalEqZero_2 (projFixedByStabilizer Z u)) (c.evalEqZero_2 (Lift.projInProof (Lift.subgroupInProof_23 Z I) u)) +
          dist (c.evalEqZero_2 (Lift.projInProof (Lift.subgroupInProof_23 Z I) u)) (projFixedByStabilizer Z (c.evalEqZero_2 u)) := dist_triangle _ _ _
    _ = dist (Lift.projInProof (Lift.subgroupInProof_23 Z I) u) (projFixedByStabilizer Z u) +
          dist (Lift.projInProof (Lift.subgroupInProof_23 Z I) (c.evalEqZero_2 u)) (projFixedByStabilizer Z (c.evalEqZero_2 u)) := by
        rw [c.isometryInProof.dist_eq, dist_comm, liftIdentity_28]
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := by ring

theorem polynomialIffIdentity_5 (u : c.W'.M.F) : c.evalEqZero_2 (polynomialIff u) = polynomialIff (c.evalEqZero_2 u) := by
  have hZImpl : Loc (fun _ : MixedSampleSpace => ()) := ⟨∅, fun _ _ _ => rfl⟩
  rw [← polynomialIffIdentity_2 () u, ← polynomialIffIdentity_2 () (c.evalEqZero_2 u)]
  exact eqOfForallDistLeLiftEq c hZImpl u

theorem submoduleIdentity_10 (I : Finset MixedAlphabetIndex) : c.evalEqZero_2 (negCoordinateFiltration c.W' I) = negCoordinateFiltration W I := by
  show FiniteMassSubmoduleSystem.mapFiltration c.φ (c.logLeNatAbs Unit) (c.W'.F (PartitionPath.negativeStep ⊤ I)) = W.F (PartitionPath.negativeStep ⊤ I)
  exact c.F _ (submoduleCondition I)

end Field

section Char
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} (c : Core W)

theorem appIncGt {k : ℕ} (e : Fin k → ℤ) (he : Function.Injective fun i => (e i : AlgebraicClosure (ZMod p)))
    (z : Fin k → c.W'.M.F) (s : ℤ) : c.evalEqZero_2 (hZImpl p e z s) = hZImpl p e (fun v => c.evalEqZero_2 (z v)) s := (appInProof p he c.φ (c.logLeNatAbs Unit) z s).symm

end Char

end ZeroFreeHalfPlane

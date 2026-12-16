module

public import P.Framework.PointHyperplaneModels.CellDecompositions.TilesLex
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OnePointStep

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
open RadialMetricAction BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {I : Type} [Fintype I]

theorem SubalgebraEndIdemSupportIdentityData_3.subCardBound_2 (F : SubalgebraEndIdemSupportIdentityData_3 M I) {x h w₀ w w' c' : I → ℤ} {Y : M.Sub Unit}
    (hY : F.finrankIdentityLowRange h Y) {s : Finset ℤ}
    (hs : ∀ k, (-x) k ∈ s) (hc' : ∀ k l, x k = x l → (c' k ≤ c' l ↔ w' k ≤ w' l))
    {B B₀ : Set I}
    (H : ∀ k ∉ B, ∀ l, h l = h k → w' l ≤ w' k → w l ≤ w k)
    (H₀ : ∀ k ∉ B₀, ∀ l, h l = h k → w l ≤ w k → w₀ l ≤ w₀ k) :
    RealValuedLattice.rankDistance (F.grImpl (-x) (F.grImpl w' Y)) (F.grImpl c' (F.grImpl (-x) (F.grImpl w Y))) ≤ 4 * val (F.E B) +
      2 * (subCard (fun n => F.E {k | n ≤ (-x) k}) s (F.grImpl (-x) (F.grImpl w' Y)) -
        subCard (fun n => F.E {k | n ≤ (-x) k}) s (F.grImpl (-x) (F.grImpl w₀ Y)) +
        s.card * (4 * val (F.E B)) + s.card * (4 * val (F.E B₀))) := by
  rw [SubalgebraEndIdemSupportIdentityData_3.tBoundHzEq (F.tBoundComap x _) hc']
  rw [F.subCardIdentity, F.subCardIdentity]
  refine (RealValuedLattice.relBound_4 _ (F.grImpl (-x) (F.grImpl w' (F.grImpl w Y))) _).trans ?_
  have isOpenMemTarget := SubalgebraEndIdemSupportIdentityData_3.mulBoundInProof_95 hY H
  have r := subCardLeCard (fun n => F.E {k | n ≤ (-x) k}) s
  linarith [(F.subBoundSubLe (-x) _ _).trans ((RealValuedLattice.supCommInfCommEq _ _).trans_le isOpenMemTarget),
    F.subCardBound_3 _ w' (F.grImpl w Y) _ hs,
    r (F.grImpl w' (F.grImpl w Y)) (F.grImpl w' Y), r (F.grImpl w (F.grImpl w₀ Y)) (F.grImpl w Y),
    mul_le_mul_of_nonneg_left isOpenMemTarget s.card.cast_nonneg,
    mul_le_mul_of_nonneg_left (SubalgebraEndIdemSupportIdentityData_3.mulBoundInProof_95 hY H₀) s.card.cast_nonneg,
    F.subCardBound w (F.grImpl w₀ Y) s fun n => {k | n ≤ (-x) k}]
variable (K) (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
def powPosOut_4 (i : ℕ) : Frobenius K :=
  ⟨p ^ i, pow_pos (Fact.out : p.Prime).pos i, iterateFrobeniusEquiv K p i, fun _ => rfl, fun s => by
    rw [sub_pow_char_pow, ← Polynomial.C_pow]; rfl⟩
variable {K}
theorem valuationBoundIdentity_37 (f i : ℕ) (s : OnePoint K) :
    (powPosOut_4 K p i).up 1 ((Frobenius.ofPerfectRing K p).down (f + i) s) = (Frobenius.ofPerfectRing K p).down f s := by
  cases s with
  | infty => rfl
  | coe a =>
    exact congrArg _ (show iterateFrobeniusEquiv K p i ((frobeniusEquiv K p).symm^[f + i] a) =
      (frobeniusEquiv K p).symm^[f] a by
        rw [add_comm f i, Function.iterate_add_apply, iterateFrobeniusEquiv_def,
          iterate_frobeniusEquiv_symm_pow_p_pow])
theorem valuationBoundIdentity_36 (f : ℕ) : (Frobenius.ofPerfectRing K p).down f (0 : K) = (0 : K) :=
  congrArg _ (show (frobeniusEquiv K p).symm^[f] 0 = 0 from Function.iterate_fixed (map_zero _) f)
theorem onePointIterateMapZeroEq (i : ℕ) : (powPosOut_4 K p i).up 1 (0 : K) = (0 : K) :=
  by simpa only [valuationBoundIdentity_36] using valuationBoundIdentity_37 p 0 i ((0 : K) : OnePoint K)
variable [Infinite K]
theorem submonoidEndEqPull (f i : ℕ) {X : SaturatedFamily M} (hX : X.HasFiniteDegree) (c : BinaryForms.TopIntSmulSubData M) :
    submonoidEnd_2.submonoidEndSub (f + i) (0 : K) c (submonoidEnd_2.gen (Frobenius.ofPerfectRing K p) f X hX) =
      (X.pull (powPosOut_4 K p i)).subInProof_12 (toZeroMatrix (0 : K)) c := by
  have hY := (X.pullIdentity_2 (powPosOut_4 K p i)).2.1.2 hX
  have e : submonoidEnd_2.gen (Frobenius.ofPerfectRing K p) f X hX = submonoidEnd_2.gen _ (f + i) _ hY :=
    submonoidEnd_2.ext fun s => by
      show X.fiber (homogeneousCoords _) = (X.pull _).fiber (homogeneousCoords _)
      rw [SaturatedFamily.pullIdentity_3 _ _ _ (valueNeZero_4 _), ← Frobenius.supportMonomialEq_2, valuationBoundIdentity_37]
  have hc : c.smul ((Frobenius.ofPerfectRing K p).q ^ 0) = c := by
    cases c
    simp [BinaryForms.TopIntSmulSubData.smul]
  have g := submonoidEnd_2.genEqSmul (Λ := Frobenius.ofPerfectRing K p) (f + i) (0 : K) c 0 _ hY
  rw [Nat.add_zero, valuationBoundIdentity_36, hc] at g
  exact e ▸ g
theorem SubalgebraEndIdemSupportIdentityData_3.submonoidEndIdentity_5 {F : SubalgebraEndIdemSupportIdentityData_3 M I} {x w : I → ℤ} {R : ℕ} (hx : ∀ k, |x k| ≤ R) (f i : ℕ)
    {X : SaturatedFamily M} (hX : X.HasFiniteDegree) (hw : ∀ k, 0 ≤ w k ∧ w k < (p ^ i : ℕ)) {c : BinaryForms.TopIntSmulSubData M}
    (hc : F.InlCondition c fun k => (p ^ i : ℕ) * x k + w k) :
    submonoidEnd_2.submonoidEndSub (f + i) (0 : K) c (submonoidEnd_2.gen (Frobenius.ofPerfectRing K p) f X hX) =
      F.grImpl (-x) (F.grImpl w (F.subInProof_91 x R (X.supportMemIdeal (toZeroMatrix (0 : K)) _))) := by
  rw [submonoidEndEqPull, SubalgebraEndIdemSupportIdentityData_3.pullIdentity_4 hx X (powPosOut_4 K p i) (0 : K) hw hc, onePointIterateMapZeroEq]
end ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition

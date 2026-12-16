module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ResidualByPow
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.SpaceNeZero
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.Telescope
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.PolynomialBound3
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.PolynomialDistinct
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.LogHeightLeLog

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsPretransitiveSegmentTheory
variable {V X I G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
  [Nonempty I] [Group G] [MulAction G I] [MulAction.IsPretransitive G I]
variable (F : Flat) {T : (V → X) → ℚ} {u : V} {c : X → I} {y : V → EuclideanPlane} {a p b : EuclideanPlane}

theorem logLePolynomial_3 (hG : MatrixAlgCondition G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p)
    (hp : p ∈ segment ℝ (y u) b) (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) {R : ℕ}
    (hR : Fintype.card I < 2 ^ R) :
    (F.g (elimInProof_20 p y) - F.g (elimInProof_20 a y)) * Real.log (Fintype.card I) -
        (F.g (elimInProof_20 p y) * Real.log 2 + 2 * F.g (elimInProof_20 p y) * Real.log R) ≤
      F.val (labelledTensor (sMul T u c) (elimInProof_20 b y)) -
        F.val (labelledTensor (sMul T u c) (elimInProof_20 p y)) := by
  obtain ⟨m, w, A, hMulLtN, hmI, hA, hinj⟩ := jIdentity_4 G I
  have hm : 0 < m := by have := Fintype.card_pos (α := I); omega
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hcvImpl := (convexOnGtPolynomial F (residualByPow w T u c) (elimInProof_20 p y)).2 (Set.mem_univ a)
    (Set.mem_univ b) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [← mid, smul_eq_mul] at hcvImpl
  have hmid := elimLePolynomial F.toTensorValuation w u c y p A hinj fun j =>
    polynomialDistinct_4 F.toTensorValuation u c hG h0 (hA j) hR (elimInProof_20 p y)
  have h1 := polynomialBound_7 F.toTensorValuation w T u c y a p
  have h2 := polynomialBound_19 F.toTensorValuation w T u c y b p hG
  have h3 := logHeightLeLog T u c F ha
  have h4 := starIdentityIdentity T u c F.toTensorValuation y b p
  have h5 := logHeightLeLog T u c F hp
  rw [Fintype.card_fin] at h1 h2 hmid
  have l1 : Real.log m ≤ Real.log (Fintype.card I) :=
    Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmI)
  have l2Impl : Real.log (Fintype.card I) ≤ Real.log 2 + Real.log m := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hMulLtN)
  nlinarith [mul_le_mul_of_nonneg_left l1 (F.valueNonneg_17 (elimInProof_20 a y)),
    mul_le_mul_of_nonneg_left l2Impl (F.valueNonneg_17 (elimInProof_20 p y))]

omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Nonempty I]
  [MulAction.IsPretransitive G I] in
theorem MatrixAlgCondition.finrankEqSubmodule (hG : MatrixAlgCondition G T u c) (k : ℕ) :
    MatrixAlgCondition (Fin k → G) (tensorPower k T) u fun (x : Fin k → X) n => c (x n) := by
  intro g
  choose r hr hc using fun n => hG (g n)
  exact ⟨fun v x n => r n v (x n), fun x => Fintype.prod_congr _ _ fun n => hr n _,
    fun x => funext fun n => hc n (x n)⟩

omit [Nonempty I] in
theorem polynomialIdentity_60 (T : (V → X) → ℚ) (u : V) (c : X → I) (y' : Option V → EuclideanPlane) (k : ℕ) :
    F.val (labelledTensor (sMul (tensorPower k T) u fun (x : Fin k → X) n => c (x n)) y') =
      k * F.val (labelledTensor (sMul T u c) y') := by
  rw [← F.pow]
  refine (F.congr (ProtectedCondition.of_isomorphic (fun _ => Equiv.arrowProdEquivProdArrow _ _ _)
    fun x => ?_) y').symm
  simp [tensorPower, sMul, Finset.prod_ite_zero, funext_iff]

theorem polynomialIdentity_2 (hG : MatrixAlgCondition G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p)
    (hp : p ∈ segment ℝ (y u) b) (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) :
    (F.g (elimInProof_20 p y) - F.g (elimInProof_20 a y)) * Real.log (Fintype.card I) ≤
      F.val (labelledTensor (sMul T u c) (elimInProof_20 b y)) -
        F.val (labelledTensor (sMul T u c) (elimInProof_20 p y)) := by
  have gp := F.valueNonneg_17 (elimInProof_20 p y)
  suffices h : (F.g (elimInProof_20 p y) - F.g (elimInProof_20 a y)) * Real.log (Fintype.card I) -
      (F.val (labelledTensor (sMul T u c) (elimInProof_20 b y)) -
        F.val (labelledTensor (sMul T u c) (elimInProof_20 p y))) ≤ 0 by linarith
  refine aNonpos_3 (C := F.g (elimInProof_20 p y) * (Real.log 2 + 2 * Real.log (Fintype.card I)))
    (D := 2 * F.g (elimInProof_20 p y)) fun k hk => ?_
  have : MulAction.IsPretransitive (Fin k → G) (Fin k → I) :=
    ⟨fun x z => ⟨fun n => (MulAction.exists_smul_eq G (x n) (z n)).choose,
      funext fun n => (MulAction.exists_smul_eq G (x n) (z n)).choose_spec⟩⟩
  have hR : Fintype.card (Fin k → I) < 2 ^ (Fintype.card I * k) := by
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
  have := logLePolynomial_3 F (hG.finrankEqSubmodule k) (valueNeZero_8 h0 k) ha hp mid hR
  rw [polynomialIdentity_60, polynomialIdentity_60, Fintype.card_fun, Fintype.card_fin] at this
  push_cast at this
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at this
  nlinarith

end ArithmeticProofFramework.FlatRealization.IsPretransitiveSegmentTheory

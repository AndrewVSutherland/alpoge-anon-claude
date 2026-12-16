import P.MixedShimuraVarieties.MixedShimuraBounds.SubmoduleCompletionCondition
import P.SpecialClosureComplexity.AdicGaloisRepresentations.DetBound
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight
import P.PureShimuraBounds.ZariskiClosureBounds.PriorityExample
import P.PureShimuraBounds.CongruenceSpans.CheckSynthOrderLtAckRight
import P.SiegelModularVarieties.UniformOptimalBounds.AckAckLeAck

set_option autoImplicit false
namespace PureShimuraBounds.MatrixNatCastNatAbsTheory
open PureShimura ValInvImpTheory
variable {R R' a b j x : ℕ} {F : ℕ → ℕ} {D : Dt}
theorem idealEqFinrank (h : a ≤ A j R) : a ≤ (x + 2) ^ A j R := h.trans (Nat.lt_pow_self (by omega)).le
theorem aLePow {c : ℕ} (h : a ≤ (x + 2) ^ c) (l : c ≤ b) : a ≤ (x + 2) ^ b := h.trans (Nat.pow_le_pow_right (by omega) l)
section
variable (factorialBoundIdentity : ContainsSpecialLinearImpl R)
include factorialBoundIdentity
theorem submoduleSubfield_2 (h : a ≤ SiegelOptimalBounds.E j R) (l : j ≤ 999 := by decide) : a ≤ A 3 R :=
  h.trans ((SiegelOptimalBounds.ackBound_12 (lt_ack_right 5 R).le j).trans ((ack_le_ack (Nat.le_succ 5)
    (up (ValInvImpTheory.ad factorialBoundIdentity (j := 0) le_rfl (coeffEqSupport factorialBoundIdentity (by omega))) : _ ≤ A 2 R)).trans_eq addEqAck.symm))
theorem xLePow_13 : x ≤ (x + 2) ^ A j R := (Nat.le_add_right x 2).trans (Nat.le_self_pow (Nat.ne_of_gt (coeffEqSupport factorialBoundIdentity (by decide))) _)
theorem matrixInProof_10 (p : a ≤ (x + 2) ^ A j R) (q : b ≤ (x + 2) ^ A j R) : a + b ≤ (x + 2) ^ A (j + 1) R :=
  aLePow (c := A j R + 1) (by rw [pow_succ, mul_add]; omega) (ValInvImpTheory.ad factorialBoundIdentity le_rfl (coeffEqSupport factorialBoundIdentity (by decide)))
theorem idealSpan_2 (p : a ≤ (x + 2) ^ A j R) (q : b ≤ (x + 2) ^ A j R) : a * b ≤ (x + 2) ^ A (j + 1) R :=
  aLePow ((Nat.mul_le_mul p q).trans_eq (pow_add ..).symm) (ValInvImpTheory.ad factorialBoundIdentity le_rfl le_rfl)
theorem evalEqFderivGt (p : a ≤ (x + 2) ^ A j R) (q : b ≤ A j R) : a ^ b ≤ (x + 2) ^ A (j + 1) R :=
  aLePow ((Nat.pow_le_pow_left p b).trans_eq (pow_mul ..).symm) (evalGtIdentity factorialBoundIdentity le_rfl q)
end
theorem succHG (g : submoduleCompletion F) (R : ℕ) : R ≤ F R := (powIdentity_2 le_rfl).trans (g.le R)
theorem xLePow_2 (g : submoduleCompletion F) (i R : ℕ) : R ≤ F^[i] R := Function.id_le_iterate_of_id_le (succHG g) i R
theorem powBoundInProof_22 (g : submoduleCompletion F) (i R : ℕ) : A (9 * i) R ≤ F^[i] R := by
  induction i with
  | zero => exact le_rfl
  | succ i h => rw [Function.iterate_succ_apply', mul_add, add_comm, ← addIdentity_4]; exact (g.le _).trans (g.mono h)
theorem matrixAckMembership (g : submoduleCompletion F) {i : ℕ} (h : a ≤ A j (F^[i] R)) (l : j ≤ 450 := by decide) (l' : i ≤ 49 := by decide) : a ≤ casesZero F R :=
  (up h l).trans ((powBoundInProof_22 g 50 _).trans ((Function.iterate_add_apply F 50 i R).ge.trans
    (Function.monotone_iterate_of_id_le (succHG g) (by omega) R)))
theorem subringMonoMatrix {K β : Type} [Field K] [LstSubgroupCondition K β] {z : β} (h : MvPolynomialMatrixCondition K R z) (l : R ≤ R') : MvPolynomialMatrixCondition K R' z := fun i => AckLeAckLtAckRightTheory.subringMono (h i) l
theorem powBoundInProof_34 {σ τ : Type} {α : Matrix σ τ ℚ} (h : subalgebraInProof_3 R α) (l : R ≤ R') : subalgebraInProof_3 R' α := fun i k => AckLeAckLtAckRightTheory.subringMono (h i k) l
theorem castLeMatrix (h : mvPowerSeries_3 D R) (l : R ≤ R') : mvPowerSeries_3 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i k m => (h.2.1.2 i k m).trans (Nat.cast_le.2 l)⟩, subringMonoMatrix h.2.2 l⟩
theorem ofNatLeNatCastNatAbs (h : mvPowerSeries_3 D R) : ValInvImpTheory.TotalDegreeCondition D R := ⟨h.2.1.1, fun i k m => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h.2.1.2 i k m))⟩
theorem detBoundNatCastNatAbs (h : ValInvImpTheory.TotalDegreeCondition D R) (l : R ≤ R') : ValInvImpTheory.TotalDegreeCondition D R' := ⟨h.1.trans l, fun i k m => (h.2 i k m).trans l⟩
theorem detBound_3 (h : ValInvImpTheory.TotalDegreeCondition D R) (i k) : |isKillingDistinct D.L ℤ i k| ≤ (D.n * (D.n * (R * R)) : ℕ) := by
  have c : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => (Int.natCast_natAbs _).symm.trans_le (by exact_mod_cast h.2 i j k)
  have s : ∀ (f : Fin D.n → ℤ) (x : ℕ), (∀ i, |f i| ≤ x) → |∑ i, f i| ≤ (D.n * x : ℕ) := fun f x p =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => p i).trans_eq (by simp))
  exact s _ _ fun a => s _ (R * R) fun b =>
    (abs_mul _ _).trans_le ((mul_le_mul (c ..) (c ..) (abs_nonneg _) (by positivity)).trans_eq (by simp))
theorem rangeIffIsAlgebraic {z : ℂ} (h : IsAlgebraicSubringCondition R z) : IsIntegral ℚ z := let ⟨P, p0, _, _, primrecGtEncode⟩ := h
  IsAlgebraic.isIntegral ⟨_, (Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℚ) Int.cast_injective).2 p0,
    (Polynomial.aeval_map_algebraMap ℚ z P).trans primrecGtEncode⟩
theorem finrankLeR {z : ℂ} (h : IsAlgebraicSubringCondition R z) : Module.finrank ℚ (IntermediateField.adjoin ℚ {z}) ≤ R := by
  rw [IntermediateField.adjoin.finrank (rangeIffIsAlgebraic h)]
  obtain ⟨P, p0, pd, -, primrecGtEncode⟩ := h
  exact (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ z ((Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℚ)
    Int.cast_injective).2 p0) ((Polynomial.aeval_map_algebraMap ℚ z P).trans primrecGtEncode))).trans (Polynomial.natDegree_map_le.trans pd)
theorem pNeNatDegree_3 {q : ℚ} (h : IsAlgebraicSubringCondition R q) : q.den ≤ R ∧ |q.num| ≤ R := (K.ForAllDataInProof.denIsIntegral R q (K.OptMemAlgebraicClosureIffTheory.algebraMapIff_2 (Rat.castHom ℂ) h)).2.2.2.2.2.2 q rfl
theorem valuationEqAeval {q : ℚ} (h : IsAlgebraicSubringCondition R q) : ∃ m : ℤ, (m : ℚ) = R.factorial * q ∧ |m| ≤ (R.factorial * R : ℕ) := by
  obtain ⟨e, he⟩ := Nat.dvd_factorial q.den_pos (pNeNatDegree_3 h).1
  refine ⟨e * q.num, by rw [he]; push_cast; rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm], ?_⟩
  rw [abs_mul, Nat.abs_cast, Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.2 (he ▸ Nat.le_mul_of_pos_left e q.den_pos)) (pNeNatDegree_3 h).2 (abs_nonneg _) (Nat.cast_nonneg _)
end PureShimuraBounds.MatrixNatCastNatAbsTheory

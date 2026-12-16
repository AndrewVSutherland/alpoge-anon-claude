import P.DiophantineApplications.PolynomialValueRadicals.Count
import P.DiophantineApplications.PolynomialValueRadicals.AckLtAckRight
import P.DiophantineApplications.PolynomialValueRadicals.Corollaries12

namespace Arithmetic.LevelSeven.Field
open Corollaries Arithmetic.LevelSeven.ExplicitInequalitiesImpl NumberField Height Module

def NumberFieldBoxConditionCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), IsNondegenerateZeroSum s →
  (TwoAdicEighthPowers.BoxCondition_2 fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨
    logHeight s ≤ ack 13 28 * countHeightOneSpectrum s + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)

variable {G : ℕ → ℕ} {A : ℕ → ℕ → ℕ} (hG : ∀ b, G b ≤ ack 12 b)
  (hA : ∀ d n, A d n ≤ ack 4 (9 + 2 ^ (d + 14) * (n + 2)))
include hG hA

theorem sqrtLeExp {x y d : ℕ} (hx : 84 ≤ x) (hy : y ≤ x) (hd : d ≤ x) : Le 5 19 x
    (bound x ((y + 3) ^ 3) d G (fun m => G m * (2 * m + 3)) (corollariesInProof_48 corollariesInProof_24 corollariesInProof_27 A)) := by
  have hn : Le 5 2 x ((y + 3) ^ 3) := by lLeSubring
  generalize (y + 3) ^ 3 = n at hn
  have h1 : Le 5 6 x (boundRangeBound_2 n) := by unfold boundRangeBound_2; lLeSubring
  have h2 : Le 5 4 x (boundRange n) := by unfold boundRange; lLeSubring
  have h3 : Le 5 6 x (G (boundRange n ^ 4)) := .polynomialIdentityAckLeAck (hG _) le_rfl (by lLeSubring)
  have h4 : Le 5 7 x (oneLeMulOfOneLeOfOneLe_3 n + 1) := by unfold oneLeMulOfOneLeOfOneLe_3; lLeSubring
  have h5 : Le 5 7 x (2 * boundRangeBound_2 n) := by lLeSubring
  have h6Impl : Le 5 4 x (6 * n ^ 2) := by lLeSubring
  have h7 : Le 5 7 x (boundRangeBound G n) := by unfold boundRangeBound; lLeSubring
  have h8Impl : Le 5 8 x (d * boundRangeBound G n) := by lLeSubring
  have h9Impl : Le 5 9 x (G (d * boundRangeBound G n)) := .polynomialIdentityAckLeAck (hG _) le_rfl h8Impl
  have h0 : Le 5 14 x ((Finset.range (6 * n ^ 2 + 1) ×ˢ Finset.range (d * boundRangeBound G n + 1)).sup fun p =>
      corollariesInProof_48 corollariesInProof_24 corollariesInProof_27 A p.1 (oneLeMulOfOneLeOfOneLe_3 n) p.2 (2 * boundRangeBound_2 n)) := ⟨Finset.sup_le fun ⟨e, m⟩ h => by
    have he : Le 5 4 x e := ⟨(Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 h).1)).trans h6Impl.le⟩
    have hm : Le 5 8 x m := ⟨(Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 h).2)).trans h8Impl.le⟩
    have hz : Le 5 7 x ((ack (5 + 7))^[7] x) := ⟨le_rfl⟩
    obtain ⟨a, b⟩ := sizeBound_10 (Le.algebraMapIdentity (m := 5) (j := 7) (show 4 ≤ x by omega)).le e 0 _ _ _
      ⟨(he.mono (by omega)).le⟩ ⟨h4.le⟩ ⟨h5.le⟩
    generalize (ack (5 + 7))^[7] x = z at hz a b
    have a : Le 5 9 x (corollariesInProof_24 e (oneLeMulOfOneLeOfOneLe_3 n) (2 * boundRangeBound_2 n)) := .polynomialIdentityAckLeAck (a.le.trans (ackBound_23 _ _ _)) (by omega) (by lLeSubring)
    have b : Le 5 9 x (corollariesInProof_27 e (oneLeMulOfOneLeOfOneLe_3 n) (2 * boundRangeBound_2 n)) := .polynomialIdentityAckLeAck (b.le.trans (ackBound_23 _ _ _)) (by omega) (by lLeSubring)
    have c : Le 5 13 x (A m (corollariesInProof_24 e (oneLeMulOfOneLeOfOneLe_3 n) (2 * boundRangeBound_2 n))) := .polynomialIdentityAckLeAck (hA _ _) (by omega) (by lLeSubring)
    exact (c.add (b.mono (by omega))).le⟩
  unfold bound
  beta_reduce
  lLeSubring

theorem impRightLeTrans {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (he : e 3 = ack 12 8) (hC : ∀ d, C 3 d = ack 12 (d + 8))
    (h : ArithmeticCondition_3 e C G (fun m => G m * (2 * m + 3)) (corollariesInProof_48 corollariesInProof_24 corollariesInProof_27 A)) : NumberFieldBoxConditionCondition := by
  intro F _ _ s p
  refine (h F s p).imp_right fun a => a.trans ?_
  have hx : 84 ≤ e 3 := (le_trans (by norm_num) (addLeAck (a := 8) (b := 8) 5 le_rfl le_rfl).2.2).trans_eq he.symm
  have up : ∀ d x, x = ack 12 (d + 8) → (ack (5 + 7))^[19] x ≤ ack 13 (d + 28) := fun d x c =>
    c ▸ (Function.iterate_succ_apply (ack 12) 19 _).ge.trans (ackBound_23 12 20 _)
  have y : e 3 ≤ C 3 (finrank ℚ F) := he.trans_le ((ack_mono_right 12 (Nat.le_add_left _ _)).trans_eq (hC _).symm)
  have k := (ExplicitInequalitiesImpl.sqrtLeExp hG (K := fun _ => 0) (fun _ => Nat.zero_le _) hx).2.le.trans (up 0 _ he)
  have b := (sqrtLeExp hG hA (hx.trans y) y (d := finrank ℚ F)
    (((Nat.le_add_right _ 8).trans (lt_ack_right 12 _).le).trans_eq (hC _).symm)).le.trans (up _ _ (hC _))
  have l : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Nat.le_add_right _ 2).trans k))
    (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) (by positivity))

end Arithmetic.LevelSeven.Field

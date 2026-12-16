import P.PureShimuraBounds.PolydiscPointCounting.ContainsSpecialLinear
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.AbsApplyAbsEqNatAbs

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.subalgebraInProof_2
open PureShimura PureShimura.ChevalleyGroups
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {F F' : ℕ → ℕ} {R k n : ℕ} {P : ∀ {n l : ℕ}, SingleSubmoduleSpanCoprimeData n l → ℕ → LtImpl l → Prop} {X : Prop} {e : X = PureShimura.ChevalleyGroups.ForAllDataInProof P}

variable (F P) in
def StdContainsSpecialLinearCondition : Prop := ∀ n l (H : SingleSubmoduleSpanCoprimeData n l), Std H → ∀ R, ContainsSpecialLinearImpl R → Sc R H.L → ∃ c ≤ F R, 0 < c ∧ ∀ Λ, P H c Λ
variable (F X) in
def argInProof_2 (_ : X = PureShimura.ChevalleyGroups.ForAllDataInProof P) : Prop := StdContainsSpecialLinearCondition F P
theorem StdContainsSpecialLinearCondition.mono (h : StdContainsSpecialLinearCondition F P) (a : ∀ R, ContainsSpecialLinearImpl R → F R ≤ F' R) : StdContainsSpecialLinearCondition F' P := fun n l H σ R b s =>
  (h n l H σ R b s).imp fun _ c => ⟨c.1.trans (a R b), c.2⟩
theorem rBound_8 (h : ContainsSpecialLinearImpl R) : 99 ≤ R := le_trans (by norm_num) h
theorem ackBound_17 (h : ContainsSpecialLinearImpl R) (a : k < R) : subgroupInProof R k ≤ A 1 R := by
  have p : ∀ x, 2 ^ x ≤ ack 3 x := fun x => by have := Nat.one_le_two_pow (n := x); rw [ack_three, pow_add]; omega
  have q : ∀ {x y}, x ≤ y → 2 ^ x ≤ ack 3 y := fun b => (p _).trans (ack_mono_right 3 b)
  have r := Nat.lt_two_pow_self (n := R)
  have s : R * R ≤ 2 ^ R := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ((by omega : 4 ≤ 99).trans (rBound_8 h))
    clear * -
    induction m with
    | zero => norm_num
    | succ m ih => rw [add_right_comm, pow_succ]; nlinarith
  calc subgroupInProof R k ≤ (2 ^ R) ^ R ^ k := Nat.pow_le_pow_left r.le _
    _ = 2 ^ R ^ (k + 1) := by rw [← pow_mul, pow_succ']
    _ ≤ ack 3 (ack 3 (ack 4 R)) := q (((Nat.pow_le_pow_left r.le _).trans (pow_mul 2 R _).ge).trans
      (q (((Nat.mul_le_mul_left R a).trans s).trans ((p R).trans (ack_mono_left R (by omega : 3 ≤ 4))))))
    _ = ack 4 (R + 1 + 1) := by rw [ack_succ_succ, ack_succ_succ]
    _ ≤ ack 6 R := (ack_succ_right_le_ack_succ_left _ _).trans (ack_succ_right_le_ack_succ_left _ _)
theorem subgroupAckBound (g : submoduleCompletion F) (h : ContainsSpecialLinearImpl R) (a : k ≤ 98 := by omega) : subgroupInProof R k ≤ F R := (ackBound_17 h (by have := rBound_8 h; omega)).trans
  ((Function.monotone_iterate_of_id_le (f := ack 6) (fun x => (lt_ack_right 6 x).le) (by omega : 1 ≤ 9) R).trans (g.le R))
theorem argInProof_2.to (h : argInProof_2 (subgroupInProof · k) X e) (g : submoduleCompletion F) (a : k ≤ 98 := by omega) : argInProof_2 F X e := StdContainsSpecialLinearCondition.mono h fun _ b => subgroupAckBound g b a
theorem subgroupBound {L : LieLattice n} (h : ContainsSpecialLinearImpl R) (s : Sc R L) : 99 ≤ R ∧ n ≤ R ∧ R ≤ subgroupInProof R 3 ∧ (n + 1) ^ n ≤ subgroupInProof R 3 ∧ n ^ n ≤ subgroupInProof R 3 ∧ n ^ n * n ≤ subgroupInProof R 3 ∧
    99 * subgroupInProof R 3 ≤ subgroupInProof R 4 ∧ 99 * subgroupInProof R 4 ≤ subgroupInProof R 5 ∧ 99 * subgroupInProof R 5 ≤ subgroupInProof R 6 ∧ 99 * subgroupInProof R 6 ≤ subgroupInProof R 7 := by
  have a := rBound_8 h
  have b := s.1
  have c : (n + 1) ^ (n + 1) ≤ subgroupInProof R 3 := (Nat.pow_le_pow_left (show n + 1 ≤ R ^ 2 by nlinarith) _).trans
    ((pow_mul R 2 _).ge.trans (Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.mul_le_mul a a])))
  have d := (Nat.pow_le_pow_right n.succ_pos n.le_succ).trans c
  exact ⟨a, b, xBound a, d, (Nat.pow_le_pow_left n.le_succ _).trans d, (Nat.pow_le_pow_left n.le_succ (n + 1)).trans c,
    addEqMul_8 a, addEqMul_8 a, addEqMul_8 a, addEqMul_8 a⟩

end PureShimuraBounds.subalgebraInProof_2

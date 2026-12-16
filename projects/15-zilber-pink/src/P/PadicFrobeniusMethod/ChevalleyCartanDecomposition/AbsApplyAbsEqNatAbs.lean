import P.PureShimuraVarieties.LieLattices.Std

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.subalgebraInProof_2
open Matrix PureShimura
variable {n N l l₀ R t d e k : ℕ} {x y : ℤ}

def Sc (R : ℕ) (L : LieLattice n) : Prop := n ≤ R ∧ ∀ i a b, |L.c i a b| ≤ R
def subgroupInProof (R k : ℕ) : ℕ := R ^ R ^ k
def BoundedDegreeCondition_3 (t d : ℕ) (x : ℤ) : Prop := x.natAbs ≤ t ^ d
theorem BoundedDegreeCondition_3.mul (a : BoundedDegreeCondition_3 t d x) (b : BoundedDegreeCondition_3 t e y) : BoundedDegreeCondition_3 t (d + e) (x * y) := by rw [BoundedDegreeCondition_3, Int.natAbs_mul, pow_add]; exact Nat.mul_le_mul a b
theorem BoundedDegreeCondition_3.le (a : BoundedDegreeCondition_3 t d x) (h : 99 ≤ t) (b : d ≤ e := by omega) : BoundedDegreeCondition_3 t e x := a.trans (Nat.pow_le_pow_right (by omega) b)
theorem BoundedDegreeCondition_3.intermediateFieldGt (a : BoundedDegreeCondition_3 t d x) (h : 99 ≤ t) (b : BoundedDegreeCondition_3 t d y) : BoundedDegreeCondition_3 t (d + 1) (x - y) :=
  (Int.natAbs_sub_le _ _).trans ((add_le_add a b).trans (by rw [pow_succ]; nlinarith [Nat.zero_le (t ^ d)]))
theorem zeroLeOneLePow : BoundedDegreeCondition_3 t d 0 := Nat.zero_le _
theorem oneLePowCard (h : 99 ≤ t) : BoundedDegreeCondition_3 t d 1 := Nat.one_le_pow _ _ (by omega)
theorem boundedDegreeLeRfl {ι : Type} [Fintype ι] {f : ι → ℤ} (c : Fintype.card ι ≤ t) (a : ∀ i, BoundedDegreeCondition_3 t d (f i)) : BoundedDegreeCondition_3 t (d + 1) (∑ i, f i) :=
  (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => a i).trans (by
    rw [pow_succ', smul_eq_mul]; exact Nat.mul_le_mul_right _ c))
theorem cardMembership_3 {ι : Type} {s : Finset ι} {f : ι → ℤ} (a : ∀ i, BoundedDegreeCondition_3 t d (f i)) : BoundedDegreeCondition_3 t (d * s.card) (∏ i ∈ s, f i) := by
  rw [BoundedDegreeCondition_3, pow_mul, show (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs from map_prod Int.natAbsHom _ _]
  exact Finset.prod_le_pow_card _ _ _ fun i _ => a i
theorem matrixDetDet {A B : FlipCondition n ℤ} (c : n ≤ t) (a : ∀ i j, BoundedDegreeCondition_3 t d (A i j)) (b : ∀ i j, BoundedDegreeCondition_3 t e (B i j)) (i j) : BoundedDegreeCondition_3 t (d + e + 1) ((A * B) i j) :=
  boundedDegreeLeRfl (by simpa using c) fun k => (a i k).mul (b k j)
theorem matrixDet_8 {A : FlipCondition n ℤ} (h : 99 ≤ t) (c : n ≤ t) (a : ∀ i j, BoundedDegreeCondition_3 t d (A i j)) : BoundedDegreeCondition_3 t ((d + 1) * t) A.det := by
  have := Matrix.det_le (abv := AbsoluteValue.abs) (A := A) (x := (t ^ d : ℕ)) fun i j => by
    rw [AbsoluteValue.abs_apply, Int.abs_eq_natAbs]; exact_mod_cast a i j
  rw [AbsoluteValue.abs_apply, Int.abs_eq_natAbs, Fintype.card_fin, nsmul_eq_mul] at this
  refine (show _ ≤ n.factorial * (t ^ d) ^ n by exact_mod_cast this).trans ?_
  rw [add_mul, one_mul, pow_add, pow_mul, mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) c)
    (n.factorial_le_pow.trans ((Nat.pow_le_pow_left c _).trans (Nat.pow_le_pow_right (by omega) c)))
theorem ackBound_9 (h : 99 ≤ R) (a : d ≤ e) : subgroupInProof R d ≤ subgroupInProof R e := Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) a)
theorem xBound (h : 99 ≤ R) : R ≤ subgroupInProof R k := by simpa [subgroupInProof] using ackBound_9 h (Nat.zero_le k)
theorem subgroupBound_2 (h : 99 ≤ R) (a : d ≤ R ^ e) : subgroupInProof R k ^ d ≤ subgroupInProof R (k + e) := by
  rw [subgroupInProof, subgroupInProof, ← pow_mul, pow_add]; exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ a)
theorem addEqMul_8 (h : 99 ≤ R) : 99 * subgroupInProof R k ≤ subgroupInProof R (k + 1) :=
  (Nat.mul_le_mul_right _ (h.trans (xBound h))).trans ((sq _).symm.trans_le (subgroupBound_2 h (by rw [pow_one]; omega)))
theorem BoundedDegreeCondition_3.mapDomainEqDegree (a : BoundedDegreeCondition_3 R d x) (h : 99 ≤ R) (b : d ≤ R ^ k) : x.natAbs ≤ subgroupInProof R k := a.le h b
theorem Sc.c {L : LieLattice n} (s : Sc R L) (i a b) : BoundedDegreeCondition_3 R 1 (L.c i a b) := by
  have := s.2 i a b; rw [Int.abs_eq_natAbs] at this; rw [BoundedDegreeCondition_3, pow_one]; exact_mod_cast this
theorem Sc.isKillingDistinct {L : LieLattice n} (s : Sc R L) (i j) : BoundedDegreeCondition_3 R 4 (isKillingDistinct L ℤ i j) := boundedDegreeLeRfl (by simpa using s.1) fun a => matrixDetDet s.1 (s.c i) (s.c j) a a
theorem Sc.colIdentity {L : LieLattice n} (s : Sc R L) (h : 99 ≤ R) (i j a b) : BoundedDegreeCondition_3 R 4 ((L.c i * L.c j - L.c j * L.c i) a b) :=
  (matrixDetDet s.1 (s.c i) (s.c j) a b).intermediateFieldGt h (matrixDetDet s.1 (s.c j) (s.c i) a b)

theorem vEqZero_34 (B : ℕ) : ∀ (l : ℕ) (v : Fin l → ℤ), (∀ k, (v k).natAbs < B) → v ⬝ᵥ (fun k => (B : ℤ) ^ k.1) = 0 → v = 0
  | 0, _, _, _ => Subsingleton.elim _ _
  | l + 1, v, a, e => by
    have e' : v 0 + B * Fin.tail v ⬝ᵥ (fun k => (B : ℤ) ^ k.1) = 0 := by
      simpa [dotProduct, Fin.sum_univ_succ, Finset.mul_sum, pow_succ', Fin.tail, mul_left_comm] using e
    have z : v 0 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨_, (eq_neg_of_add_eq_zero_left e').trans (mul_neg _ _).symm⟩ (by simpa using a 0)
    rw [z, zero_add] at e'
    have := vEqZero_34 B l _ (fun k => a k.succ) ((mul_eq_zero.1 e').resolve_left (by have := a 0; omega))
    exact funext (Fin.cases z (congrFun this))
theorem vEqAdd (h : 99 ≤ t) (c : l ≤ t) (d : ℕ) : ∃ μ : Fin l → ℤ, ∀ v, (∀ k, BoundedDegreeCondition_3 t d (v k)) → (v ⬝ᵥ μ = 0 → v = 0) ∧ BoundedDegreeCondition_3 t (d + (d + 1) * t + 1) (v ⬝ᵥ μ) :=
  ⟨_, fun v a => ⟨vEqZero_34 (t ^ (d + 1)) l v fun k => (a k).trans_lt (Nat.pow_lt_pow_right (by omega) (by omega)), boundedDegreeLeRfl (by simpa using c) fun k =>
    (a k).mul (by rw [BoundedDegreeCondition_3, Int.natAbs_pow, Int.natAbs_natCast, pow_mul]; exact Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (by omega))⟩⟩

end PureShimuraBounds.subalgebraInProof_2

import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.AckLeAckLtAckRightTheory
open Finset
open scoped Nat

def finrankEqSubmodule (x : ℕ) : ℕ := (x + 2) ^ (x + 2)
theorem derivIdealSheafIterate_pow_le {a b x : ℕ} (ha : a ≤ x + 2) (hb : b ≤ x + 2) : a ^ b ≤ finrankEqSubmodule x :=
  (Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right (by omega) hb)
theorem monotoneInProof : Monotone finrankEqSubmodule := fun _ _ h => derivIdealSheafIterate_pow_le (by omega) (by omega)
theorem idealLeValuationBound (x : ℕ) : (x + 2) * (x + 2) ≤ finrankEqSubmodule x := (sq _).symm.trans_le (derivIdealSheafIterate_pow_le le_rfl (by omega))
theorem mulLeMax {a b x : ℕ} (ha : a ≤ x) (hb : b ≤ x) : a * b ≤ finrankEqSubmodule x := (Nat.mul_le_mul (by omega) (by omega)).trans (idealLeValuationBound x)
theorem bLePow_2 (x : ℕ) : x ≤ finrankEqSubmodule x := by nlinarith [idealLeValuationBound x]
theorem isUnitFactorial (x : ℕ) : x ! ≤ finrankEqSubmodule x := (Nat.factorial_le_pow x).trans (derivIdealSheafIterate_pow_le (by omega) (by omega))
theorem xLePow_2 (k x : ℕ) : x ≤ finrankEqSubmodule^[k] x := Function.id_le_iterate_of_id_le bLePow_2 k x
theorem powBoundInProof_27 {k l : ℕ} (h : k ≤ l) (x : ℕ) : finrankEqSubmodule^[k] x ≤ finrankEqSubmodule^[l] x := Function.monotone_iterate_of_id_le bLePow_2 h x
theorem ackBound_39 (x : ℕ) : finrankEqSubmodule x ≤ ack 3 (ack 3 x) := by
  have a : (x + 2) * (x + 2) + 2 ≤ 2 ^ (x + 3) := by
    induction x with
    | zero => norm_num
    | succ n h => rw [show n + 1 + 3 = n + 3 + 1 from rfl, pow_succ]; nlinarith
  have b : finrankEqSubmodule x ≤ 2 ^ ((x + 2) * (x + 2)) := (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans (pow_mul _ _ _).ge
  have c := Nat.pow_le_pow_right two_pos a
  have d : 0 < 2 ^ ((x + 2) * (x + 2)) := by positivity
  rw [ack_three, ack_three, Nat.sub_add_cancel (by nlinarith)]
  rw [pow_add] at c; omega
theorem ackIdentity (m n k : ℕ) : ack (m + 1) (n + k) = (ack m)^[k] (ack (m + 1) n) := by
  induction k with
  | zero => rfl
  | succ k h => rw [← add_assoc, ack_succ_succ, h, Function.iterate_succ_apply']
theorem ackBound_14 (m : ℕ) {k R : ℕ} (h : 2 * k ≤ R) : (ack (m + 1))^[k] R ≤ ack (m + 2) R := by
  have := ackIdentity (m + 1) (R - k) k
  rw [Nat.sub_add_cancel (by omega)] at this
  refine ((ack_mono_right _).iterate k (le_trans ?_ (ack_le_ack (m₁ := 2) (by omega) le_rfl))).trans this.ge
  rw [ack_two]; omega
theorem powLeAck_18 (k R : ℕ) : finrankEqSubmodule^[k] R ≤ (ack 3)^[2 * k] R :=
  (monotoneInProof.iterate_le_of_le (g := (ack 3)^[2]) ackBound_39 k R).trans (congrFun (Function.iterate_mul _ 2 k) R).ge
theorem ackBound_7 {k R : ℕ} (h : 4 * k ≤ R) : finrankEqSubmodule^[k] R ≤ ack 4 R := (powLeAck_18 k R).trans (ackBound_14 2 (by omega))
theorem ackBound_24 (m k R : ℕ) : (ack m)^[k] R ≤ ack (m + 1) (R + k) :=
  ((ack_mono_right m).iterate k (lt_ack_right _ R).le).trans (ackIdentity m R k).ge
theorem powLeAck_4 (k R : ℕ) : finrankEqSubmodule^[k] R ≤ ack 4 (R + 2 * k) := (powLeAck_18 k R).trans (ackBound_24 3 _ R)

def subringInProof_5 {K : Type} [CommRing K] (R : ℕ) (z : K) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ R ∧ (∀ i, |P.coeff i| ≤ R) ∧ Polynomial.aeval z P = 0
def submoduleAddSubmonoid {σ K : Type} [CommRing K] (R : ℕ) (P : MvPolynomial σ K) : Prop := P.totalDegree ≤ R ∧ ∀ m, subringInProof_5 R (P.coeff m)

section
open Polynomial
variable {K ι α : Type} [CommRing K] [Fintype ι] {v : ι → K} {B B' R R' : ℕ} {x y z : K}
theorem subringInProof_5.mono (h : subringInProof_5 R z) (l : R ≤ R') : subringInProof_5 R' z :=
  let ⟨P, a, b, c, d⟩ := h; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩
theorem subringInProof_235 {c : ℤ} (h : |c| ≤ R) (p : 1 ≤ R) : subringInProof_5 R (c : K) :=
  ⟨X - C c, X_sub_C_ne_zero c, (natDegree_X_sub_C c).trans_le p, fun i => by
    rcases i with _ | _ | i <;> simp [coeff_X, coeff_C, h, p, -eq_intCast], by simp⟩
theorem subringMvPowerSeries_3 (p : 1 ≤ R) : subringInProof_5 R (0 : K) := by simpa using subringInProof_235 (K := K) (c := 0) (by simp) p
theorem subringInProof_5.aIdentity (h : subringInProof_5 R z) : 1 ≤ R := by
  obtain ⟨P, a, -, c, -⟩ := h
  exact_mod_cast (Int.one_le_abs (leadingCoeff_ne_zero.2 a)).trans (c _)

variable (v B x z) in
def L : Prop := ∃ m : ι → ℤ, ∑ i, (m i).natAbs ≤ B ∧ x = ∑ i, m i * v i
variable (v B z) in
def submoduleInProof_28 : Prop := ∀ i, L v B (z * v i)
theorem L.mono (h : L v B x) (l : B ≤ B') : L v B' x := h.imp fun _ h => ⟨h.1.trans l, h.2⟩
theorem L.add (h : L v B x) (h' : L v B' y) : L v (B + B') (x + y) :=
  let ⟨m, a, b⟩ := h; let ⟨m', a', b'⟩ := h'
  ⟨m + m', (sum_le_sum fun _ _ => Int.natAbs_add_le _ _).trans (sum_add_distrib.trans_le (add_le_add a a')), by
    simp [b, b', add_mul, sum_add_distrib]⟩
theorem L.castMatrix_2 (c : ℤ) (h : L v B x) : L v (c.natAbs * B) (c * x) :=
  let ⟨m, a, b⟩ := h
  ⟨fun i => c * m i, by simpa only [Int.natAbs_mul, ← mul_sum] using Nat.mul_le_mul_left _ a, by simp [b, mul_sum, mul_assoc]⟩
theorem L.algebraMapIdentity (i : ι) : L v 1 (v i) := by
  classical
  exact ⟨fun j => if j = i then 1 else 0, by simp [apply_ite Int.natAbs], by simp⟩
theorem L.mprInProof {s : Finset α} {b : α → ℕ} {f : α → K} (h : ∀ a ∈ s, L v (b a) (f a)) : L v (∑ a ∈ s, b a) (∑ a ∈ s, f a) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, by simp, by simp⟩
  | cons a s n ih => rw [sum_cons, sum_cons]; exact (h a (mem_cons_self ..)).add (ih fun b m => h b (mem_cons_of_mem m))
theorem L.eNNRealIdentity {κ : Type} [Fintype κ] {w : κ → K} (h : L v B' x) (o : ∀ i, L w B (z * v i)) : L w (B' * B) (z * x) := by
  obtain ⟨m, a, rfl⟩ := h
  have := L.mprInProof fun i (_ : i ∈ univ) => (o i).castMatrix_2 (m i)
  rw [← sum_mul] at this
  simpa only [mul_sum, mul_left_comm z] using this.mono (Nat.mul_le_mul_right _ a)
theorem submoduleInProof_28.inlMemInr {s : Finset α} {f : α → K} (h : ∀ a ∈ s, submoduleInProof_28 v B (f a)) : submoduleInProof_28 v (B ^ s.card) (∏ a ∈ s, f a) := by
  induction s using Finset.cons_induction with
  | empty => exact fun i => by simpa using L.algebraMapIdentity i
  | cons a s n ih =>
    intro i
    rw [prod_cons, card_cons, pow_succ, mul_assoc]
    exact (ih (fun b m => h b (mem_cons_of_mem m)) i).eNNRealIdentity (h a (mem_cons_self ..))

attribute [local instance] Matrix.seminormedAddCommGroup in
theorem submoduleInProof_28.smImpl {d : ℕ} (o : submoduleInProof_28 v B (d * z)) {i₀ : ι} (e : v i₀ = 1) (d0 : 0 < d) (hd : d ≤ B) (hc : Fintype.card ι ≤ B) :
    subringInProof_5 (finrankEqSubmodule (finrankEqSubmodule B)) z := by
  have n0 : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i₀⟩
  choose m m1 prodEqMul using fun j : Fin (2 * Fintype.card ι) => submoduleInProof_28.inlMemInr (s := range j) (fun _ _ => o) i₀
  simp only [prod_const, card_range, e, mul_one] at m1 prodEqMul
  obtain ⟨t, t0, k, b⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le (Matrix.of fun i j => m j i) (by simp; omega) n0
  have p : ∀ j : Fin (2 * Fintype.card ι), B ^ j.1 ≤ B ^ (2 * B) := fun j => Nat.pow_le_pow_right (by omega) (by omega)
  have n : ‖(Matrix.of fun i j => m j i)‖ ≤ (B ^ (2 * B) : ℕ) := (Matrix.norm_le_iff (by positivity)).2 fun i j => by
    have := ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (m1 j)).trans (p j)
    rw [Matrix.of_apply, Int.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast this
  have b' : ∀ j, (t j).natAbs ≤ 2 * B * B ^ (2 * B) := fun j => by
    have := (norm_le_pi_norm t j).trans b
    rw [Fintype.card_fin, show ((2 * Fintype.card ι : ℕ) : ℝ) - Fintype.card ι = Fintype.card ι by push_cast; ring,
      div_self (by positivity), Real.rpow_one, Int.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs] at this
    have q : (1 : ℝ) ≤ (B ^ (2 * B) : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this.trans (mul_le_mul (Nat.cast_le.2 (Nat.mul_le_mul_left 2 hc)) (max_le q n) (by positivity) (by positivity))
  have s := idealLeValuationBound B
  have co : ∀ j : Fin (2 * Fintype.card ι), (∑ j, monomial j.1 (t j * d ^ j.1)).coeff j = t j * d ^ j.1 := fun j => by
    simp [coeff_monomial, Fin.val_inj]
  have dg : (∑ j, monomial j.1 (t j * d ^ j.1)).degree < (2 * Fintype.card ι : ℕ) := by
    simpa only [C_mul_X_pow_eq_monomial] using degree_sum_fin_lt fun j => t j * d ^ j.1
  refine ⟨∑ j, monomial j.1 (t j * d ^ j.1), fun z => t0 (funext fun j => ?_),
    (natDegree_le_of_degree_le dg.le).trans (le_trans (by nlinarith) (bLePow_2 _)), fun i => ?_, ?_⟩
  · simpa [z, d0.ne'] using co j
  · by_cases l : i < 2 * Fintype.card ι
    · rw [show i = (⟨i, l⟩ : Fin _).1 from rfl, co, ← Nat.cast_pow, abs_mul, Nat.abs_cast, ← Int.natCast_natAbs, ← Nat.cast_mul, Nat.cast_le]
      refine (Nat.mul_le_mul (b' _) ((Nat.pow_le_pow_left hd _).trans (p _))).trans
        (le_trans ?_ (derivIdealSheafIterate_pow_le (a := 2 * B) (b := 4 * B + 1) (by nlinarith) (by nlinarith)))
      rw [mul_assoc, ← pow_add, pow_succ', show 2 * B + 2 * B = 4 * B by ring]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    · rw [coeff_eq_zero_of_degree_lt (dg.trans_le (Nat.cast_le.2 (not_lt.1 l)))]; simp
  · have : ∀ i, ∑ j, (t j : K) * m j i = 0 := fun i => by
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrArg (Int.cast : ℤ → K) (congrFun k i)
    simp only [map_sum, aeval_monomial, map_mul, map_pow, map_natCast, eq_intCast, mul_assoc, ← mul_pow, prodEqMul, mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun i _ => by simp only [← mul_assoc, ← sum_mul, this, zero_mul]

variable (R) in
def fIff [DecidableEq ι] (c : ι → K) (e : ι → Fin (R + 1)) : K := ∏ k, c k ^ (e k).1
theorem valuationLtOne_7 [DecidableEq ι] {c : ι → K} {k : ι} (h : subringInProof_5 R (c k)) : submoduleInProof_28 (fIff R c) (finrankEqSubmodule R) (R ! * c k) := fun e => by
  have u : ∀ i ≤ R, L (fIff R c) 1 (c k ^ i * ∏ j ∈ univ.erase k, c j ^ (e j).1) := fun i l => by
    convert L.algebraMapIdentity (v := fIff R c) (Function.update e k ⟨i, by omega⟩) using 1
    rw [fIff, ← mul_prod_erase _ _ (mem_univ k), Function.update_self]
    exact congrArg _ (prod_congr rfl fun j m => by rw [Function.update_of_ne (ne_of_mem_erase m)])
  rw [show fIff R c e = _ from (mul_prod_erase _ _ (mem_univ k)).symm, mul_assoc, ← mul_assoc (c k), ← pow_succ']
  rcases (Nat.lt_succ_iff.1 (e k).2).lt_or_eq with l | l
  · simpa using ((u _ l).castMatrix_2 R !).mono (by simpa using isUnitFactorial R)
  obtain ⟨P, p0, dg, co, ev⟩ := h
  have optionEquivLeftCoeff : ∀ i, (P.coeff i).natAbs ≤ R := fun i => by have := co i; rwa [← Int.natCast_natAbs, Nat.cast_le] at this
  obtain ⟨q, hq⟩ : P.leadingCoeff ∣ R ! :=
    Int.dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 (leadingCoeff_ne_zero.2 p0)) (optionEquivLeftCoeff _))
  have q1Impl : q.natAbs ≤ R ^ R :=
    (Nat.le_of_dvd R.factorial_pos (Int.dvd_natCast.1 (Dvd.intro_left _ hq.symm))).trans (Nat.factorial_le_pow R)
  have := (L.mprInProof fun i (m : i ∈ range P.natDegree) => (u (i + (R + 1 - P.natDegree)) (by rw [mem_range] at m; omega)).castMatrix_2
    (-q * P.coeff i)).mono (B' := finrankEqSubmodule R) ((sum_le_card_nsmul _ _ (R ^ R * R) fun i _ => by
      simpa [Int.natAbs_mul] using Nat.mul_le_mul q1Impl (optionEquivLeftCoeff i)).trans (by
        rw [card_range, smul_eq_mul, ← pow_succ]
        exact (Nat.mul_le_mul_right _ dg).trans ((pow_succ' _ _).ge.trans (derivIdealSheafIterate_pow_le (by omega) le_rfl))))
  convert this using 1
  rw [aeval_eq_sum_range, sum_range_succ, add_eq_zero_iff_neg_eq] at ev
  have e : (R ! : K) = P.coeff P.natDegree * q := by exact_mod_cast congrArg (Int.cast : ℤ → K) hq
  simp only [zsmul_eq_mul] at ev
  rw [l, e, ← pow_mul_pow_sub (c k) (dg.trans R.le_succ)]
  simp only [pow_add, Int.cast_mul, Int.cast_neg, mul_assoc, ← mul_sum]
  simp only [← mul_assoc, ← sum_mul]
  rw [mul_right_comm _ (q : K), ← ev]; ring
theorem fIffEqOne [DecidableEq ι] (c : ι → K) : fIff R c 0 = 1 := by simp [fIff]
theorem addBound_135 [DecidableEq ι] (h : Fintype.card ι ≤ R) : Fintype.card (ι → Fin (R + 1)) ≤ finrankEqSubmodule R := by
  rw [Fintype.card_fun, Fintype.card_fin]; exact derivIdealSheafIterate_pow_le (by omega) (by omega)
theorem contDiffAtGtSum {s : Finset α} {f : α → K} (c : s.card ≤ R) (h : ∀ a ∈ s, subringInProof_5 R (f a)) : subringInProof_5 (finrankEqSubmodule^[4] R) (∑ a ∈ s, f a) := by
  classical
  refine submoduleInProof_28.smImpl (B := finrankEqSubmodule (finrankEqSubmodule R)) (v := fIff R fun a : s => f a) (fun e => ?_) (fIffEqOne _) R.factorial_pos ((isUnitFactorial R).trans (bLePow_2 _))
    ((addBound_135 (by simpa using c)).trans (bLePow_2 _))
  rw [← sum_coe_sort, mul_sum, sum_mul]
  exact (L.mprInProof fun (a : s) _ => valuationLtOne_7 (c := fun a : s => f a) (h a.1 a.2) e).mono (by simpa using mulLeMax (c.trans (bLePow_2 R)) le_rfl)
theorem subringMembership_17 {s : Finset α} {f : α → K} (c : s.card ≤ R) (h : ∀ a ∈ s, subringInProof_5 R (f a)) : subringInProof_5 (finrankEqSubmodule^[4] R) (∏ a ∈ s, f a) := by
  classical
  have := bLePow_2 R
  have := isUnitFactorial R
  refine submoduleInProof_28.smImpl (B := finrankEqSubmodule (finrankEqSubmodule R)) (d := R ! ^ s.card) (v := fIff R fun a : s => f a) (fun e => ?_) (fIffEqOne _) (by positivity)
    (derivIdealSheafIterate_pow_le (by omega) (by omega)) ((addBound_135 (by simpa using c)).trans (bLePow_2 _))
  rw [Nat.cast_pow, ← prod_const, ← prod_mul_distrib, ← prod_coe_sort]
  exact (submoduleInProof_28.inlMemInr (fun a _ => valuationLtOne_7 (h a.1 a.2)) e).mono (derivIdealSheafIterate_pow_le (by omega) (by simp; omega))
theorem subringInProof_5.add (h : subringInProof_5 R x) (h' : subringInProof_5 R y) (l : 2 ≤ R) : subringInProof_5 (finrankEqSubmodule^[4] R) (x + y) := by
  simpa using contDiffAtGtSum (s := univ) (f := ![x, y]) l fun a _ => by fin_cases a <;> assumption
theorem subringInProof_5.mul (h : subringInProof_5 R x) (h' : subringInProof_5 R y) (l : 2 ≤ R) : subringInProof_5 (finrankEqSubmodule^[4] R) (x * y) := by
  simpa using subringMembership_17 (s := univ) (f := ![x, y]) l fun a _ => by fin_cases a <;> assumption
theorem subringInProof_493 {n : ℕ} {c : Fin (n + 1) → K} (l : n + 1 ≤ R) (h : ∀ i, subringInProof_5 R (c i)) (e : z ^ (n + 1) = -∑ i, c i * z ^ i.1) :
    subringInProof_5 (finrankEqSubmodule^[4] R) z := by
  let w : (Fin (n + 1) → Fin (R + 1)) × Fin (n + 1) → K := fun a => z ^ a.2.1 * fIff R c a.1
  have l' := l.trans (bLePow_2 R)
  refine submoduleInProof_28.smImpl (B := finrankEqSubmodule (finrankEqSubmodule R)) (v := w) (i₀ := 0) (fun ⟨a, j⟩ => ?_) (by simp [w, fIffEqOne]) R.factorial_pos
    ((isUnitFactorial R).trans (bLePow_2 _)) ((Fintype.card_prod _ _).trans_le (mulLeMax (addBound_135 (by simpa using l)) (by simpa using l')))
  show L w _ (_ * (_ * _))
  rw [mul_assoc, ← mul_assoc z, ← pow_succ']
  rcases (Nat.lt_succ_iff.1 j.2).lt_or_eq with k | k
  · simpa using ((L.algebraMapIdentity (v := w) (a, ⟨j + 1, by omega⟩)).castMatrix_2 R !).mono (by simpa using (isUnitFactorial R).trans (bLePow_2 _))
  · convert ((L.mprInProof fun i (_ : i ∈ univ) => (valuationLtOne_7 (h i) a).eNNRealIdentity (z := z ^ i.1) fun b => L.algebraMapIdentity (v := w) (b, i)).castMatrix_2 (-1)).mono
      (B' := finrankEqSubmodule (finrankEqSubmodule R)) (by simpa using mulLeMax l' le_rfl) using 1
    simp only [k, e, Int.cast_neg, Int.cast_one, neg_mul, one_mul, mul_neg, sum_mul, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
end

section
open Polynomial
variable {K : Type} [Field K] {R : ℕ} {z : K}
theorem subringInProof_5.fderivIdentity (h : subringInProof_5 R z) : subringInProof_5 R z⁻¹ := by
  by_cases z0 : z = 0
  · rwa [z0, inv_zero, ← z0]
  obtain ⟨P, a, b, c, d⟩ := h
  let _ := invertibleOfNonzero z0
  exact ⟨P.reverse, mt reverse_eq_zero.1 a, P.reverse_natDegree_le.trans b, fun i => (coeff_reverse P i).symm ▸ c _,
    (eval₂_reverse_eq_zero_iff _ z P).2 d⟩
theorem subringInProof_237 {p : K[X]} (l : 2 ≤ R) (p0 : p ≠ 0) (d : p.natDegree ≤ R) (h : ∀ i, subringInProof_5 R (p.coeff i)) (e : p.eval z = 0) :
    subringInProof_5 (finrankEqSubmodule^[8] R) z := by
  have lc : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.2 p0
  rw [eval_eq_sum_range, sum_range_succ] at e
  generalize p.natDegree = n at *
  rcases n with _ | n
  · simp [lc] at e
  refine subringInProof_493 (R := finrankEqSubmodule^[4] R) (c := fun i => (p.coeff (n + 1))⁻¹ * p.coeff i) (d.trans (xLePow_2 _ _))
    (fun i => (h _).fderivIdentity.mul (h _) l) ?_
  simp only [mul_assoc, ← mul_sum]
  rw [← sum_range fun i => p.coeff i * z ^ i, eq_neg_of_add_eq_zero_left e, mul_neg, neg_neg, inv_mul_cancel_left₀ lc]
end

section
open MvPolynomial
variable {K σ τ α : Type} [CommRing K] {R R' : ℕ} {P Q : MvPolynomial σ K}
theorem submoduleAddSubmonoid.mono (h : submoduleAddSubmonoid R P) (l : R ≤ R') : submoduleAddSubmonoid R' P := ⟨h.1.trans l, fun m => (h.2 m).mono l⟩
theorem subringMonomial_2 {c : K} (h : subringInProof_5 R c) (m m' : σ →₀ ℕ) : subringInProof_5 R ((monomial m c).coeff m') := by
  classical
  rw [coeff_monomial]; split_ifs; exacts [h, subringMvPowerSeries_3 h.aIdentity]
theorem mvPolynomialInProof_303 {c : K} (h : subringInProof_5 R c) : submoduleAddSubmonoid R (C c : MvPolynomial σ K) := ⟨by simp, subringMonomial_2 h _⟩
theorem mvPolynomialInProof_390 (l : 1 ≤ R) (i : σ) : submoduleAddSubmonoid R (X i : MvPolynomial σ K) :=
  ⟨(totalDegree_monomial_le _ _).trans (by simpa using l), subringMonomial_2 (by simpa using subringInProof_235 (K := K) (c := 1) (by simpa using l) l) _⟩
theorem sumGt_22 {s : Finset α} {f : α → MvPolynomial σ K} (c : s.card ≤ R) (h : ∀ a ∈ s, submoduleAddSubmonoid R (f a)) : submoduleAddSubmonoid (finrankEqSubmodule^[4] R) (∑ a ∈ s, f a) :=
  ⟨(totalDegree_finsetSum_le fun a m => (h a m).1).trans (xLePow_2 _ _), fun m => by
    rw [coeff_sum]; exact contDiffAtGtSum c fun a k => (h a k).2 m⟩
theorem aevalLeDegree (h : P.totalDegree ≤ R) {m : σ →₀ ℕ} (k : m ∈ P.support) (i : σ) : m i ≤ R :=
  ((monomial_le_degreeOf i k).trans (degreeOf_le_totalDegree P i)).trans h
variable [Fintype σ] (n : Fintype.card σ ≤ R)
include n
theorem cardBound_8 (h : P.totalDegree ≤ R) : P.support.card ≤ finrankEqSubmodule R := by
  classical
  refine (card_le_card_of_injOn (t := Fintype.piFinset fun _ => range (R + 1)) (fun m : σ →₀ ℕ => ⇑m)
    (fun m k => by simpa [Nat.lt_succ_iff] using aevalLeDegree h k) DFunLike.coe_injective.injOn).trans ?_
  simpa using derivIdealSheafIterate_pow_le (a := R + 1) (b := Fintype.card σ) (x := R) (by omega) (by omega)
theorem prodMembership_9 {s : Finset α} {f : α → MvPolynomial σ K} (c : s.card ≤ R) (h : ∀ a ∈ s, submoduleAddSubmonoid R (f a)) :
    submoduleAddSubmonoid (finrankEqSubmodule^[8] R) (∏ a ∈ s, f a) := by
  classical
  have := bLePow_2 R
  refine ⟨((totalDegree_finsetProd _ _).trans (sum_le_card_nsmul _ _ R fun a m => (h a m).1)).trans
    ((mulLeMax c le_rfl).trans (powBoundInProof_27 (k := 1) (by omega) R)), fun m => ?_⟩
  rw [← prod_coe_sort, prod_congr rfl fun (a : s) _ => (f a).as_sum, prod_univ_sum, coeff_sum]
  refine contDiffAtGtSum (R := finrankEqSubmodule^[4] R) (le_trans ?_ (powBoundInProof_27 (k := 2) (by omega) R)) fun g _ => ?_
  · rw [Fintype.card_piFinset]
    exact (prod_le_pow_card _ _ (finrankEqSubmodule R) fun a _ => cardBound_8 n (h a.1 a.2).1).trans (derivIdealSheafIterate_pow_le (x := finrankEqSubmodule R) (by omega) (by simp; omega))
  · rw [← monomial_sum_prod]
    exact subringMonomial_2 (subringMembership_17 (by simpa using c) fun a _ => (h a.1 a.2).2 _) _ _
theorem submoduleAddSubmonoid.mul (h : submoduleAddSubmonoid R P) (h' : submoduleAddSubmonoid R Q) (l : 2 ≤ R) : submoduleAddSubmonoid (finrankEqSubmodule^[8] R) (P * Q) := by
  simpa using prodMembership_9 n (s := univ) (f := ![P, Q]) l fun a _ => by fin_cases a <;> assumption
theorem bindInProof_6 [Fintype τ] (n' : Fintype.card τ ≤ R) (l : 2 ≤ R) {f : τ → MvPolynomial σ K} {T : MvPolynomial τ K}
    (h : ∀ i, submoduleAddSubmonoid R (f i)) (t : submoduleAddSubmonoid R T) : submoduleAddSubmonoid (finrankEqSubmodule^[28] R) (bind₁ f T) := by
  rw [T.as_sum, map_sum]
  refine sumGt_22 (R := finrankEqSubmodule^[24] R) ((cardBound_8 n' t.1).trans (powBoundInProof_27 (k := 1) (by omega) R)) fun d m => ?_
  rw [bind₁_monomial]
  refine submoduleAddSubmonoid.mul (R := finrankEqSubmodule^[16] R) (n.trans (xLePow_2 _ _)) (mvPolynomialInProof_303 ((t.2 d).mono (xLePow_2 _ _))) (prodMembership_9 (R := finrankEqSubmodule^[8] R) (n.trans (xLePow_2 _ _))
    (((card_le_univ _).trans n').trans (xLePow_2 _ _)) fun i _ => ?_) (l.trans (xLePow_2 _ _))
  simpa only [prod_const, card_range] using prodMembership_9 n (s := range (d i)) (by simpa using aevalLeDegree t.1 m i) fun _ _ => h i
end

end PureShimuraBounds.AckLeAckLtAckRightTheory

import Mathlib

noncomputable section

open PowerSeries Finset

namespace Arithmetic.MilnorWood.GenusImpl.PointedCurveCells.HPQHsuccTheory

variable {R : Type} [CommRing R]

private def CoeffCondition_37 (n : ℕ) (p q : PowerSeries R) : Prop := ∀ i < n, coeff i p = coeff i q

private theorem CoeffCondition_37.mono {n m : ℕ} {p q : PowerSeries R} (h : CoeffCondition_37 n p q) (hm : m ≤ n) :
    CoeffCondition_37 m p q := fun i hi => h i (by omega)

private theorem CoeffCondition_37.trans {n : ℕ} {p q u : PowerSeries R} (h : CoeffCondition_37 n p q) (h' : CoeffCondition_37 n q u) :
    CoeffCondition_37 n p u := fun i hi => (h i hi).trans (h' i hi)

private theorem CoeffCondition_37.add {n : ℕ} {p p' q q' : PowerSeries R} (hp : CoeffCondition_37 n p p') (hq : CoeffCondition_37 n q q') :
    CoeffCondition_37 n (p + q) (p' + q') := fun i hi => by simp [hp i hi, hq i hi]

private theorem CoeffCondition_37.intermediateFieldGt {n : ℕ} {p p' q q' : PowerSeries R} (hp : CoeffCondition_37 n p p') (hq : CoeffCondition_37 n q q') :
    CoeffCondition_37 n (p - q) (p' - q') := fun i hi => by simp [hp i hi, hq i hi]

private theorem CoeffCondition_37.mul {n : ℕ} {p p' q q' : PowerSeries R} (hp : CoeffCondition_37 n p p') (hq : CoeffCondition_37 n q q') :
    CoeffCondition_37 n (p * q) (p' * q') := fun i hi => by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun x hx => ?_
  have hx' := mem_antidiagonal.mp hx
  rw [hp x.1 (by omega), hq x.2 (by omega)]

private theorem CoeffCondition_37.pow {n : ℕ} {p p' : PowerSeries R} (hp : CoeffCondition_37 n p p') (k : ℕ) :
    CoeffCondition_37 n (p ^ k) (p' ^ k) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul hp

private theorem CoeffCondition_37.mprInProof {n : ℕ} {ι : Type} (L : Finset ι) {p p' : ι → PowerSeries R}
    (h : ∀ i ∈ L, CoeffCondition_37 n (p i) (p' i)) : CoeffCondition_37 n (∑ i ∈ L, p i) (∑ i ∈ L, p' i) := fun k hk => by
  rw [map_sum, map_sum]
  exact sum_congr rfl fun i hi => h i hi k hk

private theorem CoeffCondition_37.coeffCondition_51 {n : ℕ} {p p' q q' : PowerSeries R} (hp0 : constantCoeff p = 0)
    (hConstantCoeffEqZero_3 : constantCoeff p' = 0) (hq0Impl : constantCoeff q = 0) (hConstantCoeffEqZero_2 : constantCoeff q' = 0) (hp : CoeffCondition_37 n p p')
    (hq : CoeffCondition_37 n q q') : CoeffCondition_37 (n + 1) (p * q) (p' * q') := fun i hi => by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun x hx => ?_
  have hx' := mem_antidiagonal.mp hx
  rcases Nat.eq_zero_or_pos x.1 with h1 | h1
  · rw [h1, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hp0, hConstantCoeffEqZero_3, zero_mul, zero_mul]
  rcases Nat.eq_zero_or_pos x.2 with h2 | h2
  · rw [h2, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hq0Impl, hConstantCoeffEqZero_2, mul_zero, mul_zero]
  rw [hp x.1 (by omega), hq x.2 (by omega)]

private theorem CoeffCondition_37.succPowSucc_4 {n e : ℕ} (he : 1 ≤ e) {p p' : PowerSeries R} (hp : CoeffCondition_37 n p p') :
    CoeffCondition_37 (n + 1) (X ^ e * p) (X ^ e * p') := fun i hi => by
  rw [coeff_X_pow_mul', coeff_X_pow_mul']
  split_ifs with h
  · exact hp _ (by omega)
  · rfl

theorem constantCoeffIdentity_27 (Ψ : PowerSeries R → PowerSeries R)
    (h0 : ∀ p, constantCoeff p = 0 → constantCoeff (Ψ p) = 0)
    (h : ∀ (n : ℕ) (p q : PowerSeries R), constantCoeff p = 0 → constantCoeff q = 0 →
      (∀ i < n, coeff i p = coeff i q) → ∀ i < n + 1, coeff i (Ψ p) = coeff i (Ψ q)) :
    ∃! p, constantCoeff p = 0 ∧ Ψ p = p := by
  set u : ℕ → PowerSeries R := fun k => Ψ^[k] 0 with hu
  have hsucc : ∀ k, u (k + 1) = Ψ (u k) := fun k => Function.iterate_succ_apply' Ψ k 0
  have hu0 : ∀ k, constantCoeff (u k) = 0 := by
    intro k
    induction k with
    | zero => simp [hu]
    | succ k ih => rw [hsucc]; exact h0 _ ih
  have hstepImpl : ∀ k, CoeffCondition_37 k (u (k + 1)) (u k) := by
    intro k
    induction k with
    | zero => exact fun _ hi => absurd hi (Nat.not_lt_zero _)
    | succ k ih =>
      have := h k _ _ (hu0 (k + 1)) (hu0 k) ih
      intro i hi
      rw [hsucc (k + 1), this i hi, ← hsucc k]
  have matrixCondition_91 : ∀ k m, k ≤ m → CoeffCondition_37 k (u m) (u k) := by
    intro k m injRingHom
    induction m, injRingHom using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m injRingHom ih => exact ((hstepImpl m).mono injRingHom).trans ih
  set p := PowerSeries.mk fun i => coeff i (u (i + 1)) with hp
  have hpu : ∀ n, CoeffCondition_37 n p (u n) := by
    intro n i hi
    rw [hp, coeff_mk]
    exact (matrixCondition_91 (i + 1) n hi i (Nat.lt_succ_self i)).symm
  have hp0 : constantCoeff p = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hp, coeff_mk, coeff_zero_eq_constantCoeff_apply]
    exact hu0 1
  refine ⟨p, ⟨hp0, ?_⟩, ?_⟩
  · ext i
    rw [h i p (u i) hp0 (hu0 i) (hpu i) i (Nat.lt_succ_self i), ← hsucc, hp, coeff_mk]
  · rintro q ⟨hq0Impl, hq⟩
    have hagreeImpl : ∀ n, CoeffCondition_37 n q p := by
      intro n
      induction n with
      | zero => exact fun _ hi => absurd hi (Nat.not_lt_zero _)
      | succ n ih =>
        have := h n q p hq0Impl hp0 ih
        intro i hi
        have hpf : Ψ p = p := by
          ext j
          rw [h j p (u j) hp0 (hu0 j) (hpu j) j (Nat.lt_succ_self j), ← hsucc, hp, coeff_mk]
        rw [← hq, ← hpf]
        exact this i hi
    ext i
    exact hagreeImpl (i + 1) i (Nat.lt_succ_self i)

def powerSeries_33 (a b : ℕ) (t : R) (Y : PowerSeries R) {ι : Type} (L : Finset ι) (c : ι → R) (e f g : ι → ℕ)
    (P : PowerSeries R) : PowerSeries R :=
  C t * ((Y ^ b - 1) - P * ∑ j ∈ range a, ((1 + P) ^ j - 1) -
    ∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i)

private theorem constantCoeffEqZero_9 {P : PowerSeries R} (hP : constantCoeff P = 0) (a : ℕ) :
    constantCoeff (∑ j ∈ range a, ((1 + P) ^ j - 1)) = 0 := by
  simp [hP]

theorem constantCoeffEqPowerSeries (a b : ℕ) (t : R) {Y : PowerSeries R} (hY : constantCoeff Y = 1) {ι : Type}
    (L : Finset ι) (c : ι → R) (e f g : ι → ℕ) (he : ∀ i ∈ L, 1 ≤ e i) :
    ∃! P, constantCoeff P = 0 ∧ powerSeries_33 a b t Y L c e f g P = P := by
  have htermImpl : ∀ (P : PowerSeries R), ∀ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i =
      X ^ e i * (C (c i) * Y ^ f i * (1 + P) ^ g i) := fun _ _ _ => by ring
  apply constantCoeffIdentity_27
  · intro P hP
    have hsum : constantCoeff (∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i) = 0 := by
      rw [sum_congr rfl (htermImpl P), map_sum]
      refine sum_eq_zero fun i hi => ?_
      rw [map_mul, map_pow, constantCoeff_X, zero_pow (by have := he i hi; omega), zero_mul]
    simp only [powerSeries_33, map_mul, map_sub, hsum, map_pow, hY, hP, constantCoeffEqZero_9 hP]
    simp
  · intro n P Q hP hQ hPQ
    have hPQ' : CoeffCondition_37 n P Q := hPQ
    have h1 : CoeffCondition_37 n (1 + P) (1 + Q) := CoeffCondition_37.add (fun _ _ => rfl) hPQ'
    have hT : CoeffCondition_37 n (∑ j ∈ range a, ((1 + P) ^ j - 1)) (∑ j ∈ range a, ((1 + Q) ^ j - 1)) :=
      CoeffCondition_37.mprInProof _ fun j _ => (h1.pow j).intermediateFieldGt fun _ _ => rfl
    have hmainImpl : CoeffCondition_37 (n + 1) (P * ∑ j ∈ range a, ((1 + P) ^ j - 1)) (Q * ∑ j ∈ range a, ((1 + Q) ^ j - 1)) :=
      CoeffCondition_37.coeffCondition_51 hP hQ (constantCoeffEqZero_9 hP a) (constantCoeffEqZero_9 hQ a) hPQ' hT
    have hsum : CoeffCondition_37 (n + 1) (∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i)
        (∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + Q) ^ g i) := by
      rw [sum_congr rfl (htermImpl P), sum_congr rfl (htermImpl Q)]
      exact CoeffCondition_37.mprInProof _ fun i hi =>
        CoeffCondition_37.succPowSucc_4 (he i hi) (CoeffCondition_37.mul (fun _ _ => rfl) (h1.pow _))
    have hallImpl : CoeffCondition_37 (n + 1) (powerSeries_33 a b t Y L c e f g P) (powerSeries_33 a b t Y L c e f g Q) :=
      CoeffCondition_37.mul (fun _ _ => rfl) (CoeffCondition_37.intermediateFieldGt (CoeffCondition_37.intermediateFieldGt (fun _ _ => rfl) hmainImpl) hsum)
    exact hallImpl

end Arithmetic.MilnorWood.GenusImpl.PointedCurveCells.HPQHsuccTheory

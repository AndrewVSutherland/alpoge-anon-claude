module

public import P.BinaryFormInterpolation.RationalMapPullbacks.Frame

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane
namespace NatDegreeMulLeReflectMulTheory
open Polynomial

section Ring
variable {R : Type} [CommRing R]

theorem coeffIdentity_15 (p : R × R) (Q : R[X]) : (natDegreeLinearLe p * Q).coeff 0 = p.2 * Q.coeff 0 := by
  simp [natDegreeLinearLe, add_mul, mul_assoc]

theorem coeffIdentity_12 (p : R × R) (Q : R[X]) (r : ℕ) :
    (natDegreeLinearLe p * Q).coeff (r + 1) = p.1 * Q.coeff r + p.2 * Q.coeff (r + 1) := by
  simp [natDegreeLinearLe, add_mul, mul_assoc, coeff_C_mul, coeff_X_mul]

theorem natDegreeLeJ (p : R × R) (j : ℕ) : (natDegreeLinearLe p ^ j).natDegree ≤ j :=
  natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left j (natDegreeLeOne_5 p))

theorem natDegreeLeSum {ι : Type} (S : Finset ι) (q : ι → R × R) (f : ι → ℕ) :
    (∏ u ∈ S, natDegreeLinearLe (q u) ^ f u).natDegree ≤ ∑ u ∈ S, f u :=
  (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun _ _ => natDegreeLeJ _ _)

theorem reflectIdentity (p : R × R) : reflect 1 (natDegreeLinearLe p) = natDegreeLinearLe (p.2, p.1) := by
  have h1 : reflect 1 (C p.1 * X) = C p.1 := by
    simp
  simp only [natDegreeLinearLe, reflect_add, h1, reflect_C]
  ring

theorem reflectEqPow (p : R × R) (j : ℕ) : reflect j (natDegreeLinearLe p ^ j) = natDegreeLinearLe (p.2, p.1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, reflect_mul _ _ (natDegreeLeJ p j) (natDegreeLeOne_5 p), ih, reflectIdentity,
      pow_succ]

theorem reflectEqProd {ι : Type} [DecidableEq ι] (S : Finset ι) (q : ι → R × R) (f : ι → ℕ) :
    reflect (∑ u ∈ S, f u) (∏ u ∈ S, natDegreeLinearLe (q u) ^ f u) = ∏ u ∈ S, natDegreeLinearLe ((q u).2, (q u).1) ^ f u := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
      reflect_mul _ _ (natDegreeLeJ _ _) (natDegreeLeSum S q f), ih, reflectEqPow]

end Ring

section Int

theorem coeffLeMul_15 {p : ℤ × ℤ} {H B : ℤ} (h1 : |p.1| ≤ H) (h2 : |p.2| ≤ H) {Q : ℤ[X]}
    (hQ : ∀ r, |Q.coeff r| ≤ B) (r : ℕ) : |(natDegreeLinearLe p * Q).coeff r| ≤ 2 * H * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hQ 0)
  have hH : 0 ≤ H := (abs_nonneg _).trans h1
  rcases r with _ | r
  · rw [coeffIdentity_15, abs_mul]
    nlinarith [abs_nonneg p.2, abs_nonneg (Q.coeff 0), hQ 0]
  · rw [coeffIdentity_12]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg p.1, abs_nonneg p.2, abs_nonneg (Q.coeff r), abs_nonneg (Q.coeff (r + 1)), hQ r,
      hQ (r + 1)]

theorem coeffLePow_6 {p : ℤ × ℤ} {H B : ℤ} (h1 : |p.1| ≤ H) (h2 : |p.2| ≤ H) {Q : ℤ[X]}
    (hQ : ∀ r, |Q.coeff r| ≤ B) (j : ℕ) (r : ℕ) : |(natDegreeLinearLe p ^ j * Q).coeff r| ≤ (2 * H) ^ j * B := by
  induction j generalizing r with
  | zero => simpa using hQ r
  | succ j ih =>
    rw [pow_succ, mul_comm (natDegreeLinearLe p ^ j) (natDegreeLinearLe p), mul_assoc, pow_succ]
    have := coeffLeMul_15 h1 h2 ih r
    linarith

theorem coeffInductionOn {ι : Type} [DecidableEq ι] (S : Finset ι) (q : ι → ℤ × ℤ) (f : ι → ℕ)
    {H B : ℤ} (h1 : ∀ u, |(q u).1| ≤ H) (h2 : ∀ u, |(q u).2| ≤ H) {Q : ℤ[X]} (hQ : ∀ r, |Q.coeff r| ≤ B) (r : ℕ) :
    |((∏ u ∈ S, natDegreeLinearLe (q u) ^ f u) * Q).coeff r| ≤ (2 * H) ^ (∑ u ∈ S, f u) * B := by
  induction S using Finset.induction_on generalizing r with
  | empty => simpa using hQ r
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_assoc, pow_add, mul_assoc]
    exact coeffLePow_6 (h1 a) (h2 a) ih (f a) r

end Int

section Field
variable {K : Type} [Field K]

theorem isCoprimeInProof {p q : K × K} (h : p.1 * q.2 ≠ p.2 * q.1) : IsCoprime (natDegreeLinearLe p) (natDegreeLinearLe q) := by
  have hd : p.2 * q.1 - p.1 * q.2 ≠ 0 := fun h' => h (by linear_combination -h')
  refine ⟨C (q.1 / (p.2 * q.1 - p.1 * q.2)), C (-p.1 / (p.2 * q.1 - p.1 * q.2)), ?_⟩
  have e1 : q.1 / (p.2 * q.1 - p.1 * q.2) * p.1 + -p.1 / (p.2 * q.1 - p.1 * q.2) * q.1 = 0 := by
    field_simp; ring
  have e2 : q.1 / (p.2 * q.1 - p.1 * q.2) * p.2 + -p.1 / (p.2 * q.1 - p.1 * q.2) * q.2 = 1 := by
    rw [show q.1 / (p.2 * q.1 - p.1 * q.2) * p.2 + -p.1 / (p.2 * q.1 - p.1 * q.2) * q.2 =
      (p.2 * q.1 - p.1 * q.2) / (p.2 * q.1 - p.1 * q.2) by ring, div_self hd]
  calc C (q.1 / (p.2 * q.1 - p.1 * q.2)) * natDegreeLinearLe p + C (-p.1 / (p.2 * q.1 - p.1 * q.2)) * natDegreeLinearLe q
      = C (q.1 / (p.2 * q.1 - p.1 * q.2) * p.1 + -p.1 / (p.2 * q.1 - p.1 * q.2) * q.1) * X +
        C (q.1 / (p.2 * q.1 - p.1 * q.2) * p.2 + -p.1 / (p.2 * q.1 - p.1 * q.2) * q.2) := by
        simp only [natDegreeLinearLe, C_add, C_mul]; ring
    _ = 1 := by rw [e1, e2]; simp

theorem notNatDegreeLeOfDvdCNeZero {p : K × K} (hp : p.1 ≠ 0) {c : K} (hc : c ≠ 0) : ¬ natDegreeLinearLe p ∣ C c := by
  intro h
  have := natDegree_le_of_dvd h (C_ne_zero.2 hc)
  rw [natDegree_C, natDegreeLinearLe, natDegree_linear hp] at this
  exact absurd this (by norm_num)


theorem dEqZero_2 {k : ℕ} (m m' : Fin k → K × K) (s c : Fin k → ℕ) (hm : ∀ v, (m v).1 ≠ 0)
    (hmm' : ∀ v, IsCoprime (natDegreeLinearLe (m v)) (natDegreeLinearLe (m' v)))
    (hmm : Pairwise fun v u => IsCoprime (natDegreeLinearLe (m v)) (natDegreeLinearLe (m u))) (P : K[X]) (d : (Σ v, Fin (s v)) → K)
    (h : (∏ w, natDegreeLinearLe (m w) ^ s w) * P + ∑ p : (Σ v, Fin (s v)), C (d p) * (natDegreeLinearLe (m p.1) ^ (p.2 : ℕ) *
      natDegreeLinearLe (m' p.1) ^ (c p.1 - p.2) * ∏ u ∈ Finset.univ.erase p.1, natDegreeLinearLe (m u) ^ (3 * s u)) = 0) :
    d = 0 := by
  suffices key : ∀ v (i : ℕ) (hi : i < s v), d ⟨v, ⟨i, hi⟩⟩ = 0 by
    funext p
    exact key p.1 p.2 p.2.2
  intro v i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  have hAlgebraMapNeZero : natDegreeLinearLe (m v) ≠ 0 := by
    intro h0
    have := congrArg (coeff · 1) h0
    simp [natDegreeLinearLe] at this
    exact hm v this
  have hD : natDegreeLinearLe (m v) ^ (i + 1) ∣ (∏ w, natDegreeLinearLe (m w) ^ s w) * P :=
    dvd_mul_of_dvd_left ((pow_dvd_pow _ hi).trans
      (Finset.dvd_prod_of_mem (fun w => natDegreeLinearLe (m w) ^ s w) (Finset.mem_univ v))) P
  have hR : ∀ p ∈ Finset.univ.erase (⟨v, ⟨i, hi⟩⟩ : Σ v, Fin (s v)), natDegreeLinearLe (m v) ^ (i + 1) ∣
      C (d p) * (natDegreeLinearLe (m p.1) ^ (p.2 : ℕ) * natDegreeLinearLe (m' p.1) ^ (c p.1 - p.2) *
        ∏ u ∈ Finset.univ.erase p.1, natDegreeLinearLe (m u) ^ (3 * s u)) := by
    rintro ⟨u, ⟨j, hj⟩⟩ hp
    have hNeInProof := Finset.ne_of_mem_erase hp
    by_cases hu : u = v
    · subst hu
      have hji : j ≠ i := fun e => hNeInProof (by subst e; rfl)
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · rw [ih j hlt hj]
        simp
      · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ hgt) _) _) _
    · have hvImpl : v ∈ Finset.univ.erase u := Finset.mem_erase.2 ⟨fun e => hu e.symm, Finset.mem_univ v⟩
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega : i + 1 ≤ 3 * s v)).trans
        (Finset.dvd_prod_of_mem (fun u' => natDegreeLinearLe (m u') ^ (3 * s u')) hvImpl)) _) _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨v, ⟨i, hi⟩⟩ : Σ v, Fin (s v)))] at h
  have h0 : natDegreeLinearLe (m v) ^ (i + 1) ∣ natDegreeLinearLe (m v) ^ i * (C (d ⟨v, ⟨i, hi⟩⟩) * (natDegreeLinearLe (m' v) ^ (c v - i) *
      ∏ u ∈ Finset.univ.erase v, natDegreeLinearLe (m u) ^ (3 * s u))) := by
    have e : natDegreeLinearLe (m v) ^ i * (C (d ⟨v, ⟨i, hi⟩⟩) * (natDegreeLinearLe (m' v) ^ (c v - i) *
        ∏ u ∈ Finset.univ.erase v, natDegreeLinearLe (m u) ^ (3 * s u))) = -((∏ w, natDegreeLinearLe (m w) ^ s w) * P +
        ∑ p ∈ Finset.univ.erase (⟨v, ⟨i, hi⟩⟩ : Σ v, Fin (s v)), C (d p) * (natDegreeLinearLe (m p.1) ^ (p.2 : ℕ) *
          natDegreeLinearLe (m' p.1) ^ (c p.1 - p.2) * ∏ u ∈ Finset.univ.erase p.1, natDegreeLinearLe (m u) ^ (3 * s u))) := by
      linear_combination h
    rw [e]
    exact (dvd_neg).2 (dvd_add hD (Finset.dvd_sum hR))
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero i hAlgebraMapNeZero)] at h0
  have hcop : IsCoprime (natDegreeLinearLe (m v)) (natDegreeLinearLe (m' v) ^ (c v - i) *
      ∏ u ∈ Finset.univ.erase v, natDegreeLinearLe (m u) ^ (3 * s u)) :=
    ((hmm' v).pow_right).mul_right (IsCoprime.prod_right fun u hu =>
      (hmm (Finset.ne_of_mem_erase hu).symm).pow_right)
  by_contra hd
  exact notNatDegreeLeOfDvdCNeZero (hm v) hd (hcop.dvd_of_dvd_mul_right h0)

end Field

end NatDegreeMulLeReflectMulTheory

end ZeroFreeHalfPlane

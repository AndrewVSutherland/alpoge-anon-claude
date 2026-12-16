module
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.CorollariesCondition

@[expose] public section

namespace Corollaries

open Polynomial

private theorem supportCoeffEqCoeff_7 (Q : ℤ[X]) {S : Finset ℕ} (h : Q.support ⊆ S) :
    supportCoeff_12 Q = ∑ i ∈ S, (Q.coeff i).natAbs :=
  Finset.sum_subset h fun i _ hi => by simp [Polynomial.notMem_support_iff.mp hi]

private theorem coeffLeSupportCoeff_7 (Q : ℤ[X]) (i : ℕ) :
    (Q.coeff i).natAbs ≤ supportCoeff_12 Q := by
  by_cases hi : i ∈ Q.support
  · exact Finset.single_le_sum (f := fun i => (Q.coeff i).natAbs) (fun _ _ => Nat.zero_le _) hi
  · simp [Polynomial.notMem_support_iff.mp hi]

private theorem supportCoeffBound_24 (P Q : ℤ[X]) :
    supportCoeff_12 (P + Q) ≤ supportCoeff_12 P + supportCoeff_12 Q := by
  classical
  rw [supportCoeffEqCoeff_7 (P + Q) (Polynomial.support_add (p := P) (q := Q)),
    supportCoeffEqCoeff_7 P Finset.subset_union_left,
    supportCoeffEqCoeff_7 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [coeff_add]; exact Int.natAbs_add_le _ _

private theorem supportCoeffIdentity_7 (P : ℤ[X]) : supportCoeff_12 (-P) = supportCoeff_12 P := by
  simp [supportCoeff_12]

private theorem supportCoeffBound_20 {ι : Type} (s : Finset ι) (f : ι → ℤ[X]) :
    supportCoeff_12 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff_12 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeff_12]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (supportCoeffBound_24 _ _).trans (Nat.add_le_add_left ih _)

private theorem monomialEqCoeff_3 (n : ℕ) (a : ℤ) (Q : ℤ[X]) (k : ℕ) :
    (monomial n a * Q).coeff k = if n ≤ k then a * Q.coeff (k - n) else 0 := by
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

private theorem monomialSubsetSupport (n : ℕ) (a : ℤ) (Q : ℤ[X]) :
    (monomial n a * Q).support ⊆ Q.support.image (· + n) := by
  intro k hk
  rw [Polynomial.mem_support_iff, monomialEqCoeff_3] at hk
  split_ifs at hk with h
  · refine Finset.mem_image.mpr ⟨k - n, ?_, by omega⟩
    rw [Polynomial.mem_support_iff]
    exact right_ne_zero_of_mul hk
  · exact absurd rfl hk

private theorem supportCoeffEqNatAbs_4 (n : ℕ) (a : ℤ) (Q : ℤ[X]) :
    supportCoeff_12 (monomial n a * Q) = a.natAbs * supportCoeff_12 Q := by
  rw [supportCoeffEqCoeff_7 _ (monomialSubsetSupport n a Q),
    Finset.sum_image (fun x _ y _ h => by simpa using h), supportCoeff_12, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [monomialEqCoeff_3]
  simp [Int.natAbs_mul]

private theorem supportCoeffBound_21 (P Q : ℤ[X]) :
    supportCoeff_12 (P * Q) ≤ supportCoeff_12 P * supportCoeff_12 Q := by
  conv_lhs => rw [P.as_sum_support, Finset.sum_mul]
  refine (supportCoeffBound_20 _ _).trans ?_
  rw [supportCoeff_12, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (supportCoeffEqNatAbs_4 _ _ _).le

private def CastRingHomSupportCoeffCondition (H : ℕ) (e : ℤ) (B : ℚ) (P : ℚ[X]) : Prop :=
  ∃ Q : ℤ[X], Q.map (Int.castRingHom ℚ) = ((H : ℚ) ^ e) • P ∧ (supportCoeff_12 Q : ℚ) ≤ B

private theorem CastRingHomSupportCoeffCondition.andEventuallyFilter {H : ℕ} {e : ℤ} {B B' : ℚ} {P : ℚ[X]}
    (h : CastRingHomSupportCoeffCondition H e B P) (hB : B ≤ B') : CastRingHomSupportCoeffCondition H e B' P := by
  obtain ⟨Q, hQ, hb⟩ := h
  exact ⟨Q, hQ, hb.trans hB⟩

private theorem CastRingHomSupportCoeffCondition.add {H : ℕ} {e : ℤ} {B B' : ℚ} {P P' : ℚ[X]}
    (h : CastRingHomSupportCoeffCondition H e B P) (h' : CastRingHomSupportCoeffCondition H e B' P') : CastRingHomSupportCoeffCondition H e (B + B') (P + P') := by
  obtain ⟨Q, hQ, hb⟩ := h
  obtain ⟨Q', hQ', hb'⟩ := h'
  refine ⟨Q + Q', by rw [Polynomial.map_add, hQ, hQ', smul_add], ?_⟩
  calc (supportCoeff_12 (Q + Q') : ℚ) ≤ (supportCoeff_12 Q + supportCoeff_12 Q' : ℕ) := by
        exact_mod_cast supportCoeffBound_24 Q Q'
    _ ≤ B + B' := by push_cast; linarith

private theorem CastRingHomSupportCoeffCondition.mprInProof {H : ℕ} {e : ℤ} {ι : Type} (s : Finset ι) (B : ι → ℚ)
    (f : ι → ℚ[X]) (h : ∀ i ∈ s, CastRingHomSupportCoeffCondition H e (B i) (f i)) :
    CastRingHomSupportCoeffCondition H e (∑ i ∈ s, B i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp [supportCoeff_12]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem CastRingHomSupportCoeffCondition.algebraMapInProof_6 {H : ℕ} {e : ℤ} {B : ℚ} {P : ℚ[X]} (c : ℤ)
    (h : CastRingHomSupportCoeffCondition H e B P) : CastRingHomSupportCoeffCondition H e (c.natAbs * B) (C (c : ℚ) * P) := by
  obtain ⟨Q, hQ, hb⟩ := h
  refine ⟨C c * Q, ?_, ?_⟩
  · rw [Polynomial.map_mul, hQ, Polynomial.map_C, mul_smul_comm]
    rfl
  · rw [← monomial_zero_left, supportCoeffEqNatAbs_4]
    push_cast
    exact mul_le_mul_of_nonneg_left hb (by positivity)

private theorem CastRingHomSupportCoeffCondition.shift {H : ℕ} (hH : 1 ≤ H) {e : ℤ} {B : ℚ} {P : ℚ[X]} (d : ℕ)
    (h : CastRingHomSupportCoeffCondition H e B P) : CastRingHomSupportCoeffCondition H (e + d) ((H : ℚ) ^ d * B) P := by
  obtain ⟨Q, hQ, hb⟩ := h
  have hH0 : (H : ℚ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  refine ⟨C ((H : ℤ) ^ d) * Q, ?_, ?_⟩
  · rw [Polynomial.map_mul, hQ, Polynomial.map_C, zpow_add₀ hH0, zpow_natCast, mul_comm,
      mul_smul]
    simp [Polynomial.smul_eq_C_mul, mul_comm, mul_left_comm]
    ring
  · rw [← monomial_zero_left, supportCoeffEqNatAbs_4]
    push_cast
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    push_cast
    exact mul_le_mul_of_nonneg_left hb (by positivity)

private theorem CastRingHomSupportCoeffCondition.mul {H : ℕ} (hH : 1 ≤ H) {e f : ℤ} {B B' : ℚ} {P P' : ℚ[X]}
    (h : CastRingHomSupportCoeffCondition H e B P) (h' : CastRingHomSupportCoeffCondition H f B' P') :
    CastRingHomSupportCoeffCondition H (e + f) (B * B') (P * P') := by
  obtain ⟨Q, hQ, hb⟩ := h
  obtain ⟨Q', hQ', hb'⟩ := h'
  have hH0 : (H : ℚ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  refine ⟨Q * Q', ?_, ?_⟩
  · rw [Polynomial.map_mul, hQ, hQ', smul_mul_smul_comm, zpow_add₀ hH0]
  · calc (supportCoeff_12 (Q * Q') : ℚ) ≤ (supportCoeff_12 Q * supportCoeff_12 Q' : ℕ) := by
          exact_mod_cast supportCoeffBound_21 Q Q'
      _ ≤ B * B' := by
          push_cast
          exact mul_le_mul hb hb' (by positivity) ((Nat.cast_nonneg _).trans hb)


private theorem memSingletonPolynomial (H : ℕ) : CastRingHomSupportCoeffCondition H 0 1 (1 : ℚ[X]) :=
  by
  refine ⟨1, by simp, ?_⟩
  rw [supportCoeffEqCoeff_7 1 (S := {0}) fun i hi => Finset.mem_singleton.mpr
    (by simpa [Polynomial.mem_support_iff, Polynomial.coeff_one, eq_comm] using hi)]
  simp

private theorem CastRingHomSupportCoeffCondition.zpowAddZpowNatCast {H : ℕ} (hH : 1 ≤ H) {e : ℤ} {B : ℚ} {P : ℚ[X]} (m : ℕ)
    (h : CastRingHomSupportCoeffCondition H e B (C ((H : ℚ) ^ m) * P)) : CastRingHomSupportCoeffCondition H (e + m) B P := by
  obtain ⟨Q, hQ, hb⟩ := h
  have hH0 : (H : ℚ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  refine ⟨Q, ?_, hb⟩
  rw [hQ, zpow_add₀ hH0, zpow_natCast, mul_smul, Polynomial.smul_eq_C_mul ((H : ℚ) ^ m)]

theorem zpowAdd_2 : PolynomialNatAbsCondition := by
  intro H hH
  have expInProof_149 : 1 ≤ H := by omega
  have hH0 : (H : ℚ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  have mvPolynomialEval_43 : (2 : ℚ) ≤ H := by exact_mod_cast hH
  have realInProof_46 : (0 : ℚ) < H := by linarith
  have hz : ∀ a b : ℤ, (H : ℚ) ^ (a + b) = (H : ℚ) ^ a * (H : ℚ) ^ b := fun a b => zpow_add₀ hH0 a b
  have hzpos : ∀ a : ℤ, 0 < (H : ℚ) ^ a := fun a => zpow_pos realInProof_46 a
  have hsq : ∀ e : ℤ, (H : ℚ) ^ (2 * (e + 1)) = (H : ℚ) ^ (2 * e) * ((H : ℚ) * H) := by
    intro e
    rw [mul_add, hz, mul_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, sq]
  have hmono : ∀ (e e' : ℤ) (P : ℚ[X]), e ≤ e' → PolynomialCastRingHomCondition H e P → PolynomialCastRingHomCondition H e' P := by
    intro e e' P hee h
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hee)
    have heImpl : e' = e + d := by omega
    subst heImpl
    refine (CastRingHomSupportCoeffCondition.shift expInProof_149 d h).andEventuallyFilter ?_
    rw [mul_add, hz, show 2 * (d : ℤ) = ((2 * d : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (hzpos _).le
  refine ⟨hmono, fun e => ⟨0, by simp, by simpa [supportCoeff_12] using (hzpos _).le⟩,
    ⟨Polynomial.X, by simp, by simp [supportCoeff_12]⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro c hc
    have h := (((memSingletonPolynomial H).algebraMapInProof_6 c).shift expInProof_149 1)
    simp only [mul_one, Nat.cast_one, zero_add] at h
    refine h.andEventuallyFilter ?_
    have hc' : (c.natAbs : ℚ) ≤ H := by exact_mod_cast hc
    rw [pow_one, show (2 * (1 : ℤ)) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    nlinarith
  ·
    intro e f P Q hP hQ
    refine (CastRingHomSupportCoeffCondition.mul expInProof_149 hP hQ).andEventuallyFilter ?_
    rw [mul_add, hz]
  ·
    intro e P Q hP hQ
    refine ((CastRingHomSupportCoeffCondition.add hP hQ).shift expInProof_149 1).andEventuallyFilter ?_
    rw [hsq, pow_one]
    have h2 : 0 ≤ ((H : ℚ) - 2) * H * (H : ℚ) ^ (2 * e) :=
      mul_nonneg (mul_nonneg (by linarith) realInProof_46.le) (hzpos _).le
    nlinarith [h2]
  ·
    intro e P ⟨Q, hQ, hb⟩
    exact ⟨-Q, by rw [Polynomial.map_neg, hQ, smul_neg], by rw [supportCoeffIdentity_7]; exact hb⟩
  ·
    intro e c P hc hP
    refine ((CastRingHomSupportCoeffCondition.algebraMapInProof_6 c hP).shift expInProof_149 1).andEventuallyFilter ?_
    have hc' : (c.natAbs : ℚ) ≤ H := by exact_mod_cast hc
    rw [hsq, pow_one]
    have h2 : 0 ≤ ((H : ℚ) - c.natAbs) * H * (H : ℚ) ^ (2 * e) :=
      mul_nonneg (mul_nonneg (by linarith) realInProof_46.le) (hzpos _).le
    nlinarith [h2]
  ·
    intro e m L P hL0Impl hDifferentiableOnStrictBound hP
    obtain ⟨k, hk⟩ := hDifferentiableOnStrictBound
    have h := CastRingHomSupportCoeffCondition.algebraMapInProof_6 k hP
    have aevalEqEvalEval : C (k : ℚ) * (C (L : ℚ) * P) = C ((H : ℚ) ^ m) * P := by
      rw [← mul_assoc, ← C_mul]
      congr 2
      exact_mod_cast (by rw [hk]; ring : (k * L : ℤ) = (H : ℤ) ^ m)
    rw [aevalEqEvalEval] at h
    refine (h.zpowAddZpowNatCast expInProof_149 m).andEventuallyFilter ?_
    have injRingHom : k.natAbs ≤ H ^ m := by
      have h1 : ((H : ℤ) ^ m).natAbs = L.natAbs * k.natAbs := by rw [hk, Int.natAbs_mul]
      rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
      have : 1 ≤ L.natAbs := Int.natAbs_pos.mpr hL0Impl
      rw [h1]
      exact Nat.le_mul_of_pos_left _ this
    have hkm' : (k.natAbs : ℚ) ≤ (H : ℚ) ^ m := by exact_mod_cast injRingHom
    rw [mul_add, hz, show 2 * (m : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    have : (H : ℚ) ^ m ≤ (H : ℚ) ^ (2 * m) := pow_le_pow_right₀ (by linarith) (by omega)
    have hp := hzpos (2 * e)
    nlinarith
  ·
    intro e P ⟨Q, hQ, hb⟩
    have hdvd : (Polynomial.X : ℤ[X]) ^ 3 ∣ Q := by
      refine Polynomial.X_pow_dvd_iff.mpr fun d hd => ?_
      have h := congrArg (fun R => Polynomial.coeff R d) hQ
      simpa [coeff_X_pow_mul', show ¬ 3 ≤ d by omega] using h
    obtain ⟨Q', rfl⟩ := hdvd
    refine ⟨Q', ?_, ?_⟩
    · apply mul_left_cancel₀ (pow_ne_zero 3 (Polynomial.X_ne_zero : (Polynomial.X : ℚ[X]) ≠ 0))
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X] at hQ
      rw [hQ, mul_smul_comm]
    · rw [Polynomial.X_pow_eq_monomial, supportCoeffEqNatAbs_4] at hb
      simpa using hb
  ·
    intro A B w w' v M hM hA hB hvImpl k hk
    rw [PowerSeries.coeff_mul]
    have htermImpl : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        CastRingHomSupportCoeffCondition H (v k) ((H : ℚ) ^ (2 * v k))
        (PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 B) := by
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have h := CastRingHomSupportCoeffCondition.mul expInProof_149 (hA p.1 (by omega)) (hB p.2 (by omega))
      rw [← hz, ← mul_add] at h
      exact hmono _ _ _ (by rw [← hp]; exact hvImpl p.1 p.2 (by omega)) h
    have hs := (CastRingHomSupportCoeffCondition.mprInProof _ _ _ htermImpl).shift expInProof_149 1
    refine hs.andEventuallyFilter ?_
    rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, hsq, pow_one]
    have hk1Impl : ((k + 1 : ℕ) : ℚ) ≤ H := by exact_mod_cast (by omega : k + 1 ≤ H)
    have h2 : 0 ≤ ((H : ℚ) - ((k + 1 : ℕ) : ℚ)) * H * (H : ℚ) ^ (2 * v k) :=
      mul_nonneg (mul_nonneg (by linarith) realInProof_46.le) (hzpos _).le
    nlinarith [h2]
  ·
    intro e E P ⟨Q, hQ, hb⟩ heE
    refine ⟨C ((H : ℤ) ^ (E - e)) * Q, ?_, fun i => ?_⟩
    · rw [Polynomial.map_mul, hQ, Polynomial.map_C, zpow_natCast, mul_smul_comm, map_pow,
        map_natCast, ← Polynomial.smul_eq_C_mul, smul_smul, ← pow_add, Nat.add_sub_cancel' heE]
    · have hb' : supportCoeff_12 Q ≤ H ^ (2 * e) := by
        have : (H : ℚ) ^ (2 * (e : ℤ)) = ((H ^ (2 * e) : ℕ) : ℚ) := by
          rw [show 2 * (e : ℤ) = ((2 * e : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
          push_cast
          ring
        rw [this] at hb
        exact_mod_cast hb
      calc (Polynomial.coeff (C ((H : ℤ) ^ (E - e)) * Q) i).natAbs
          ≤ supportCoeff_12 (C ((H : ℤ) ^ (E - e)) * Q) := coeffLeSupportCoeff_7 _ _
        _ = H ^ (E - e) * supportCoeff_12 Q := by
          rw [← monomial_zero_left, supportCoeffEqNatAbs_4, Int.natAbs_pow, Int.natAbs_natCast]
        _ ≤ H ^ (E - e) * H ^ (2 * e) := Nat.mul_le_mul_left _ hb'
        _ = H ^ (E + e) := by rw [← pow_add]; congr 1; omega

end Corollaries

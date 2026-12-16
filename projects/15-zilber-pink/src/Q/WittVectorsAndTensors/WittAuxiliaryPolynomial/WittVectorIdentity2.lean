module
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.Loc
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction2

@[expose] public section

noncomputable section
namespace WittVectorDegrees
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type*} [Field K] [CharP K p] {Φ : MulCompatibleAddSubgroups K} {τ : K}

namespace ToIAddCoeffZeroTheory

theorem coeffIdentity_24 {S : Type*} [CommRing S] (a : WittVector p S) (r : ℕ) :
    (a ^ r).coeff 0 = a.coeff 0 ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, pow_succ, WittVector.mul_coeff_zero, ih]
theorem wittVectorIdentity_9 {S : Type*} [CommRing S] [CharP S p] {m : ℕ} {v : WittVector p S}
    (hvImpl : v.coeff 0 = 1) (a : ℕ) :
    WittVector.truncate (m + 1) (v ^ a) = WittVector.truncate (m + 1) (v ^ (a % p ^ m)) := by
  conv_lhs => rw [← Nat.div_add_mod a (p ^ m), pow_add, pow_mul]
  rw [map_mul, map_pow (WittVector.truncate (m + 1)) (v ^ p ^ m), wittVectorEqOne hvImpl, one_pow, one_mul]
omit [Fact p.Prime] in
theorem wittVectorEqA_2 {S : Type*} [CommRing S] (a : WittVector p S) (ha : a.coeff 0 = 1) :
    wittVector_7 p (fun j => a.coeff j) = a :=
  WittVector.ext fun j => by rcases j with _ | j <;> simp [wittVector_7, ha]
end ToIAddCoeffZeroTheory

open ToIAddCoeffZeroTheory in
theorem wittVectorIdentity_27 (hΦ : Loc Φ τ) {m E : ℕ} {e : Fin n → ℕ} {i0 : Fin n} (he : ¬ p ∣ e i0)
    (hE : ∀ i, e i + m + 1 ≤ E) {Z : WittVector p K} {S η : Fin n → WittVector p K}
    (hZImpl : AnalyticAtCondition Φ 0 m Z) (hZ0 : Z.coeff 0 = τ) (hS : ∀ i, AnalyticAtCondition Φ 0 m (S i))
    (hS0 : ∀ i, Φ.U ((S i).coeff 0)) (hη : ∀ i, AnalyticAtCondition Φ (-(E : ℤ)) m (η i)) :
    ∃ y : V n → K, (∀ i, y (i, 0) ∈ Φ.F (-(e i : ℤ))) ∧
      (∀ i j, 1 ≤ j → j ≤ m → y (i, j) ∈ Φ.F (wyImpl p i0 (i, j))) ∧
      ∀ i, WittVector.truncate (m + 1) (Z ^ e i * S i + η i) =
        WittVector.truncate (m + 1) (chartImpl p e i0 y i) := by
  have hp : p.Prime := Fact.out
  have hm := hΦ.mono
  have hτ := hΦ.ne
  obtain ⟨u, hZu, hCocompact⟩ : ∃ u, Z = WittVector.teichmuller p τ * u ∧
      u = WittVector.teichmuller p τ⁻¹ * Z :=
    ⟨_, by rw [← mul_assoc, ← map_mul (WittVector.teichmuller p), mul_inv_cancel₀ hτ, map_one,
      one_mul], rfl⟩
  have hu0 : u.coeff 0 = 1 := by rw [hCocompact, wittVectorEqCoeff]; simp [hZ0, hτ]
  have hu1 : AnalyticAtCondition Φ 1 m u := by rw [hCocompact]; exact (AnalyticAtCondition.mul (AnalyticAtCondition.lamWittVector hΦ.inv) hZImpl).of_eqImpl (add_zero 1)
  have hSpecEqFromSpec : CoeffCondition_3 Φ 0 m u := fun j hj => by
    rcases j with _ | j
    · simpa [hu0] using Φ.one
    · exact hm (mul_le_mul_of_nonneg_right (by omega) (by positivity)) (hu1 _ hj)
  obtain ⟨c, hc⟩ : ∃ c : Fin n → K, ∀ i, c i = (Z ^ e i * S i + η i).coeff 0 := ⟨_, fun _ => rfl⟩
  have hq : ∀ i, Φ.U ((S i).coeff 0 + (η i).coeff 0 * τ⁻¹ ^ e i) := fun i =>
    hΦ.loc _ _ (hS0 i) (hm (by have := hE i; simp only [pow_zero, mul_one]; omega)
      (Φ.mul (hη i 0 (Nat.zero_le _)) (Φ.pow hΦ.inv (e i))))
  have hc' : ∀ i, c i = τ ^ e i * ((S i).coeff 0 + (η i).coeff 0 * τ⁻¹ ^ e i) := fun i => by
    rw [hc, WittVector.add_coeff_zero, WittVector.mul_coeff_zero, coeffIdentity_24, hZ0]
    linear_combination (-(η i).coeff 0) * mul_inv_cancel₀ (pow_ne_zero (e i) hτ)
  have hcneImpl : ∀ i, c i ≠ 0 := fun i => by rw [hc' i]; exact mul_ne_zero (pow_ne_zero _ hτ) (hq i).1
  obtain ⟨B, hBd⟩ : ∃ B : _ → WittVector p K,
      ∀ i, B i = WittVector.teichmuller p (c i)⁻¹ * (Z ^ e i * S i + η i) := ⟨_, fun _ => rfl⟩
  have hAB : ∀ i, Z ^ e i * S i + η i = WittVector.teichmuller p (c i) * B i := fun i => by
    rw [hBd i, ← mul_assoc, ← map_mul (WittVector.teichmuller p), mul_inv_cancel₀ (hcneImpl i),
      map_one, one_mul]
  have hB0 : ∀ i, (B i).coeff 0 = 1 := fun i => by
    rw [hBd i, wittVectorEqCoeff, ← hc i]; simp [hcneImpl i]
  obtain ⟨G, differentiableAtInProof_33⟩ : ∃ G : _ → WittVector p K, ∀ i, G i =
      WittVector.teichmuller p (τ ^ e i * (c i)⁻¹) * S i +
        WittVector.teichmuller p (c i)⁻¹ * η i * u ^ (p ^ m * e i - e i) := ⟨_, fun _ => rfl⟩
  have hpe : ∀ k : ℕ, k + (p ^ m * k - k) = p ^ m * k := fun k =>
    Nat.add_sub_of_le (Nat.le_mul_of_pos_left k (pow_pos hp.pos m))
  have hbasisApply : ∀ i, WittVector.truncate (m + 1) (B i) =
      WittVector.truncate (m + 1) (u ^ e i * G i) := fun i => by
    have e1 : B i = WittVector.teichmuller p (τ ^ e i * (c i)⁻¹) * u ^ e i * S i +
        WittVector.teichmuller p (c i)⁻¹ * η i := by
      simp only [hBd i, hZu, mul_pow, ← map_pow, map_mul]; ring
    have e2 : u ^ e i * G i = WittVector.teichmuller p (τ ^ e i * (c i)⁻¹) * u ^ e i * S i +
        WittVector.teichmuller p (c i)⁻¹ * η i * (u ^ p ^ m) ^ e i := by
      rw [← pow_mul, ← hpe (e i), pow_add, differentiableAtInProof_33 i]; ring
    rw [e1, e2, map_add, map_add, map_mul (WittVector.truncate (m + 1))
      (WittVector.teichmuller p (c i)⁻¹ * η i), map_pow, wittVectorEqOne hu0, one_pow, mul_one]
  have hG0Impl : ∀ i, (G i).coeff 0 = 1 := fun i => by
    simpa [hB0, WittVector.mul_coeff_zero, coeffIdentity_24, hu0] using
      (wittVectorIffCoeff.1 (hbasisApply i) 0 (Nat.zero_le m)).symm
  have hIMembership : ∀ i, AnalyticAtCondition Φ 0 m (G i) := fun i => by
    rw [differentiableAtInProof_33 i]
    refine (AnalyticAtCondition.mul (AnalyticAtCondition.lamWittVector (γ := 0) ?_) (hS i)).add ((CoeffCondition_3.toI hm
      (CoeffCondition_3.mul hm (AnalyticAtCondition.toR hm (AnalyticAtCondition.mul (AnalyticAtCondition.lamWittVector (γ := e i) ?_) (hη i))) (CoeffCondition_3.pow hm hSpecEqFromSpec _))).mono
        hm (by have := hE i; omega))
    · rw [hc' i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hτ), one_mul]
      exact (hq i).2.2
    · rw [hc' i, mul_inv, ← inv_pow]; simpa using Φ.mul (Φ.pow hΦ.inv (e i)) (hq i).2.2
  obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_of_coprime 1
    (Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hp).2 he).symm) (pow_pos hp.pos m).ne'
  obtain ⟨R, hInsertNotMem⟩ : ∃ R, R = G i0 ^ a := ⟨_, rfl⟩
  have hR0Impl : R.coeff 0 = 1 := by rw [hInsertNotMem, coeffIdentity_24, hG0Impl, one_pow]
  have hRI : AnalyticAtCondition Φ 0 m R := by rw [hInsertNotMem]; simpa using AnalyticAtCondition.pow (hIMembership i0) a
  obtain ⟨v, hValuationPolynomial⟩ : ∃ v, v = u * R := ⟨_, rfl⟩
  have hWittVectorIdentity_14 : WittVector.truncate (m + 1) (v ^ e i0) = WittVector.truncate (m + 1) (B i0) := by
    rw [hbasisApply i0, hValuationPolynomial, mul_pow, map_mul, map_mul, hInsertNotMem, ← pow_mul', wittVectorIdentity_9 (hG0Impl i0), ha,
      ← wittVectorIdentity_9 (hG0Impl i0), pow_one]
  obtain ⟨D, hDd⟩ : ∃ D : _ → WittVector p K, ∀ i, D i = G i * R ^ (p ^ m * e i - e i) :=
    ⟨_, fun _ => rfl⟩
  have rationalInProof_3 : ∀ i, WittVector.truncate (m + 1) (v ^ e i * D i) =
      WittVector.truncate (m + 1) (B i) := fun i => by
    have e3Impl : v ^ e i * D i = u ^ e i * G i * (R ^ p ^ m) ^ e i := by
      rw [← pow_mul, ← hpe (e i), pow_add, hValuationPolynomial, hDd i]; ring
    rw [e3Impl, hbasisApply i, map_mul (WittVector.truncate (m + 1)) (u ^ e i * G i),
      map_pow (WittVector.truncate (m + 1)) (R ^ p ^ m), wittVectorEqOne hR0Impl, one_pow, mul_one]
  obtain ⟨y, hy0, hDistIdentity_5, hyi⟩ : ∃ y : V n → K, (∀ i, y (i, 0) = c i) ∧
      (∀ j, j ≠ 0 → y (i0, j) = v.coeff j) ∧
      (∀ i j, i ≠ i0 → j ≠ 0 → y (i, j) = (D i).coeff j) :=
    ⟨fun x => if x.2 = 0 then c x.1 else if x.1 = i0 then v.coeff x.2 else (D x.1).coeff x.2,
      fun i => by simp, fun j hj => by simp [hj], fun i j hi hj => by simp [hi, hj]⟩
  have honeImpl : ∀ i (w : WittVector p K), w.coeff 0 = 1 →
      (∀ j, j ≠ 0 → y (i, j) = w.coeff j) → wittVector_7 p (fun j => y (i, j)) = w := fun i w hw h =>
    WittVector.ext fun j => by rcases j with _ | j <;> simp [wittVector_7, hw, h]
  have hv1 := honeImpl i0 v (by rw [hValuationPolynomial, WittVector.mul_coeff_zero, hu0, hR0Impl, one_mul]) hDistIdentity_5
  refine ⟨y, fun i => by rw [hy0, hc' i]; simpa using Φ.mul (Φ.pow hΦ.mem (e i)) (hq i).2.1,
    fun i j hj1 hjm => ?_, fun i => ?_⟩
  · have hj0 : j ≠ 0 := by omega
    by_cases hi : i = i0
    · rw [hi, hDistIdentity_5 j hj0, hValuationPolynomial]; simpa [wyImpl, hj0] using AnalyticAtCondition.mul hu1 hRI j hjm
    · rw [hyi i j hi hj0, hDd i]
      simpa [wyImpl, hi] using (hIMembership i).mul (AnalyticAtCondition.pow hRI _) j hjm
  · rw [hAB i, map_mul]
    unfold chartImpl
    by_cases hi : i = i0
    · subst hi
      rw [← hWittVectorIdentity_14, if_pos rfl, mul_one, hy0, hv1, map_mul]
    · rw [← rationalInProof_3 i, if_neg hi, hy0, hv1, honeImpl i (D i) (by
        rw [hDd i, WittVector.mul_coeff_zero, coeffIdentity_24, hG0Impl, hR0Impl, one_pow, one_mul])
          (fun j hj => hyi i j hi hj), mul_assoc,
        map_mul (WittVector.truncate (m + 1)) (WittVector.teichmuller p (c i))]
end WittVectorDegrees

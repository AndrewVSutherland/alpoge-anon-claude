module
public import P.DiophantineApplications.AbcStatementSettings.ArithmeticCondition2
public import P.DiophantineApplications.BoundedHeightCurvePoints.UnfoldVAdd
public import P.DiophantineApplications.BoundedHeightCurvePoints.UnfoldVAdd2
public import P.DiophantineApplications.BoundedHeightCurvePoints.SubNeZeroValuation

@[expose] public section

noncomputable section

namespace Arithmetic.SuperellipticCurves

open NumberField IsDedekindDomain Arithmetic.IsDedekindDomainHeightOneSpectrumTheory

private theorem vAddEqZero_5 {L : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L)) :
    vAdd v (1 : L) = 0 := by
  simp [vAdd]

private theorem vAddIdentity_5 {L ι : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L))
    (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, f i ≠ 0) :
    vAdd v (∏ i ∈ s, f i) = ∑ i ∈ s, vAdd v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vAddEqZero_5]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      unfoldVAdd L v _ _ (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem vAddIdentity_3 {L : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L)) {z : L}
    (hz : z ≠ 0) (n : ℕ) : vAdd v (z ^ n) = n * vAdd v z := by
  induction n with
  | zero => simp [vAddEqZero_5]
  | succ n ih =>
    rw [pow_succ, unfoldVAdd L v _ _ (pow_ne_zero n hz) hz, ih]
    push_cast
    ring

private theorem rangeIdentity_148 {k : ℕ} (g : Fin (k + 2) → ℤ) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2), (g p.1 + g p.2) =
      ((k : ℤ) + 1) * ∑ a, g a := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hsplit : ∀ a b : Fin (k + 2), (if a < b then g a + g b else 0) =
      (if a < b then g a else 0) + (if a < b then g b else 0) := by
    intro a b
    split_ifs <;> simp
  simp only [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => if a < b then g b else 0), ← Finset.sum_add_distrib]
  have hptImpl : ∀ a : Fin (k + 2), ∑ b, ((if a < b then g a else 0) + (if b < a then g a else 0)) =
      ((k : ℤ) + 1) * g a := by
    intro a
    have h1 : ∀ b : Fin (k + 2), (if a < b then g a else 0) + (if b < a then g a else 0) =
        if b ≠ a then g a else 0 := by
      intro b
      rcases lt_trichotomy a b with h | h | h
      · simp [h, ne_of_gt h, not_lt_of_gt h]
      · simp [h]
      · simp [h, ne_of_lt h, not_lt_of_gt h]
    simp only [h1]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    simp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, hptImpl]

private theorem gcdDvdN {N r n : ℕ} (hr : 0 < r) (h : N ∣ r * n) : N / Nat.gcd N r ∣ n := by
  have hg : 0 < Nat.gcd N r := Nat.gcd_pos_of_pos_right N hr
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  refine hcop.dvd_of_dvd_mul_left ?_
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hg
  rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right N r), ← mul_assoc, mul_comm (Nat.gcd N r),
    Nat.div_mul_cancel (Nat.gcd_dvd_left N r), hc]

private theorem addIdentity_1109 (k : ℕ) :
    2 * ((k + 2).choose 2 : ℤ) = (k + 2) * (k + 1) ∧
      ((k + 3).choose 2 : ℤ) = (k + 2).choose 2 + (k + 2) := by
  have h1 : ∀ n : ℕ, 2 * (n + 1).choose 2 = (n + 1) * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right, mul_add, ih]
      ring
  have h2 : (k + 3).choose 2 = (k + 2).choose 1 + (k + 2).choose 2 := Nat.choose_succ_succ' (k + 2) 1
  rw [Nat.choose_one_right] at h2
  constructor
  · have := h1 (k + 1)
    have h3 : ((2 * (k + 2).choose 2 : ℕ) : ℤ) = ((k + 2) * (k + 1) : ℕ) := by exact_mod_cast this
    push_cast at h3
    exact h3
  · rw [h2]
    push_cast
    ring

theorem hnormInjective : NumberFieldHeightOneSpectrum_71 := by
  intro L _ _ N k ρ x x₀ z v hnorm hx hx₀ hz hUnivGtGood hnormInProof rangeInProof_117 m hm
  have hinj : Function.Injective (aevalIdentity_13 ρ) := hnorm.2
  have hd : ∀ a, x - aevalIdentity_13 ρ a ≠ 0 := fun a => Finset.prod_ne_zero_iff.mp hx a (Finset.mem_univ a)
  have hd₀ : ∀ a, x₀ - aevalIdentity_13 ρ a ≠ 0 := fun a => Finset.prod_ne_zero_iff.mp hx₀ a (Finset.mem_univ a)
  have hFinrankLtLog : ∀ a b, a ≠ b → vAdd v (aevalIdentity_13 ρ a - aevalIdentity_13 ρ b) = 0 := by
    intro a b hab
    by_contra h
    exact hUnivGtGood ⟨a, b, hab, h⟩
  have hVAddIdentity_8 : ∀ a, vAdd v (x₀ - aevalIdentity_13 ρ a) = 0 := by
    intro a
    by_contra h
    exact hnormInProof ⟨a, h⟩
  obtain ⟨a₁, ha₁⟩ := rangeInProof_117
  set o : Fin (k + 2) → ℤ := fun a => vAdd v (x - aevalIdentity_13 ρ a) with ho
  have hminImpl : ∀ a b, a ≠ b → min (o a) (o b) ≤ 0 ∧ (o a ≠ o b → min (o a) (o b) = 0) := by
    intro a b hab
    have hsub : (x - aevalIdentity_13 ρ a) - (x - aevalIdentity_13 ρ b) = aevalIdentity_13 ρ b - aevalIdentity_13 ρ a := by ring
    have hNeInProof : x - aevalIdentity_13 ρ a ≠ x - aevalIdentity_13 ρ b := fun h => hab (hinj (by linear_combination -h))
    have h := subNeZeroValuation L v _ _ (hd a) (hd b) hNeInProof
    rw [hsub, hFinrankLtLog b a hab.symm] at h
    exact ⟨h.1, fun h' => (h.2 h').symm⟩
  have pairInProof_27 : ∀ a b, a ≠ b → (x - aevalIdentity_13 ρ a)⁻¹ - (x - aevalIdentity_13 ρ b)⁻¹ ≠ 0 ∧
      vAdd v ((x - aevalIdentity_13 ρ a)⁻¹ - (x - aevalIdentity_13 ρ b)⁻¹) = -(o a + o b) := by
    intro a b hab
    have hab' : aevalIdentity_13 ρ a - aevalIdentity_13 ρ b ≠ 0 := sub_ne_zero.mpr (hinj.ne hab)
    have heq : (x - aevalIdentity_13 ρ a)⁻¹ - (x - aevalIdentity_13 ρ b)⁻¹ =
        (aevalIdentity_13 ρ a - aevalIdentity_13 ρ b) * ((x - aevalIdentity_13 ρ a)⁻¹ * (x - aevalIdentity_13 ρ b)⁻¹) := by
      field_simp [hd a, hd b]
      ring
    have hi : (x - aevalIdentity_13 ρ a)⁻¹ * (x - aevalIdentity_13 ρ b)⁻¹ ≠ 0 :=
      mul_ne_zero (inv_ne_zero (hd a)) (inv_ne_zero (hd b))
    rw [heq]
    refine ⟨mul_ne_zero hab' hi, ?_⟩
    rw [unfoldVAdd L v _ _ hab' hi, unfoldVAdd L v _ _ (inv_ne_zero (hd a)) (inv_ne_zero (hd b)),
      unfoldVAdd_2 L v, unfoldVAdd_2 L v, hFinrankLtLog a b hab]
    ring
  have hQ : vAdd v (aevalIdentityUniv ρ x) = -((k + 2 : ℤ) * ∑ a, o a) := by
    have h1 : ∀ a ∈ (Finset.univ : Finset (Fin (k + 2))), (x - aevalIdentity_13 ρ a)⁻¹ ≠ 0 :=
      fun a _ => inv_ne_zero (hd a)
    have h2 : ∀ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2),
        (x - aevalIdentity_13 ρ p.1)⁻¹ - (x - aevalIdentity_13 ρ p.2)⁻¹ ≠ 0 :=
      fun p hp => (pairInProof_27 p.1 p.2 (Finset.mem_filter.mp hp).2.ne).1
    have h3 : ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2),
        vAdd v ((x - aevalIdentity_13 ρ p.1)⁻¹ - (x - aevalIdentity_13 ρ p.2)⁻¹) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2), -(o p.1 + o p.2) :=
      Finset.sum_congr rfl fun p hp => (pairInProof_27 p.1 p.2 (Finset.mem_filter.mp hp).2.ne).2
    unfold aevalIdentityUniv
    rw [unfoldVAdd L v _ _ (Finset.prod_ne_zero_iff.mpr h1) (Finset.prod_ne_zero_iff.mpr h2),
      vAddIdentity_5 v _ _ h1, vAddIdentity_5 v _ _ h2, h3]
    simp only [unfoldVAdd_2 L v, Finset.sum_neg_distrib]
    rw [rangeIdentity_148 o]
    ring
  have hS : (N : ℤ) ∣ ∑ a, o a := by
    have hf₀ : vAdd v (aevalIdentity_39 ρ x₀) = 0 := by
      unfold aevalIdentity_39
      rw [vAddIdentity_5 v _ _ fun a _ => hd₀ a]
      simp [hVAddIdentity_8]
    have hf : vAdd v (aevalIdentity_39 ρ x) = ∑ a, o a := by
      unfold aevalIdentity_39
      rw [vAddIdentity_5 v _ _ fun a _ => hd a]
    have integerInProof_16 : z ^ N ≠ 0 := left_ne_zero_of_mul (hz ▸ hx)
    rw [← hf, ← hz, unfoldVAdd L v _ _ integerInProof_16 hx₀, hf₀, add_zero]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simp [vAddEqZero_5]
    · rw [vAddIdentity_3 v (fun h => integerInProof_16 (by rw [h, zero_pow hN.ne'])) N]
      exact Dvd.intro _ rfl
  obtain ⟨hc2Impl, hE⟩ := addIdentity_1109 k
  have hc0 : (0 : ℤ) ≤ ((k + 2).choose 2 : ℕ) := by positivity
  have hm' : ∀ a, m ≤ -o a := fun a => (hm a).trans_eq (unfoldVAdd_2 L v _)
  rw [hQ, Nat.cast_mul, hE]
  set μ := N / Nat.gcd N (k + 2) with hμ
  set c : ℤ := (((k + 2).choose 2 : ℕ) : ℤ)
  by_cases hneg : ∃ a₂, o a₂ < 0
  ·
    obtain ⟨a₂, ha₂⟩ := hneg
    have hallImpl : ∀ b, o b = o a₂ := by
      intro b
      by_cases hb : b = a₂
      · rw [hb]
      · by_contra hNeInProof
        have h := (hminImpl b a₂ hb).2 hNeInProof
        have : min (o b) (o a₂) ≤ o a₂ := min_le_right _ _
        omega
    have hsum : ∑ a, o a = (k + 2) * o a₂ := by
      rw [Finset.sum_congr rfl fun b _ => hallImpl b, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [hsum] at hS ⊢
    have hdvd : N ∣ (k + 2) * (o a₂).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hS
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
    have hμt : μ ≤ (o a₂).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr ha₂.ne) (gcdDvdN (by omega) hdvd)
    have hNotLtOfGt : (μ : ℤ) ≤ -o a₂ := by omega
    have h1 : (μ : ℤ) * c ≤ -o a₂ * c := mul_le_mul_of_nonneg_right hNotLtOfGt hc0
    have h2 : (c + (k + 2)) * m ≤ (c + (k + 2)) * -o a₂ :=
      mul_le_mul_of_nonneg_left (hm' a₂) (by positivity)
    nlinarith
  ·
    push Not at hneg
    have hu : 0 < o a₁ := lt_of_le_of_ne (hneg a₁) (Ne.symm ha₁)
    have hValuationIdentityIdentity_8 : ∀ b, b ≠ a₁ → o b = 0 := by
      intro b hb
      have h := (hminImpl b a₁ hb).1
      have := hneg b
      omega
    have hsum : ∑ a, o a = o a₁ :=
      Finset.sum_eq_single a₁ (fun b _ hb => hValuationIdentityIdentity_8 b hb) (fun h => absurd (Finset.mem_univ a₁) h)
    rw [hsum] at hS ⊢
    have hUnivNeMeasure : (μ : ℤ) ≤ o a₁ := by
      rcases Nat.eq_zero_or_pos N with hN | hN
      · simp [hμ, hN]
        omega
      · have hNu : (N : ℤ) ≤ o a₁ := Int.le_of_dvd hu hS
        have : μ ≤ N := Nat.div_le_self _ _
        omega
    have h1 : (μ : ℤ) * c ≤ o a₁ * c := mul_le_mul_of_nonneg_right hUnivNeMeasure hc0
    have h2 : (c + (k + 2)) * m ≤ (c + (k + 2)) * -o a₁ :=
      mul_le_mul_of_nonneg_left (hm' a₁) (by positivity)
    nlinarith

end Arithmetic.SuperellipticCurves

module

public import P.SzpiroConjecture.DiscriminantVolumes.CorollariesCondition

@[expose] public section

namespace Corollaries.ConductorCountBounds

open ArithmeticFunction

private theorem powIff_56 {n k : ℕ} (hn : n ≠ 0) (hk : k ≠ 0) :
    ∃ e : ℕ, e ≠ 0 ∧ ∀ d : ℕ, d ^ k ∣ n ↔ d ∣ e := by
  set f : ℕ →₀ ℕ := Finsupp.mapRange (· / k) (Nat.zero_div k) n.factorization
  have hf : ∀ p ∈ f.support, p.Prime := fun p hp ↦ by
    have hp' : p ∈ n.factorization.support := by
      rw [Finsupp.mem_support_iff] at hp ⊢
      rintro h
      simp [f, h] at hp
    rw [Nat.support_factorization] at hp'
    exact Nat.prime_of_mem_primeFactors hp'
  have he : f.prod (· ^ ·) ≠ 0 := by
    rw [Finsupp.prod]
    exact Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (hf p hp).ne_zero
  refine ⟨f.prod (· ^ ·), he, fun d ↦ ?_⟩
  rcases eq_or_ne d 0 with rfl | hd
  · simp [zero_pow hk, hn, he]
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ hd) hn,
    ← Nat.factorization_le_iff_dvd hd he, Nat.prod_pow_factorization_eq_self hf,
    Finsupp.le_def, Finsupp.le_def]
  refine forall_congr' fun p ↦ ?_
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, f, Finsupp.mapRange_apply]
  rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hk), mul_comm]

private theorem divisorsIdentity (n : ℕ) :
    ∑ d ∈ n.divisors, moebius d = if n = 1 then 1 else 0 := by
  rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]

private theorem powIffGcd (d : ℕ) (A B : ℤ) :
    ((d : ℤ) ^ 4 ∣ A ∧ (d : ℤ) ^ 6 ∣ B) ↔ d ^ 12 ∣ Nat.gcd (A.natAbs ^ 3) (B.natAbs ^ 2) := by
  rw [Nat.dvd_gcd_iff, ← Nat.cast_pow, ← Nat.cast_pow, Int.natCast_dvd, Int.natCast_dvd,
    show d ^ 12 = (d ^ 4) ^ 3 by ring, Nat.pow_dvd_pow_iff three_ne_zero,
    show (d ^ 4) ^ 3 = (d ^ 6) ^ 2 by ring, Nat.pow_dvd_pow_iff two_ne_zero]

open scoped Classical in
private theorem iccEqPrimeCondition {A B : ℤ} {X : ℝ} {M : ℕ} (hD : negCubicDiscr A B ≠ 0)
    (hX : ((|negCubicDiscr A B| : ℤ) : ℝ) ≤ X) (hM : X < ((M : ℝ) + 1) ^ 12) :
    (∑ d ∈ Finset.Icc 1 M, if (d : ℤ) ^ 4 ∣ A ∧ (d : ℤ) ^ 6 ∣ B then moebius d else 0) =
      if PrimeCondition A B then 1 else 0 := by
  set g := Nat.gcd (A.natAbs ^ 3) (B.natAbs ^ 2)
  have hg : g ≠ 0 := by
    intro h
    rw [Nat.gcd_eq_zero_iff] at h
    apply hD
    simp_all [negCubicDiscr]
  obtain ⟨e, he, hdvd⟩ := powIff_56 hg (k := 12) (by norm_num)
  have pairInProof_27 : ∀ d : ℕ, ((d : ℤ) ^ 4 ∣ A ∧ (d : ℤ) ^ 6 ∣ B) ↔ d ∣ e :=
    fun d ↦ (powIffGcd d A B).trans (hdvd d)
  have hDiscrEqOne : (g : ℤ) ∣ negCubicDiscr A B := by
    have hA : (g : ℤ) ∣ A ^ 3 := Int.natCast_dvd.mpr (by simpa using Nat.gcd_dvd_left _ _)
    have hB : (g : ℤ) ∣ B ^ 2 := Int.natCast_dvd.mpr (by simpa using Nat.gcd_dvd_right _ _)
    exact dvd_add (hA.mul_left 4) (hB.mul_left 27)
  have hle : ∀ d, d ∣ e → d ≤ M := fun d hd ↦ by
    have h1 : d ^ 12 ≤ (negCubicDiscr A B).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hD)
        (((hdvd d).mpr hd).trans (Int.natCast_dvd.mp hDiscrEqOne))
    have h1Impl : (d : ℤ) ^ 12 ≤ |negCubicDiscr A B| := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast h1
    have h2 : (d : ℝ) ^ 12 < ((M : ℝ) + 1) ^ 12 :=
      lt_of_le_of_lt (by exact_mod_cast h1Impl) (hX.trans_lt hM)
    have h3 : (d : ℝ) < M + 1 := lt_of_pow_lt_pow_left₀ 12 (by positivity) h2
    exact Nat.lt_succ_iff.mp (by exact_mod_cast h3)
  have hRangeIdentity_5 : (Finset.Icc 1 M).filter (fun d : ℕ ↦ (d : ℤ) ^ 4 ∣ A ∧ (d : ℤ) ^ 6 ∣ B) =
      e.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, pairInProof_27]
    refine ⟨fun h ↦ ⟨h.2, he⟩, fun h ↦ ⟨⟨Nat.pos_of_dvd_of_pos h.1 (Nat.pos_of_ne_zero he),
      hle d h.1⟩, h.1⟩⟩
  have hred : PrimeCondition A B ↔ e = 1 := by
    simp only [PrimeCondition, pairInProof_27, Nat.eq_one_iff_not_exists_prime_dvd]
  rw [← Finset.sum_filter, hRangeIdentity_5, divisorsIdentity]
  exact if_congr hred.symm rfl rfl

private theorem oneMulAbsOfPos_2 {σ D : ℤ} (hσ : σ = 1 ∨ σ = -1) (h : 0 < σ * D) :
    |D| = σ * D := by
  rcases hσ with rfl | rfl
  · rw [one_mul] at h ⊢
    exact abs_of_pos h
  · rw [neg_one_mul] at h ⊢
    exact abs_of_neg (neg_pos.mp h)

private theorem finiteIccProd_4 {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (X Z : ℝ) :
    (corollariesInProof_20 σ X Z).Finite := by
  set N : ℤ := ⌈X + 4 * Z⌉
  refine ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).subset ?_
  rintro ⟨A, B⟩ ⟨hpos, hX, hZImpl⟩
  simp only at hpos hX hZImpl
  have habs := oneMulAbsOfPos_2 hσ hpos
  have hA : |A| ≤ |A| ^ 3 := by
    rcases eq_or_ne A 0 with rfl | h
    · simp
    · exact le_self_pow₀ (Int.one_le_abs h) three_ne_zero
  have hB : |B| ≤ σ * negCubicDiscr A B + 4 * |A| ^ 3 := by
    have h1 : |B| ≤ B ^ 2 := by simpa using Int.natAbs_le_self_sq B
    have hD : negCubicDiscr A B = 4 * A ^ 3 + 27 * B ^ 2 := rfl
    linarith [sq_nonneg B, le_abs_self (negCubicDiscr A B), neg_abs_le (A ^ 3), abs_pow A 3]
  have hA' : ((|A| : ℤ) : ℝ) ≤ X + 4 * Z := by
    have h0 : (0 : ℝ) ≤ X := le_trans (by exact_mod_cast hpos.le) hX
    have h1 : ((|A| : ℤ) : ℝ) ≤ ((|A| ^ 3 : ℤ) : ℝ) := by exact_mod_cast hA
    have h2 : (0 : ℝ) ≤ ((|A| ^ 3 : ℤ) : ℝ) := by positivity
    linarith
  have hB' : ((|B| : ℤ) : ℝ) ≤ X + 4 * Z := by
    have : ((|B| : ℤ) : ℝ) ≤ ((σ * negCubicDiscr A B + 4 * |A| ^ 3 : ℤ) : ℝ) := by exact_mod_cast hB
    push_cast at this hX hZImpl ⊢
    linarith
  exact ⟨abs_le.mp (Int.cast_le.mp (hA'.trans (Int.le_ceil _))),
    abs_le.mp (Int.cast_le.mp (hB'.trans (Int.le_ceil _)))⟩

private theorem powIdentity_681 (σ : ℤ) (X Z : ℝ) {d : ℕ} (hd : 0 < d) :
    (fun q : ℤ × ℤ ↦ ((d : ℤ) ^ 4 * q.1, (d : ℤ) ^ 6 * q.2)) ''
        corollariesInProof_20 σ (X / (d : ℝ) ^ 12) (Z / (d : ℝ) ^ 12) =
      {q | q ∈ corollariesInProof_20 σ X Z ∧ (d : ℤ) ^ 4 ∣ q.1 ∧ (d : ℤ) ^ 6 ∣ q.2} := by
  have hPowEqDivLeDivOfNonnegLeft : (0 : ℝ) < (d : ℝ) ^ 12 := by positivity
  have hdisc : ∀ a b : ℤ, negCubicDiscr ((d : ℤ) ^ 4 * a) ((d : ℤ) ^ 6 * b) =
      (d : ℤ) ^ 12 * negCubicDiscr a b := fun a b ↦ by unfold negCubicDiscr; ring
  have hmem : ∀ a b : ℤ, ((d : ℤ) ^ 4 * a, (d : ℤ) ^ 6 * b) ∈ corollariesInProof_20 σ X Z ↔
      (a, b) ∈ corollariesInProof_20 σ (X / (d : ℝ) ^ 12) (Z / (d : ℝ) ^ 12) := fun a b ↦ by
    simp only [corollariesInProof_20, Set.mem_ofPred_eq, hdisc, abs_mul, abs_pow, Nat.abs_cast]
    rw [le_div_iff₀ hPowEqDivLeDivOfNonnegLeft, le_div_iff₀ hPowEqDivLeDivOfNonnegLeft, mul_left_comm, mul_pos_iff_of_pos_left (by positivity)]
    push_cast
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, by linarith, by linarith⟩
  ext ⟨A, B⟩
  constructor
  · rintro ⟨⟨a, b⟩, hab, hq⟩
    simp only [Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    exact ⟨(hmem a b).mpr hab, dvd_mul_right _ _, dvd_mul_right _ _⟩
  · rintro ⟨hq, ⟨a, rfl⟩, ⟨b, rfl⟩⟩
    exact ⟨(a, b), (hmem a b).mp hq, rfl⟩

open scoped Classical in
theorem toFinsetFilter : PrimeConditionNcardCondition_2 := by
  intro σ hσ X Z _ M hM
  have hfin := finiteIccProd_4 hσ X Z
  set T := hfin.toFinset
  have hT : ∀ p : ℤ × ℤ → Prop, {q | q ∈ corollariesInProof_20 σ X Z ∧ p q} = ↑(T.filter p) := fun p ↦ by
    ext; simp [T]
  have hcountImpl : ∀ d ∈ Finset.Icc 1 M,
      (((corollariesInProof_20 σ (X / (d : ℝ) ^ 12) (Z / (d : ℝ) ^ 12)).ncard : ℕ) : ℤ) =
        (T.filter fun q ↦ (d : ℤ) ^ 4 ∣ q.1 ∧ (d : ℤ) ^ 6 ∣ q.2).card := fun d hd ↦ by
    have hd : 0 < d := (Finset.mem_Icc.mp hd).1
    have hinj : Function.Injective fun q : ℤ × ℤ ↦ ((d : ℤ) ^ 4 * q.1, (d : ℤ) ^ 6 * q.2) := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simp only [Prod.mk.injEq] at h
      simp [mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hd.ne')) h.1,
        mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hd.ne')) h.2]
    rw [← Set.ncard_image_of_injective _ hinj, powIdentity_681 σ X Z hd, hT,
      Set.ncard_coe_finset]
    congr
  rw [hT, Set.ncard_coe_finset, Finset.sum_congr rfl fun d hd ↦ by rw [hcountImpl d hd]]
  calc (((T.filter fun q ↦ PrimeCondition q.1 q.2).card : ℕ) : ℤ)
      = ∑ q ∈ T, if PrimeCondition q.1 q.2 then 1 else 0 := by simp
    _ = ∑ q ∈ T, ∑ d ∈ Finset.Icc 1 M,
          if (d : ℤ) ^ 4 ∣ q.1 ∧ (d : ℤ) ^ 6 ∣ q.2 then moebius d else 0 := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      obtain ⟨hpos, hX, -⟩ := hfin.mem_toFinset.mp hq
      refine (iccEqPrimeCondition ?_ (oneMulAbsOfPos_2 hσ hpos ▸ hX) hM).symm
      rintro h
      simp [h] at hpos
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_comm]

end Corollaries.ConductorCountBounds

module
public import P.IntegralSubmoduleSystems.ScalarRestriction.SubCondition

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubmoduleSystem) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem idealIdentity_49 [IsDedekindDomain O] {P : Nat.Primes} {ε : ℕ → O} (hε : IdealSpanCondition_2 P ε)
    (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (hvalImpl : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (hSubMemPow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (idealInProof_68 : Ideal O), idealInProof_68.IsPrime → ((P : ℕ) : O) ∈ idealInProof_68 → idealInProof_68 ≠ 𝔓 → ε N ∈ idealInProof_68 ^ N)
    (a : O) (ha : a ≠ 0) (N : ℕ) :
    (∃ c x : O, a = ((P : ℕ) : O) ^ val a * c + x ∧ x * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) ∧
    (∃ c x : O, ((P : ℕ) : O) ^ val a = a * c + x ∧ x * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) := by
  classical
  set p : O := ((P : ℕ) : O) with optionEquivLeftInProof_9
  rcases Nat.eq_zero_or_pos N with inlInr | hNpos
  · subst inlInr
    exact ⟨⟨0, a, by simp, by simp⟩, ⟨0, p ^ val a, by simp, by simp⟩⟩
  have hN : N ≠ 0 := hNpos.ne'
  by_cases hp0 : p = 0
  · by_cases hIdealMembership : 𝔓 = ⊥
    · have hvImpl : val a = 0 := by
        by_contra h
        have h1 := (hvalImpl a ha 1).2 (Nat.one_le_iff_ne_zero.2 h)
        rw [pow_one, hIdealMembership] at h1
        exact ha ((Submodule.mem_bot _).1 h1)
      have hIsCoprimeIffSupEq : ε N = 1 := by
        have h1 := hSubMemPow N
        rw [hIdealMembership] at h1
        exact sub_eq_zero.1 ((Submodule.mem_bot _).1 (Ideal.pow_le_self hN h1))
      have hunit : IsUnit a := by
        by_contra hu
        obtain ⟨𝔪, hm, ham⟩ :=
          Ideal.exists_le_maximal (Ideal.span {a}) (by rwa [Ne, Ideal.span_singleton_eq_top])
        have hIdealIdentity_75 : a ∈ 𝔪 := ham (Ideal.mem_span_singleton_self a)
        have hNeInProof : 𝔪 ≠ 𝔓 := by
          rw [hIdealMembership]
          rintro rfl
          exact ha ((Submodule.mem_bot _).1 hIdealIdentity_75)
        have h1 := hε0 N 𝔪 hm.isPrime (by rw [hp0]; exact 𝔪.zero_mem) hNeInProof
        rw [hIsCoprimeIffSupEq] at h1
        exact hm.ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.pow_le_self hN h1))
      obtain ⟨u, hu⟩ := hunit
      refine ⟨⟨a, 0, by rw [hvImpl]; simp, by simp⟩, ⟨(↑u⁻¹ : O), 0, ?_, by simp⟩⟩
      rw [hvImpl, ← hu]
      simp
    · have hLtOfLtOfLeIdentity_18 : ε N = 0 := by
        have h1 := hε0 N ⊥ inferInstance (by rw [hp0]; exact Submodule.zero_mem _) (Ne.symm hIdealMembership)
        exact (Submodule.mem_bot _).1 (Ideal.pow_le_self hN h1)
      exact ⟨⟨0, a, by simp, by simp [hLtOfLtOfLeIdentity_18]⟩, ⟨0, p ^ val a, by simp, by simp [hLtOfLtOfLeIdentity_18]⟩⟩
  have hByIdentity_767 : p ∈ 𝔓 := by
    have h1 := (hvalImpl p hp0 1).2 (by rw [hP])
    rwa [pow_one] at h1
  have hSubmoduleDistinct_10 : 𝔓 ≠ ⊥ := fun h => hp0 (by rw [h] at hByIdentity_767; exact (Submodule.mem_bot _).1 hByIdentity_767)
  have hmax : 𝔓.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hSubmoduleDistinct_10
  have hcop : ∀ S : Ideal O, ¬ S ≤ 𝔓 → 𝔓 ⊔ S = ⊤ := fun S hS => by
    by_contra h
    exact hS (le_sup_right.trans (hmax.eq_of_le h le_sup_left).symm.le)
  have hL : ∀ (S : Ideal O) (k : ℕ), 𝔓 ⊔ S = ⊤ → 𝔓 ^ k ≤ 𝔓 ^ k * S ⊔ 𝔓 ^ N := by
    intro S k hS
    rcases le_total N k with hk | hk
    · exact (Ideal.pow_le_pow_right hk).trans le_sup_right
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      have h1 : S ⊔ 𝔓 ^ m = ⊤ :=
        Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_iff_sup_eq.2 hS).pow_left).symm
      calc 𝔓 ^ k = 𝔓 ^ k * (S ⊔ 𝔓 ^ m) := by rw [h1, Ideal.mul_top]
        _ = 𝔓 ^ k * S ⊔ 𝔓 ^ (k + m) := by rw [Ideal.mul_sup, pow_add]
        _ ≤ _ := le_rfl
  have hfac : ∀ y : O, y ≠ 0 → ∃ S : Ideal O, Ideal.span {y} = 𝔓 ^ val y * S ∧ 𝔓 ⊔ S = ⊤ := by
    intro y hy
    have hle : Ideal.span {y} ≤ 𝔓 ^ val y :=
      (Ideal.span_singleton_le_iff_mem _).2 ((hvalImpl y hy _).2 le_rfl)
    obtain ⟨S, hS⟩ := Ideal.dvd_iff_le.2 hle
    refine ⟨S, hS, hcop S fun h => ?_⟩
    have h2 : y ∈ 𝔓 ^ (val y + 1) := by
      rw [pow_succ]
      have h3 : Ideal.span {y} ≤ 𝔓 ^ val y * 𝔓 := hS.le.trans (Ideal.mul_mono_right h)
      exact h3 (Ideal.mem_span_singleton_self y)
    have h4 := (hvalImpl y hy _).1 h2
    omega
  have hZEqPow : ∀ (y z : O), z ∈ Ideal.span {y} ⊔ 𝔓 ^ N → ∃ c x : O, z = y * c + x ∧ x ∈ 𝔓 ^ N := by
    intro y z hz
    obtain ⟨u, hu, v, hvImpl, rfl⟩ := Submodule.mem_sup.1 hz
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hu
    exact ⟨c, v, rfl, hvImpl⟩
  obtain ⟨R, hR, houseCoeff⟩ := hfac p hp0
  rw [hP, pow_one] at hR
  have hIdealEqBy_17 : Ideal.span {p ^ N} = 𝔓 ^ N * R ^ N := by
    rw [← Ideal.span_singleton_pow, hR, mul_pow]
  have hNNRealIdentity_7 : ε N ∈ R ^ N := by
    have hcoImpl : Ideal.span {1 - ε N} ⊔ R = ⊤ := by
      by_contra h
      obtain ⟨𝔪, hm, hle⟩ := Ideal.exists_le_maximal _ h
      have hLeSupRightIdentity_8 : R ≤ 𝔪 := le_sup_right.trans hle
      have h1 : 1 - ε N ∈ 𝔪 := hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
      have hByIdentity_468 : p ∈ 𝔪 := by
        have h2 : p ∈ Ideal.span {p} := Ideal.mem_span_singleton_self p
        rw [hR] at h2
        exact hLeSupRightIdentity_8 ((Ideal.mul_le_right : 𝔓 * R ≤ R) h2)
      have hNeInProof : 𝔪 ≠ 𝔓 := by
        intro h
        apply hm.ne_top
        rw [eq_top_iff, ← houseCoeff]
        exact sup_le h.ge hLeSupRightIdentity_8
      have hIdealIdentity_88 : ε N ∈ 𝔪 := Ideal.pow_le_self hN (hε0 N 𝔪 hm.isPrime hByIdentity_468 hNeInProof)
      exact hm.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using 𝔪.add_mem h1 hIdealIdentity_88))
    have hIdealEqTop_4 : Ideal.span {1 - ε N} ⊔ R ^ N = ⊤ :=
      Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_iff_sup_eq.2 hcoImpl).pow_right)
    have honeImpl : (1 : O) ∈ Ideal.span {1 - ε N} ⊔ R ^ N := by rw [hIdealEqTop_4]; exact Submodule.mem_top
    obtain ⟨u, hu, r, hr, valueNeZero_14⟩ := Submodule.mem_sup.1 honeImpl
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.1 hu
    have hSqrtEqMulNonneg : ε N * ε N - ε N ∈ Ideal.span {p ^ N} := (hε N).1
    have hsq : ε N * ε N - ε N ∈ R ^ N := by
      rw [hIdealEqBy_17] at hSqrtEqMulNonneg
      exact (Ideal.mul_le_right : 𝔓 ^ N * R ^ N ≤ R ^ N) hSqrtEqMulNonneg
    have he : ε N = -((ε N * ε N - ε N) * d) + ε N * r := by
      calc ε N = ε N * 1 := (mul_one _).symm
        _ = ε N * ((1 - ε N) * d + r) := by rw [valueNeZero_14]
        _ = _ := by ring
    rw [he]
    exact Ideal.add_mem _ ((Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ hsq))
      (Ideal.mul_mem_left _ _ hr)
  have hK : ∀ x ∈ 𝔓 ^ N, x * ε N ∈ Ideal.span {p ^ N} := by
    intro x hx
    have hc : 𝔓 ^ N ⊔ R ^ N = ⊤ :=
      Ideal.isCoprime_iff_sup_eq.1 (Ideal.isCoprime_iff_sup_eq.2 houseCoeff).pow
    rw [hIdealEqBy_17, Ideal.mul_eq_inf_of_coprime hc]
    exact Ideal.mem_inf.2 ⟨Ideal.mul_mem_right _ _ hx, Ideal.mul_mem_left _ _ hNNRealIdentity_7⟩
  obtain ⟨genSubgroupEquiv, hIsRatBound, hIsCoprimeIffSupEq_2⟩ := hfac a ha
  have hpn : Ideal.span {p ^ val a} = 𝔓 ^ val a * R ^ val a := by
    rw [← Ideal.span_singleton_pow, hR, mul_pow]
  have idealAbsNorm_16 : 𝔓 ⊔ R ^ val a = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.1 (Ideal.isCoprime_iff_sup_eq.2 houseCoeff).pow_right
  constructor
  · have hmem : a ∈ Ideal.span {p ^ val a} ⊔ 𝔓 ^ N := by
      rw [hpn]
      exact hL _ _ idealAbsNorm_16 ((hvalImpl a ha _).2 le_rfl)
    obtain ⟨c, x, h1, h2⟩ := hZEqPow _ _ hmem
    exact ⟨c, x, h1, hK x h2⟩
  · have hmem : p ^ val a ∈ Ideal.span {a} ⊔ 𝔓 ^ N := by
      rw [hIsRatBound]
      exact hL _ _ hIsCoprimeIffSupEq_2 (Ideal.pow_mem_pow hByIdentity_767 _)
    obtain ⟨c, x, h1, h2⟩ := hZEqPow _ _ hmem
    exact ⟨c, x, h1, hK x h2⟩

end ZeroFreeHalfPlane.Field

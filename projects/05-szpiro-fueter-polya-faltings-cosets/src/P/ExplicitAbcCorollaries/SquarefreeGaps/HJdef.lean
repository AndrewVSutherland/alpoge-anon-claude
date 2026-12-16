module
public import P.ExplicitAbcCorollaries.SquarefreeGaps.SquarefreeConditionCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries

open AbcStatement Corollaries

namespace CardConditionCondition_29

theorem tLtM (m t : ℕ) (hm : 1 ≤ m)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)) : t < m := by
  by_contra hc
  rw [not_lt] at hc
  obtain ⟨p, hp, hmp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  refine h (p - m) (by omega) (by omega) ?_
  rw [Nat.add_sub_cancel' hmp.le]
  exact hp.squarefree

theorem iIdentity_11 {m t p i i' : ℕ} (ht : 100 ≤ t) (hp : t < 10 * p) (hi1 : 1 ≤ i)
    (hi : i ≤ t) (hOneBound_48 : 1 ≤ i') (hi' : i' ≤ t) (h : p ^ 2 ∣ m + i) (h' : p ^ 2 ∣ m + i') :
    i = i' := by
  wlog hlt : i < i' generalizing i i'
  · rcases lt_or_eq_of_le (not_lt.mp hlt) with h1 | h1
    · exact (this hOneBound_48 hi' hi1 hi h' h h1).symm
    · exact h1.symm
  have hd : p ^ 2 ∣ i' - i := by
    have := Nat.dvd_sub h' h
    rwa [Nat.add_sub_add_left] at this
  have hle : p ^ 2 ≤ i' - i := Nat.le_of_dvd (by omega) hd
  generalize hP : p ^ 2 = P at hle
  have hEvalGtElim : P < t := by omega
  have hsq : t * t < 10 * p * (10 * p) := Nat.mul_lt_mul'' hp hp
  have : 100 * t ≤ t * t := Nat.mul_le_mul_right t ht
  rw [← hP] at hEvalGtElim
  nlinarith

theorem powBoundInProof_632 (J q M R : ℕ) (c x : ℝ) (hc : 0 < c) (hx : 0 < x) (hMulLeM : q * R ≤ M)
    (hR : c * x ^ ((J : ℝ) - 1 - 1 / 2) ≤ R) (hM : (M : ℝ) ≤ (4 * x) ^ J)
    (hC : (4 : ℝ) ^ J / c ≤ Real.sqrt x) : (q : ℝ) ≤ x ^ 2 := by
  have hy : 0 < x ^ ((J : ℝ) - 1 - 1 / 2) := Real.rpow_pos_of_pos hx _
  have e1 : x * Real.sqrt x = x ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hx,
      Real.rpow_one]
  have hxJ : x ^ J = x ^ ((J : ℝ) - 1 - 1 / 2) * (x * Real.sqrt x) := by
    rw [e1, ← Real.rpow_add hx, ← Real.rpow_natCast]
    congr 1
    ring
  have hMulIdentity_156 : (q : ℝ) * R ≤ M := by exact_mod_cast hMulLeM
  have h1 : (q : ℝ) * c * x ^ ((J : ℝ) - 1 - 1 / 2) ≤
      4 ^ J * (x * Real.sqrt x) * x ^ ((J : ℝ) - 1 - 1 / 2) :=
    calc (q : ℝ) * c * x ^ ((J : ℝ) - 1 - 1 / 2) = q * (c * x ^ ((J : ℝ) - 1 - 1 / 2)) := by ring
      _ ≤ q * R := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _)
      _ ≤ M := hMulIdentity_156
      _ ≤ (4 * x) ^ J := hM
      _ = 4 ^ J * (x * Real.sqrt x) * x ^ ((J : ℝ) - 1 - 1 / 2) := by rw [mul_pow, hxJ]; ring
  have h2 : (q : ℝ) * c ≤ 4 ^ J * (x * Real.sqrt x) := le_of_mul_le_mul_right h1 hy
  have h3 : (4 : ℝ) ^ J ≤ c * Real.sqrt x := by
    rw [div_le_iff₀ hc] at hC
    linarith
  have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have h4 : (q : ℝ) * c ≤ x ^ 2 * c :=
    calc (q : ℝ) * c ≤ 4 ^ J * (x * Real.sqrt x) := h2
      _ ≤ c * Real.sqrt x * (x * Real.sqrt x) :=
        mul_le_mul_of_nonneg_right h3 (mul_nonneg hx.le (Real.sqrt_nonneg x))
      _ = x * (Real.sqrt x * Real.sqrt x) * c := by ring
      _ = x ^ 2 * c := by rw [hs]; ring
  exact le_of_mul_le_mul_right h4 hc

end CardConditionCondition_29

open CardConditionCondition_29 in
theorem hJdef_3 : CardConditionCondition_29 := by
  intro squarefreeCondition_2 hSqImpl dualInProof_77 argumentInProof_19 argumentInProof_2 k hk
  set J := 60 * k with hJdef
  have hJ1 : 1 ≤ J := by omega
  have hRLeJ : (J : ℝ) = 60 * k := by rw [hJdef]; push_cast; ring
  have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨c, hc, hHucard⟩ := dualInProof_77 J hJ1 (1 / 2) (by norm_num)
  refine ⟨⌈((4 : ℝ) ^ J / c) ^ 2⌉₊ + 1, J ^ 2 + 100, ?_⟩
  intro x t m hx ht hxm hm2Impl hrunImpl
  have hx1 : 1 ≤ x := by omega
  have hmarkedImpl : 100 ≤ t := le_trans (Nat.le_add_left 100 (J ^ 2)) ht
  have htm : t < m := tLtM m t (by omega) hrunImpl
  classical
  set S : Finset ℕ := (Finset.Icc 1 t).filter
    (fun i => ∃ p : ℕ, p.Prime ∧ t < 10 * p ∧ p ^ 2 ∣ m + i) with hS
  have hRootsIdentity : (t : ℝ) ≤ 7 * S.card := by
    have h := squarefreeCondition_2 m t (by omega) hrunImpl
    have hsetImpl : {i : ℕ | 1 ≤ i ∧ i ≤ t ∧ ∃ p : ℕ, p.Prime ∧ t < 10 * p ∧ p ^ 2 ∣ m + i} = ↑S := by
      ext i
      simp [hS, and_assoc]
    rwa [hsetImpl, Set.ncard_coe_finset] at h
  have hSmem : ∀ i ∈ S, 1 ≤ i ∧ i ≤ t := fun i hi => Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
  have hPrimeIdentity_4 : ∀ i ∈ S, ∃ p : ℕ, p.Prime ∧ t < 10 * p ∧ p ^ 2 ∣ m + i :=
    fun i hi => (Finset.mem_filter.mp hi).2
  choose! P hPp hEvalGtElim hNatDegreeLeN using hPrimeIdentity_4
  have hInjectiveEqBy_2 : Set.InjOn P ↑S := by
    intro i hi i' hi' he
    have hi2Impl := hSmem i hi
    have hHSmemIdentity := hSmem i' hi'
    exact iIdentity_11 hmarkedImpl (hEvalGtElim i hi) hi2Impl.1 hi2Impl.2 hHSmemIdentity.1 hHSmemIdentity.2 (hNatDegreeLeN i hi) (he ▸ hNatDegreeLeN i' hi')
  obtain ⟨b, hbJImpl, hLeTransLeAddRight⟩ := argumentInProof_19 J t S hJ1 (le_trans (Nat.le_add_right _ _) ht) hSmem hRootsIdentity
  set B := S.filter (fun i => b < i ∧ i ≤ b + J)
  have hBS : B ⊆ S := Finset.filter_subset _ _
  have hBcard : 4 * k ≤ B.card := by
    have h : ((4 * k : ℕ) : ℝ) ≤ B.card := by
      rw [hRLeJ] at hLeTransLeAddRight
      push_cast
      linarith
    exact_mod_cast h
  set s := B.image P with hs
  have hInjectiveIdentity_10 : Set.InjOn P ↑B := Set.InjOn.mono (Finset.coe_subset.mpr hBS) hInjectiveEqBy_2
  have hscard : s.card = B.card := Finset.card_image_of_injOn hInjectiveIdentity_10
  have hPrimeEqBy : ∀ p ∈ s, p.Prime := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact hPp i (hBS hi)
  set M := ∏ j ∈ Finset.Ioc (m + b) (m + b + J), j
  have hMPos : 0 < M := Finset.prod_pos fun j hj => by
    have := (Finset.mem_Ioc.mp hj).1
    omega
  have hSquarefreeEqBy_2 : Squarefree (∏ p ∈ s, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp p' hp' hNeInProof => ?_)
      (fun p hp => (hPrimeEqBy p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hPrimeEqBy p hp) (hPrimeEqBy p' hp')).mpr hNeInProof)
  have hqdvd : (∏ p ∈ s, p) ^ 2 ∣ M := by
    rw [← Finset.prod_pow, hs, Finset.prod_image hInjectiveIdentity_10]
    calc ∏ i ∈ B, P i ^ 2 ∣ ∏ i ∈ B, (m + i) :=
          Finset.prod_dvd_prod_of_dvd _ _ (fun i hi => hNatDegreeLeN i (hBS hi))
      _ = ∏ j ∈ B.image (fun i => m + i), j :=
          by rw [Finset.prod_image (fun i _ i' _ h => Nat.add_left_cancel h)]
      _ ∣ M := by
          refine Finset.prod_dvd_prod_of_subset _ _ _ (fun j hj => ?_)
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
          have := (Finset.mem_filter.mp hi).2
          rw [Finset.mem_Ioc]
          omega
  have hradImpl := hHucard (m + b) (by omega)
  have hMulLeM := hSqImpl M _ hMPos hSquarefreeEqBy_2 hqdvd
  have hMle : (M : ℝ) ≤ (4 * x) ^ J := by
    have h : M ≤ (4 * x) ^ J :=
      calc M ≤ (m + b + J) ^ J := by
            have h := Finset.prod_le_pow_card (Finset.Ioc (m + b) (m + b + J)) (fun j => j) (m + b + J)
              (fun j hj => (Finset.mem_Ioc.mp hj).2)
            simpa using h
        _ ≤ (4 * x) ^ J := Nat.pow_le_pow_left (by omega) J
    exact_mod_cast h
  have hexpImpl : (0 : ℝ) ≤ (J : ℝ) - 1 - 1 / 2 := by rw [hRLeJ]; linarith
  have hxNImpl : (x : ℝ) ≤ ((m + b : ℕ) : ℝ) := by exact_mod_cast (by omega : x ≤ m + b)
  have hNaturalRadicalIdentity : c * (x : ℝ) ^ ((J : ℝ) - 1 - 1 / 2) ≤ naturalRadical M :=
    le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hxNImpl hexpImpl) hc.le) hradImpl
  have hValueNonneg_34 : (4 : ℝ) ^ J / c ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have h1 := Nat.le_ceil (((4 : ℝ) ^ J / c) ^ 2)
    have h2 : ((⌈((4 : ℝ) ^ J / c) ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ x := by exact_mod_cast hx
    push_cast at h2
    linarith
  have hq : ((∏ p ∈ s, p : ℕ) : ℝ) ≤ (x : ℝ) ^ 2 :=
    powBoundInProof_632 J _ M (naturalRadical M) c x hc (by positivity) hMulLeM hNaturalRadicalIdentity hMle hValueNonneg_34
  have hq' : ∏ p ∈ s, p ≤ x ^ 2 := by exact_mod_cast hq
  obtain ⟨u, hus, hucard, hPowIdentity_10⟩ :=
    argumentInProof_2 s k (hscard ▸ hBcard) (fun p hp => (hPrimeEqBy p hp).one_lt.le)
  have hu2 : (∏ p ∈ u, p) ^ 2 ≤ x := by
    have h : ((∏ p ∈ u, p) ^ 2) ^ 2 ≤ x ^ 2 := by
      rw [← pow_mul]
      exact le_trans hPowIdentity_10 hq'
    exact (Nat.pow_le_pow_iff_left two_ne_zero).mp h
  set e := u.orderEmbOfFin hucard
  have hex : ∀ j : Fin k, ∃ i ∈ B, P i = e j :=
    fun j => Finset.mem_image.mp (hus (u.orderEmbOfFin_mem hucard j))
  choose I hIB hIP using hex
  refine ⟨m + b + 1, fun j => I j - b - 1, ⇑e, by omega, by omega, ?_, ?_, e.injective,
    ?_, ?_, ?_⟩
  · intro j
    have := (Finset.mem_filter.mp (hIB j)).2
    show I j - b - 1 < J
    omega
  · intro j
    rw [← hIP j]
    exact hPp _ (hBS (hIB j))
  · intro j
    rw [← hIP j]
    exact hEvalGtElim _ (hBS (hIB j))
  · calc ∏ j, e j ^ 2 = ∏ p ∈ u, p ^ 2 := by
          conv_rhs => rw [← u.image_orderEmbOfFin_univ hucard]
          rw [Finset.prod_image (fun a _ a' _ h => e.injective h)]
      _ = (∏ p ∈ u, p) ^ 2 := Finset.prod_pow _ _ _
      _ ≤ x := hu2
  · intro j
    have := (Finset.mem_filter.mp (hIB j)).2
    have h : m + b + 1 + (I j - b - 1) = m + I j := by omega
    dsimp only
    rw [h, ← hIP j]
    exact hNatDegreeLeN _ (hBS (hIB j))

end Arithmetic.IntegerAbcCorollaries

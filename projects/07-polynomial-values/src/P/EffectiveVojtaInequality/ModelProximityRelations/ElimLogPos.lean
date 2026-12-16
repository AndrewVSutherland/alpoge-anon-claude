module
public import P.EffectiveVojtaInequality.ModelProximityRelations.Tower

@[expose] public section

noncomputable section
namespace Arithmetic.V.FinitePlaceCoreTheory
open NumberField Module

theorem prodEqPow_3 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (q : ℕ)
    (hq : ∀ q' : ℕ, q'.Prime → q' ≠ q → w (q' : F) = 1) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (k : ℕ → ℕ) :
    w ((∏ p ∈ P, p ^ k p : ℕ) : F) = if q ∈ P then w (q : F) ^ k q else 1 := by
  rw [Nat.cast_prod, map_prod]
  simp_rw [Nat.cast_pow, map_pow]
  split_ifs with h
  · rw [Finset.prod_eq_single q]
    · intro p hp hNeInProof
      rw [hq p (hP p hp) hNeInProof, one_pow]
    · intro h'
      exact absurd h h'
  · apply Finset.prod_eq_one
    intro p hp
    rw [hq p (hP p hp) (fun e => h (e ▸ hp)), one_pow]

theorem logBound_439 (F : Type) [Field F] [NumberField F] (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hd : ∀ p ∈ P, (p : ℤ) ∣ discr F) : ∑ p ∈ P, Real.log p ≤ Real.log |(discr F : ℝ)| := by
  have hdvd : (∏ p ∈ P, p) ∣ (discr F).natAbs :=
    Finset.prod_primes_dvd _ (fun p hp => (hP p hp).prime) (fun p hp => Int.natCast_dvd.1 (hd p hp))
  have hd0Impl : (discr F).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero F)
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0Impl) hdvd
  have habs : |(discr F : ℝ)| = ((discr F).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← Real.log_prod (fun p hp => by exact_mod_cast (hP p hp).ne_zero), habs]
  apply Real.log_le_log (Finset.prod_pos fun p hp => by exact_mod_cast (hP p hp).pos)
  have hle' : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ ((discr F).natAbs : ℝ) := by exact_mod_cast hle
  rwa [Nat.cast_prod] at hle'

theorem elimLogPos : SideCondition := by
  intro PB F _ _ n A hA hfin hn
  obtain ⟨q, hq, hsum⟩ := PB F
  classical
  have hA0Impl : (0 : ℝ) < A := by exact_mod_cast hA
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  set T := hfin.toFinset with hT
  have yMemT : ∀ w, w ∈ T ↔ n w ≠ 0 := fun w => by rw [hT, Set.Finite.mem_toFinset, Function.mem_support]
  have hq2Impl : ∀ w : FinitePlace F, (1 : ℝ) < q w := fun w => by exact_mod_cast (hq w).1.one_lt
  have hLogIdentity_163 : ∀ w : FinitePlace F, Real.log (q w) ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    fun w => Real.log_le_log (by linarith [hq2Impl w]) (by exact_mod_cast (hq w).2.1)
  have hnn : ∀ w, 0 ≤ n w := fun w => by
    rcases hn w with h | h
    · exact h.ge
    · exact (Real.log_pos (hq2Impl w)).le.trans ((hLogIdentity_163 w).trans h)
  have hLogLeAdd_2 : ∀ w ∈ T, Real.log (q w) ≤ n w := fun w hw => by
    rcases hn w with h | h
    · exact absurd h ((yMemT w).1 hw)
    · exact (hLogIdentity_163 w).trans h
  set Q := T.image q with hQ
  have hQp : ∀ p ∈ Q, p.Prime := by
    intro p hp
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hp
    exact (hq w).1
  have hLogEqLogPos : ∀ p ∈ Q, 0 < Real.log p := fun p hp => Real.log_pos (by exact_mod_cast (hQp p hp).one_lt)
  let instValuationSubringMax : ℕ → ℝ := fun p => ∑ w ∈ T with q w = p, n w
  have hSumNonnegIdentity_11 : ∀ p, 0 ≤ instValuationSubringMax p := fun p => Finset.sum_nonneg fun w _ => hnn w
  have hDiscr : ∀ w ∈ T, n w ≤ instValuationSubringMax (q w) := fun w hw =>
    Finset.single_le_sum (f := n) (fun w _ => hnn w) (Finset.mem_filter.2 ⟨hw, rfl⟩)
  have hSumMemUniv : ∑ᶠ w, n w = ∑ p ∈ Q, instValuationSubringMax p := by
    rw [finsum_eq_sum n hfin, ← hT]
    exact (Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem q hw) n).symm
  have hLogEqMulLeMulOfNonnegLeft : ∀ p ∈ Q, Real.log p ≤ instValuationSubringMax p := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hp
    exact (hLogLeAdd_2 w hw).trans (hDiscr w hw)
  let multiplicityLeMul : ℕ → Prop := fun p : ℕ => (p : ℤ) ∣ discr F ∨ A * Real.log p < instValuationSubringMax p
  let k : ℕ → ℕ := fun p => if multiplicityLeMul p then ⌊instValuationSubringMax p / (A * Real.log p)⌋₊ + 1 else 1
  have hkInProof : ∀ p, 0 < k p := fun p => by
    simp only [k]
    split_ifs <;> omega
  have realInProof_40 : ∀ p ∈ Q, multiplicityLeMul p → (k p : ℝ) * Real.log p ≤ instValuationSubringMax p / A + Real.log p := by
    intro p hp hc
    have hl := hLogEqLogPos p hp
    have hx : (⌊instValuationSubringMax p / (A * Real.log p)⌋₊ : ℝ) ≤ instValuationSubringMax p / (A * Real.log p) :=
      Nat.floor_le (div_nonneg (hSumNonnegIdentity_11 p) (mul_pos hA0Impl hl).le)
    simp only [k, ite_eq_left hc]
    push_cast
    calc ((⌊instValuationSubringMax p / (A * Real.log p)⌋₊ : ℝ) + 1) * Real.log p ≤ (instValuationSubringMax p / (A * Real.log p) + 1) * Real.log p := by
          gcongr
      _ = instValuationSubringMax p / A + Real.log p := by rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ hl.ne']
  have hk2Impl : ∀ p ∈ Q, (k p : ℝ) * Real.log p ≤ 2 * instValuationSubringMax p := by
    intro p hp
    by_cases hc : multiplicityLeMul p
    · have := realInProof_40 p hp hc
      have := div_le_self (hSumNonnegIdentity_11 p) hA1
      linarith [hLogEqMulLeMulOfNonnegLeft p hp]
    · simp only [k, ite_eq_right hc]
      push_cast
      linarith [hLogEqMulLeMulOfNonnegLeft p hp, hSumNonnegIdentity_11 p]
  set AevalIdentitySubmoduleSystem := Q.filter multiplicityLeMul with hQc
  have hPrimeEqMemFilter : ∀ p ∈ AevalIdentitySubmoduleSystem, p.Prime := fun p hp => hQp p (Finset.mem_filter.1 hp).1
  have hvalImpl := fun w => prodEqPow_3 (F := F) w (q w) (hq w).2.2.2.1
  refine ⟨∏ p ∈ Q, p ^ k p, T.filter (fun w => multiplicityLeMul (q w)), ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hQp p hp).ne_zero
  · rw [hSumMemUniv, Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast pow_ne_zero _ (hQp p hp).ne_zero),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Nat.cast_pow, Real.log_pow]
    exact hk2Impl p hp
  · intro w hw
    obtain ⟨hwTImpl, hc⟩ := Finset.mem_filter.1 hw
    rw [hvalImpl w Q hQp k, ite_eq_left (Finset.mem_image_of_mem q hwTImpl)]
    have h0 : 0 < w (q w : F) := FinitePlace.pos_iff.2 (by exact_mod_cast (hq w).1.ne_zero)
    have h1 : w (q w : F) < 1 := (hq w).2.2.1.trans_lt (inv_lt_one_of_one_lt₀ (hq2Impl w))
    refine ⟨pow_lt_one₀ h0.le h1 (hkInProof (q w)).ne', ?_⟩
    rw [Real.log_pow]
    have hgeImpl : Real.log (q w) ≤ -Real.log (w (q w : F)) := by
      have := Real.log_le_log h0 (hq w).2.2.1
      rw [Real.log_inv] at this
      linarith
    have hlt : instValuationSubringMax (q w) < A * (k (q w) * Real.log (q w)) := by
      have hl := Real.log_pos (hq2Impl w)
      have := Nat.lt_floor_add_one (instValuationSubringMax (q w) / (A * Real.log (q w)))
      rw [div_lt_iff₀ (mul_pos hA0Impl hl)] at this
      simp only [k, ite_eq_left hc]
      push_cast
      calc instValuationSubringMax (q w) < _ := this
        _ = _ := by ring
    have h3 : (k (q w) : ℝ) * Real.log (q w) ≤ -((k (q w) : ℝ) * Real.log (w (q w : F))) := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left hgeImpl (Nat.cast_nonneg _)
    have := mul_le_mul_of_nonneg_left h3 hA0Impl.le
    linarith [hDiscr w hwTImpl]
  · intro w hw
    by_cases h0 : n w = 0
    · exact Or.inl h0
    right
    have hwTImpl : w ∈ T := (yMemT w).2 h0
    have hc : ¬ multiplicityLeMul (q w) := fun hc => hw (Finset.mem_filter.2 ⟨hwTImpl, hc⟩)
    have hk : k (q w) = 1 := by simp only [k, ite_eq_right hc]
    simp only [multiplicityLeMul, not_or, not_lt] at hc
    rw [hvalImpl w Q hQp k, ite_eq_left (Finset.mem_image_of_mem q hwTImpl), hk, pow_one]
    exact ⟨(hq w).2.2.2.2 hc.1,
      (hDiscr w hwTImpl).trans (hc.2.trans (mul_le_mul_of_nonneg_left (hLogIdentity_163 w) hA0Impl.le))⟩
  · have hm0 : (∏ p ∈ AevalIdentitySubmoduleSystem, p ^ k p) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hPrimeEqMemFilter p hp).ne_zero
    have heq : ∀ w ∈ T.filter (fun w => multiplicityLeMul (q w)),
        w ((∏ p ∈ Q, p ^ k p : ℕ) : F) = w ((∏ p ∈ AevalIdentitySubmoduleSystem, p ^ k p : ℕ) : F) := by
      intro w hw
      obtain ⟨hwTImpl, hc⟩ := Finset.mem_filter.1 hw
      rw [hvalImpl w Q hQp k, hvalImpl w AevalIdentitySubmoduleSystem hPrimeEqMemFilter k, ite_eq_left (Finset.mem_image_of_mem q hwTImpl),
        ite_eq_left (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem q hwTImpl, hc⟩)]
    rw [Finset.sum_congr rfl fun w hw => congrArg (fun x => -Real.log x) (heq w hw)]
    refine (hsum _ _ hm0).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast pow_ne_zero _ (hPrimeEqMemFilter p hp).ne_zero)]
    simp_rw [Nat.cast_pow, Real.log_pow]
    have hdisc := logBound_439 F (AevalIdentitySubmoduleSystem.filter fun p : ℕ => (p : ℤ) ∣ discr F)
      (fun p hp => hPrimeEqMemFilter p (Finset.mem_filter.1 hp).1) (fun p hp => (Finset.mem_filter.1 hp).2)
    have hrestImpl : ∑ p ∈ AevalIdentitySubmoduleSystem.filter (fun p : ℕ => ¬ (p : ℤ) ∣ discr F), Real.log p ≤ ∑ p ∈ Q, instValuationSubringMax p / A := by
      calc _ ≤ ∑ p ∈ AevalIdentitySubmoduleSystem.filter (fun p : ℕ => ¬ (p : ℤ) ∣ discr F), instValuationSubringMax p / A := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨hpc, hnd⟩ := Finset.mem_filter.1 hp
            have hlt : A * Real.log p < instValuationSubringMax p := ((Finset.mem_filter.1 hpc).2).resolve_left hnd
            rw [le_div_iff₀ hA0Impl]
            linarith
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
            fun p _ _ => div_nonneg (hSumNonnegIdentity_11 p) hA0Impl.le
    have hcrImpl : ∑ p ∈ AevalIdentitySubmoduleSystem, instValuationSubringMax p / A ≤ ∑ p ∈ Q, instValuationSubringMax p / A :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => div_nonneg (hSumNonnegIdentity_11 p) hA0Impl.le
    have hOneLeMul_3 : ∑ p ∈ Q, instValuationSubringMax p / A = (∑ᶠ w, n w) / A := by rw [hSumMemUniv, Finset.sum_div]
    calc ∑ p ∈ AevalIdentitySubmoduleSystem, (k p : ℝ) * Real.log p ≤ ∑ p ∈ AevalIdentitySubmoduleSystem, (instValuationSubringMax p / A + Real.log p) :=
          Finset.sum_le_sum fun p hp => realInProof_40 p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2
      _ = ∑ p ∈ AevalIdentitySubmoduleSystem, instValuationSubringMax p / A + (∑ p ∈ AevalIdentitySubmoduleSystem.filter (fun p : ℕ => (p : ℤ) ∣ discr F), Real.log p +
            ∑ p ∈ AevalIdentitySubmoduleSystem.filter (fun p : ℕ => ¬ (p : ℤ) ∣ discr F), Real.log p) := by
          rw [Finset.sum_add_distrib, Finset.sum_filter_add_sum_filter_not]
      _ ≤ 2 * (∑ᶠ w, n w) / A + Real.log |(discr F : ℝ)| := by
          rw [mul_div_assoc]
          linarith

end Arithmetic.V.FinitePlaceCoreTheory

module
public import P.IntegralSubmoduleSystems.ScalarRestriction.SubCondition
public import P.IntegralSubmoduleSystems.ScalarRestriction.PowMembership

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

variable {L : Type} [Field L] [NumberField L] {P : Nat.Primes}

theorem primeInProof_25 (P : Nat.Primes) : Prime ((P : ℕ) : ℤ) :=
  Nat.prime_iff_prime_int.mp P.2

instance instIdealSpan (P : Nat.Primes) : (Ideal.span {((P : ℕ) : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (primeInProof_25 P).irreducible

theorem liesOverIff (𝔔 : Ideal (𝓞 L)) [𝔔.IsPrime] :
    𝔔.LiesOver (Ideal.span {((P : ℕ) : ℤ)}) ↔ ((P : ℕ) : 𝓞 L) ∈ 𝔔 := by
  rw [Ideal.liesOver_span_iff ‹𝔔.IsPrime›.ne_top (primeInProof_25 P)]
  simp

theorem ramificationIdxEqOne (hP : ValuationCondition L P) (𝔔 : Ideal (𝓞 L)) [𝔔.IsPrime]
    (h : ((P : ℕ) : 𝓞 L) ∈ 𝔔) : 𝔔.ramificationIdx ℤ = 1 := by
  haveI : Algebra.IsUnramifiedAt ℤ 𝔔 :=
    (NumberField.not_dvd_discr_iff_forall_mem L (𝓞 L) (primeInProof_25 P)).mp hP 𝔔 inferInstance
      (by simpa using h)
  exact Ideal.ramificationIdx_eq_one 𝔔 ℤ

theorem idealIdentity_112 (hP : ValuationCondition L P) :
    Ideal.span {((P : ℕ) : 𝓞 L)} = ∏ 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L), 𝔔 := by
  have hNeInProof : Ideal.span {((P : ℕ) : ℤ)} ≠ 0 := by
    simpa [Ideal.zero_eq_bot] using (primeInProof_25 P).ne_zero
  have hmapImpl := Ideal.map_algebraMap_eq_finsetProd_pow (R := 𝓞 L) hNeInProof
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at hmapImpl
  rw [hmapImpl]
  refine Finset.prod_congr rfl fun 𝔔 isPrimeInProof_26 => ?_
  have hIdealIdentity_90 : 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simpa using isPrimeInProof_26
  haveI := hIdealIdentity_90.1
  haveI := hIdealIdentity_90.2
  rw [ramificationIdxEqOne hP 𝔔 ((liesOverIff 𝔔).mp hIdealIdentity_90.2), pow_one]

theorem isMaximalInProof_10 (𝔔 : Ideal (𝓞 L)) [isPrimeInProof_26 : 𝔔.IsPrime] (h : ((P : ℕ) : 𝓞 L) ∈ 𝔔) : 𝔔.IsMaximal :=
  isPrimeInProof_26.isMaximal fun hb => Nat.cast_ne_zero.mpr P.2.ne_zero (Ideal.mem_bot.mp (hb ▸ h))

theorem powNotMem_5 (hP : ValuationCondition L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (hIdealMembership : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    ((P : ℕ) : 𝓞 L) ∉ 𝔓 ^ 2 := by
  intro h2
  haveI : 𝔓.LiesOver (Ideal.span {((P : ℕ) : ℤ)}) := (liesOverIff 𝔓).mpr hIdealMembership
  have hNeInProof : Ideal.span {((P : ℕ) : ℤ)} ≠ ⊥ := by simpa using (primeInProof_25 P).ne_zero
  have he := Ideal.ramificationIdx'_eq_ramificationIdx (p := Ideal.span {((P : ℕ) : ℤ)}) (q := 𝔓) hNeInProof
  rw [ramificationIdxEqOne hP 𝔓 hIdealMembership] at he
  have hmapImpl : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 L)) = Ideal.span {((P : ℕ) : 𝓞 L)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hle : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 L)) ≤ 𝔓 := by
    rw [hmapImpl, Ideal.span_le, Set.singleton_subset_iff]
    exact hIdealMembership
  have hle2 : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 L)) ≤ 𝔓 ^ 2 := by
    rw [hmapImpl, Ideal.span_le, Set.singleton_subset_iff]
    exact h2
  exact (Ideal.ramificationIdx'_ne_one_iff hle).mpr hle2 he

theorem aMemIdeal (hP : ValuationCondition L P) (N : ℕ) (a : 𝓞 L)
    (ha : ∀ 𝔔 : Ideal (𝓞 L), 𝔔.IsPrime → ((P : ℕ) : 𝓞 L) ∈ 𝔔 → a ∈ 𝔔 ^ N) :
    a ∈ Ideal.span {((P : ℕ) : 𝓞 L) ^ N} := by
  classical
  rw [← Ideal.span_singleton_pow, idealIdentity_112 hP, ← Finset.prod_pow,
    Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · simp only [Submodule.mem_iInf]
    intro 𝔔 isPrimeInProof_26
    have hIdealIdentity_90 : 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simpa using isPrimeInProof_26
    haveI := hIdealIdentity_90.1
    exact ha 𝔔 hIdealIdentity_90.1 ((liesOverIff 𝔔).mp hIdealIdentity_90.2)
  · intro 𝔔 isPrimeInProof_26 primesOverInProof_2 hIdealIdentity_90 hNeInProof
    have h1 : 𝔔 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simpa using isPrimeInProof_26
    have h2 : primesOverInProof_2 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := by simpa using hIdealIdentity_90
    haveI := h1.1
    haveI := h2.1
    haveI := isMaximalInProof_10 𝔔 ((liesOverIff 𝔔).mp h1.2)
    haveI := isMaximalInProof_10 primesOverInProof_2 ((liesOverIff primesOverInProof_2).mp h2.2)
    exact (Ideal.isCoprime_of_isMaximal hNeInProof).pow

theorem powMembership_18 (hP : ValuationCondition L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (hIdealMembership : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    ∃ ε : ℕ → 𝓞 L, IdealSpanCondition_2 P ε ∧ (∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N) ∧
      ∀ (N : ℕ) (𝔔 : Ideal (𝓞 L)), 𝔔.IsPrime → ((P : ℕ) : 𝓞 L) ∈ 𝔔 → 𝔔 ≠ 𝔓 → ε N ∈ 𝔔 ^ N := by
  choose ε hSubMemPow hε0 using fun N => powMembership_43 (L := L) P.2 𝔓 hIdealMembership N
  refine ⟨ε, fun N => ⟨?_, ?_⟩, hSubMemPow, hε0⟩
  · refine aMemIdeal hP N _ fun 𝔔 isPrimeInProof_26 primesOverInProof => ?_
    rcases eq_or_ne 𝔔 𝔓 with rfl | hNeInProof
    · rw [show ε N * ε N - ε N = (ε N - 1) * ε N by ring]
      exact Ideal.mul_mem_right _ _ (hSubMemPow N)
    · rw [show ε N * ε N - ε N = ε N * (ε N - 1) by ring]
      exact Ideal.mul_mem_right _ _ (hε0 N 𝔔 isPrimeInProof_26 primesOverInProof hNeInProof)
  · refine aMemIdeal hP N _ fun 𝔔 isPrimeInProof_26 primesOverInProof => ?_
    rcases eq_or_ne 𝔔 𝔓 with rfl | hNeInProof
    · rw [show ε (N + 1) - ε N = (ε (N + 1) - 1) - (ε N - 1) by ring]
      exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (Nat.le_succ N) (hSubMemPow (N + 1))) (hSubMemPow N)
    · exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (Nat.le_succ N) (hε0 (N + 1) 𝔔 isPrimeInProof_26 primesOverInProof hNeInProof))
        (hε0 N 𝔔 isPrimeInProof_26 primesOverInProof hNeInProof)

theorem valuationIdentity_17 (hP : ValuationCondition L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (hIdealMembership : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    ∃ val : 𝓞 L → ℕ, (∀ a : 𝓞 L, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) ∧ val ((P : ℕ) : 𝓞 L) = 1 := by
  classical
  have hex : ∀ a : 𝓞 L, a ≠ 0 → ∃ n, a ∉ 𝔓 ^ (n + 1) := by
    intro a ha
    by_contra hallImpl
    push_neg at hallImpl
    apply ha
    have hmem : a ∈ ⨅ i : ℕ, 𝔓 ^ i := by
      rw [Submodule.mem_iInf]
      intro i
      cases i with
      | zero => simp
      | succ n => exact hallImpl n
    have hbot := Ideal.iInf_pow_eq_bot_of_isDomain (I := 𝔓) ‹𝔓.IsPrime›.ne_top
    exact Ideal.mem_bot.mp (hbot ▸ hmem)
  have key : ∀ (a : 𝓞 L) (ha : a ≠ 0) (n : ℕ), a ∈ 𝔓 ^ n ↔ n ≤ Nat.find (hex a ha) := by
    intro a ha n
    constructor
    · intro hn
      by_contra hlt
      push_neg at hlt
      exact Nat.find_spec (hex a ha) (Ideal.pow_le_pow_right (Nat.succ_le_of_lt hlt) hn)
    · intro hn
      cases n with
      | zero => simp
      | succ m => exact not_not.mp (Nat.find_min (hex a ha) (show m < Nat.find (hex a ha) by omega))
  have hP0 : ((P : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr P.2.ne_zero
  refine ⟨fun a => if ha : a ≠ 0 then Nat.find (hex a ha) else 0, fun a ha n => ?_, ?_⟩
  · dsimp only
    rw [dif_pos ha]
    exact key a ha n
  · dsimp only
    rw [dif_pos hP0]
    have h1 := (key _ hP0 1).mp (by simpa using hIdealMembership)
    have h2 := mt (key _ hP0 2).mpr (powNotMem_5 hP 𝔓 hIdealMembership)
    omega

theorem logIdealIdentity (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (hIdealMembership : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    0 < logIdeal_5 L P 𝔓 ∧ Nat.card (𝓞 L ⧸ 𝔓) = (P : ℕ) ^ logIdeal_5 L P 𝔓 := by
  haveI : 𝔓.LiesOver (Ideal.span {((P : ℕ) : ℤ)}) := (liesOverIff 𝔓).mpr hIdealMembership
  have hN := Ideal.natAbs_pow_inertiaDeg ((P : ℕ) : ℤ) 𝔓
  rw [Int.natAbs_natCast] at hN
  have hf : logIdeal_5 L P 𝔓 = 𝔓.inertiaDeg ℤ := by
    unfold logIdeal_5
    rw [← hN, Nat.log_pow P.2.one_lt]
  have hcard : Nat.card (𝓞 L ⧸ 𝔓) = Ideal.absNorm 𝔓 := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  refine ⟨?_, ?_⟩
  · rw [hf]
    exact Ideal.inertiaDeg_pos 𝔓 ℤ
  · rw [hcard, hf, hN]

end ZeroFreeHalfPlane.Field

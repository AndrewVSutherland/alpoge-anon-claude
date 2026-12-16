module
public import P.AbcRelativeForms.PadicValuations.ArithmeticSubmoduleMatrixCondition

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open Arithmetic.WittVectorMethod.Core NumberField IsDedekindDomain

section
variable {L : Type} [Field L] [NumberField L]

private theorem finCasesEq_3 (σ : L ≃ₐ[ℚ] L) (u : Fin 3) (y : L) : σ (arithmeticSubmoduleMatrix_2 u y) = arithmeticSubmoduleMatrix_2 u (σ y) := by
  fin_cases u <;> simp [arithmeticSubmoduleMatrix_2]

theorem yIdentity_59 {γ h : L ≃ₐ[ℚ] L} {y : L} (hγ : γ y = y) (hh : h ∈ Subgroup.zpowers γ) :
    h y = y := by
  have hs : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) y := MulAction.mem_stabilizer_iff.mpr hγ
  exact MulAction.mem_stabilizer_iff.mp ((Subgroup.zpowers_le.mpr hs) hh)

theorem rangeIdentity_318 {M : Type} [AddCommGroup M] (g : ℕ → M) (n : ℕ) (h : g n = g 0) :
    ∑ j ∈ Finset.range n, g (j + 1) = ∑ j ∈ Finset.range n, g j := by
  have h1 := Finset.sum_range_succ' g n
  have h2 := Finset.sum_range_succ g n
  rw [h] at h2
  exact add_right_cancel (h1.symm.trans h2)

theorem rangeIdentity_271 {d : ℕ} (ζ : L) (x : Fin d → L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d)
    (k : Fin d.factorial) : (arithmeticSubmoduleMatrix_18 π u i k).algebraMapIdentity ζ x =
      ∑ j ∈ Finset.range d.factorial, ζ ^ (j * (k : ℕ)) * arithmeticSubmoduleMatrix_2 u (x ((π ^ j) i)) := by
  simp [arithmeticSubmoduleMatrix_18, PermEquivPermData.algebraMapIdentity]

theorem powIdentity_637 {d : ℕ} {ζ : L} {x : Fin d → L} {γ : L ≃ₐ[ℚ] L} {π : Equiv.Perm (Fin d)}
    (u : Fin 3) (i : Fin d) (k : Fin d.factorial) (hζ : IsPrimitiveRoot ζ d.factorial) (hact : SubmoduleCondition_5 ζ x γ π) :
    ζ ^ (k : ℕ) * γ ((arithmeticSubmoduleMatrix_18 π u i k).algebraMapIdentity ζ x) = (arithmeticSubmoduleMatrix_18 π u i k).algebraMapIdentity ζ x := by
  have hπ : π ^ d.factorial = 1 := by
    have := pow_card_eq_one (x := π)
    rwa [Fintype.card_perm, Fintype.card_fin] at this
  have h3 : (fun j : ℕ => ζ ^ (j * (k : ℕ)) * arithmeticSubmoduleMatrix_2 u (x ((π ^ j) i))) d.factorial =
      (fun j : ℕ => ζ ^ (j * (k : ℕ)) * arithmeticSubmoduleMatrix_2 u (x ((π ^ j) i))) 0 := by
    simp [pow_mul, hζ.pow_eq_one, hπ]
  rw [rangeIdentity_271, map_sum, Finset.mul_sum]
  refine Eq.trans ?_ (rangeIdentity_318 _ _ h3)
  refine Finset.sum_congr rfl fun j _ => ?_
  beta_reduce
  rw [map_mul, map_pow, hact.1, finCasesEq_3, hact.2, pow_succ' π j, Equiv.Perm.mul_apply,
    show (j + 1) * (k : ℕ) = k + j * k by ring, pow_add, mul_assoc]

theorem valuationEqOne_218 (w : PrImpl L) {ζ : L} {n : ℕ} (hn : n ≠ 0) (h : ζ ^ n = 1) :
    w.valuation L ζ = 1 := by
  have : w.valuation L ζ ^ n = 1 := by rw [← map_pow, h, map_one]
  exact (pow_eq_one_iff.mp this).resolve_right hn

theorem valuationIffAsIdeal (w : PrImpl L) (m : ℕ) :
    w.valuation L (m : L) < 1 ↔ (m : 𝓞 L) ∈ w.asIdeal := by
  rw [← map_natCast (algebraMap (𝓞 L) L) m, w.valuation_lt_one_iff_mem]

theorem valuationLtOne_128 (w : PrImpl L) {q m : ℕ} (hq : Over w q) (hm : Nat.Coprime q m) :
    ¬ w.valuation L (m : L) < 1 := by
  intro h
  have hm' : (m : 𝓞 L) ∈ w.asIdeal := (valuationIffAsIdeal w m).mp h
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hm
  have h1 : (1 : 𝓞 L) ∈ w.asIdeal := by
    have := congrArg (Int.cast : ℤ → 𝓞 L) hab
    push_cast at this
    rw [← this]
    exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hq.2) (w.asIdeal.mul_mem_left _ hm')
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

theorem valuationEqOne_56 (w : PrImpl L) {q N : ℕ} (hq : Over w q) (hN : Nat.Coprime q N) (inlInr : N ≠ 0)
    {ω : L} (hω : ω ^ N = 1) (hOneDistinct_2 : ω ≠ 1) : w.valuation L (1 - ω) = 1 := by
  have hvImpl : w.valuation L ω = 1 := valuationEqOne_218 w inlInr hω
  have hle : w.valuation L (1 - ω) ≤ 1 :=
    ((w.valuation L).map_sub 1 ω).trans (max_le (by rw [map_one]) hvImpl.le)
  by_contra hNeInProof
  have hlt := lt_of_le_of_ne hle hNeInProof
  apply valuationLtOne_128 w hq hN
  have hsum : (N : L) = ∑ j ∈ Finset.range N, (1 - ω ^ j) := by
    rw [Finset.sum_sub_distrib, geom_sum_eq hOneDistinct_2, hω, sub_self, zero_div, sub_zero]
    simp
  rw [hsum]
  refine (w.valuation L).map_sum_lt one_ne_zero fun j _ => ?_
  have hfac : 1 - ω ^ j = (1 - ω) * ∑ t ∈ Finset.range j, ω ^ t := by
    linear_combination mul_geom_sum ω j
  have hs : w.valuation L (∑ t ∈ Finset.range j, ω ^ t) ≤ 1 :=
    (w.valuation L).map_sum_le fun t _ => by rw [map_pow, hvImpl, one_pow]
  rw [hfac, map_mul]
  exact mul_lt_one_of_lt_of_le hlt hs

theorem valuationIdentityPos {w : PrImpl L} {y : L} (hy : y ≠ 0) (hvImpl : w.valuation L y < 1) : 0 < valuationIdentity w y := by
  unfold valuationIdentity
  have h0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hvImpl
  omega

theorem valuePos_197 {w : PrImpl L} {q : ℕ} (hq : Over w q) {y : L} (hy : y ≠ 0) (hvImpl : w.valuation L y < 1) :
    0 < pMemIdeal w q y := by
  unfold pMemIdeal
  have hq0Impl : (q : L) ≠ 0 := Nat.cast_ne_zero.mpr hq.1.ne_zero
  have hqv : w.valuation L (q : L) < 1 := (valuationIffAsIdeal w q).mpr hq.2
  exact div_pos (by exact_mod_cast valuationIdentityPos hy hvImpl) (by exact_mod_cast valuationIdentityPos hq0Impl hqv)

theorem powEqS (w : PrImpl L) (q : ℕ) {y : L} (hy : y ≠ 0) (n : ℕ) : pMemIdeal w q (y ^ n) = n * pMemIdeal w q y := by
  have h0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  unfold pMemIdeal valuationIdentity
  rw [map_pow, ← WithZero.exp_log h0, ← WithZero.exp_nsmul, WithZero.log_exp, WithZero.log_exp]
  simp only [nsmul_eq_mul, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
  ring

end

theorem powIdentityHcoord : NumberFieldIsGaloisCondition_20 := by
  intro memStabilizerIff L _ _ _ d ζ x w q γ π u i k e hζ hact
  refine ⟨powIdentity_637 u i k hζ hact, fun hq hDLtQ hγ hk he hfix hint hNeInProof => ?_⟩
  set ξ := (arithmeticSubmoduleMatrix_18 π u i k).algebraMapIdentity ζ x with hξ
  have weierstrassPInProof_12 : ζ ^ (k : ℕ) * γ ξ = ξ := powIdentity_637 u i k hζ hact
  have inlInr : d.factorial ≠ 0 := Nat.factorial_ne_zero d
  have hValuationEqInlInr : w.valuation L ζ = 1 := valuationEqOne_218 w inlInr hζ.pow_eq_one
  have hValuationBound_4 : w.valuation L ξ ≤ 1 := by
    rw [hξ, rangeIdentity_271]
    refine (w.valuation L).map_sum_le fun j _ => ?_
    rw [map_mul, map_pow, hValuationEqInlInr, one_pow, one_mul]
    exact hint j
  have hPowNePowNeOneOfPosOfLt : ζ ^ (k : ℕ) ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hk k.isLt
  have hcop : Nat.Coprime q d.factorial := (Nat.Prime.coprime_iff_not_dvd hq.1).mpr fun h => by
    rw [hq.1.dvd_factorial] at h
    omega
  have hFactorialIdentity_27 : (ζ ^ (k : ℕ)) ^ d.factorial = 1 := by
    rw [← pow_mul, mul_comm (k : ℕ), pow_mul, hζ.pow_eq_one, one_pow]
  have hunit := valuationEqOne_56 w hq hcop inlInr hFactorialIdentity_27 hPowNePowNeOneOfPosOfLt
  have hValuationEqBy_60 : w.valuation L ξ < 1 := by
    have h1 := hγ.1 ξ hValuationBound_4
    have h2 : (1 - ζ ^ (k : ℕ)) * ξ = ζ ^ (k : ℕ) * (γ ξ - ξ) := by linear_combination -weierstrassPInProof_12
    have h3 : w.valuation L ((1 - ζ ^ (k : ℕ)) * ξ) < 1 := by
      rw [h2, map_mul, map_pow, hValuationEqInlInr, one_pow, one_mul]
      exact h1
    rwa [map_mul, hunit, one_mul] at h3
  have hSubgroupIdentity_5 : ∀ n : ℕ, γ ^ n ∈ Subgroup.zpowers γ := fun n =>
    (Subgroup.zpowers γ).pow_mem (Subgroup.mem_zpowers γ) n
  have hPowIdentity_572 : (γ ^ e) ξ = ξ := by
    rw [hξ, rangeIdentity_271, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, yIdentity_59 hact.1 (hSubgroupIdentity_5 e), finCasesEq_3, hfix j]
  have hiterImpl : ∀ n : ℕ, ζ ^ ((k : ℕ) * n) * (γ ^ n) ξ = ξ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hIsPrimitiveRootEqPowOfCoprime : (γ ^ n) ζ = ζ := yIdentity_59 hact.1 (hSubgroupIdentity_5 n)
      have h := congrArg (γ ^ n) weierstrassPInProof_12
      rw [map_mul, map_pow, hIsPrimitiveRootEqPowOfCoprime] at h
      rw [pow_succ γ n, AlgEquiv.mul_apply, mul_add, pow_add, mul_one, mul_assoc, h, ih]
  have hPowIdentity_879 : ζ ^ ((k : ℕ) * e) = 1 := by
    have h := hiterImpl e
    rw [hPowIdentity_572] at h
    exact mul_right_cancel₀ hNeInProof (h.trans (one_mul ξ).symm)
  have hPowIdentity_901 : γ (ξ ^ e) = ξ ^ e := by
    have h := congrArg (· ^ e) weierstrassPInProof_12
    rw [mul_pow, ← pow_mul, hPowIdentity_879, one_mul] at h
    rw [map_pow]
    exact h
  have hInertiaEqBot : ∀ h, ValuationCondition_2 w h → h (ξ ^ e) = ξ ^ e := fun h hh =>
    yIdentity_59 hPowIdentity_901 (hγ.2 h hh)
  obtain ⟨n, hn⟩ := memStabilizerIff L w q (ξ ^ e) hq hInertiaEqBot
  rw [powEqS w q hNeInProof e] at hn
  have hpos := valuePos_197 hq hNeInProof hValuationEqBy_60
  have heImpl : (0 : ℝ) < e := by exact_mod_cast he
  have hn0Impl : (0 : ℝ) < n := by rw [← hn]; positivity
  have hn1 : (1 : ℤ) ≤ n := by
    have : (0 : ℤ) < n := by exact_mod_cast hn0Impl
    omega
  have hLeTransIdentity_3 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [div_le_iff₀ heImpl]
  linarith

end Arithmetic.WittVectorMethod.NumberFieldSide

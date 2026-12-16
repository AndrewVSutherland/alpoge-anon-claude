import P.AbcPolynomialMethod.FinalStage.NumberFieldIsGaloisCondition

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.primeAlgebraicNumbers
open NumberField IsDedekindDomain

namespace OrderOfDvdCardNpowMemZpowersTheory_2

variable {L : Type} [Field L] [NumberField L]

theorem finCasesEq_3 (γ : L ≃ₐ[ℚ] L) (u : Fin 3) (y : L) : γ (SharpInequalityReduction.arithmeticSubmoduleMatrix_2 u y) =
    SharpInequalityReduction.arithmeticSubmoduleMatrix_2 u (γ y) := by
  fin_cases u <;> simp [SharpInequalityReduction.arithmeticSubmoduleMatrix_2]

omit [NumberField L] in
theorem rangeIdentity_154 {d : ℕ} (ζ : L) (x : Fin d → L) (π : Equiv.Perm (Fin d)) (u : Fin 3)
    (i : Fin d)
    (k : Fin d.factorial) :
    (SharpInequalityReduction.arithmeticSubmoduleMatrix_18 π u i k).algebraMapIdentity ζ x =
      ∑ j ∈ Finset.range d.factorial, ζ ^ (j * (k : ℕ)) * SharpInequalityReduction.arithmeticSubmoduleMatrix_2 u (x ((π ^ j) i)) :=
          by
  simp [SharpInequalityReduction.PermEquivPermData.algebraMapIdentity, SharpInequalityReduction.arithmeticSubmoduleMatrix_18]

theorem factorialEqOne_6 {d : ℕ} (π : Equiv.Perm (Fin d)) : π ^ d.factorial = 1 := by
  have h : orderOf π ∣ d.factorial := by
    simpa [Fintype.card_perm, Fintype.card_fin] using orderOf_dvd_card (G := Equiv.Perm (Fin d))
        (x := π)
  exact orderOf_dvd_iff_pow_eq_one.1 h

theorem powIdentity_48 {d : ℕ} (ζ : L) (x : Fin d → L) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (u : Fin 3)
    (i : Fin d) (k : Fin d.factorial) (hζ : IsPrimitiveRoot ζ d.factorial) (hγ : SharpInequalityReduction.SubmoduleCondition_5 ζ x
        γ π) :
    ζ ^ (k : ℕ) * γ ((SharpInequalityReduction.arithmeticSubmoduleMatrix_18 π u i k).algebraMapIdentity ζ x) = (SharpInequalityReduction.arithmeticSubmoduleMatrix_18 π u i
        k).algebraMapIdentity ζ x := by
  have key : ∀ j ∈ Finset.range d.factorial,
      ζ ^ (k : ℕ) * γ (ζ ^ (j * (k : ℕ)) * SharpInequalityReduction.arithmeticSubmoduleMatrix_2 u (x ((π ^ j) i))) =
        ζ ^ ((j + 1) * (k : ℕ)) * SharpInequalityReduction.arithmeticSubmoduleMatrix_2 u (x ((π ^ (j + 1)) i)) := by
    intro j _
    rw [map_mul, map_pow, hγ.1, finCasesEq_3, hγ.2, pow_succ', Equiv.Perm.mul_apply]
    ring
  have h1 := Finset.sum_range_succ'
      (fun j => ζ ^ (j * (k : ℕ)) * SharpInequalityReduction.arithmeticSubmoduleMatrix_2 u (x ((π ^ j) i)))
      d.factorial
  have h2 := Finset.sum_range_succ
      (fun j => ζ ^ (j * (k : ℕ)) * SharpInequalityReduction.arithmeticSubmoduleMatrix_2 u (x ((π ^ j) i)))
      d.factorial
  have hN : ζ ^ (d.factorial * (k : ℕ)) * SharpInequalityReduction.arithmeticSubmoduleMatrix_2 u (x ((π ^ d.factorial) i)) =
      ζ ^ (0 * (k : ℕ)) * SharpInequalityReduction.arithmeticSubmoduleMatrix_2 u (x ((π ^ 0) i)) := by
    rw [factorialEqOne_6, pow_mul, hζ.pow_eq_one]
    simp
  beta_reduce at h1 h2
  rw [hN] at h2
  rw [rangeIdentity_154, map_sum, Finset.mul_sum, Finset.sum_congr rfl key]
  exact add_right_cancel (h1.symm.trans h2)

theorem valuationLeOne_33 (w : SharpInequalityReduction.heightOneSpectrum_3 L) {ξ : L} {n : ℕ} (hn : 0 < n) (h
    : ξ ^ n = 1) :
    w.valuation L ξ ≤ 1 := by
  by_contra hc
  have hlt : 1 < w.valuation L ξ ^ n := one_lt_pow₀ (not_le.1 hc) hn.ne'
  rw [← map_pow, h, map_one] at hlt
  exact lt_irrefl _ hlt

theorem valuationIdentity_21 {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q n : ℕ} (hw : SharpInequalityReduction.AlgebraMapDefsCondition w
    q) (hn : ¬ q ∣ n) :
    w.valuation L (n : L) = 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro hmem
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hw.1).2 hn)
  apply w.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← map_one (Int.castRingHom (𝓞 L)), ← hab]
  simpa using add_mem (Ideal.mul_mem_left _ (a : 𝓞 L) hw.2) (Ideal.mul_mem_left _ (b : 𝓞 L) hmem)

theorem valuationEqOne_56 {w : SharpInequalityReduction.heightOneSpectrum_3 L} {q n : ℕ} (hw : SharpInequalityReduction.AlgebraMapDefsCondition w
    q) (hn : ¬ q ∣ n) {ξ : L}
    (hPowEqOne_5 : ξ ^ n = 1) (hξ : ξ ≠ 1) : w.valuation L (1 - ξ) = 1 := by
  have hn0Impl : 0 < n := Nat.pos_of_ne_zero fun h => hn (h ▸ dvd_zero q)
  have hValueEqZero_25 := valuationLeOne_33 w hn0Impl hPowEqOne_5
  have hle : w.valuation L (1 - ξ) ≤ 1 :=
    (Valuation.map_sub _ _ _).trans (max_le (by simp) hValueEqZero_25)
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have hpowImpl : ∀ j : ℕ, w.valuation L (1 - ξ ^ j) < 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have he : 1 - ξ ^ (j + 1) = (1 - ξ ^ j) + ξ ^ j * (1 - ξ) := by ring
      rw [he]
      refine (Valuation.map_add _ _ _).trans_lt (max_lt ih ?_)
      rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' hValueEqZero_25 j)) hlt
  have hgeom : ∑ j ∈ Finset.range n, ξ ^ j = 0 := by
    rw [geom_sum_eq hξ, hPowEqOne_5, sub_self, zero_div]
  have hsum : (n : L) = ∑ j ∈ Finset.range n, (1 - ξ ^ j) := by
    rw [Finset.sum_sub_distrib, hgeom]
    simp
  have hlt' : w.valuation L (n : L) < 1 := by
    rw [hsum]
    exact Valuation.map_sum_lt _ one_ne_zero fun j _ => hpowImpl j
  rw [valuationIdentity_21 hw hn] at hlt'
  exact lt_irrefl _ hlt'

theorem yIdentity_48 {γ h : L ≃ₐ[ℚ] L} {y : L} (hy : γ y = y)
    (hh : h ∈ Subgroup.zpowers γ) :
    h y = y := by
  have hmem : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) y := by
    rw [MulAction.mem_stabilizer_iff]
    exact hy
  exact MulAction.mem_stabilizer_iff.1 (Subgroup.zpowers_le.2 hmem hh)

theorem valuationIdentityPos_3 (w : SharpInequalityReduction.heightOneSpectrum_3 L) {y : L} (hy : y ≠ 0) (h : w.valuation L y <
    1) :
    0 < SharpInequalityReduction.sInfMatrixGt w y := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)
  unfold SharpInequalityReduction.sInfMatrixGt
  rw [← he, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  omega

theorem powIdentityFactorialLe (memStabilizerIff : PadicValRatPadicValNatTheory.NumberFieldIsGaloisCondition_25) [IsGalois ℚ L] {d : ℕ} (ζ :
    L) (x : Fin d → L)
    (w : SharpInequalityReduction.heightOneSpectrum_3 L)
    (q : ℕ) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d)
    (k : Fin d.factorial) (e : ℕ)
    (hζ : IsPrimitiveRoot ζ d.factorial) (hγ : SharpInequalityReduction.SubmoduleCondition_5 ζ x γ π) (hw : SharpInequalityReduction.AlgebraMapDefsCondition w q)
        (hDLtQ : d < q)
    (hgen : SharpInequalityReduction.SubgroupZpowersCondition w γ) (hk : (k : ℕ) ≠ 0) (he : 0 < e)
    (hfix : ∀ j : ℕ, (γ ^ e) (x ((π ^ j) i)) = x ((π ^ j) i))
    (hcoord : ∀ j : ℕ, w.valuation L (SharpInequalityReduction.arithmeticSubmoduleMatrix_2 u (x ((π ^ j) i))) ≤ 1)
    (hB0 : (SharpInequalityReduction.arithmeticSubmoduleMatrix_18 π u i k).algebraMapIdentity ζ x ≠ 0) :
    1 / (e : ℝ) ≤ SharpInequalityReduction.clsInProof_2 w q ((SharpInequalityReduction.arithmeticSubmoduleMatrix_18 π u i k).algebraMapIdentity ζ x) := by
  set B := (SharpInequalityReduction.arithmeticSubmoduleMatrix_18 π u i k).algebraMapIdentity ζ x with hB
  have hE : ζ ^ (k : ℕ) * γ B = B := powIdentity_48 ζ x γ π u i k hζ hγ
  have hLogBound_45 : ¬ q ∣ d.factorial := fun h =>
      absurd ((Nat.Prime.dvd_factorial hw.1).1 h) (not_le.2 hDLtQ)
  have hζ1 : w.valuation L ζ ≤ 1 := valuationLeOne_33 w d.factorial_pos hζ.pow_eq_one
  have hB1 : w.valuation L B ≤ 1 := by
    rw [hB, rangeIdentity_154]
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (pow_le_one' hζ1 _) (hcoord j)
  have hξ : ζ ^ (k : ℕ) ≠ 1 := fun h =>
    hk (Nat.eq_zero_of_dvd_of_lt ((hζ.pow_eq_one_iff_dvd _).1 h) k.isLt)
  have hPowEqOne_5 : (ζ ^ (k : ℕ)) ^ d.factorial = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hunit := valuationEqOne_56 hw hLogBound_45 hPowEqOne_5 hξ
  have hlt : w.valuation L B < 1 := by
    have hidImpl : (1 - ζ ^ (k : ℕ)) * B = ζ ^ (k : ℕ) * (γ B - B) := by linear_combination -hE
    have h := congrArg (w.valuation L) hidImpl
    rw [map_mul, map_mul, hunit, one_mul] at h
    rw [h]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (by rw [map_pow]; exact pow_le_one' hζ1 _))
      (hgen.1 B hB1)
  have hPowEqYIdentity : (γ ^ e) ζ = ζ := yIdentity_48 hγ.1 (Subgroup.npow_mem_zpowers γ e)
  have hBe : (γ ^ e) B = B := by
    rw [hB, rangeIdentity_154, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, hPowEqYIdentity, finCasesEq_3, hfix j]
  have hpowImpl : ∀ n : ℕ, (ζ ^ (k : ℕ)) ^ n * (γ ^ n) B = B := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := congrArg γ ih
      rw [map_mul, map_pow, map_pow, hγ.1] at h
      rw [show γ ^ (n + 1) = γ * γ ^ n from pow_succ' γ n, AlgEquiv.mul_apply]
      calc (ζ ^ (k : ℕ)) ^ (n + 1) * γ ((γ ^ n) B) =
            ζ ^ (k : ℕ) * ((ζ ^ (k : ℕ)) ^ n * γ ((γ ^ n) B)) := by
            ring
        _ = B := by rw [h, hE]
  have hce : (ζ ^ (k : ℕ)) ^ e = 1 := by
    have h0 : ((ζ ^ (k : ℕ)) ^ e - 1) * B = 0 := by
      have := hpowImpl e
      rw [hBe] at this
      linear_combination this
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hB0)
  have hPowIdentity_230 : γ (B ^ e) = B ^ e := by
    calc γ (B ^ e) = (ζ ^ (k : ℕ)) ^ e * (γ B) ^ e := by rw [hce, one_mul, map_pow]
      _ = B ^ e := by rw [← mul_pow, hE]
  obtain ⟨n, hn⟩ := memStabilizerIff L w q (B ^ e) hw fun h hh => yIdentity_48 hPowIdentity_230 (hgen.2 h hh)
  have hov : SharpInequalityReduction.clsInProof_2 w q (B ^ e) = e * SharpInequalityReduction.clsInProof_2 w q B := by
    unfold SharpInequalityReduction.clsInProof_2 SharpInequalityReduction.sInfMatrixGt
    simp only [map_pow, WithZero.log_pow, nsmul_eq_mul, Int.cast_neg, Int.cast_mul,
        Int.cast_natCast]
    ring
  have hByIdentity_165 : 0 < SharpInequalityReduction.clsInProof_2 w q B := by
    have hq0Impl : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
    have hq1Impl : w.valuation L (q : L) < 1 := by
      rw [← map_natCast (algebraMap (𝓞 L) L) q]
      exact (w.valuation_lt_one_iff_mem _).2 hw.2
    exact div_pos (Int.cast_pos.2 (valuationIdentityPos_3 w hB0 hlt))
      (Int.cast_pos.2 (valuationIdentityPos_3 w hq0Impl hq1Impl))
  have heImpl : (0 : ℝ) < e := Nat.cast_pos.2 he
  have hnpos : (0 : ℝ) < n := by rw [← hn, hov]; positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Int.cast_pos.1 hnpos : 0 < n)
  rw [div_le_iff₀ heImpl]
  linarith [hn, hov]

end OrderOfDvdCardNpowMemZpowersTheory_2

open OrderOfDvdCardNpowMemZpowersTheory_2

theorem powIdentityHcoord : SharpInequalityReduction.NumberFieldIsGaloisCondition_20 := by
  intro memStabilizerIff L _ _ _ d ζ x w q γ π u i k e hζ hγ
  exact ⟨powIdentity_48 ζ x γ π u i k hζ hγ, fun hw hDLtQ hgen hk he hfix hcoord hB0 =>
    powIdentityFactorialLe memStabilizerIff ζ x w q γ π u i k e hζ hγ hw hDLtQ hgen hk he hfix hcoord hB0⟩

end ExplicitBounds.NumberFieldAbc.primeAlgebraicNumbers

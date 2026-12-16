module
public import P.SzpiroConjecture.FixedLocusForms.CorollariesCondition
public import P.SzpiroConjecture.FixedLocusForms.PowMemMul
public import P.SzpiroConjecture.FixedLocusForms.RangeEqPeriodicQParam
public import P.SzpiroConjecture.FixedLocusForms.RangeEqAdd

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private theorem periodicQParamIdentity_6 {b e : ℕ → ℤ}
    (hb : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (b n : ℂ) * q ^ n)
    (he : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (e n : ℂ) * q ^ n) (c d : ℤ) (γ : SL(2, ℤ))
    (τ : ℍ) : corollariesInProof_166 (periodicQParam fun n => c * b n - d * e n) γ τ =
      c * corollariesInProof_166 (periodicQParam b) γ τ - d * corollariesInProof_166 (periodicQParam e) γ τ := by
  simp only [corollariesInProof_166, periodicQParamIdentity hb he]
  ring

private theorem periodicQParamIdentity_3 (hU : PrimeEquivCondition) {a : ℕ → ℤ} {M N : ℕ}
    (k : ℕ) (ha : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (a n : ℂ) * q ^ n)
    (hΦ : ∀ γ ∈ Gamma0 M, ∀ τ τ' : ℍ, corollariesInProof_166 (periodicQParam a) γ τ = corollariesInProof_166 (periodicQParam a) γ τ')
    (hMN : M ∣ N) (coreInProof_93 : 2 ∣ N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    ∃ g ∈ Gamma1 M, ∀ τ : ℍ, corollariesInProof_166 (periodicQParam fun n => a (2 ^ k * n)) γ τ =
      2 ^ k * corollariesInProof_166 (periodicQParam a) γ τ + corollariesInProof_166 (periodicQParam a) g τ := by
  obtain ⟨ρ, δ, hδ⟩ := hU N 2 k Nat.prime_two coreInProof_93 γ hγ
  have hh : 0 < 2 ^ k := by positivity
  obtain ⟨g, hg, hLamBound_5⟩ := rangeEqAdd_10 (Φ := periodicQParam a) (h := 2 ^ k) hh hMN hΦ hγ
    ρ δ fun i => ⟨(hδ i).1, by push_cast; exact (hδ i).2⟩
  refine ⟨g, hg, fun τ => ?_⟩
  have h := hLamBound_5 τ
  rw [rangeEqPeriodicQParam ha hh, rangeEqPeriodicQParam ha hh] at h
  push_cast at h
  exact h

private theorem periodicQParamIdentity_4 {a : ℕ → ℤ} {M N : ℕ}
    (hΦ : ∀ γ ∈ Gamma0 M, ∀ τ τ' : ℍ, corollariesInProof_166 (periodicQParam a) γ τ = corollariesInProof_166 (periodicQParam a) γ τ')
    (hPowMembership : ∀ γ ∈ Gamma0 M, γ ^ 6 ∈ Gamma0 N) (k : ℤ) (hk1Impl : 1 ≤ k) (hk : 6 * k ≤ 60)
    (H : ∀ γ ∈ Gamma0 N, ∃ g ∈ Gamma1 M, ∀ τ : ℍ,
      k * corollariesInProof_166 (periodicQParam a) γ τ = corollariesInProof_166 (periodicQParam a) g τ) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 60 ∧ ∀ γ ∈ Gamma0 M, ∃ γ' ∈ Gamma1 M, ∀ τ : ℍ,
      m * (periodicQParam a (γ • τ) - periodicQParam a τ) = periodicQParam a (γ' • τ) - periodicQParam a τ := by
  refine ⟨(6 * k).toNat, by omega, by omega, fun γ hγ => ?_⟩
  obtain ⟨g, hg, hLamBound_5⟩ := H _ (hPowMembership γ hγ)
  refine ⟨g, hg, fun τ => ?_⟩
  have h6Impl := powEqMul_32 hΦ hγ 6 τ
  rw [zpow_ofNat] at h6Impl
  have hm : (((6 * k).toNat : ℕ) : ℂ) = ((6 * k : ℤ) : ℂ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  change _ * corollariesInProof_166 (periodicQParam a) γ τ = corollariesInProof_166 (periodicQParam a) g τ
  rw [← hLamBound_5 τ, h6Impl, hm]
  push_cast
  ring

theorem summablePeriodicQParam : CorollariesCondition_151 := by
  intro hE hU hH W M f a hM squarefreeInProof_10 hC
  have ha : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (a n : ℂ) * q ^ n :=
    fun q hq => hC.summableGtPow_8 hq
  have hΦ : ∀ γ ∈ Gamma0 M, ∀ τ τ' : ℍ, corollariesInProof_166 (periodicQParam a) γ τ = corollariesInProof_166 (periodicQParam a) γ τ' :=
    fun γ hγ τ τ' => (hE M f a hM hC).2.2.1 γ hγ τ τ'
  have hΓ : Gamma1 M ≤ Gamma0 M := Gamma1_in_Gamma0 M
  obtain ⟨N, hMN, coreInProof_93, hPowMembership⟩ : ∃ N : ℕ, M ∣ N ∧ 2 ∣ N ∧ ∀ γ ∈ Gamma0 M, γ ^ 6 ∈ Gamma0 N := by
    rcases Nat.even_or_odd M with logHeightLeFinrank | hodd
    · exact ⟨M, dvd_rfl, even_iff_two_dvd.mp logHeightLeFinrank, fun γ hγ => Subgroup.pow_mem _ hγ 6⟩
    · exact ⟨2 * M, dvd_mul_left M 2, dvd_mul_right 2 M, fun γ hγ => powMemMul_11 hodd hγ⟩
  have hPrimeTwoIdentity := fun n => squarefreeInProof_10.2.2 2 n Nat.prime_two
  have ha2Impl := fun q (hq : ‖q‖ < 1) => summableGtPow_6 ha (h := 2 ^ 1) (by norm_num) hq
  set t := cardZMod W 2 with ht
  by_cases hb : (2 : ℤ) ∣ W.Δ
  ·
    have ht1Impl : t ^ 2 ≤ 1 := by
      have := (hH W 2 Nat.prime_two).2 (by exact_mod_cast hb)
      rw [← ht] at this
      rw [this]
      split_ifs <;> norm_num
    have htbImpl : -1 ≤ t ∧ t ≤ 1 := by
      constructor <;> by_contra hc <;> rw [not_le] at hc
      · nlinarith [show t ≤ -2 by omega]
      · nlinarith [show 2 ≤ t by omega]
    have hcoefImpl : (fun n => a (2 ^ 1 * n)) = fun n => t * a n - 0 * a n := by
      funext n
      rw [pow_one, hPrimeTwoIdentity n]
      simp [corollariesInProof_16, hb]
    refine periodicQParamIdentity_4 hΦ hPowMembership (2 - t) (by omega) (by omega) fun γ hγ => ?_
    obtain ⟨g, hg, hLamBound_5⟩ := periodicQParamIdentity_3 hU 1 ha hΦ hMN coreInProof_93 hγ
    refine ⟨g⁻¹, inv_mem hg, fun τ => ?_⟩
    have h := hLamBound_5 τ
    rw [hcoefImpl, periodicQParamIdentity_6 ha ha] at h
    have hinv := powEqMul_32 hΦ (hΓ hg) (-1) τ
    rw [zpow_neg_one] at hinv
    rw [hinv]
    push_cast at h ⊢
    linear_combination -h
  ·
    have hExpIdentity_15 : t ^ 2 ≤ 8 := by
      have := (hH W 2 Nat.prime_two).1 (by exact_mod_cast hb)
      rw [← ht] at this
      push_cast at this
      linarith
    have htbImpl : -2 ≤ t ∧ t ≤ 2 := by
      constructor <;> by_contra hc <;> rw [not_le] at hc
      · nlinarith [show t ≤ -3 by omega]
      · nlinarith [show 3 ≤ t by omega]
    have hcoefImpl : (fun n => a (2 ^ 2 * n)) = fun n => t * a (2 ^ 1 * n) - 2 * a n := by
      funext n
      have h4 : 2 ^ 2 * n = 2 * (2 * n) := by ring
      rw [h4, hPrimeTwoIdentity (2 * n), pow_one]
      simp [corollariesInProof_16, hb]
    refine periodicQParamIdentity_4 hΦ hPowMembership (6 - 2 * t) (by omega) (by omega) fun γ hγ => ?_
    obtain ⟨g₂, hg₂, hPrimeTwo_2⟩ := periodicQParamIdentity_3 hU 1 ha hΦ hMN coreInProof_93 hγ
    obtain ⟨g₄, hg₄, hPrimeTwo⟩ := periodicQParamIdentity_3 hU 2 ha hΦ hMN coreInProof_93 hγ
    refine ⟨g₂ ^ t * g₄⁻¹, mul_mem (zpow_mem hg₂ t) (inv_mem hg₄), fun τ => ?_⟩
    have h2 := hPrimeTwo_2 τ
    have h4 := hPrimeTwo τ
    rw [hcoefImpl, periodicQParamIdentity_6 ha2Impl ha, h2] at h4
    have hinv := powEqMul_32 hΦ (hΓ hg₄) (-1) τ
    rw [zpow_neg_one] at hinv
    rw [mulEqAdd_27 hΦ (hΓ (zpow_mem hg₂ t)), powEqMul_32 hΦ (hΓ hg₂), hinv]
    push_cast at h4 ⊢
    linear_combination -h4

end Corollaries

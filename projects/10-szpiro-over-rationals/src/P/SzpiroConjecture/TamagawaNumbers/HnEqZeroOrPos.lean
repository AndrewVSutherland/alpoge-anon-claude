module
public import P.SzpiroConjecture.TamagawaNumbers.CorollariesCondition2
public import P.SzpiroConjecture.TamagawaNumbers.CorollariesCondition

@[expose] public section

namespace Corollaries

open Corollaries.ConductorCount WeierstrassCurve

private theorem powIffValuation {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (hx : x ≠ 0)
    (n : ℕ) : (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← PadicInt.mem_span_pow_iff_le_valuation x hx, Ideal.mem_span_singleton]

private theorem padicValNatIdentity_6 : padicValNat 2 1728 = 6 := by
  rw [show 1728 = 2 ^ 6 * 27 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]

private theorem padicValNatIdentity_4 : padicValNat 3 1728 = 3 := by
  rw [show 1728 = 3 ^ 3 * 64 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]

theorem componentCountInProof (h₁ : TypeIITypeIVCondition) (h₂ : TypeIIITypeIIIStarCondition) (h₃ : TypeIStarTypeIIStarCondition)
    (h₄ : OddTypeIStarCondition) (h₅ : EvenTypeIStarCondition) {κ : KodairaSymbol}
    (hκ : ∀ n, κ ≠ .typeI n) : WeierstrassCurveIsTateFormCondition 2 κ (κ.componentCountImpl + 8) := by
  cases κ with
  | typeI n => exact absurd rfl (hκ n)
  | typeII => exact h₁.1
  | typeIII => exact h₂.1
  | typeIV => exact h₁.2.1
  | typeIStar n =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h₃.1
    · exact (Nat.even_or_odd n).elim (fun h => h₅ n h hn) (h₄ n)
  | typeIVStar => exact h₁.2.2
  | typeIIIStar => exact h₂.2
  | typeIIStar => exact h₃.2

theorem componentCountInProof_2 (h₁ : TypeIITypeIIICondition) (h₂ : TypeIVStarTypeIIIStarCondition) (h₃ : TypeIStarCondition)
    {κ : KodairaSymbol} (hκ : ∀ n, κ ≠ .typeI n) :
    WeierstrassCurveIsTateFormCondition 3 κ (κ.componentCountImpl + 5) := by
  cases κ with
  | typeI n => exact absurd rfl (hκ n)
  | typeII => exact h₁.1
  | typeIII => exact h₁.2.1
  | typeIV => exact h₁.2.2
  | typeIStar n => exact h₃ n
  | typeIVStar => exact h₂.1
  | typeIIIStar => exact h₂.2.1
  | typeIIStar => exact h₂.2.2

theorem factorialInProof_158 (cardFinset_2 : PrimeWeierstrassCurveCondition_35) (initInProof_2 : PrimeWeierstrassCurveCondition_16)
    (factorialInProof_9 : ∀ κ : KodairaSymbol, (∀ n, κ ≠ .typeI n) → WeierstrassCurveIsTateFormCondition 2 κ (κ.componentCountImpl + 8))
    (hTypeIDistinct : ∀ κ : KodairaSymbol, (∀ n, κ ≠ .typeI n) →
      WeierstrassCurveIsTateFormCondition 3 κ (κ.componentCountImpl + 5)) : PrimeWeierstrassCurveCondition_3 := by
  intro p hp W κ hΔ hW hκ
  obtain ⟨hc, hd⟩ := cardFinset_2 p W κ hW hκ
  refine ⟨hc, (powIffValuation hΔ _).1 hd, ?_⟩
  by_cases h2 : p = 2
  · subst h2
    have h := mt (powIffValuation hΔ _).2 (factorialInProof_9 κ hκ W hW)
    rw [padicValNatIdentity_6]
    omega
  by_cases h3 : p = 3
  · subst h3
    have h := mt (powIffValuation hΔ _).2 (hTypeIDistinct κ hκ W hW)
    rw [padicValNatIdentity_4]
    omega
  have h5 : 5 ≤ p := hp.out.five_le_of_ne_two_of_ne_three h2 h3
  have h := (initInProof_2 p h5 W κ hΔ hW).2.2.2 ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans hd) hc
  omega

theorem addLeMin (h₁ : PrimeWeierstrassCurveCondition_14) (h₂ : PrimeWeierstrassCurveCondition_32) (h₃ : PrimeWeierstrassCurveCondition_41)
    (h₄ : PrimeWeierstrassCurveCondition_30) (h₅ : PrimeWeierstrassCurveCondition_37) {p : ℕ} [Fact p.Prime]
    {W : WeierstrassCurve ℤ_[p]} {κ : KodairaSymbol} (ho : HasCoefficientOrders W 1 1 1 1 1)
    (hW : IsTateFormImpl W κ) (hκ : ∀ n, κ ≠ .typeI n) :
    ∃ m, CorollariesCondition_430 W m ∧ m + 1 ≤ min 4 κ.componentCountImpl := by
  cases κ with
  | typeI n => exact absurd rfl (hκ n)
  | typeII => exact ⟨0, (h₁ p W ho).1 hW, by decide⟩
  | typeIII => exact ⟨1, (h₁ p W ho).2.1 hW, by decide⟩
  | typeIV => exact ⟨2, (h₁ p W ho).2.2 hW, by decide⟩
  | typeIStar n =>
    refine ⟨3, ?_, le_min le_rfl (by simp [KodairaSymbol.componentCountImpl])⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h₃ p W hW
    · exact (Nat.even_or_odd n).elim (fun h => h₅ p W n h hn hW) fun h => h₄ p W n h hW
  | typeIVStar => exact ⟨2, (h₂ p W).1 hW, by decide⟩
  | typeIIIStar => exact ⟨1, (h₂ p W).2.1 hW, by decide⟩
  | typeIIStar => exact ⟨0, (h₂ p W).2.2 hW, by decide⟩

theorem corollariesInProof_221 (coeUnitOfCoprime : PrimeWeierstrassCurveCondition_17) (dualInProof_78 : PrimeWeierstrassCurveCondition_7 → PrimeWeierstrassCurveCondition_33)
    (h₁ : PrimeWeierstrassCurveCondition_14) (h₂ : PrimeWeierstrassCurveCondition_32) (h₃ : PrimeWeierstrassCurveCondition_41) (h₄ : PrimeWeierstrassCurveCondition_30)
    (h₅ : PrimeWeierstrassCurveCondition_37) : CorollariesCondition_171 := by
  intro argumentInProof_40 optionEquivLeftInProof_7 p _ W κ _ hW hκ
  obtain ⟨C, ho, hC⟩ := coeUnitOfCoprime p W κ hW hκ
  obtain ⟨m, hm, hle⟩ := addLeMin h₁ h₂ h₃ h₄ h₅ ho hC hκ
  have h := dualInProof_78 optionEquivLeftInProof_7 p (C • W) m ho hm
  rw [argumentInProof_40 p W C] at h
  exact ⟨h.1, h.2.trans hle⟩

theorem hnEqZeroOrPos (filterInProof_55 : PrimeWeierstrassCurveCondition_28) (lamInProof_85 : PrimeWeierstrassCurveCondition_12)
    (boundsInProof : AbsoluteValueWeierstrassCurve → PrimeWeierstrassCurveCondition_39) : CorollariesCondition_255 := by
  intro argumentInProof_40 circleMapInProof_5 p _ W n ⟨hn, hn', hc⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [filterInProof_55 p W (by simpa using hn')]
    simp
  have hΔ : W.Δ ≠ 0 := fun h => hn' (h ▸ dvd_zero _)
  obtain ⟨C, hC, hA⟩ := lamInProof_85 p W hΔ ((dvd_pow_self _ hpos.ne').trans hn)
    (hc.resolve_left hpos.ne')
  have h := boundsInProof circleMapInProof_5 p (C • W) hC
  rw [argumentInProof_40 p W C] at h
  have hvImpl : ¬ n + 1 ≤ (C • W).b₈.valuation := fun hvImpl =>
    hn' (((powIffValuation hC.2.2.2.2 _).2 hvImpl).trans hA.dvd)
  exact ⟨h.1, h.2.trans (le_max_of_le_left (by omega))⟩

end Corollaries

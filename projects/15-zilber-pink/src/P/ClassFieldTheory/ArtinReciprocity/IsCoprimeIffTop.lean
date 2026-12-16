import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.ArtinReciprocity.IsCoprimeIffTop2
import P.ClassFieldTheory.ArtinReciprocity.SubgroupEqTop
import P.ClassFieldTheory.ArtinReciprocity.IsMaximalEqPow
import P.ClassFieldTheory.ArtinReciprocity.GalMulIdentity

namespace DeductionImpl

namespace ArtinReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem finiteOfCardNeZeroIsOfFinOrder {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] {m : Ideal (𝓞 K)}
    (hpos : 0 < cardQuotInProof K L m) {q : Ideal (𝓞 K)} (hq : q ≠ ⊥ ∧ IsCoprime q m) {k : ℕ}
    (hk : cardQuotInProof K L m ∣ k) : IdealIsCoprimeCondition K L m (q ^ k) ⊤ := by
  have hfin : Finite (AlgebraMapCondition_5.QuotientCarrier K L m) :=
    Nat.finite_of_card_ne_zero (by rw [AlgebraMapCondition_5.cardIdentity_23]; omega)
  have := AlgebraMapCondition_5.isCancelMulQuotientCarrier K L m
  let s : AlgebraMapCondition_5.submonoidIdeal K m := ⟨q, hq⟩
  have hfo : ∀ y : AlgebraMapCondition_5.QuotientCarrier K L m, IsOfFinOrder y := by
    intro y
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => y ^ n)
    rw [isOfFinOrder_iff_pow_eq_one]
    rcases lt_or_gt_of_ne hij with h | h
    · refine ⟨j - i, by omega, ?_⟩
      apply mul_left_cancel (a := y ^ i)
      rw [← pow_add, mul_one, Nat.add_sub_cancel' h.le]
      exact heq.symm
    · refine ⟨i - j, by omega, ?_⟩
      apply mul_left_cancel (a := y ^ j)
      rw [← pow_add, mul_one, Nat.add_sub_cancel' h.le]
      exact heq
  have hCardEqCardLeUniv_4 : Nat.card (AlgebraMapCondition_5.QuotientCarrier K L m)ˣ = cardQuotInProof K L m := by
    rw [← AlgebraMapCondition_5.cardIdentity_23 K L m]
    exact Nat.card_congr (Equiv.ofBijective (fun u => (u : AlgebraMapCondition_5.QuotientCarrier K L m))
      ⟨fun u v h => Units.ext h, fun y => ⟨(hfo y).unit, rfl⟩⟩)
  have hx1 : ((AlgebraMapCondition_5.conSubmonoidIdeal K L m).mk' s) ^ k = 1 := by
    obtain ⟨c, rfl⟩ := hk
    have hu : (hfo ((AlgebraMapCondition_5.conSubmonoidIdeal K L m).mk' s)).unit ^ cardQuotInProof K L m = 1 := by
      rw [← hCardEqCardLeUniv_4]
      exact pow_card_eq_one'
    have h2 : ((AlgebraMapCondition_5.conSubmonoidIdeal K L m).mk' s) ^ cardQuotInProof K L m = 1 := by
      have := congrArg Units.val hu
      rw [Units.val_pow_eq_pow_val, Units.val_one] at this
      exact this
    rw [pow_mul, h2, one_pow]
  have h3 : (AlgebraMapCondition_5.conSubmonoidIdeal K L m).mk' (s ^ k) = (AlgebraMapCondition_5.conSubmonoidIdeal K L m).mk' 1 := by
    rw [map_pow, map_one]
    exact hx1
  have h4 : IdealIsCoprimeCondition K L m (s ^ k).1 (1 : AlgebraMapCondition_5.submonoidIdeal K m).1 :=
    (Con.eq (AlgebraMapCondition_5.conSubmonoidIdeal K L m)).mp h3
  rwa [SubmonoidClass.coe_pow, OneMemClass.coe_one, Ideal.one_eq_top] at h4

theorem isCoprimeIffTop (hH : NumberFieldDifferentiableCondition) (h₁ : NumberFieldIsGaloisCondition_5)
    (h₂ : NumberFieldIsGaloisCondition_10) {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) :
    ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧ (∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ IdealIsMaximalCondition K L p)) ∧
      ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m ≤ m₀ → ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m →
        (uniqueFactorizationMonoidInProof_2 K L ψ I = 1 ↔ IdealIsCoprimeCondition K L m I ⊤) := by
  classical
  have hc : IsCyclic Gal(L/K) := isCyclicInProof ψ hψ
  obtain ⟨m₀, hm₀, hsupp, hle⟩ := h₁ K L hc
  refine ⟨m₀, hm₀, hsupp, ?_⟩
  intro m hm hFindEqFindMin
  have hidx : cardQuotInProof K L m = Module.finrank K L :=
    le_antisymm (h₂ K L m hm) (hle m hm hFindEqFindMin)
  have idealInProof_71 : ∀ p : Ideal (𝓞 K), p.IsMaximal → IdealIsMaximalCondition K L p → m ≤ p :=
    fun p hp hr => hFindEqFindMin.trans ((hsupp p hp).2 hr)
  have hsurj := subgroupEqTop h₁ hc m hm
  refine isCoprimeIffTop_2 ψ hψ hm idealInProof_71 hidx hsurj ?_
  have hab : ∀ a b : Gal(L/K), a * b = b * a := by
    let := IsCyclic.commGroup (α := Gal(L/K))
    exact fun a b => mul_comm a b
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  have hcard : Nat.card Gal(L/K) = Module.finrank K L :=
    IsGalois.card_aut_eq_finrank (F := K) (E := L)
  have subringIdentity_58 : orderOf g = Module.finrank K L := by
    rw [← hcard]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  obtain ⟨q₀, hq₀, isCoprimeInProof_30, -, u, hu, hfq⟩ := isMaximalEqPow hab g hm
  have hgen : orderOf (valuationBound_3 K L q₀) = Module.finrank K L := by
    rw [hfq, hu.symm.orderOf_pow, subringIdentity_58]
  have hNeInProof : ∀ p : Ideal (𝓞 K), p.IsMaximal → p ≠ ⊥ := fun p hp =>
    Ring.ne_bot_of_isMaximal_of_not_isField hp (NumberField.RingOfIntegers.not_isField K)
  have htop : ∀ x : Gal(L/K), ∃ a : ℕ, valuationBound_3 K L q₀ ^ a = x := by
    have hz : Subgroup.zpowers (valuationBound_3 K L q₀) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hgen, hcard])
    intro x
    have hx : x ∈ Subgroup.zpowers (valuationBound_3 K L q₀) := by
      rw [hz]
      exact Subgroup.mem_top x
    obtain ⟨a, ha⟩ := mem_powers_iff_mem_zpowers.mpr hx
    exact ⟨a, ha⟩
  have hstepImpl : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m →
      ∃ k : ℕ, IdealIsCoprimeCondition K L m I (q₀ ^ k) ∧
        uniqueFactorizationMonoidInProof_2 K L ψ I = ((ψ (valuationBound_3 K L q₀) : ℂˣ) : ℂ) ^ k := by
    intro I
    refine UniqueFactorizationMonoid.induction_on_prime I ?_ ?_ ?_
    · intro h
      exact (h Ideal.zero_eq_bot).elim
    · intro x hx _ _
      rw [Ideal.isUnit_iff] at hx
      subst hx
      refine ⟨0, ?_, ?_⟩
      · rw [pow_zero, Ideal.one_eq_top]
        exact AlgebraMapCondition_5.topNeBotIdeal _
      · rw [topEqOne, pow_zero]
    · intro a p ha hp ih _ hcop
      have hp0 : p ≠ ⊥ := hp.ne_zero
      have ha0 : a ≠ ⊥ := ha
      obtain ⟨hpmImpl, ham⟩ := IsCoprime.mul_left_iff.mp hcop
      obtain ⟨k, hk1Impl, hk2Impl⟩ := ih ha0 ham
      have hIsMaximalEqIdeal : p.IsMaximal := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hp) hp0
      obtain ⟨b, hb⟩ := htop (valuationBound_3 K L p)
      refine ⟨b + k, ?_, ?_⟩
      · rw [pow_add]
        exact AlgebraMapCondition_5.heMulNeZero_2 (galMulIdentity hH h₁ h₂ ψ hψ m hm idealInProof_71 hidx
          hIsMaximalEqIdeal hq₀ hpmImpl isCoprimeInProof_30 hgen b hb.symm) hk1Impl
      · rw [mulIdentity_87 ψ hp0 ha0, valuationBoundIdentity_6 ψ hIsMaximalEqIdeal hp0, hk2Impl, ← hb, map_pow,
          Units.val_pow_eq_pow_val, pow_add]
  intro I hI hIm h1
  obtain ⟨k, hk1Impl, hk2Impl⟩ := hstepImpl I hI hIm
  have hdvd : Module.finrank K L ∣ k := by
    rw [← hgen, ← orderOf_injective ψ hψ (valuationBound_3 K L q₀)]
    apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, ← hk2Impl, h1, Units.val_one]
  have hpos : 0 < cardQuotInProof K L m := by
    rw [hidx]
    exact Module.finrank_pos
  exact AlgebraMapCondition_5.heMulNeZero hk1Impl (finiteOfCardNeZeroIsOfFinOrder hpos ⟨hNeInProof q₀ hq₀, isCoprimeInProof_30⟩ (hidx ▸ hdvd))

end

end ArtinReciprocity

end DeductionImpl

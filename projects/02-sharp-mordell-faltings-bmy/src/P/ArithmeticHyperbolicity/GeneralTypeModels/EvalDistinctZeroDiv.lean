import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumOneLeMul
import P.ArithmeticHyperbolicity.GeneralTypeModels.BirationalData

noncomputable section

namespace Arithmetic.GeneralTypeModels

open Arithmetic.V.SchemeSetting

namespace evalDistinctZeroDiv

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : Model L K} {b : Fin (X.M + 1)}

theorem localRingNotMem {q : PrimeSpectrum (X.chartImpl b)} {g : X.chartImpl b} (hg0 : (g : K) ≠ 0)
    (hg : g ∈ q.asIdeal) : (g : K)⁻¹ ∉ X.localRingImpl b q := by
  rintro ⟨s, hs, h⟩
  apply hs
  have hs' : s = g * ⟨_, h⟩ := Subtype.ext (by push_cast; field_simp)
  rw [hs']
  exact q.asIdeal.mul_mem_right _ hg

theorem valuationLtOne_30 {O : ValuationSubring K} {q : PrimeSpectrum (X.chartImpl b)}
    (hO : (O : Set K) = X.localRingImpl b q) {g : X.chartImpl b} (hg0 : (g : K) ≠ 0)
    (hg : g ∈ q.asIdeal) : O.valuation (g : K) < 1 := by
  by_contra hlt
  push Not at hlt
  apply localRingNotMem hg0 hg
  rw [← hO, SetLike.mem_coe]
  exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hlt)

theorem valuationEqOne_10 {O : ValuationSubring K} {q : PrimeSpectrum (X.chartImpl b)}
    (hO : (O : Set K) = X.localRingImpl b q) {s : X.chartImpl b} (hs : s ∉ q.asIdeal) :
    O.valuation (s : K) = 1 := by
  have h1 : (s : K) ∈ O := by
    rw [← SetLike.mem_coe, hO]; exact aMemLocalRing q s.2
  have h2 : (s : K)⁻¹ ∈ O := by
    rw [← SetLike.mem_coe, hO]; exact localRingMembership hs
  have h1Impl := (O.valuation_le_one_iff _).2 h1
  have h2' := (O.valuation_le_one_iff _).2 h2
  have hm : O.valuation (s : K) * O.valuation (s : K)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (dNeZero hs), map_one]
  refine le_antisymm h1Impl ?_
  calc (1 : _) = O.valuation (s : K) * O.valuation (s : K)⁻¹ := hm.symm
    _ ≤ O.valuation (s : K) * 1 := mul_le_mul_right h2' _
    _ = O.valuation (s : K) := mul_one _

theorem idealSpan_40 {O : ValuationSubring K} {q : PrimeSpectrum (X.chartImpl b)}
    (hO : (O : Set K) = X.localRingImpl b q) {π : K} (hπ : ValuationConditionValuationCondition O π) {g : X.chartImpl b}
    (hg0 : (g : K) ≠ 0) (hg : g ∈ q.asIdeal) : (Ideal.span {g}).IsMinimalPrime q.asIdeal := by
  refine ⟨⟨q.isPrime, (Ideal.span_singleton_le_iff_mem _).2 hg⟩, fun p hp hpq => ?_⟩
  let P : PrimeSpectrum (X.chartImpl b) := ⟨p, hp.1⟩
  have realInProof_31 : P ≤ q := hpq
  have hgPImpl : g ∈ P.asIdeal := hp.2 (Ideal.mem_span_singleton_self g)
  intro c hc
  by_contra hcp
  have hc0 : (c : K) ≠ 0 := dNeZero (q := P) hcp
  have hvc : O.valuation (c : K) < 1 := valuationLtOne_30 hO hc0 hc
  obtain ⟨j, hj⟩ := hπ.2 g hg0
  have hValuationIdentity_45 : O.valuation (c : K) ≤ O.valuation π := (hπ.1.2 c).1 hvc
  have primrecSuccPolynomial : O.valuation π ≤ 1 := hπ.1.valuationLtOne_8.le
  obtain ⟨N, hN⟩ : ∃ N : ℕ, O.valuation (c : K) ^ N ≤ O.valuation (g : K) := by
    rcases Int.eq_nat_or_neg j with ⟨N, rfl | rfl⟩
    · exact ⟨N, by rw [hj, zpow_natCast]; exact pow_le_pow_left₀ zero_le hValuationIdentity_45 N⟩
    · refine ⟨0, ?_⟩
      rw [pow_zero, hj, zpow_neg, zpow_natCast]
      have hpos : 0 < O.valuation π ^ N :=
        pow_pos (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hπ.1.1)) N
      exact (one_le_inv₀ hpos).2 (pow_le_one₀ zero_le primrecSuccPolynomial)
  have hg1 : 0 < O.valuation (g : K) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hg0)
  have hw : (c : K) ^ N / g ∈ O :=
    (O.valuation_le_one_iff _).1 (by rw [map_div₀, map_pow]; exact div_le_one_of_le₀ hN hg1.le)
  have h1 : (c : K)⁻¹ ∈ X.localRingImpl b P := localRingMembership hcp
  have h2 : (c : K) ^ N / g ∈ X.localRingImpl b P := by
    apply localRingInclusion realInProof_31
    rw [← hO]; exact hw
  have he : (g : K)⁻¹ = (c : K)⁻¹ ^ N * ((c : K) ^ N / g) := by
    rw [inv_pow, ← mul_div_assoc, inv_mul_cancel₀ (pow_ne_zero N hc0), one_div]
  exact localRingNotMem (q := P) hg0 hgPImpl (he ▸ (detLog P).mul_mem ((detLog P).pow_mem h1 N) h2)

theorem finsuppLeNatAbs (hD : UnitIsUnitPosEuclideanDomainData) (X : Model L K) (b : Fin (X.M + 1)) {g h : K}
    (hg : g ∈ X.chartImpl b) (hh : h ∈ X.chartImpl b) (hg0 : g ≠ 0) (listHeightLog : h ≠ 0) :
    {O : ValuationSubring K | O ≠ ⊤ ∧ ∃ q : PrimeSpectrum (X.chartImpl b),
      (O : Set K) = X.localRingImpl b q ∧ (O.valuation g ≠ 1 ∨ O.valuation h ≠ 1)}.Finite := by
  have : IsNoetherianRing (X.chartImpl b) :=
    isNoetherianRing_of_fg (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
  let F : Set (Ideal (X.chartImpl b)) :=
    (Ideal.span {(⟨g, hg⟩ : X.chartImpl b)}).minimalPrimes ∪
      (Ideal.span {(⟨h, hh⟩ : X.chartImpl b)}).minimalPrimes
  have hF : F.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).union
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _)
  let f : Ideal (X.chartImpl b) → Set K :=
    fun I => {y | ∃ s : X.chartImpl b, s ∉ I ∧ (s : K) * y ∈ X.chartImpl b}
  refine ((hF.image f).preimage SetLike.coe_injective.injOn).subset ?_
  rintro O ⟨hONeTop, q, hO, hvImpl⟩
  obtain ⟨-, π, hπ⟩ := hD L K X O ⟨hONeTop, b, q, hO⟩
  refine ⟨q.asIdeal, ?_, hO.symm⟩
  by_cases hgq : (⟨g, hg⟩ : X.chartImpl b) ∈ q.asIdeal
  · exact Or.inl (idealSpan_40 hO hπ hg0 hgq)
  by_cases hActEqBy : (⟨h, hh⟩ : X.chartImpl b) ∈ q.asIdeal
  · exact Or.inr (idealSpan_40 hO hπ listHeightLog hActEqBy)
  exact (hvImpl.elim (· (valuationEqOne_10 hO hgq)) (· (valuationEqOne_10 hO hActEqBy))).elim

end evalDistinctZeroDiv

theorem evalDistinctZeroDiv : NumberFieldTopFormModelCondition_6 := by
  intro hD L K _ _ _ X a ha
  choose g h hg hh listHeightLog hgh using fun b => evalDistinct_3 X b a
  have hg0 : ∀ b, g b ≠ 0 := fun b h0 => ha (by rw [hgh b, h0, zero_div])
  refine (Set.finite_iUnion fun b =>
    evalDistinctZeroDiv.finsuppLeNatAbs hD X b (hg b) (hh b) (hg0 b) (listHeightLog b)).subset ?_
  rintro O ⟨⟨hONeTop, b, q, hO⟩, hvImpl⟩
  refine Set.mem_iUnion.2 ⟨b, hONeTop, q, hO, ?_⟩
  by_contra hc
  push Not at hc
  exact hvImpl (by rw [hgh b, map_div₀, hc.1, hc.2, div_one])

end Arithmetic.GeneralTypeModels

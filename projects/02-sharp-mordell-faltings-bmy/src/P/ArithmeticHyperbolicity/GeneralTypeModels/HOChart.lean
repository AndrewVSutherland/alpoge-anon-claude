import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumOneLeMul
import P.ArithmeticHyperbolicity.GeneralTypeModels.BirationalData

noncomputable section

namespace Arithmetic.GeneralTypeModels

open Arithmetic.V.SchemeSetting

namespace hOChart

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : Model L K} {b : Fin (X.M + 1)}

theorem ringHomIffBind {O : ValuationSubring K} {q : PrimeSpectrum (X.chartImpl b)}
    (hO : (O : Set K) = X.localRingImpl b q) (y : K) : y ∈ O ↔ y ∈ X.localRingImpl b q := by
  rw [← SetLike.mem_coe, hO]

theorem valuationLtOne_113 {O : ValuationSubring K} {q : PrimeSpectrum (X.chartImpl b)}
    (hO : (O : Set K) = X.localRingImpl b q) {s : X.chartImpl b} (hs : s ∈ q.asIdeal)
    (h0 : (s : K) ≠ 0) : O.valuation (s : K) < 1 := by
  have h1 : O.valuation (s : K) ≤ 1 :=
    (O.valuation_le_one_iff _).2 ((ringHomIffBind hO _).2 (aMemLocalRing q s.2))
  refine lt_of_le_of_ne h1 fun heq => ?_
  have hinv : (s : K)⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, heq, inv_one]
  obtain ⟨t, ht, addBoundCls⟩ := (ringHomIffBind hO _).1 hinv
  have htsImpl : t = ⟨_, addBoundCls⟩ * s := Subtype.ext (by
    change (t : K) = (t : K) * (s : K)⁻¹ * (s : K)
    field_simp)
  exact ht (htsImpl ▸ q.asIdeal.mul_mem_left _ hs)

theorem evalIdentity_21 {O : ValuationSubring K} {π : K} (hπ : ValuationConditionValuationCondition O π) {g : K} (hg : g ≠ 0)
    (hValuationBound_2 : g ∈ O) : ∃ n : ℕ, O.valuation g = O.valuation π ^ n := by
  obtain ⟨j, hj⟩ := hπ.2 g hg
  have primrecSuccPolynomial : O.valuation π < 1 := hπ.1.valuationLtOne_8
  have hValueNeZero : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 hπ.1.1
  have hg1 : O.valuation g ≤ 1 := (O.valuation_le_one_iff _).2 hValuationBound_2
  have hj0 : 0 ≤ j := by
    by_contra hneg
    obtain ⟨m, hm⟩ : ∃ m : ℕ, j = -((m : ℤ) + 1) := ⟨(-j - 1).toNat, by omega⟩
    have : O.valuation g = (O.valuation π ^ (m + 1))⁻¹ := by
      rw [hj, hm, zpow_neg, ← Nat.cast_succ, zpow_natCast]
    have hlt : O.valuation π ^ (m + 1) < 1 := pow_lt_one' primrecSuccPolynomial (Nat.succ_ne_zero m)
    rw [this] at hg1
    have hmul := mul_le_mul' hg1 (le_refl (O.valuation π ^ (m + 1)))
    rw [inv_mul_cancel₀ (pow_ne_zero _ hValueNeZero), one_mul] at hmul
    exact absurd hmul (not_le.2 hlt)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  exact ⟨n, by rw [hj, zpow_natCast]⟩

theorem asIdealEqOne_4 {O : ValuationSubring K} {π : K} {q : PrimeSpectrum (X.chartImpl b)}
    (hπ : ValuationConditionValuationCondition O π) (hO : (O : Set K) = X.localRingImpl b q) (htop : O ≠ ⊤) :
    q.asIdeal.height = 1 := by
  have hbot : q.asIdeal ≠ ⊥ := by
    intro hq
    refine htop (top_unique fun y _ => ?_)
    obtain ⟨a, s, ha, hs, hs0, rfl⟩ := evalDistinct_3 X b y
    refine (ringHomIffBind hO _).2 ⟨⟨s, hs⟩, fun h => hs0 ?_, ?_⟩
    · rw [hq, Ideal.mem_bot] at h
      exact congrArg Subtype.val h
    · change s * (a / s) ∈ X.chartImpl b
      rwa [mul_div_cancel₀ _ hs0]
  have hlowImpl : ∀ p : Ideal (X.chartImpl b), p.IsPrime → p < q.asIdeal → p = ⊥ := by
    intro p hp hpq
    by_contra hp0
    obtain ⟨g, hgp, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp0
    obtain ⟨s, hsq, hspImpl⟩ := SetLike.exists_of_lt hpq
    have hDivNeZeroDistinct : (g : K) ≠ 0 := fun h => hg0 (Subtype.ext h)
    have hs0 : (s : K) ≠ 0 := fun h => hspImpl ((Subtype.ext h : s = 0) ▸ p.zero_mem)
    have pullInProof_24 : O.valuation (s : K) ≤ O.valuation π := (hπ.1.2 _).1 (valuationLtOne_113 hO hsq hs0)
    obtain ⟨n, hn⟩ := evalIdentity_21 hπ hDivNeZeroDistinct ((ringHomIffBind hO _).2 (aMemLocalRing q g.2))
    have hmem : (s : K) ^ n / g ∈ O := by
      rw [← O.valuation_le_one_iff, map_div₀, map_pow, hn,
        div_le_one₀ (zero_lt_iff.2 (by rw [← hn]; exact (Valuation.ne_zero_iff _).2 hDivNeZeroDistinct))]
      exact pow_le_pow_left' pullInProof_24 n
    obtain ⟨t, ht, addBoundCls⟩ := (ringHomIffBind hO _).1 hmem
    have htsImpl : t * s ^ n = ⟨_, addBoundCls⟩ * g := Subtype.ext (by
      change (t : K) * (s : K) ^ n = (t : K) * ((s : K) ^ n / g) * g
      field_simp)
    have hinImpl : t * s ^ n ∈ p := htsImpl ▸ p.mul_mem_left _ hgp
    rcases hp.mem_or_mem hinImpl with h | h
    · exact ht (hpq.le h)
    · exact hspImpl (hp.mem_of_pow_mem n h)
  refine le_antisymm ?_ ?_
  · rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, Ideal.height_le_iff]
    intro p hp hpq
    rw [hlowImpl p hp hpq, Ideal.height_bot]
    exact zero_lt_one
  · exact Order.one_le_iff_ne_zero.2 fun h => hbot (Ideal.height_eq_zero_iff_eq_bot.1 h)

end hOChart

theorem hOChart : SmoothEtaleChartCondition_5 := by
  intro hSC realInProof_52 hD L K _ _ _ _ X n O hn hX hP
  obtain ⟨htop, b, q, hO⟩ := hP
  obtain ⟨-, π, hπ⟩ := hD L K X O ⟨htop, b, q, hO⟩
  obtain ⟨O', hdivImpl, hO'⟩ := realInProof_52 L K n (X.chartImpl b) (hSC L K X n hn hX b) hn q
    (hOChart.asIdealEqOne_4 hπ hO htop)
  have hEqImpl : O' = O := SetLike.coe_injective (hO'.trans hO.symm)
  exact hEqImpl ▸ hdivImpl

end Arithmetic.GeneralTypeModels

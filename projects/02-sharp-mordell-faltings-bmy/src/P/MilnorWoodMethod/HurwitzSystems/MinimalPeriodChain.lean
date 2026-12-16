import P.MilnorWoodMethod.HurwitzSystems.OrderAndNormalFormInputs
import P.MilnorWoodMethod.HurwitzSystems.RangeEqMul
import P.MilnorWoodMethod.HurwitzSystems.RangeEqMinimalPeriod

open Function

namespace Arithmetic.MilnorWood.MarkedCurves.TranspositionSystemsProof
open Arithmetic.MilnorWood.Order Arithmetic.MilnorWood.TranspositionSystems

private lemma powIdentity_275 (hW : ForAllDataGenCondition) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (v : V) (x : Order.DualNumberInProof (d + 2)) (h1 : endInProof_2 ε v x = 1) (hvImpl : subalgebraMatrixInl ε v x = v) :
    ∀ n : ℕ, endInProof_2 ε v (x ^ n) = 1 ∧ subalgebraMatrixInl ε v (x ^ n) = v
  | 0 => by simp [(hW d V ε v).2.1, (hW d V ε v).2.2.1]
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := powIdentity_275 hW ε v x h1 hvImpl n
    have hm := ((hW d V ε v).2.2.2.2 (x ^ n)).1 x
    rw [pow_succ, hm.1, hm.2, ih1, ih2, hvImpl, h1, mul_one]
    exact ⟨rfl, rfl⟩

private lemma powIdentity_1092 (hW : ForAllDataGenCondition) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (v : V) (x : Order.DualNumberInProof (d + 2)) (h1 : endInProof_2 ε v x = 1) (hvImpl : subalgebraMatrixInl ε v x = v)
    (n : ℤ) : endInProof_2 ε v (x ^ n) = 1 ∧ subalgebraMatrixInl ε v (x ^ n) = v := by
  have hm := ((hW d V ε v).2.2.2.2 x).1 x⁻¹
  rw [mul_inv_cancel, hvImpl] at hm
  have hd : subalgebraMatrixInl ε v x⁻¹ = v := hm.1.symm.trans (hW d V ε v).2.1
  have hi : endInProof_2 ε v x⁻¹ = 1 := by
    have := hm.2.symm.trans (hW d V ε v).2.2.1
    rwa [h1, one_mul] at this
  cases n with
  | ofNat n => simpa using powIdentity_275 hW ε v x h1 hvImpl n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact powIdentity_275 hW ε v x⁻¹ hi hd (n + 1)

private lemma powIdentity_1178 (hW : ForAllDataGenCondition) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (v : V) :
    ∀ n : ℕ, subalgebraMatrixInl ε v (cardLeAdd S ^ n) = (fun w => subalgebraMatrixInl ε w (cardLeAdd S))^[n] v
  | 0 => by simp [(hW d V ε v).2.1]
  | n + 1 => by
    rw [pow_succ, (((hW d V ε v).2.2.2.2 _).1 _).1, powIdentity_1178 hW ε S v n, iterate_succ_apply']

private lemma rangeIdentity_113 {a : ℕ → ℤ} {p : ℕ} (ha : ∀ j, a (p + j) = a j) :
    ∀ k : ℕ, ∑ j ∈ Finset.range (p * k), a j = k * ∑ j ∈ Finset.range p, a j
  | 0 => by simp
  | k + 1 => by
    have hper : ∀ j, a (p * k + j) = a j := by
      intro j
      induction k with
      | zero => simp
      | succ k ih => rw [mul_add, mul_one, add_comm (p * k) p, add_assoc, ha, ih]
    rw [mul_add, mul_one, Finset.sum_range_add, rangeIdentity_113 ha k]
    simp only [hper]
    push_cast
    ring

private lemma minimalPeriodEqUniv (hN : MvPolynomialHouseExpHouseData) (hB : AnalyticOnNhdSubfieldCondition) (hW : ForAllDataGenCondition) (hBC : ForAllDataIccCondition)
    {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (hε : ∀ i, ¬(ε i).IsDiag)
    (S : Finset (Fin (d + 2))) (v : V) (hvImpl : ClosedImpl ε S v) :
    0 < minimalPeriod (fun w => subalgebraMatrixInl ε w (cardLeAdd S)) v ∧
      endInProof_2 ε v (cardLeAdd S ^ minimalPeriod (fun w => subalgebraMatrixInl ε w (cardLeAdd S)) v) = 1 := by
  classical
  set f := fun w => subalgebraMatrixInl ε w (cardLeAdd S)
  set p := minimalPeriod f v
  have hex : ∃ n : ℕ, 0 < n ∧ endInProof_2 ε v (cardLeAdd S ^ n) = 1 := hvImpl
  set N := Nat.find hex
  obtain ⟨inlInr, hN1⟩ : 0 < N ∧ endInProof_2 ε v (cardLeAdd S ^ N) = 1 := Nat.find_spec hex
  have hminImpl : ∀ j, 0 < j → j < N → endInProof_2 ε v (cardLeAdd S ^ j) ≠ 1 :=
    fun j hj hAddLeN h => Nat.find_min hex hAddLeN ⟨hj, h⟩
  have hsum := Arithmetic.MilnorWood.TranspositionSystems.MetricBallTheory.IsDiagCardCondition.RelOfPairwiseConsIsChainTheory_2.rangeEqMul_5 hN hB hW hBC ε S v N inlInr hN1 hminImpl
  have hper := Arithmetic.MilnorWood.TranspositionSystems.MetricBallTheory.IsDiagCardCondition.RelOfPairwiseConsIsChainTheory.rangeEqMinimalPeriod hN hB hW hBC ε hε S v hvImpl
  have hPowIdentity_631 : f^[N] v = v := by
    rw [← powIdentity_1178 hW ε S v N, ← (hW d V ε v).2.2.2.2 _ |>.2.1, hN1, (hW d V ε v).2.1]
  have coprimeCard : p ∣ N := IsPeriodicPt.minimalPeriod_dvd hPowIdentity_631
  have hp0 : 0 < p := minimalPeriod_pos_of_mem_periodicPts ⟨N, inlInr, hPowIdentity_631⟩
  obtain ⟨k, hk⟩ := coprimeCard
  have hpvImpl : IsPeriodicPt f p v := isPeriodicPt_minimalPeriod f v
  set a : ℕ → ℤ := fun j => ((existsNumberFieldFinrank (endInProof_2 ε (f^[j] v) (cardLeAdd S))).length : ℤ) with ha
  have hAddIdentity_343 : ∀ j, a (p + j) = a j := by
    intro j
    simp only [ha]
    rw [Nat.add_comm p j, iterate_add_apply, hpvImpl.eq]
  have hsum' : ∑ j ∈ Finset.range N, a j = 2 * N - 2 := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ha, powIdentity_1178 hW ε S v j]
    rfl
  rw [hk, rangeIdentity_113 hAddIdentity_343 k] at hsum'
  change ∑ j ∈ Finset.range p, a j = 2 * (p : ℤ) - 2 at hper
  rw [hper] at hsum'
  have hk1Impl : (k : ℤ) = 1 := by push_cast at hsum'; nlinarith
  have : N = p := by rw [hk]; simp [show k = 1 by exact_mod_cast hk1Impl]
  rw [← this]
  exact ⟨inlInr, hN1⟩

theorem minimalPeriodChain : CMFieldPropertiesCondition_7 := by
  intro hw d V _ _ ε S v hε hvImpl g hg hVIdentity
  have hW := hw.arithmeticCondition_4
  have hL := fun z => hW d V ε z
  set f := fun w => subalgebraMatrixInl ε w (cardLeAdd S)
  set p := minimalPeriod f v
  have hoff : ¬subalgebraMvPolynomial ε S v g := fun h => ((hw.chain d V ε S v).2 g hg h).1 hvImpl
  simp only [subalgebraMvPolynomial, not_forall, not_not] at hoff
  obtain ⟨n, hn⟩ := hoff
  have hdn : subalgebraMatrixInl ε v (cardLeAdd S ^ n) = v := by
    rw [← (hL v).2.2.2.2 _ |>.2.1, ← hn, (hL v).2.2.2.2 _ |>.2.1, hVIdentity]
  obtain ⟨hp0, hP⟩ := minimalPeriodEqUniv hw.normalForm hw.branch hW hw.heightOneSpectrumValuation_2 ε hε S v hvImpl
  have hNatDegreeLeN : subalgebraMatrixInl ε v (cardLeAdd S ^ p) = v := by
    rw [powIdentity_1178 hW ε S v p]
    exact (isPeriodicPt_minimalPeriod f v).eq
  obtain ⟨hq1Impl, hNatDegreeStrictBound⟩ := powIdentity_1092 hW ε v _ hP hNatDegreeLeN (n / p)
  have hr0 : 0 ≤ n % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp0.ne')
  have hsplit : cardLeAdd S ^ n = (cardLeAdd S ^ p) ^ (n / p) * cardLeAdd S ^ (n % (p : ℤ)).toNat := by
    rw [← zpow_natCast (cardLeAdd S) p, ← zpow_mul, ← zpow_natCast (cardLeAdd S) (n % (p : ℤ)).toNat,
      Int.toNat_of_nonneg hr0, ← zpow_add, Int.mul_ediv_add_emod]
  set r := (n % (p : ℤ)).toNat
  have hm := ((hL v).2.2.2.2 ((cardLeAdd S ^ p) ^ (n / p))).1 (cardLeAdd S ^ r)
  rw [← hsplit, hNatDegreeStrictBound, hq1Impl, one_mul] at hm
  have hrp : r < p := by
    have := Int.emod_lt_of_pos n (show (0 : ℤ) < p by exact_mod_cast hp0)
    omega
  have hfr : IsPeriodicPt f r v := by
    change f^[r] v = v
    rw [← powIdentity_1178 hW ε S v r, ← hm.1, hdn]
  have hr' : r = 0 := hfr.eq_zero_of_lt_minimalPeriod hrp
  rw [hn, hm.2, hr', pow_zero, (hL v).2.2.1]

end Arithmetic.MilnorWood.MarkedCurves.TranspositionSystemsProof

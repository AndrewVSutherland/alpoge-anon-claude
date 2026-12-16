module
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.ValuationSubring
public import P.RationalPointApproximation.RationalPointSteps.NeZeroSubmoduleZModDigitsData
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.CardIdealEqFinrank
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.SurjectiveEqIdeal
public import P.GaloisPrimeEstimates.DepthProfiles.OneLeIic

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FinrankEqCardBasisSumSubtypeEqSumTheory
open ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem iicLeIcc_2 {c m vr Z : ℝ} {sh : ℕ → ℝ} (hc : 0 < c) (hm : 1 ≤ m) (hVrEqExp : 0 < vr)
    (hsh : ∀ p, 0 ≤ sh p ∧ sh p ≤ 1) :
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh p * Real.log p *
        (regularizedLog (m ^ 2 / p) / m ^ 2 - regularizedLog (vr * m ^ 2 / p) / (vr * m ^ 2)) ≤
      ∑ P ∈ (Finset.Icc ⌈8 * c * m⌉₊ ⌊Z⌋₊).subtype Nat.Prime, sh (P : ℕ) * Real.log ((P : ℕ) : ℝ) *
        (regularizedLog (m ^ 2 / ((P : ℕ) : ℝ)) / m ^ 2 -
          regularizedLog (vr * m ^ 2 / ((P : ℕ) : ℝ)) / (vr * m ^ 2)) +
        16 * c * (4 + 2 * Real.log m) / m := by
  set κ := regularizedLog with hLogIdentity_6
  set N := ⌈8 * c * m⌉₊ with hN
  have hm2Impl : 0 < m ^ 2 := by positivity
  rw [Finset.sum_subtype_eq_sum_filter (f := fun p : ℕ => sh p * Real.log (p : ℝ) *
    (κ (m ^ 2 / (p : ℝ)) / m ^ 2 - κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2)))]
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime) (fun p => N ≤ p)]
  have e1 : ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => N ≤ p) =
      (Finset.Icc N ⌊Z⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Iic]
    tauto
  rw [e1]
  have finsuppSingle_53 := ZeroFreeHalfPlane.iooLeLog (κ := κ)
    (fun y hy => ⟨maxNonneg_3 hy.le, maxBound_12 hy⟩) hc hm
  have hsub : ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => ¬ N ≤ p) ⊆
      (Finset.Ioo 0 N).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Iic, not_le] at hp ⊢
    exact ⟨⟨hp.1.2.pos, hp.2⟩, hp.1.2⟩
  have h2 : ∑ p ∈ ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => ¬ N ≤ p),
      sh p * Real.log (p : ℝ) * (κ (m ^ 2 / (p : ℝ)) / m ^ 2 - κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2)) ≤
      ∑ p ∈ (Finset.Ioo 0 N).filter Nat.Prime, Real.log (p : ℝ) * (κ (m ^ 2 / (p : ℝ)) / m ^ 2) := by
    refine le_trans (Finset.sum_le_sum fun p _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
    · have hk1Impl : 0 ≤ κ (m ^ 2 / (p : ℝ)) / m ^ 2 :=
        div_nonneg (maxNonneg_3 (by positivity)) hm2Impl.le
      have hk2Impl : 0 ≤ κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2) :=
        div_nonneg (maxNonneg_3 (by positivity)) (by positivity)
      have hl := Real.log_natCast_nonneg p
      have hs := hsh p
      nlinarith [mul_nonneg (mul_nonneg hs.1 hl) hk2Impl, mul_nonneg (sub_nonneg.2 hs.2) (mul_nonneg hl hk1Impl)]
    · intro p _ _
      exact mul_nonneg (Real.log_natCast_nonneg p)
        (div_nonneg (maxNonneg_3 (by positivity)) hm2Impl.le)
  linarith

theorem valueNonneg_112 (σ : L ≃ₐ[ℚ] L) (p : ℕ) : 0 ≤ frobeniusWeight L σ p ∧ frobeniusWeight L σ p ≤ 1 := by
  obtain ⟨hAddNonneg, hHP, -⟩ := primeConditionPrimeDiscr L
  exact ⟨hAddNonneg σ p, (Finset.single_le_sum (fun c _ => hAddNonneg c p) (Finset.mem_univ σ)).trans (hHP p)⟩

theorem qIdentity_5 {q : Nat.Primes} (hq : (q : ℕ) ∈ identityFrobeniusPrimes L) : ∃ p : valuationSubringInProof L, p.1.P = q := by
  have hgood : ValuationCondition L q := by
    obtain ⟨-, h1⟩ := hq
    unfold frobeniusWeight at h1
    split_ifs at h1 with h
    · exact h.2
    · exact absurd h1 (by norm_num)
  haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
  have hc := cardEqFinrank_2 (L := L) (q : ℕ) hgood
  have hpos : 0 < Nat.card (𝓞 L →+* AlgebraicClosure (ZMod (q : ℕ))) := by
    rw [hc]; exact Module.finrank_pos
  obtain ⟨ι⟩ := (Nat.card_pos_iff.1 hpos).1
  exact ⟨⟨⟨q, ι⟩, hgood⟩, rfl⟩

theorem sumEqLog (w : PairMemDomUpperData L) (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    ∑ p ∈ hbasisInrConst σ S, w.logCard p * f p.1.P = ∑ P ∈ S, frobeniusWeight L σ (P : ℕ) * Real.log (P : ℕ) * f P := by
  rw [← logEqPrimeDiscr σ S f]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hd : (Fintype.card w.D : ℝ) = Module.finrank ℚ L := by
    exact_mod_cast (Module.finrank_eq_card_basis w.b).symm
  simp only [Ext.logCard, hd]

theorem topLeMul {c m M a r hi top Q : ℝ} (hc1 : 1 ≤ c) (hm0 : 0 < m) (hmM : m * M = a) (ha0 : 0 < a)
    (hr : r ≤ 2) (hhi : M / c ≤ hi) (htop : r * a = top) (hQ : 32 * c * m ≤ Q) : 16 * top ≤ Q * hi := by
  have hc0 : (0 : ℝ) < c := by linarith
  have hM0Impl : 0 ≤ M := by
    by_contra h
    push_neg at h
    nlinarith
  have e1 : 32 * c * m * (M / c) = 32 * a := by rw [← hmM]; field_simp
  have e2 : 32 * c * m * (M / c) ≤ Q * hi :=
    mul_le_mul hQ hhi (div_nonneg hM0Impl hc0.le) (le_trans (mul_nonneg (by linarith) hm0.le) hQ)
  have e3Impl : r * a ≤ 2 * a := mul_le_mul_of_nonneg_right hr ha0.le
  rw [← htop]; linarith

theorem infinitePlaceLeOne {infinitePlaceInProof j₀ m : ℝ} {c : ℕ} (hc : 1 ≤ c) (hm : 2 ≤ m) (hj : 0 < j₀) (hκ : infinitePlaceInProof ≤ m) :
    infinitePlaceInProof * j₀ / (j₀ * m ^ c) ≤ 1 := by
  rw [div_le_one (by positivity)]
  have e1 : m ≤ m ^ c := le_self_pow₀ (by linarith) (by omega)
  have e3Impl := mul_le_mul_of_nonneg_right (hκ.trans e1) hj.le
  linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FinrankEqCardBasisSumSubtypeEqSumTheory

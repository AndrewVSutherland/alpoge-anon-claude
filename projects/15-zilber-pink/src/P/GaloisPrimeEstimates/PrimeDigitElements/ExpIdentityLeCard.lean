module
public import P.GaloisPrimeEstimates.PrimeDigitElements.SmallBound
public import P.GaloisPrimeEstimates.PrimeDigitElements.ExpIdentitySubmodule

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace BasisPrimesNeZeroData
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : BasisPrimesNeZeroData b c)

theorem expIdentityLeCard {k : ℕ} (hk : k ≤ G.n) (m : ℕ) [NeZero m] :
    ∃ E : MixedSampleSpace → (Fin (G.n + 1) → expIdentity D m), IsUniformLocal E ∧
      eventProbability (fun ω => ∃ j : Fin (G.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ expIdentity_2 b m (G.submoduleInProof_84 k j ω)) ≤
        (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + ((G.n : ℝ) + 1) / G.u) := by
  have hB : (0 : ℝ) < G.B₀ := by exact_mod_cast G.valuePos_25
  have hu0 : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos _
  rcases isEmpty_or_nonempty D with hD | hD
  · obtain ⟨E, hE, -⟩ := isRatLeSqrt (Fin (G.n + 1) → expIdentity D m) (AbsSubLeExpectEqSumDivCardTheory.locGtC ())
    refine ⟨E, hE, ?_⟩
    rw [AbsSubLeExpectEqSumDivCardTheory.valueEqZero_28 fun ω ⟨j, _, hNeInProof⟩ => hNeInProof (funext fun i => isEmptyElim i)]
    positivity
  have hd : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.card_pos
  by_cases hmBImpl : m ≤ G.B₀
  · obtain ⟨F, hF, hSubIdentity_3⟩ := FinSumFinEquivSymmApplyNatAddFinTheory.expIdentityLeCard_6 G G.Z (FinSumFinEquivSymmApplyNatAddFinTheory.valuationIdentityGt_3 G) m hmBImpl hmBImpl
    have hlowImpl : ∀ j < k, G.submoduleInProof_84 k j = FinSumFinEquivSymmApplyNatAddFinTheory.sizeZMod G G.Z j := fun j hj => by
      unfold submoduleInProof_84 FinSumFinEquivSymmApplyNatAddFinTheory.sizeZMod
      rw [ite_eq_left hj, ite_eq_left (lt_of_lt_of_le hj hk)]
    have htop : k < G.n → G.submoduleInProof_84 k G.n = FinSumFinEquivSymmApplyNatAddFinTheory.sizeZMod G G.Z G.n := fun hknImpl => by
      unfold submoduleInProof_84 FinSumFinEquivSymmApplyNatAddFinTheory.sizeZMod
      rw [ite_eq_right (by omega), ite_eq_right (lt_irrefl _)]
      funext ω
      simp [factorialBound, submoduleInProof_125]
    have hchain : ∀ j, k < j → j < G.n →
        eventProbability (fun ω => G.submoduleInProof_84 k j ω ≠ FinSumFinEquivSymmApplyNatAddFinTheory.sizeZMod G G.Z j ω +
          (fun _ => ((G.s : ℕ) : 𝓞 L)) j * G.submoduleInProof_84 k (j + 1) ω) ≤ (Fintype.card D : ℝ) / G.u := by
      intro j hkj hjn
      have e1 : G.submoduleInProof_84 k j = G.factorialBound j := by unfold submoduleInProof_84; rw [ite_eq_right (by omega)]
      have e2 : G.submoduleInProof_84 k (j + 1) = G.factorialBound (j + 1) := by unfold submoduleInProof_84; rw [ite_eq_right (by omega)]
      have e3Impl : FinSumFinEquivSymmApplyNatAddFinTheory.sizeZMod G G.Z j = fun ω => lieLeNorm b (G.X j ω) := by
        unfold FinSumFinEquivSymmApplyNatAddFinTheory.sizeZMod; rw [ite_eq_left hjn]
      rw [e1, e2, e3Impl]
      exact G.factorialBoundLeCard hjn
    obtain ⟨E, hE, hOneLeMul_5⟩ := CardIooValMkTheory.expIdentityLeSum b G.n k (fun _ => ((G.s : ℕ) : 𝓞 L)) hk
      (FinSumFinEquivSymmApplyNatAddFinTheory.sizeZMod G G.Z) (G.submoduleInProof_84 k) hF _ hSubIdentity_3 (by positivity) hlowImpl htop hchain
    refine ⟨E, hE, le_trans hOneLeMul_5 ?_⟩
    rw [FinSumFinEquivSymmApplyNatAddFinTheory.sumEqAdd_2]
    have hx : (0 : ℝ) ≤ Fintype.card D * (m : ℝ) / G.B₀ := by positivity
    have hy : (0 : ℝ) ≤ Fintype.card D / (G.u : ℝ) := by positivity
    have hn : (0 : ℝ) ≤ G.n := by positivity
    have e : (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + ((G.n : ℝ) + 1) / G.u) =
        2 * ((G.n : ℝ) + 1) * (Fintype.card D * (m : ℝ) / G.B₀) + ((G.n : ℝ) + 1) * (Fintype.card D / (G.u : ℝ)) := by
      ring
    rw [e]
    nlinarith [mul_nonneg hn hx, mul_nonneg hn hy]
  · obtain ⟨E, hE, -⟩ := isRatLeSqrt (Fin (G.n + 1) → expIdentity D m) (AbsSubLeExpectEqSumDivCardTheory.locGtC ())
    refine ⟨E, hE, le_trans (AbsSubLeExpectEqSumDivCardTheory.oneBound_8 _) ?_⟩
    have h1 : (1 : ℝ) ≤ m / G.B₀ := by
      rw [le_div_iff₀ hB, one_mul]
      exact_mod_cast (not_le.mp hmBImpl).le
    have hn : (0 : ℝ) ≤ G.n := by positivity
    have h2 : (1 : ℝ) ≤ 2 * ((G.n : ℝ) + 1) * m / G.B₀ + ((G.n : ℝ) + 1) / G.u := by
      have : (0 : ℝ) ≤ ((G.n : ℝ) + 1) / G.u := by positivity
      rw [mul_div_assoc]
      nlinarith
    exact le_trans h2 (le_mul_of_one_le_left (by linarith) hd)

theorem expIdentityLeCard_2 {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k ≤ G.n) (m : ℕ) [NeZero m] :
    ∃ E : MixedSampleSpace → (Fin (G.n + 1) → expIdentity D m), IsUniformLocal E ∧
      eventProbability (fun ω => ∃ j : Fin (G.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ expIdentity_2 b m (G.submoduleInProof_97 c₀ k j ω)) ≤
        (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + 2 * m / G.MatrixTraceCondition + ((G.n : ℝ) + 1) / G.u) := by
  have hB : (0 : ℝ) < G.B₀ := by exact_mod_cast G.valuePos_25
  have hQ : (0 : ℝ) < G.MatrixTraceCondition := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.MatrixTraceCondition)
  have hu0 : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos _
  rcases isEmpty_or_nonempty D with hD | hD
  · obtain ⟨E, hE, -⟩ := isRatLeSqrt (Fin (G.n + 1) → expIdentity D m) (AbsSubLeExpectEqSumDivCardTheory.locGtC ())
    refine ⟨E, hE, ?_⟩
    rw [AbsSubLeExpectEqSumDivCardTheory.valueEqZero_28 fun ω ⟨j, _, hNeInProof⟩ => hNeInProof (funext fun i => isEmptyElim i)]
    positivity
  have hd : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.card_pos
  have hn : (0 : ℝ) ≤ G.n := by positivity
  by_cases hm : m ≤ G.B₀ ∧ m ≤ G.MatrixTraceCondition
  · obtain ⟨F, hF, hSubIdentity_3⟩ :=
      FinSumFinEquivSymmApplyNatAddFinTheory.expIdentityLeCard_6 G G.R (FinSumFinEquivSymmApplyNatAddFinTheory.valuationIdentityGt_2 G) m hm.1 hm.2
    have hlowImpl : ∀ j < k, G.submoduleInProof_97 c₀ k j = FinSumFinEquivSymmApplyNatAddFinTheory.sizeZMod G G.R j := fun j hj => by
      unfold submoduleInProof_97 FinSumFinEquivSymmApplyNatAddFinTheory.sizeZMod
      rw [ite_eq_left hj, ite_eq_left (lt_of_lt_of_le hj hk)]
    have htop : k < G.n → G.submoduleInProof_97 c₀ k G.n = FinSumFinEquivSymmApplyNatAddFinTheory.sizeZMod G G.R G.n := fun hknImpl => by
      unfold submoduleInProof_97 FinSumFinEquivSymmApplyNatAddFinTheory.sizeZMod
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (lt_irrefl _)]
    have hchain : ∀ j, k < j → j < G.n →
        eventProbability (fun ω => G.submoduleInProof_97 c₀ k j ω ≠ FinSumFinEquivSymmApplyNatAddFinTheory.sizeZMod G G.R j ω +
          (fun i => G.π i * (if i + 1 = G.n then (c₀ : 𝓞 L) else 1)) j * G.submoduleInProof_97 c₀ k (j + 1) ω) ≤
            1 / (G.u : ℝ) := by
      intro j hkj hjn
      have e1 : G.submoduleInProof_97 c₀ k j = G.small (G.submoduleInProof_73 c₀) j := by
        unfold submoduleInProof_97; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have e3Impl : ∀ ω, FinSumFinEquivSymmApplyNatAddFinTheory.sizeZMod G G.R j ω = lieLeNorm b (G.X j ω) := fun ω => by
        unfold FinSumFinEquivSymmApplyNatAddFinTheory.sizeZMod; rw [ite_eq_left hjn]
      have e2 : ∀ ω, (fun i => G.π i * (if i + 1 = G.n then (c₀ : 𝓞 L) else 1)) j * G.submoduleInProof_97 c₀ k (j + 1) ω =
          G.π j * G.small (G.submoduleInProof_73 c₀) (j + 1) ω := fun ω => by
        by_cases hj1 : j + 1 = G.n
        · have hs : G.small (G.submoduleInProof_73 c₀) (j + 1) = G.submoduleInProof_73 c₀ := by
            unfold small
            rw [show G.n - (j + 1) = 0 by omega]
            rfl
          have hh : G.submoduleInProof_97 c₀ k (j + 1) = fun ω => lieLeNorm b (G.R ω) := by
            unfold submoduleInProof_97; rw [ite_eq_right (by omega), ite_eq_left hj1]
          simp only [ite_eq_left hj1, hs, hh, submoduleInProof_73, mul_assoc]
        · have hh : G.submoduleInProof_97 c₀ k (j + 1) = G.small (G.submoduleInProof_73 c₀) (j + 1) := by
            unfold submoduleInProof_97; rw [ite_eq_right (by omega), ite_eq_right hj1]
          simp only [ite_eq_right hj1, hh, mul_one]
      refine le_trans (le_of_eq (AbsSubLeExpectEqSumDivCardTheory.propextSubmoduleEq fun ω => ?_)) (G.smallBound_2 hc hjn)
      rw [e1, e3Impl ω, e2 ω]
    obtain ⟨E, hE, hOneLeMul_5⟩ := CardIooValMkTheory.expIdentityLeSum b G.n k
      (fun i => G.π i * (if i + 1 = G.n then (c₀ : 𝓞 L) else 1)) hk
      (FinSumFinEquivSymmApplyNatAddFinTheory.sizeZMod G G.R) (G.submoduleInProof_97 c₀ k) hF _ hSubIdentity_3 (by positivity) hlowImpl htop hchain
    refine ⟨E, hE, le_trans hOneLeMul_5 ?_⟩
    rw [FinSumFinEquivSymmApplyNatAddFinTheory.sumEqAdd_2]
    have hx : (0 : ℝ) ≤ Fintype.card D * (m : ℝ) / G.B₀ := by positivity
    have hz : (0 : ℝ) ≤ Fintype.card D * (m : ℝ) / G.MatrixTraceCondition := by positivity
    have hy : (G.n : ℝ) * (1 / G.u) ≤ ((G.n : ℝ) + 1) * (Fintype.card D / (G.u : ℝ)) :=
      mul_le_mul (by linarith) (div_le_div_of_nonneg_right hd hu0.le) (by positivity) (by positivity)
    have e : (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + 2 * m / G.MatrixTraceCondition + ((G.n : ℝ) + 1) / G.u) =
        2 * ((G.n : ℝ) + 1) * (Fintype.card D * (m : ℝ) / G.B₀) + 2 * (Fintype.card D * (m : ℝ) / G.MatrixTraceCondition) +
          ((G.n : ℝ) + 1) * (Fintype.card D / (G.u : ℝ)) := by
      ring
    rw [e]
    nlinarith [mul_nonneg hn hx]
  · obtain ⟨E, hE, -⟩ := isRatLeSqrt (Fin (G.n + 1) → expIdentity D m) (AbsSubLeExpectEqSumDivCardTheory.locGtC ())
    refine ⟨E, hE, le_trans (AbsSubLeExpectEqSumDivCardTheory.oneBound_8 _) ?_⟩
    have h0 : (0 : ℝ) ≤ 2 * ((G.n : ℝ) + 1) * m / G.B₀ := by positivity
    have h0Impl : (0 : ℝ) ≤ 2 * m / G.MatrixTraceCondition := by positivity
    have hPowEqInjective_2 : (0 : ℝ) ≤ ((G.n : ℝ) + 1) / G.u := by positivity
    have h2 : (1 : ℝ) ≤ 2 * ((G.n : ℝ) + 1) * m / G.B₀ + 2 * m / G.MatrixTraceCondition + ((G.n : ℝ) + 1) / G.u := by
      rcases not_and_or.mp hm with h | h
      · have h1 : (1 : ℝ) ≤ m / G.B₀ := by
          rw [le_div_iff₀ hB, one_mul]
          exact_mod_cast (not_le.mp h).le
        have : (1 : ℝ) ≤ 2 * ((G.n : ℝ) + 1) * m / G.B₀ := by
          rw [mul_div_assoc]
          nlinarith
        linarith
      · have h1 : (1 : ℝ) ≤ m / G.MatrixTraceCondition := by
          rw [le_div_iff₀ hQ, one_mul]
          exact_mod_cast (not_le.mp h).le
        have : (1 : ℝ) ≤ 2 * m / G.MatrixTraceCondition := by
          rw [mul_div_assoc]
          linarith
        linarith
    exact le_trans h2 (le_mul_of_one_le_left (by linarith) hd)

end BasisPrimesNeZeroData
end ZeroFreeHalfPlane.Field

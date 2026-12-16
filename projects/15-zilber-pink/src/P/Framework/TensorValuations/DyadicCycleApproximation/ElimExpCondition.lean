module

public import P.Framework.TensorValuations.DyadicCycleApproximation.DyadicFourCycleTable
public import P.Framework.TensorValuations.LabelSpaceGeometry.ExistsTopGt
public import P.Framework.TensorValuations.DyadicCycleApproximation.LoadPos
public import P.Framework.TensorValuations.LabelSpaceGeometry.ProtectedIntegral
import P.Framework.TensorValuations.DyadicCycleApproximation.Table
import P.Framework.TensorValuations.DyadicCycleApproximation.PiFinsetUniv
import P.Framework.TensorValuations.DyadicCycleApproximation.ElimCard

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace GridTensorNetworks

def ElimExpCondition (u J : ℕ) (D : (weierstrassCurveSubmodule → Fin (2 ^ u)) → ℚ) : Prop :=
  ∃ R : Fin J → (weierstrassCurveSubmodule → Fin (2 ^ u)) → ℚ, D = ∑ j, R j ∧ ∀ j, ∃ p ≤ u,
    IsRationalTensorRestriction (R j) (logIdentity loadInProof fun i => Fin (2 ^ ![p, p, u - p, u - p] i))

theorem subLeRexp (h : ¬ DyadicCycleLowerBound) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (C₀ : ℕ) :
    ∀ᶠ u : ℕ in atTop, ∃ (L : Fin 3 → (weierstrassCurveSubmodule → Fin (2 ^ u)) → ℚ) (J : ℕ), 0 < J ∧
      (J : ℝ) ≤ 2 ^ (δ * u) ∧
      ElimExpCondition u J (L 0) ∧ ArithmeticCondition L (1 / 2 ^ (C₀ * u)) (2 ^ (8 * u)) := by
  filter_upwards [not_frequently.1 fun H => h (FilterAtTopCondition_5.andEventuallyFilter ⟨δ, C₀ + 5, hδ.1, H⟩),
    eventually_ge_atTop 2] with u hu hu2
  push_neg at hu
  obtain ⟨J, hJImpl, hR⟩ := hu
  have formallyUnramifiedInProof_5 : (J : ℝ) ≤ 2 ^ u := hJImpl.trans <| by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_of_le_one_left u.cast_nonneg hδ.2)
  obtain ⟨L, t, hL0Impl, hS⟩ := tableIdentity hu2 formallyUnramifiedInProof_5 hR
  rcases Nat.eq_zero_or_pos J with rfl | hJ0Impl
  · exact ⟨L, 1, one_pos,
      by exact_mod_cast Real.one_le_rpow one_le_two (mul_nonneg hδ.1.le u.cast_nonneg),
      ⟨fun _ => 0, by simpa using hL0Impl, fun _ => ⟨0, u.zero_le, LogIdentityCondition.aevalIff.finrankBound⟩⟩, hS⟩
  · exact ⟨L, J, hJ0Impl, hJImpl, ⟨_, hL0Impl, fun j => ⟨(t j).p, (t j).hp,
      (IsRationalTensorRestriction.smul _ _).trans (tableGt (t j)).finrankBound⟩⟩, hS⟩

private theorem smulSmulMulComm {Q : Type} [Fintype Q] {a q : ℕ} (h : a ∣ q) (T : (weierstrassCurveSubmodule → Q) → ℚ) :
    MaxCondition ((q : ℚ) • T) ((a : ℚ) • T) := by
  obtain ⟨c, rfl⟩ := h
  simpa [smul_smul, mul_comm] using MaxCondition.applyIteCast (c : ℤ) ((a : ℚ) • T)

theorem logIdentityIdentity {u J : ℕ} (hJImpl : 0 < J) (L : Fin 3 → (weierstrassCurveSubmodule → Fin (2 ^ u)) → ℚ)
    (hL : ElimExpCondition u J (L 0)) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (k : ℕ) (τ : Fin 3 → ℕ), τ 0 ≤ k →
      ∃ (R : Fin (u * k + 1) → (weierstrassCurveSubmodule → Fin k → Fin (2 ^ u)) → ℚ) (sz : Fin (u * k + 1) → Fin 4 → ℕ),
        expIntegral L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧
          MaxConditionCondition (H ^ k) (R P) (logIdentity loadInProof fun i => Fin (sz P i)) ∧
          ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
          ∑ i, Real.log (sz P i) ≤
            (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * Real.log 2 + 3 * k * Real.log J := by
  obtain ⟨R₀, hR₀, hp⟩ := hL
  choose p hpu hclosedInProof_4 using hp
  choose H a ha0 haHImpl haZ using fun j => (hclosedInProof_4 j).existsCardPosCard
  choose b hb0Impl hb using fun c => cNeNatAbs (L c)
  obtain ⟨q, hqa, hqb, hq0Impl⟩ : ∃ q : ℕ, (∀ j, a j ∣ q) ∧ (∀ c, b c ∣ q) ∧ 0 < q :=
    ⟨_, fun j => (dvd_prod_of_mem a (mem_univ j)).mul_right _,
      fun c => (dvd_prod_of_mem b (mem_univ c)).mul_left _,
      Nat.mul_pos (prod_pos fun j _ => ha0 j) (prod_pos fun c _ => hb0Impl c)⟩
  set B : ℝ := ∑ o, ∑ c, ∑ z, |(zMemRange L R₀ c o z : ℝ)|
  have hB0 : 0 ≤ B := by positivity
  refine ⟨q + B, le_add_of_le_of_nonneg (by exact_mod_cast hq0Impl) hB0, fun k τ hτ =>
    ⟨fun P => ∑ ν : Fin k → Option (Fin J),
      if ∑ i, (ν i).elim 0 p = (P : ℕ) then localResolutionDataNeZero L R₀ τ ν else 0,
    fun P i => ((J + 1) ^ k) ^ ![1, 1, 1, 0] i * 2 ^ (![min (P : ℕ) (u * τ 0),
      min (P : ℕ) (u * τ 0), u * τ 0 - P, u * τ 0 - P] i + u * (k - τ 0) * ![1, 1, 2, 0] i),
    ?_, fun P => ⟨fun i => by positivity,
      ⟨q ^ k, pow_pos hq0Impl k, by push_cast; gcongr; linarith, ?_⟩, ?_, infinitePlaceLeC hJImpl hτ P⟩⟩⟩
  · rw [expIntegralEqSum hR₀ τ, sum_comm]
    refine sum_congr rfl fun ν _ => ?_
    rw [Fintype.sum_eq_single ⟨∑ i, (ν i).elim 0 p, (sum_le_card_nsmul _ _ u
      fun i _ => by cases ν i <;> simp [hpu]).trans_lt (by simp [mul_comm])⟩ fun P hP =>
      ite_eq_right_iff.2 fun h => (hP (Fin.ext h.symm)).elim]
    simp
  · push_cast
    simpa only [powIdentity_139, smul_sum, smul_ite, smul_zero] using elimEqMin (k := k)
      (L := (q : ℚ) • L) (R := (q : ℚ) • R₀) (Fintype.card_fin _)
      (fun c => (smulSmulMulComm (hqb c) (L c)).valuationLeMul (hb c)) hpu
      (fun j => (smulSmulMulComm (hqa j) (R₀ j)).trans (haZ j)) τ P
  · refine (sum_le_sum fun z _ => ?_).trans (sum_comm.trans_le ((sumBound_50 τ).trans
      (pow_le_pow_left₀ hB0 (by linarith) k)))
    simp only [Finset.sum_apply, Rat.cast_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ν _ => by split_ifs <;> simp)

theorem pushLogIdentity {g : ℕ} {Q Λ : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype Λ]
    [DecidableEq Λ] (R : LamDenseIsDenseLamData g → (weierstrassCurveSubmodule → Q) → ℚ) (sz : LamDenseIsDenseLamData g → Fin 4 → ℕ) (heightLeFinrank : ∀ s i, 0 < sz s i)
    {H : ℝ} (hR : ∀ s, MaxConditionCondition H (R s) (logIdentity loadInProof fun i => Fin (sz s i))) (π : MeasureProdCondition g → Λ)
    (hm : mvPolynomialMatrix g → Λ) :
    MaxConditionCondition (H ^ g ^ 2) (push hm (algebraMapIdentity_15 R))
      (logIdentity (E := LamDenseIsDenseLamData g × Fin 4 ⊕ mvPolynomialMatrix g)
        (Sum.elim (fun w b => π (succCastSucc w.1 (loadInProof w.2 b))) fun e b => cond b (hm e) (π (lastInProof e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  choose q hq0Impl hMvPolynomialDivisibility hq using hR
  refine ⟨∏ s, q s, prod_pos fun s _ => hq0Impl s, ?_, ?_⟩ <;> push_cast
  · exact (prod_le_prod₀ (fun s _ => by positivity) fun s _ => hMvPolynomialDivisibility s).trans_eq (by simp)
  · have hz := pushLogIdentity_2 loadInProof (fun s => (q s : ℚ) • R s) sz heightLeFinrank hq π hm
    simp only [prodIdentity_30] at hz
    exact hz

end GridTensorNetworks

end ArithmeticProofFramework

module

public import P.Framework.TensorValuations.DyadicCycleApproximation.DyadicFourCycleTable
public import P.Framework.TensorValuations.DyadicCycleApproximation.SubmoduleSpanCondition
public import P.Framework.TensorValuations.DyadicCycleApproximation.OrderDualIntegral
public import P.Framework.TensorValuations.DyadicCycleApproximation.AccOneLeTwo
import P.Framework.TensorValuations.DyadicCycleApproximation.IteZeroMulIteZeroAcc
import P.Framework.TensorValuations.DyadicCycleApproximation.FinCases

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

private theorem expLePow_37 {k : ℕ} {x : ℝ} (h : (k : ℝ) ≤ x) :
    Real.exp (-x) ≤ 1 / 2 ^ k := by
  have h2 := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
  rw [one_div, ← Real.exp_log (two_pos : (0 : ℝ) < 2), ← Real.exp_nat_mul, ← Real.exp_neg,
    Real.exp_le_exp]
  nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

open ForAllDataTranscendentalCondition.ProdUnivFourSignTypeTheory in
theorem expBound_112 {O : MemConstMaxMaxData} (h : ¬ MaxCondition_2 O) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → ∀ θ : ℝ, ∃ J : ℕ,
      (J : ℝ) ≤ Real.exp (η * n) ∧ HasDyadicCycleApproximation n J θ (Real.exp (-C * n)) := by
  obtain ⟨L, hL1Impl, hL⟩ : ∃ L : ℕ, 1 ≤ L ∧ Real.log 2 ≤ η / 3 * L := by
    obtain ⟨L, hL⟩ := exists_nat_ge (3 * Real.log 2 / η)
    rw [div_le_iff₀ hη] at hL
    exact ⟨L + 1, by omega, by push_cast; linarith⟩
  haveI : Nonempty (Fin (2 ^ L)) := ⟨⟨0, by positivity⟩⟩
  have hProtected : 0 < η / 3 := by positivity
  have H := (MemConstMaxMaxData.ChainLiftValidData.evalIff (topBoundNeIff (Q := Fin (2 ^ L)) h (η / 3) hProtected) (K := 2 * L)
    (by norm_cast; omega)).depGt (MemConstMaxMaxData.constLe O (4 ^ L / (η / 3)))
  show O.ChainLiftValidData fun C n => ∀ θ : ℝ, ∃ J : ℕ,
    (J : ℝ) ≤ Real.exp (η * n) ∧ HasDyadicCycleApproximation n J θ (Real.exp (-C * n))
  refine H.mono fun C hC n hp θ => ?_
  obtain ⟨⟨shortInProof_3, hl⟩, hn⟩ := hp
  have hltImpl : L ≤ n := by
    have : (L : ℝ) ≤ n := by nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    exact_mod_cast this
  have hr := Nat.mod_lt n (by omega : 0 < L)
  have hdm := Nat.div_add_mod n L
  have hl1Impl : 1 ≤ n / L := (Nat.one_le_div_iff (by omega)).2 hltImpl
  generalize n / L = l at hdm hl1Impl
  generalize n % L = r at hdm hr
  have hLLeLam : L * l ≤ n := by rw [← hdm]; exact Nat.le_add_right _ _
  have hnl : n ≤ 2 * L * l := by nlinarith
  obtain ⟨J, hJImpl, hA⟩ := hl l (by exact_mod_cast hnl) θ
  have e : Fin (2 ^ n) ≃ (Fin l → Fin (2 ^ L)) × Fin (2 ^ r) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [← pow_mul, ← pow_add, hdm])
  obtain ⟨J', hJ', hI⟩ := ((topBoundAcc (Fintype.card_fin _) hA).mvPolynomialIdentity_6 e).accBound hLLeLam
  have hMulIdentity_488 : (L : ℝ) * l ≤ n := by exact_mod_cast hLLeLam
  have hln : (l : ℝ) ≤ n := by nlinarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l),
    (by exact_mod_cast hL1Impl : (1 : ℝ) ≤ L)]
  rw [div_le_iff₀ hProtected, mul_comm] at hn
  refine ⟨J', hJ'.trans ?_, hI.mono (Real.exp_le_exp.2 ?_)⟩
  · have hE : Real.exp (η * n) =
        Real.exp (η / 3 * n) * Real.exp (η / 3 * n) * Real.exp (η / 3 * n) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [hE, Fintype.card_fin]
    push_cast
    gcongr
    · exact hJImpl.trans (Real.exp_le_exp.2 (by gcongr))
    · rw [← Real.exp_log (two_pos : (0 : ℝ) < 2), ← Real.exp_nat_mul, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
    · calc ((2 : ℝ) ^ r) ^ 2 = 4 ^ r := by rw [← pow_mul, pow_mul']; norm_num
        _ ≤ 4 ^ L := pow_le_pow_right₀ (by norm_num) hr.le
        _ ≤ _ := by linarith [Real.add_one_le_exp (η / 3 * n)]
  · have := mul_le_mul_of_nonneg_left (by exact_mod_cast hnl : (n : ℝ) ≤ 2 * L * l)
      (by linarith : (0 : ℝ) ≤ C)
    linarith

theorem DyadicCycleLowerBound.maxConditionMemUniv (h : DyadicCycleLowerBound) : MaxCondition_2 MemConstMaxMaxData.memUniv := by
  by_contra hT
  obtain ⟨δ, C, hδ, hf⟩ := h
  obtain ⟨n₀, -, H⟩ := expBound_112 hT (η := δ * Real.log 2) (mul_pos hδ (Real.log_pos one_lt_two))
  obtain ⟨N, hN, hN'⟩ :=
    (hf.and_eventually (eventually_ge_atTop ⌈n₀ (2 * C + 1)⌉₊)).exists
  obtain ⟨J, hJImpl, hI⟩ := H (2 * C + 1) (by linarith [(Nat.cast_nonneg C : (0 : ℝ) ≤ C)]) N
    ((Nat.le_ceil _).trans (by exact_mod_cast hN')) (1 / 2 ^ (C * N))
  refine hN J (hJImpl.trans_eq ?_) (hI.mono ?_)
  · rw [Real.rpow_def_of_pos two_pos]; ring_nf
  · rw [neg_mul]
    exact expLePow_37 (by push_cast; nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])

namespace ForAllDataTranscendentalCondition
open DyadicCycleBound

abbrev memConst : MemConstMaxMaxData := MemConstMaxMaxData.memConst_2 3 (by norm_num)

open ProdUnivFourSignTypeTheory in
private theorem permGt {n J J' lo hi acc z : ℕ} (hhi : 0 < hi) (hJImpl : J ≤ J')
    (hJ' : J' ≤ 2 ^ n) (hlo : acc + 3 * n + 1 ≤ lo) (hz : 3 * n + 2 ≤ z)
    (h : HasDyadicCycleApproximation n J (1 / 2 ^ hi) (1 / 2 ^ (hi + acc + 1))) :
    MvPolynomialHouseExpHouseData (oppositePairIndicator n)
      (fun t => ∃ p ≤ n, SignTypeCondition (weierstrassCurveSubmodule := fun _ => Fin (2 ^ n)) resultantIffRoots ![p, p, n - p, n - p] t)
      J' lo hi acc z := by
  obtain ⟨t, Z, hZImpl⟩ := h
  refine valuationConditionAcc (b := 3 * n)
    ⟨0, n.zero_le, by
      convert finCasesInProof_3 (X := Fin (2 ^ n)) (p := 0) (q := n - 0) fun _ _ _ _ => 0
      funext x; simp [signType_2]⟩
    hhi (fun j => signType_2 (t j).table) (fun j => ⟨_, (t j).hp, finCasesInProof_3 _⟩)
    (fun j => (t j).h) Z (fun x => ⟨?_, ?_⟩) hlo hz hJImpl
    (fun x => by simpa only [integrableEqExp] using hZImpl x)
  · unfold oppositePairIndicator; split_ifs <;> simp [one_le_pow₀]
  · calc ∑ j, |signType_2 (t j).table x| ≤ ∑ _j : Fin J, (2 : ℤ) ^ (2 * n) := by
          refine sum_le_sum fun j _ => (cardSignType _ _).trans_eq ?_
          simp only [Fintype.card_fin, ← pow_add, Nat.add_sub_cancel' (t j).hp]
          push_cast; rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ n * 2 ^ (2 * n) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          gcongr; exact_mod_cast hJImpl.trans hJ'
      _ = 2 ^ (3 * n) := by rw [← pow_add]; ring_nf

theorem logLogPos_5 (h : ¬ MaxCondition_2 memConst) : PermCondition_2 := by
  intro ρ hρ
  obtain ⟨f, ⟨a, ha⟩, H⟩ := expBound_112 h (η := Real.log 2 / (2 * ρ))
    (div_pos (Real.log_pos one_lt_two) (by positivity))
  refine ⟨8 * ⌈a⌉₊ + ρ, 5, fun C C' n hC hC' hn => ?_⟩
  have hLeTransIdentity_4 : ρ ≤ n := le_trans (by nlinarith [Nat.one_le_pow 3 (C + C') (by omega)]) hn
  have hq := Nat.div_pos hLeTransIdentity_4 hρ
  have hnq : n ≤ 2 * ρ * (n / ρ) := by nlinarith [Nat.lt_mul_div_succ n hρ]
  have hcomapImpl : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hAbsNonnegIdentity : (1 : ℝ) ≤ C' := by exact_mod_cast hC'
  have hn' : ((8 * ⌈a⌉₊ + ρ) * (C + C') ^ 3 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
  push_cast at hn'
  have hf : f (C + C' + 1) ≤ n := by
    calc f _ ≤ a * (C + C' + 1) ^ 3 := ha _ (by linarith)
      _ ≤ ⌈a⌉₊ * (2 * (C + C')) ^ 3 := by gcongr; exacts [Nat.le_ceil a, by linarith]
      _ ≤ (8 * ⌈a⌉₊ + ρ) * (C + C') ^ 3 := by
          nlinarith [(Nat.cast_nonneg ρ : (0 : ℝ) ≤ ρ), pow_pos (by linarith : (0 : ℝ) < C + C') 3]
      _ ≤ n := hn'
  obtain ⟨J, hJImpl, hI⟩ := H _ (by linarith) n hf (1 / 2 ^ (C' * n))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  refine permGt (Nat.mul_pos (by omega) (by omega)) ?_
    (Nat.pow_le_pow_right two_pos (Nat.div_le_self n ρ)) (by nlinarith) (by omega) (hI.mono ?_)
  · have : Real.exp (Real.log 2 / (2 * ρ) * n) ≤ (2 : ℝ) ^ (n / ρ) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, Real.exp_le_exp,
        div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left (by exact_mod_cast hnq : (n : ℝ) ≤ 2 * ρ * ↑(n / ρ))
        (Real.log_pos one_lt_two).le
      nlinarith
    exact_mod_cast hJImpl.trans this
  · rw [neg_mul]; exact expLePow_37 (by push_cast; nlinarith)

end ForAllDataTranscendentalCondition

end ArithmeticProofFramework

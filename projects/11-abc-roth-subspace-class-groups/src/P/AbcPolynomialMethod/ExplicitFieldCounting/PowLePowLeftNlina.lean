import P.AbcPolynomialMethod.ExplicitFieldCounting.TwoPos
import P.AbcPolynomialMethod.ExplicitFieldCounting.RangeLeRoots

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic Arithmetic.V Polynomial _root_.AbcStatement Arithmetic.V.EffectiveForm ArootsToFinsetCardLeTheory TowerFiveExponentialsConstant

namespace TowerCondition_11

theorem yLeTower (h y : ℕ) : y ≤ tower h y := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans Nat.lt_two_pow_self.le

theorem sizeLeTower {x a : ℕ} (h : 2 ^ (x + 3) ≤ a) :
    (tower 2 x * tower 2 x).factorial * tower 2 x ^ tower 2 x + 1 ≤ tower 2 a := by
  have hB : tower 2 x ^ 5 ≤ 2 ^ a := by
    change (2 ^ 2 ^ x) ^ 5 ≤ _
    rw [← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by rw [pow_add] at h; omega)
  have h₂ : 2 ≤ tower 2 x := Nat.le_self_pow (Nat.two_pow_pos x).ne' 2
  change _ ≤ 2 ^ 2 ^ a
  generalize tower 2 x = B at hB h₂
  have h₃ : B * (2 * (B * B) + B) < B ^ 5 := by
    have h₄ : 4 ≤ B * B := by nlinarith
    rw [show B ^ 5 = B * (B * B * (B * B)) by ring]
    exact Nat.mul_lt_mul_of_pos_left (by nlinarith) (by omega)
  calc (B * B).factorial * B ^ B ≤ (B * B) ^ (B * B) * B ^ B :=
        Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)
    _ = B ^ (2 * (B * B) + B) := by rw [pow_add, pow_mul B 2, sq]
    _ ≤ (2 ^ B) ^ (2 * (B * B) + B) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ < 2 ^ 2 ^ a := by rw [← pow_mul]; exact Nat.pow_lt_pow_right one_lt_two (h₃.trans_le hB)

theorem logBound_15 {g k a : ℕ} {J : ℝ} (h4 : 4 * (g + 1) ≤ a) (hk : k * (2 * (g + 1)) ≤ a)
    (hJImpl : (a : ℝ) ≤ J) :
    (k : ℝ) * Real.exp (2 * J / a) ≤ Real.exp (J / (g + 1)) := by
  have hJ0Impl : 0 ≤ J := (Nat.cast_nonneg a).trans hJImpl
  have h4Impl : (4 * (g + 1) : ℝ) ≤ a := by exact_mod_cast h4
  have hk' : (k * (2 * (g + 1)) : ℝ) ≤ a := by exact_mod_cast hk
  have ha : (0 : ℝ) < a := lt_of_lt_of_le (by positivity) h4Impl
  rw [show J / (g + 1) = J / (2 * (g + 1)) + J / (2 * (g + 1)) by field_simp; ring, Real.exp_add]
  refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Real.exp_pos _).le
  · have h : (k : ℝ) ≤ J / (2 * (g + 1)) := by rw [le_div_iff₀ (by positivity)]; exact hk'.trans hJImpl
    linarith [Real.add_one_le_exp (J / (2 * (g + 1)))]
  · rw [div_le_div_iff₀ ha (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h4Impl hJ0Impl]

end TowerCondition_11

open TowerCondition_11 in
theorem powLePowLeftNlina : TowerCondition_11 := by
  intro hMC hLF naturalInProof_41 subfieldInvFun n c g π J hJImpl m T hm hIsLocalRingEqIdeal hT
  classical
  rw [towerInProof_9] at hJImpl
  have he : (n + 4) ^ 2 + 3 ≤ (n + 4) ^ 4 ∧ (n + 1) * (n + 2) * 2 ≤ (n + 4) ^ 4 := by
    have h : 4 ^ 2 ≤ (n + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h' : (n + 1) * (n + 2) ≤ (n + 4) ^ 2 := by nlinarith
    rw [show (n + 4) ^ 4 = (n + 4) ^ 2 * (n + 4) ^ 2 by ring]
    constructor <;> nlinarith
  have hnB : n < tower 2 ((n + 4) ^ 2) := lt_of_lt_of_le (by nlinarith) (yLeTower _ _)
  have h₀ : (n + 1) * (n + 2) * 2 ≤ 2 ^ (n + 4) ^ 4 := he.2.trans Nat.lt_two_pow_self.le
  have hx : 2 ^ ((n + 4) ^ 2 + 3) ≤ 2 ^ (n + 4) ^ 4 := Nat.pow_le_pow_right two_pos he.1
  have family : ∀ d ≤ n + 1, ∃ (Φ : Type) (_ : Fintype Φ) (ξ : Φ → MvPolynomial (Fin d) ℤ),
      d + Fintype.card Φ ≤ 2 ^ (n + 4) ^ 4 ∧ (∀ i, Bounded (2 ^ 2 ^ (n + 4) ^ 4) (ξ i)) ∧
        LamNatAbsCondition (tower 2 ((n + 4) ^ 2)) (n + 1) ξ := hLF (n + 1)
  generalize 2 ^ (n + 4) ^ 4 = a₀ at hJImpl h₀ hx family
  have ha₀ : a₀ ≤ a₀ * (c + g + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hκ := sizeLeTower (hx.trans ha₀)
  have h4 : 4 * (g + 1) ≤ a₀ * (c + g + 1) := Nat.mul_le_mul (by nlinarith) (by omega)
  have hk : (n + 1) * (n + 2) * (2 * (g + 1)) ≤ a₀ * (c + g + 1) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul h₀ (by omega)
  have hc : (n + 1) * (c + 1) ≤ a₀ * (c + g + 1) := Nat.mul_le_mul (by nlinarith) (by omega)
  generalize a₀ * (c + g + 1) = a at hJImpl ha₀ hκ h4 hk hc
  generalize tower 2 ((n + 4) ^ 2) = B at hκ hnB family
  have hTowerEqBy : ((tower 2 a : ℕ) : ℝ) ≤ J := by
    have h₁ : a ≤ 10 ^ 7 * a ^ 6 := (Nat.le_self_pow (by norm_num) a).trans
        (Nat.le_mul_of_pos_left _ (by norm_num))
    have h₂ : tower 2 a ≤ tower 4 (10 ^ 7 * a ^ 6) := towerBoundInProof 2 (h₁.trans (yLeTower 2 _))
    exact le_trans (Nat.cast_le.2 h₂) hJImpl
  have haJ : (a : ℝ) ≤ J := le_trans (Nat.cast_le.2 (yLeTower 2 a)) hTowerEqBy
  have hJ1 : (1 : ℝ) ≤ J := le_trans (by exact_mod_cast (show 1 ≤ a by omega)) haJ
  have hJ0Impl : (0 : ℝ) ≤ J := zero_le_one.trans hJ1
  have hLamBound_6 : ((m * (B * B).factorial : ℕ) : ℝ) ≤ Real.exp (2 * J) := by
    have h₁ : (B * B).factorial ≤ (B * B).factorial * B ^ B :=
        Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
    have h₂ : (((B * B).factorial : ℕ) : ℝ) ≤ J := le_trans (Nat.cast_le.2 (by omega)) hTowerEqBy
    rw [two_mul, Real.exp_add, Nat.cast_mul]
    exact mul_le_mul hIsLocalRingEqIdeal (by linarith [Real.add_one_le_exp J]) (Nat.cast_nonneg _)
        (Real.exp_pos _).le
  set P : Finset ℚ[X] := T.image fun t => minpoly ℚ t with hP
  have key : ∀ p ∈ P, p.Monic ∧ p.natDegree ≤ n + 1 ∧
      (∀ i, ((p.coeff i).num : ℚ) = p.coeff i ∧ |((p.coeff i).num : ℝ)| ≤
          Real.exp ((n + 1) * (c * J + 1))) ∧
      ∃ z, CycleTypeRingOfIntegersTheory.SizeIntermediateFieldCondition m π z ∧ minpoly ℚ (z 0) = p := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨z, hz, hznImpl, rfl⟩ := hT t ht
    obtain ⟨hdegImpl, hcoeff⟩ := hMC n m π (c * J) z (mul_nonneg (Nat.cast_nonneg _) hJ0Impl) hz hznImpl
    refine ⟨minpoly.monic hz.integral.tower_top, hdegImpl, fun i => ?_, z, hz, rfl⟩
    obtain ⟨b, hb, hab⟩ := hcoeff i
    rw [hb, Rat.num_intCast]
    exact ⟨rfl, hab⟩
  have hcountImpl : ∀ d ≤ n + 1, (((P.filter fun p => p.natDegree = d).card : ℕ) : ℝ) ≤
      Real.exp (2 * J / a) := by
    intro d hd
    obtain ⟨Φ, _, ξ, hcard, hsize, hdetImpl⟩ := family d hd
    have hinj : Set.InjOn (fun p : ℚ[X] => fun i : Fin d => (p.coeff i).num)
        (P.filter fun p => p.natDegree = d) := by
      intro p hp q hq hpq
      obtain ⟨hpP, hpd⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqPImpl, hNatDegreeStrictBound⟩ := Finset.mem_filter.mp hq
      obtain ⟨hpmImpl, -, hpc, -⟩ := key p hpP
      obtain ⟨hqm, -, hqc, -⟩ := key q hqPImpl
      refine pEqQ_11 hpmImpl hqm (hpd.trans hNatDegreeStrictBound.symm) fun i hi => ?_
      have := congrFun hpq ⟨i, by omega⟩
      dsimp only at this
      rw [← (hpc i).1, ← (hqc i).1, this]
    have hpowImpl : 2 ^ a₀ ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha₀
    rw [← Finset.card_image_of_injOn hinj]
    refine subfieldInvFun a _ (m * (B * B).factorial) (Fin d) Φ ξ (2 * J) _ (by rw [Fintype.card_fin]; omega)
      (fun i => ⟨(hsize i).1.trans hpowImpl, (hsize i).2.trans (Nat.pow_le_pow_right two_pos hpowImpl)⟩) hκ
      (Nat.mul_pos hm (Nat.factorial_pos _)) hLamBound_6 (hJImpl.trans (by linarith)) fun e he => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hpP, hpd⟩ := Finset.mem_filter.mp hp
    obtain ⟨-, -, hpc, z, hz, rfl⟩ := key p hpP
    refine ⟨fun l => (hpc l).2.trans (Real.exp_le_exp.mpr ?_), ?_⟩
    · have hc' : ((n : ℝ) + 1) * (c + 1) ≤ a := by exact_mod_cast hc
      calc ((n : ℝ) + 1) * (c * J + 1) ≤ (n + 1) * ((c + 1) * J) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = ((n + 1) * (c + 1)) * J := by ring
        _ ≤ a * (2 * J) := mul_le_mul hc' (by linarith) hJ0Impl (Nat.cast_nonneg a)
    · convert naturalInProof_41 B _ d n m Φ π z ξ hnB (Nat.lt_succ_self _) hdetImpl hz hpd using 1
      funext l
      exact (hpc l).1
  have hsub : T ⊆ P.biUnion fun p => (p.aroots ℂ).toFinset := by
    intro t ht
    obtain ⟨z, hz, -, hz0Impl⟩ := hT t ht
    have hint : IsIntegral ℚ t := by rw [← hz0Impl]; exact hz.integral.tower_top
    refine Finset.mem_biUnion.mpr ⟨minpoly ℚ t, Finset.mem_image_of_mem _ ht, ?_⟩
    exact Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨minpoly.ne_zero hint, minpoly.aeval ℚ t⟩)
  have coefficientNormInProof : T.card ≤ P.card * (n + 1) :=
    calc T.card ≤ (P.biUnion fun p => (p.aroots ℂ).toFinset).card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ P, (p.aroots ℂ).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ P, (n + 1) := Finset.sum_le_sum fun p hp => (rangeLeRoots p).trans (key p hp).2.1
      _ = P.card * (n + 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hP1 : P.card = ∑ d ∈ Finset.range (n + 2), (P.filter fun p => p.natDegree = d).card :=
    Finset.card_eq_sum_card_fiberwise fun p hp =>
        Finset.mem_range.mpr (by have := (key p hp).2.1; omega)
  have hPle : (P.card : ℝ) ≤ (n + 2 : ℕ) * Real.exp (2 * J / a) := by
    rw [hP1, Nat.cast_sum]
    calc ∑ d ∈ Finset.range (n + 2), (((P.filter fun p => p.natDegree = d).card : ℕ) : ℝ)
        ≤ ∑ _d ∈ Finset.range (n + 2), Real.exp (2 * J / a) :=
          Finset.sum_le_sum fun d hd => hcountImpl d (by have := Finset.mem_range.mp hd; omega)
      _ = (n + 2 : ℕ) * Real.exp (2 * J / a) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc (T.card : ℝ) ≤ ((P.card * (n + 1) : ℕ) : ℝ) := by exact_mod_cast coefficientNormInProof
    _ = ((n + 1 : ℕ) : ℝ) * P.card := by push_cast; ring
    _ ≤ ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) * Real.exp (2 * J / a)) :=
        mul_le_mul_of_nonneg_left hPle (Nat.cast_nonneg _)
    _ = (((n + 1) * (n + 2) : ℕ) : ℝ) * Real.exp (2 * J / a) := by push_cast; ring
    _ ≤ Real.exp (J / (g + 1)) := logBound_15 h4 hk haJ

end ExplicitBounds.CountingFieldsBounds.TowerConstants

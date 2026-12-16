import P.AbcPolynomialMethod.ExplicitFieldCounting.ExpConditionCondition
import P.AbcPolynomialMethod.ExplicitFieldCounting.MvPolynomial

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.TowerConstants.ExpCardCondition_3
open MvPolynomial Finset

theorem piFinsetBound {k : ℕ} {P : MvPolynomial (Fin k) ℤ} (hP : P ≠ 0) (T : Finset ℚ)
    (hT : T.Nonempty) :
    #{t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0} * #T ≤ P.totalDegree * #T ^ k := by
  classical
  set Q : MvPolynomial (Fin k) ℚ := map (algebraMap ℤ ℚ) P with hQ
  have hAevalGtElim : Q ≠ 0 := by
    intro h
    apply hP
    apply map_injective (algebraMap ℤ ℚ) (RingHom.injective_int (algebraMap ℤ ℚ))
    rw [← hQ, h, map_zero]
  have hdegImpl : Q.totalDegree ≤ P.totalDegree := Finset.sup_mono (support_map_subset _ _)
  have hfilt : ({t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0} : Finset (Fin k → ℚ)) =
      {t ∈ Fintype.piFinset fun _ : Fin k => T | eval t Q = 0} := by
    refine Finset.filter_congr fun t _ => ?_
    rw [hQ, eval_map, aeval_def]
  rw [hfilt]
  have heightLeFinrank := schwartz_zippel_totalDegree hAevalGtElim T
  have hLtOfLtOfLeIdentity : (0 : ℚ≥0) < #T := by exact_mod_cast hT.card_pos
  have ncardInProof_5 : (0 : ℚ≥0) < (#T : ℚ≥0) ^ k := pow_pos hLtOfLtOfLeIdentity k
  rw [div_le_div_iff₀ ncardInProof_5 hLtOfLtOfLeIdentity] at heightLeFinrank
  have : (#{t ∈ Fintype.piFinset fun _ : Fin k => T | eval t Q = 0} * #T : ℚ≥0) ≤
      (P.totalDegree * #T ^ k : ℚ≥0) :=
    heightLeFinrank.trans (by gcongr)
  exact_mod_cast this

theorem coeffLeSupportCoeff {σ : Type} (P : MvPolynomial σ ℤ) (s : σ →₀ ℕ) :
    (P.coeff s).natAbs ≤ supportCoeff P := by
  unfold supportCoeff
  by_cases h : P.coeff s = 0
  · simp [h]
  · exact Finset.single_le_sum (f := fun s => (P.coeff s).natAbs) (fun _ _ => Nat.zero_le _)
      (MvPolynomial.mem_support_iff.mpr h)

def supportCard (m E : ℕ) (J : ℝ) : ℤ := ⌊Real.exp (E * J / m)⌋

theorem pNeTotalDegree_6 {m E k : ℕ} {J : ℝ} (hm : 0 < m) {t : Fin k → ℚ}
    (h : LogCondition_16 m E J t) :
    ∃ P ∈ CycleTypeRingOfIntegersTheory.Choice.mvPolynomialInProof_530 k E (supportCard m E J), P ≠ 0 ∧ P.totalDegree ≤ E ∧ aeval
        t P = 0 := by
  obtain ⟨X, hX, differentiableOnEqExp, H, hH0, ⟨hdegImpl, hl1Impl⟩, hzeroImpl⟩ := h
  refine ⟨H, CycleTypeRingOfIntegersTheory.Choice.pMemMvPolynomial hdegImpl fun s => ?_, hH0, hdegImpl, hzeroImpl⟩
  have hClosedBallMembership : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hMultiplicityEqBy : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : |H.coeff s| ≤ ((X ^ E : ℕ) : ℤ) := by
    have := (coeffLeSupportCoeff H s).trans hl1Impl
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this
  have hcR : ((|H.coeff s| : ℤ) : ℝ) ≤ (X : ℝ) ^ E := by exact_mod_cast hc
  have hLogEqLogLeLog : Real.log X ≤ J / m := by
    rw [le_div_iff₀ hMultiplicityEqBy]
    linarith
  have hXE : (X : ℝ) ^ E ≤ Real.exp (E * J / m) := by
    calc (X : ℝ) ^ E = Real.exp (E * Real.log X) := by rw [Real.exp_nat_mul, Real.exp_log hClosedBallMembership]
      _ ≤ Real.exp (E * (J / m)) := Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_left hLogEqLogLeLog (Nat.cast_nonneg _))
      _ = Real.exp (E * J / m) := by rw [mul_div_assoc]
  unfold supportCard
  rw [Int.le_floor]
  exact hcR.trans hXE

theorem choiceLeExp {m E k : ℕ} {J : ℝ} (hJImpl : 0 ≤ J) :
    (#(CycleTypeRingOfIntegersTheory.Choice.mvPolynomialInProof_530 k E (supportCard m E J)) : ℝ) ≤
        3 ^ ((E + 1) ^ k) * Real.exp ((E + 1) ^ k * E * J / m) := by
  have hnn : 0 ≤ (E : ℝ) * J / m := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hJImpl)
      (Nat.cast_nonneg _)
  have hH : 1 ≤ Real.exp (E * J / m) := Real.one_le_exp hnn
  have hpowImpl : Real.exp (E * J / m) ^ ((E + 1) ^ k) = Real.exp ((E + 1) ^ k * E * J / m) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hB0 : 0 ≤ supportCard m E J := Int.floor_nonneg.2 (by linarith)
  have hCoeffBound : ((supportCard m E J : ℤ) : ℝ) ≤ Real.exp (E * J / m) := Int.floor_le _
  have hIccEqIco : (#(Icc (-supportCard m E J) (supportCard m E J)) : ℝ) ≤ 3 * Real.exp (E * J / m) := by
    have h1 := Int.card_Icc_of_le (a := -supportCard m E J) (b := supportCard m E J) (by linarith)
    have h2 : (#(Icc (-supportCard m E J) (supportCard m E J)) : ℝ) =
        (((supportCard m E J + 1 - -supportCard m E J : ℤ)) : ℝ) := by
      rw [← h1]; norm_cast
    rw [h2]; push_cast; linarith
  calc (#(CycleTypeRingOfIntegersTheory.Choice.mvPolynomialInProof_530 k E (supportCard m E J)) : ℝ)
      ≤ ((#(Icc (-supportCard m E J) (supportCard m E J)) ^ ((E + 1) ^ k) : ℕ) : ℝ) := by
        exact_mod_cast CycleTypeRingOfIntegersTheory.Choice.mvPolynomialLeIcc k E _
    _ = (#(Icc (-supportCard m E J) (supportCard m E J)) : ℝ) ^ ((E + 1) ^ k) := by push_cast; rfl
    _ ≤ (3 * Real.exp (E * J / m)) ^ ((E + 1) ^ k) := by gcongr
    _ = 3 ^ ((E + 1) ^ k) * Real.exp ((E + 1) ^ k * E * J / m) := by rw [mul_pow, hpowImpl]

theorem choiceLtExp {a k E m : ℕ} {J : ℝ} (ha : 0 < a)
    (hAlgebraMapBound_7 : 4 * a * (E + 2) ^ (k + 1) = m)
    (hJImpl : (m : ℝ) ≤ J) : (#(CycleTypeRingOfIntegersTheory.Choice.mvPolynomialInProof_530 k E (supportCard m E J)) : ℝ) * E <
             Real.exp (J / a) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hLeMaxRightIdentity_5 : (m : ℝ) = 4 * a * ((E : ℝ) + 2) ^ (k + 1) := by rw [← hAlgebraMapBound_7]; push_cast; ring
  have hN1 : (1 : ℝ) ≤ ((E : ℝ) + 2) ^ (k + 1) :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)])
  have hMultiplicityEqBy : (0 : ℝ) < m := by rw [hLeMaxRightIdentity_5]; positivity
  have hJ0Impl : 0 ≤ J := by linarith
  have hL : ((E : ℝ) + 2) ^ (k + 1) ≤ J / (4 * a) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hFinrankEqBy : ((E : ℝ) + 1) ^ k * E ≤ ((E : ℝ) + 2) ^ (k + 1) := by
    rw [pow_succ]
    have h1 : ((E : ℝ) + 1) ^ k ≤ ((E : ℝ) + 2) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    exact mul_le_mul h1 (by linarith) (Nat.cast_nonneg _) (by positivity)
  have hexpImpl : ((E : ℝ) + 1) ^ k * E * J / m ≤ J / (4 * a) := by
    calc ((E : ℝ) + 1) ^ k * E * J / m ≤ ((E : ℝ) + 2) ^ (k + 1) * J / m := by
          rw [div_le_div_iff_of_pos_right hMultiplicityEqBy]
          exact mul_le_mul_of_nonneg_right hFinrankEqBy hJ0Impl
      _ = J / (4 * a) := by
          rw [hLeMaxRightIdentity_5]
          field_simp
  have prodMulDistribHprod := choiceLeExp (m := m) (E := E) (k := k) hJ0Impl
  have hcast : ((((E + 1) ^ k : ℕ)) : ℝ) = ((E : ℝ) + 1) ^ k := by push_cast; ring
  have hMap_3 : (E : ℝ) ≤ 3 ^ E := by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 3)).le
  have hnatImpl : E + (E + 1) ^ k ≤ (E + 2) ^ (k + 1) := by
    have h1 : (E + 1) ^ k ≤ (E + 2) ^ k := Nat.pow_le_pow_left (by omega) k
    have h2 : 1 ≤ (E + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hPowEqExp : (3 : ℝ) ^ (E + (E + 1) ^ k) ≤ Real.exp (2 * ((E : ℝ) + 2) ^ (k + 1)) := by
    calc (3 : ℝ) ^ (E + (E + 1) ^ k) ≤ 3 ^ ((E + 2) ^ (k + 1)) :=
          pow_le_pow_right₀ (by norm_num) hnatImpl
      _ ≤ Real.exp 2 ^ ((E + 2) ^ (k + 1)) := pow_le_pow_left₀ (by norm_num) h3 _
      _ = Real.exp (2 * ((E : ℝ) + 2) ^ (k + 1)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
  have cardBaseChange : 4 * (J / (4 * a)) = J / a := by field_simp
  calc (#(CycleTypeRingOfIntegersTheory.Choice.mvPolynomialInProof_530 k E (supportCard m E J)) : ℝ) * E
      ≤ (3 ^ ((E + 1) ^ k) * Real.exp ((E + 1) ^ k * E * J / m)) * 3 ^ E :=
        mul_le_mul prodMulDistribHprod hMap_3 (Nat.cast_nonneg _) (by positivity)
    _ = 3 ^ (E + (E + 1) ^ k) * Real.exp ((E + 1) ^ k * E * J / m) := by rw [pow_add]; ring
    _ ≤ Real.exp (2 * ((E : ℝ) + 2) ^ (k + 1)) * Real.exp (J / (4 * a)) := by
        refine mul_le_mul hPowEqExp (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Real.exp_pos _).le
        exact_mod_cast hexpImpl
    _ = Real.exp (2 * ((E : ℝ) + 2) ^ (k + 1) + J / (4 * a)) := by rw [Real.exp_add]
    _ < Real.exp (J / a) := by
        rw [Real.exp_lt_exp, ← cardBaseChange]
        linarith

theorem mvPolynomialIdentity_10 {a k E m : ℕ} {J : ℝ} {T : Finset ℚ} (ha : 0 < a)
    (hAlgebraMapBound_7 : 4 * a * (E + 2) ^ (k + 1) = m)
    (hJImpl : (m : ℝ) ≤ J) (hT : Real.exp (J / a) ≤ #T) :
    ∃ t : Fin k → ℚ, (∀ j, t j ∈ T) ∧ ¬ LogCondition_16 m E J t := by
  classical
  have hm0 : 0 < m := by rw [← hAlgebraMapBound_7]; positivity
  let Qs : Finset (MvPolynomial (Fin k) ℤ) :=
    (CycleTypeRingOfIntegersTheory.Choice.mvPolynomialInProof_530 k E (supportCard m E J)).filter
        fun P => P ≠ 0 ∧ P.totalDegree ≤ E
  let notInPrime : Finset (Fin k → ℚ) := Qs.biUnion fun P =>
      {t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0}
  have hLtOfLtOfLeIdentity : 0 < #T := by
    have : (0 : ℝ) < #T := lt_of_lt_of_le (Real.exp_pos _) hT
    exact_mod_cast this
  have hTne : T.Nonempty := card_pos.1 hLtOfLtOfLeIdentity
  have hmainImpl := (choiceLtExp ha hAlgebraMapBound_7 hJImpl).trans_le hT
  have hnatImpl : #(CycleTypeRingOfIntegersTheory.Choice.mvPolynomialInProof_530 k E (supportCard m E J)) * E < #T :=
      by exact_mod_cast hmainImpl
  have hBad : #notInPrime * #T ≤ #(CycleTypeRingOfIntegersTheory.Choice.mvPolynomialInProof_530 k E (supportCard m E J)) * E * #T ^ k :=
      by
    calc #notInPrime * #T ≤ (∑ P ∈ Qs, #{t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0}) * #T :=
          Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ P ∈ Qs, #{t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0} * #T := sum_mul _ _ _
      _ ≤ ∑ P ∈ Qs, E * #T ^ k := sum_le_sum fun P hP => by
          obtain ⟨-, h0, hd⟩ := mem_filter.1 hP
          exact (piFinsetBound h0 T hTne).trans (Nat.mul_le_mul_right _ hd)
      _ = #Qs * (E * #T ^ k) := by rw [sum_const, smul_eq_mul]
      _ ≤ #(CycleTypeRingOfIntegersTheory.Choice.mvPolynomialInProof_530 k E (supportCard m E J)) * (E * #T ^ k) :=
          Nat.mul_le_mul_right _ (card_filter_le _ _)
      _ = #(CycleTypeRingOfIntegersTheory.Choice.mvPolynomialInProof_530 k E (supportCard m E J)) * E * #T ^ k := by ring
  have ncardInProof_5 : 0 < #T ^ k := pow_pos hLtOfLtOfLeIdentity k
  have hlt : #notInPrime < #T ^ k := by
    by_contra hc
    rw [not_lt] at hc
    have h1 : #T ^ k * #T ≤ #notInPrime * #T := Nat.mul_le_mul_right _ hc
    have h2 : #(CycleTypeRingOfIntegersTheory.Choice.mvPolynomialInProof_530 k E (supportCard m E J)) * E * #T ^ k < #T * #T ^
        k :=
        Nat.mul_lt_mul_of_pos_right hnatImpl ncardInProof_5
    nlinarith
  obtain ⟨t, ht, htBImpl⟩ := exists_mem_notMem_of_card_lt_card (s := notInPrime)
      (t := Fintype.piFinset fun _ : Fin k => T)
    (by rw [Fintype.card_piFinset_const]; exact hlt)
  refine ⟨t, fun j => Fintype.mem_piFinset.1 ht j, fun h => htBImpl ?_⟩
  obtain ⟨P, hChoice, hP0, hNatDegreeLeN, hPz⟩ := pNeTotalDegree_6 hm0 h
  exact mem_biUnion.2 ⟨P, mem_filter.2 ⟨hChoice, hP0, hNatDegreeLeN⟩, mem_filter.2 ⟨ht, hPz⟩⟩

end ExplicitBounds.CountingFieldsBounds.TowerConstants.ExpCardCondition_3

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants

theorem explicitBoundsCountingFieldsBounds_4 : ExpCardCondition_3 := by
  intro a k E J T ha hJImpl hT
  exact ExpCardCondition_3.mvPolynomialIdentity_10 ha rfl hJImpl hT

end ExplicitBounds.CountingFieldsBounds.TowerConstants

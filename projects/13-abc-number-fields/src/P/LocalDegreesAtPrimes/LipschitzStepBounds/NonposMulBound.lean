import P.LocalDegreesAtPrimes.LipschitzStepBounds.SublatticeSubCondition2

section

open scoped NNReal BigOperators

noncomputable section

namespace Arithmetic.E.BoundCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules RadialMetricAction RealValuedLattice

theorem hUSup : SubDegCondition := by
  intro A d U U' hU hU'
  have sup := d.degBoundInProof hU hU'
  rw [Fintype.card_unit, Nat.cast_one] at sup
  have h0 : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ U U' :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hs := d.nonpos _ (ArithmeticGaussianGeometry.submoduleSystemSup hU hU')
  have hi := d.nonpos _ (ArithmeticGaussianGeometry.submoduleSystemInf hU hU')
  unfold primesLog_3
  exact ⟨h0, by linarith, by linarith, by linarith⟩

theorem atomDeg : StabSubringCondition := by
  intro hI A d α f D x hx
  induction x with
  | atom a =>
    obtain ⟨expInProof_15, ha⟩ := hx
    refine ⟨expInProof_15, ?_⟩
    change -d.deg (f a) + 4 ≤ ((1 : ℕ) : ℝ) * (D + 4)
    rw [Nat.cast_one, one_mul]
    linarith
  | sup y z ih ih' =>
    obtain ⟨wyImpl, valueEqZero_14⟩ := ih hx.1
    obtain ⟨wz, totalDegreeEqElim⟩ := ih' hx.2
    obtain ⟨-, -, h, -⟩ := hI A d _ _ wyImpl wz
    refine ⟨ArithmeticGaussianGeometry.submoduleSystemSup wyImpl wz, ?_⟩
    change -d.deg (y.eval f ⊔ z.eval f) + 4 ≤ ((submoduleInProof_177 y + submoduleInProof_177 z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith
  | inf y z ih ih' =>
    obtain ⟨wyImpl, valueEqZero_14⟩ := ih hx.1
    obtain ⟨wz, totalDegreeEqElim⟩ := ih' hx.2
    obtain ⟨-, -, -, h⟩ := hI A d _ _ wyImpl wz
    refine ⟨ArithmeticGaussianGeometry.submoduleSystemInf wyImpl wz, ?_⟩
    change -d.deg (y.eval f ⊓ z.eval f) + 4 ≤ ((submoduleInProof_177 y + submoduleInProof_177 z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith

private theorem logBound_65 (P : Nat.Primes) : Real.log 2 ≤ Real.log (P : ℕ) :=
  Real.log_le_log two_pos (by exact_mod_cast P.2.two_le)

private theorem logBound_195 {f : Nat.Primes → ℝ} {η : ℝ} (hη : 0 < η) (P : Nat.Primes)
    (h : η < f P) :
    η * Real.log 2 ≤ Real.log (P : ℕ) * f P := by
  rw [mul_comm η]
  exact mul_le_mul (logBound_65 P) h.le hη.le ((Real.log_pos one_lt_two).le.trans (logBound_65 P))

theorem logMulPos_2 : lieInProof := by
  intro f X η hf hs hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  have ev := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hc)
  have hfin : {P : Nat.Primes | η < f P}.Finite :=
    (Filter.eventually_cofinite.1 ev).subset fun P hP => not_lt.2 (logBound_195 hη P hP)
  refine ⟨hfin.toFinset, ?_, fun P hP => ?_⟩
  · rw [le_div_iff₀ hc]
    calc (hfin.toFinset.card : ℝ) * (η * Real.log 2) = ∑ P ∈ hfin.toFinset, η * Real.log 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ P ∈ hfin.toFinset, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum fun P hP => logBound_195 hη P (hfin.mem_toFinset.1 hP)
      _ ≤ ∑' P : Nat.Primes, Real.log (P : ℕ) * f P :=
          hs.sum_le_tsum _ fun P _ => mul_nonneg
              ((Real.log_pos one_lt_two).le.trans (logBound_65 P)) (hf P)
      _ ≤ X := hX
  · by_contra h
    exact hP (hfin.mem_toFinset.2 (not_le.1 h))

theorem logMulPos : PrimesLogCondition := by
  classical
  intro s f X η hf hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  refine ⟨s.filter fun P => η < f P, Finset.filter_subset _ _, ?_, fun P hPs hP => ?_⟩
  · rw [le_div_iff₀ hc]
    calc ((s.filter fun P => η < f P).card : ℝ) * (η * Real.log 2)
          = ∑ P ∈ s.filter fun P => η < f P, η * Real.log 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ P ∈ s.filter fun P => η < f P, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum fun P hP => logBound_195 hη P (Finset.mem_filter.1 hP).2
      _ ≤ ∑ P ∈ s, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P hP _ =>
            mul_nonneg ((Real.log_pos one_lt_two).le.trans (logBound_65 P)) (hf P hP)
      _ ≤ X := hX
  · by_contra h
    exact hP (Finset.mem_filter.2 ⟨hPs, not_le.1 h⟩)

private theorem submoduleForAllData {α : Type} {q : α → Prop} : ∀ {x : submoduleInProof_6 α}, x.ForAllDataInProof q → ∃ a, q a
  | .atom a, h => ⟨a, h⟩
  | .sup x _, h => submoduleForAllData (x := x) h.1
  | .inf x _, h => submoduleForAllData (x := x) h.1

private theorem mulBoundInProof_251 (lieInProof_141 : lieInProof) (hI : SubDegCondition) (hW : uniformPointsIffValuationSubring) (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A)
    {α : Type}
    (f : α → A.M.Sub Unit) (D η N : ℝ) (hη : 0 < η) (hD : 0 ≤ D + 4) (x : submoduleInProof_6 α)
    (hx : x.ForAllDataInProof (fun a => A.IsStepGenerated (f a) ∧ -D ≤ d.deg (f a))) (hN : (submoduleInProof_177 x : ℝ) ≤ N) :
    ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤
        ((submoduleInProof_177 x : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → submoduleInProof_191 A P f x ≤ ((submoduleInProof_177 x : ℝ) - 1) * η := by
  classical
  induction x with
  | atom a =>
    refine ⟨∅, ?_, fun P _ => ?_⟩
    · change ((∅ : Finset Nat.Primes).card : ℝ) ≤ (((1 : ℕ) : ℝ) - 1) * _
      simp
    · change (0 : ℝ) ≤ (((1 : ℕ) : ℝ) - 1) * η
      simp
  | sup y z ih ih' =>
    have en : ((submoduleInProof_177 (submoduleInProof_6.sup y z) : ℕ) : ℝ) = submoduleInProof_177 y + submoduleInProof_177 z := by
      change ((submoduleInProof_177 y + submoduleInProof_177 z : ℕ) : ℝ) = _
      push_cast; rfl
    have hN' : (submoduleInProof_177 y : ℝ) + submoduleInProof_177 z ≤ N := en ▸ hN
    have hCastNonnegIdentity_29 : (0 : ℝ) ≤ submoduleInProof_177 y := Nat.cast_nonneg _
    have neIffSubring : (0 : ℝ) ≤ submoduleInProof_177 z := Nat.cast_nonneg _
    obtain ⟨hIh, hBy, hy⟩ := ih hx.1 (by linarith)
    obtain ⟨BoundedDegreeCondition_3, hunitInProof_5, hz⟩ := ih' hx.2 (by linarith)
    obtain ⟨wyImpl, valueEqZero_14⟩ := hW A d α f D y hx.1
    obtain ⟨wz, totalDegreeEqElim⟩ := hW A d α f D z hx.2
    obtain ⟨-, hi, -, -⟩ := hI A d _ _ wyImpl wz
    unfold primesLog_3 at hi
    have transcendentalZMod : ((submoduleInProof_177 y : ℝ) + submoduleInProof_177 z) * (D + 4) ≤ N * (D + 4) := mul_le_mul_of_nonneg_right hN' hD
    obtain ⟨EffectiveFormInjectiveCondition, isOpenInProof_33, ho⟩ := lieInProof_141 (fun P => A.localJoinDefect P (y.eval f) (z.eval f)) (4 + N * (D + 4)) η
      (fun P => ENNReal.toReal_nonneg) (AddNeTopToRealLeAddTheory.summableGtLog_3 d wyImpl wz) (by
        show ∑' P : Nat.Primes, Real.log (P : ℕ) * A.localJoinDefect P (y.eval f) (z.eval f) ≤ _
        linarith) hη
    refine ⟨hIh ∪ BoundedDegreeCondition_3 ∪ EffectiveFormInjectiveCondition, ?_, fun P hP => ?_⟩
    · have c1 := Finset.card_union_le (hIh ∪ BoundedDegreeCondition_3) EffectiveFormInjectiveCondition
      have c2 := Finset.card_union_le hIh BoundedDegreeCondition_3
      have hc : ((hIh ∪ BoundedDegreeCondition_3 ∪ EffectiveFormInjectiveCondition).card : ℝ) ≤ hIh.card + BoundedDegreeCondition_3.card + EffectiveFormInjectiveCondition.card := by
        exact_mod_cast c1.trans (Nat.add_le_add_right c2 _)
      rw [en]
      linarith
    · simp only [Finset.mem_union, not_or] at hP
      have e1 := hy P hP.1.1
      have e2 := hz P hP.1.2
      have e3Impl : A.localJoinDefect P (y.eval f) (z.eval f) ≤ η := ho P hP.2
      change submoduleInProof_191 A P f y + submoduleInProof_191 A P f z + A.localJoinDefect P (y.eval f) (z.eval f) ≤ _
      rw [en]
      linarith
  | inf y z ih ih' =>
    have en : ((submoduleInProof_177 (submoduleInProof_6.inf y z) : ℕ) : ℝ) = submoduleInProof_177 y + submoduleInProof_177 z := by
      change ((submoduleInProof_177 y + submoduleInProof_177 z : ℕ) : ℝ) = _
      push_cast; rfl
    have hN' : (submoduleInProof_177 y : ℝ) + submoduleInProof_177 z ≤ N := en ▸ hN
    have hCastNonnegIdentity_29 : (0 : ℝ) ≤ submoduleInProof_177 y := Nat.cast_nonneg _
    have neIffSubring : (0 : ℝ) ≤ submoduleInProof_177 z := Nat.cast_nonneg _
    obtain ⟨hIh, hBy, hy⟩ := ih hx.1 (by linarith)
    obtain ⟨BoundedDegreeCondition_3, hunitInProof_5, hz⟩ := ih' hx.2 (by linarith)
    obtain ⟨wyImpl, valueEqZero_14⟩ := hW A d α f D y hx.1
    obtain ⟨wz, totalDegreeEqElim⟩ := hW A d α f D z hx.2
    obtain ⟨-, hi, -, -⟩ := hI A d _ _ wyImpl wz
    unfold primesLog_3 at hi
    have transcendentalZMod : ((submoduleInProof_177 y : ℝ) + submoduleInProof_177 z) * (D + 4) ≤ N * (D + 4) := mul_le_mul_of_nonneg_right hN' hD
    obtain ⟨EffectiveFormInjectiveCondition, isOpenInProof_33, ho⟩ := lieInProof_141 (fun P => A.localJoinDefect P (y.eval f) (z.eval f)) (4 + N * (D + 4)) η
      (fun P => ENNReal.toReal_nonneg) (AddNeTopToRealLeAddTheory.summableGtLog_3 d wyImpl wz) (by
        show ∑' P : Nat.Primes, Real.log (P : ℕ) * A.localJoinDefect P (y.eval f) (z.eval f) ≤ _
        linarith) hη
    refine ⟨hIh ∪ BoundedDegreeCondition_3 ∪ EffectiveFormInjectiveCondition, ?_, fun P hP => ?_⟩
    · have c1 := Finset.card_union_le (hIh ∪ BoundedDegreeCondition_3) EffectiveFormInjectiveCondition
      have c2 := Finset.card_union_le hIh BoundedDegreeCondition_3
      have hc : ((hIh ∪ BoundedDegreeCondition_3 ∪ EffectiveFormInjectiveCondition).card : ℝ) ≤ hIh.card + BoundedDegreeCondition_3.card + EffectiveFormInjectiveCondition.card := by
        exact_mod_cast c1.trans (Nat.add_le_add_right c2 _)
      rw [en]
      linarith
    · simp only [Finset.mem_union, not_or] at hP
      have e1 := hy P hP.1.1
      have e2 := hz P hP.1.2
      have e3Impl : A.localJoinDefect P (y.eval f) (z.eval f) ≤ η := ho P hP.2
      change submoduleInProof_191 A P f y + submoduleInProof_191 A P f z + A.localJoinDefect P (y.eval f) (z.eval f) ≤ _
      rw [en]
      linarith

theorem nonposMulBound : LieSubringCondition := by
  intro lieInProof_141 hI hW A d α f D η x hx hη
  obtain ⟨a, expInProof_15, ha⟩ := submoduleForAllData hx
  have hD : 0 ≤ D := by linarith [d.nonpos _ expInProof_15]
  obtain ⟨B, hB, hP⟩ := mulBoundInProof_251 lieInProof_141 hI hW A d f D η (submoduleInProof_177 x) hη (by linarith) x hx le_rfl
  have hn : (0 : ℝ) ≤ submoduleInProof_177 x := Nat.cast_nonneg _
  have hK : 0 ≤ (4 + (submoduleInProof_177 x : ℝ) * (D + 4)) / (η * Real.log 2) :=
    div_nonneg (add_nonneg (by norm_num) (mul_nonneg hn (by linarith)))
      (mul_pos hη (Real.log_pos one_lt_two)).le
  refine ⟨B, ?_, fun P h => (hP P h).trans (by linarith)⟩
  rw [mul_div_assoc]
  linarith

end Arithmetic.E.BoundCondition

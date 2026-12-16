module

public import P.GaussianGeometryEstimates.Ultralimits.SupIdentityBoxEq
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.MulLeLog
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.Ultralimits.InfLeSupIsModularLatticeTheory
open RadialMetricAction

section Order
variable {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] {r : ℕ} {Y Z : ℤ → L}

private theorem iocIdentity_20 (hY : NumberFieldFinrankCondition_10.AntiAntitoneTopInfLeOfRightLeData r Y) (hZImpl : NumberFieldFinrankCondition_10.AntiAntitoneTopInfLeOfRightLeData r Z)
    (h0 : Y (-r) = Z (-r)) (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (NumberFieldFinrankCondition_10.conv r Y Z i) =
      ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) := by
  let P : L → Prop := fun a => a = ⊥ ∨ ∃ j, a = Y j ∨ a = Z j
  have cmp : ∀ a b, P a → P b → a ≤ b ∨ b ≤ a := by
    rintro a b (rfl | ⟨i, rfl | rfl⟩) (rfl | ⟨j, rfl | rfl⟩)
    all_goals first
      | exact Or.inl bot_le | exact Or.inr bot_le | exact hc i j | exact (hc j i).symm
      | exact ((le_total i j).imp (hY.anti ·) (hY.anti ·)).symm
      | exact ((le_total i j).imp (hZImpl.anti ·) (hZImpl.anti ·)).symm
  obtain ⟨q, hq⟩ : ∃ q : ℕ, 2 * r ≤ 2 ^ q := ⟨2 * r, Nat.lt_two_pow_self.le⟩
  have key (χ : L → ℝ) (h₀ : χ ⊥ = 0) := NumberFieldFinrankCondition_10.iocBound hY hZImpl hq h0 P
    (fun j => ⟨.inr ⟨j, .inl rfl⟩, .inr ⟨j, .inr rfl⟩⟩)
    (fun a b ha hb => (cmp a b ha hb).elim (fun h => (sup_eq_right.2 h).symm ▸ hb)
      fun h => (sup_eq_left.2 h).symm ▸ ha)
    (fun a b ha hb => (cmp a b ha hb).elim (fun h => (inf_eq_left.2 h).symm ▸ ha)
      fun h => (inf_eq_right.2 h).symm ▸ hb)
    χ h₀ 0 fun a b ha hb => by
      rcases cmp a b ha hb with h | h
      · rw [sup_eq_right.2 h, inf_eq_left.2 h]; linarith
      · rw [sup_eq_left.2 h, inf_eq_right.2 h]; linarith
  have h₁ := key (-χ ·) (by simp [h₀])
  simp only [mul_zero, sub_zero, ← neg_add, Finset.sum_neg_distrib, neg_le_neg_iff] at h₁
  exact le_antisymm h₁ (by simpa using key χ h₀)

end Order

section OnePointZModCondition
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {y y' : M.F} {ρ ρ' : ℕ}

private theorem iocIdentity_25 (f : ℤ → ℝ) {a b c : ℤ} (h₁ : a ≤ b) (h₂ : b ≤ c) :
    ∑ i ∈ Finset.Ioc a b, f i + ∑ i ∈ Finset.Ioc b c, f i = ∑ i ∈ Finset.Ioc a c, f i := by
  rw [← Finset.sum_union (Finset.disjoint_left.2 fun i hi hi' => by
    simp only [Finset.mem_Ioc] at hi hi'; omega)]
  congr 1; ext i; simp only [Finset.mem_union, Finset.mem_Ioc]; omega

private theorem stepEqTop_9 (h : BinaryForms.IsIntegerStepWithin y ρ) {i : ℤ} (hi : i ≤ -(ρ : ℤ)) : y.step i = ⊤ := by
  have le := y.anti (show (i : ℝ) ≤ -(ρ : ℝ) by exact_mod_cast hi)
  rw [h.2.1] at le
  exact top_unique le

private theorem stepEqBot_19 (h : BinaryForms.IsIntegerStepWithin y ρ) {i : ℤ} (hi : (ρ : ℤ) < i) : y.step i = ⊥ := by
  have le := y.anti (show (ρ : ℝ) + 1 ≤ i by exact_mod_cast Int.add_one_le_iff.2 hi)
  rw [h.2.2] at le
  exact le_bot_iff.1 le

private theorem iocIdentity_21 (h : BinaryForms.IsIntegerStepWithin y ρ) (φ : M.Sub Unit → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ), φ (y.step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + k * (φ ⊤ + φ ⊥) := by
  have e1 := iocIdentity_25 (fun i : ℤ => φ (y.step i))
    (show -((ρ + k : ℕ) : ℤ) ≤ -(ρ : ℤ) by omega) (show -(ρ : ℤ) ≤ ρ by omega)
  have e2 := iocIdentity_25 (fun i : ℤ => φ (y.step i))
    (show -((ρ + k : ℕ) : ℤ) ≤ ρ by omega) (show (ρ : ℤ) ≤ (ρ + k : ℕ) by omega)
  have t1 : ∑ i ∈ Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (-(ρ : ℤ)), φ (y.step i) = k * φ ⊤ := by
    rw [Finset.sum_congr rfl fun i hi => by rw [stepEqTop_9 h (Finset.mem_Ioc.1 hi).2],
      Finset.sum_const,
      Int.card_Ioc, nsmul_eq_mul, show (-(ρ : ℤ) - -((ρ + k : ℕ) : ℤ)).toNat = k by omega]
  have t2 : ∑ i ∈ Finset.Ioc (ρ : ℤ) (ρ + k : ℕ), φ (y.step i) = k * φ ⊥ := by
    rw [Finset.sum_congr rfl fun i hi => by rw [stepEqBot_19 h (Finset.mem_Ioc.1 hi).1],
      Finset.sum_const,
      Int.card_Ioc, nsmul_eq_mul, show (((ρ + k : ℕ) : ℤ) - ρ).toNat = k by omega]
  linarith

private theorem stepEqConv_2 (h : BinaryForms.IsIntegerStepWithin y ρ) (h' : BinaryForms.IsIntegerStepWithin y' ρ') (c : ℝ) :
    (y ⊞₂ y').step c =
      NumberFieldFinrankCondition_10.conv (ρ + ρ') (fun j : ℤ => y.step j) (fun j : ℤ => y'.step j) ⌈c⌉ := by
  have hy : StepLogCondition y 1 ((ρ + ρ' : ℕ) : ℝ) := supportMonomialIff.2 (h.lamInProof_2 (Nat.le_add_right ρ ρ'))
  have hy' : StepLogCondition y' 1 ((ρ + ρ' : ℕ) : ℝ) := supportMonomialIff.2 (h'.lamInProof_2 (Nat.le_add_left ρ' ρ))
  rw [StepLogCondition.stepEqConv one_pos hy hy' c]
  simp only [div_one, mul_one, Nat.floor_natCast]

private theorem supportMonomial_23 (h : BinaryForms.IsIntegerStepWithin y ρ) (h' : BinaryForms.IsIntegerStepWithin y' ρ') :
    BinaryForms.IsIntegerStepWithin (y ⊞₂ y') (ρ + ρ') := by
  refine ⟨fun a => by rw [stepEqConv_2 h h', stepEqConv_2 h h', Int.ceil_intCast], ?_, ?_⟩
  · have le := L2Filtration.stepBoundInProof_6 y y' (-(ρ : ℝ)) (-(ρ' : ℝ))
    rw [h.2.1, h'.2.1, top_inf_eq,
      show -(ρ : ℝ) + -(ρ' : ℝ) = -((ρ + ρ' : ℕ) : ℝ) by push_cast; ring] at le
    exact top_unique le
  · rw [stepEqConv_2 h h', show ((ρ + ρ' : ℕ) : ℝ) + 1 = ((ρ + ρ' + 1 : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    refine le_bot_iff.1 (Finset.sup_le fun j _ => ?_)
    dsimp only
    rcases le_or_gt j ρ with hj | hj
    · rw [stepEqBot_19 h' (show (ρ' : ℤ) < ρ + ρ' + 1 - j by omega)]; exact inf_le_right
    · rw [stepEqBot_19 h hj]; exact inf_le_left

theorem iocIdentity_11 (h : BinaryForms.IsIntegerStepWithin y ρ) (h' : BinaryForms.IsIntegerStepWithin y' ρ') (hc : StepCondition_4 y y')
    (φ : M.Sub Unit → ℝ) :
    ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂ y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) +
        ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) := by
  obtain ⟨r, hr⟩ : ∃ r, r = ρ + ρ' := ⟨_, rfl⟩
  rw [← hr]
  have hb : BinaryForms.IsIntegerStepWithin (y ⊞₂ y') r := hr ▸ supportMonomial_23 h h'
  have hconv : ∀ x : ℤ,
      NumberFieldFinrankCondition_10.conv r (fun j : ℤ => y.step j) (fun j : ℤ => y'.step j) x = (y ⊞₂ y').step x :=
    fun x => by rw [hr, stepEqConv_2 h h', Int.ceil_intCast]
  have hy := (StepLogCondition.stepEqTop_3 one_pos (supportMonomialIff.2 (h.lamInProof_2 (Nat.le_add_right ρ ρ'))) (r := r)
    (by rw [div_one, Nat.floor_natCast, hr])).1
  have hy' := (StepLogCondition.stepEqTop_3 one_pos (supportMonomialIff.2 (h'.lamInProof_2 (Nat.le_add_left ρ' ρ))) (r := r)
    (by rw [div_one, Nat.floor_natCast, hr])).1
  simp only [mul_one] at hy hy'
  have h0 : y.step ((-(r : ℤ) : ℤ) : ℝ) = y'.step ((-(r : ℤ) : ℤ) : ℝ) := by
    rw [stepEqTop_9 (h.lamInProof_2 (hr ▸ Nat.le_add_right ρ ρ')) le_rfl,
      stepEqTop_9 (h'.lamInProof_2 (hr ▸ Nat.le_add_left ρ' ρ)) le_rfl]
  have main := iocIdentity_20 hy hy' h0 (fun i j => hc i j) (fun S => φ S - φ ⊥) (sub_self _)
  simp only [hconv, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Int.card_Ioc, nsmul_eq_mul] at main
  have a1 := iocIdentity_21 hb φ r
  have a2 := iocIdentity_21 h φ ρ'
  have a3 := iocIdentity_21 h' φ ρ
  rw [← hr] at a2
  rw [show ρ' + ρ = r by omega] at a3
  have hrR : (r : ℝ) = ρ + ρ' := by rw [hr]; push_cast; ring
  rw [show -((r + r : ℕ) : ℤ) = -(2 * r : ℤ) by push_cast; ring,
    show ((r + r : ℕ) : ℤ) = 2 * r by push_cast; ring] at a1
  rw [show (2 * (r : ℤ) - -(2 * r)).toNat = 4 * r by omega,
    show ((r : ℤ) - -r).toNat = 2 * r by omega] at main
  push_cast at main
  linear_combination -a1 + main + a2 + a3 - (φ ⊤ + φ ⊥) * hrR

theorem ceilNonposCastOne (U : M.Sub Unit) : BinaryForms.IsIntegerStepWithin (L2Filtration.ofLatticeElement U : M.F) 1 := by
  refine ⟨fun a => ?_, L2Filtration.stepEqTop U (by norm_num),
    L2Filtration.stepEqBot_3 U (by norm_num)⟩
  have h0 : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [Int.cast_nonpos, Int.ceil_nonpos]
  have h1 : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by
    rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, Int.cast_le, Int.ceil_le]
  simp only [L2Filtration.stepEqBot_2, h0, h1]

end OnePointZModCondition

section BoundCondition
variable {L : Type*} [CompleteRankLattice L] {y y' w w' : L2Filtration L}

def StepCondition_5 (w y : L2Filtration L) : Prop := ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨ ∃ b, w.step a = y.step b

theorem StepCondition_5.stepCondition_7 (h : StepCondition_5 w y) (h' : StepCondition_5 w' y') (hc : StepCondition_4 y y') : StepCondition_4 w w' := by
  intro a b
  rcases h a with ha | ha | ⟨c, hca⟩
  · exact Or.inr (by rw [ha]; exact le_top)
  · exact Or.inl (by rw [ha]; exact bot_le)
  rcases h' b with hb | hb | ⟨e, getDInProof_2⟩
  · exact Or.inl (by rw [hb]; exact le_top)
  · exact Or.inr (by rw [hb]; exact bot_le)
  · rw [hca, getDInProof_2]; exact hc c e

theorem StepCondition_5.natAbsInProof (h : StepCondition_5 w y) (c : ℝ) : StepCondition_5 (w.shift c) y := fun a => by
  rw [L2Filtration.natAbsEqStep]; exact h (a - c)

theorem stepCondition_21 (y : L2Filtration L) (a : ℝ≥0) : StepCondition_5 (y.truncate a) y := fun b => by
  rw [L2Filtration.stepIdentity]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨b, rfl⟩)
  · exact Or.inr (Or.inl rfl)

theorem stepCondition_11 (y : L2Filtration L) (t : ℝ≥0) : StepCondition_5 (t • y) y := fun b => by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [RadialMetricAction.zero_smul', L2Filtration.stepEqBot]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨b / t, L2Filtration.stepBoundInProof ht y b⟩)

theorem stepCondition_14 {U U' : L} (h : U' ≤ U) : StepCondition_4 (L2Filtration.ofLatticeElement U) (L2Filtration.ofLatticeElement U') := by
  intro a b
  simp only [L2Filtration.stepEqBot_2]
  split_ifs <;> simp [h]

end BoundCondition

section HyperbolicUniformPointsCondition
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {y y' : A.M.F} {ρ ρ' : ℕ}

private theorem iocIdentity_5 (h : BinaryForms.IsIntegerStepWithin y ρ) :
    d.D y = -∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, d.deg (y.step i) := by
  rw [ArakelovDegree.D,
    (supportMonomialIff.2 h).stepEqIoc one_pos d.deg d.degEqZero d.degEqZero_2 (r := ρ) (by simp)]
  simp

theorem addBound_47 (xEqZero : A.IsFiniteStepGenerated y) (closeInProof : A.IsFiniteStepGenerated y') (h : BinaryForms.IsIntegerStepWithin y ρ) (h' : BinaryForms.IsIntegerStepWithin y' ρ')
    (hc : StepCondition_4 y y') :
    d.D (y ⊞₂ y') = d.D y + d.D y' := by
  rw [iocIdentity_5 d (supportMonomial_23 h h'), iocIdentity_5 d h, iocIdentity_5 d h', iocIdentity_11 h h' hc d.deg]
  ring

theorem logBoundIdentity_4 (h : BinaryForms.IsIntegerStepWithin y ρ) (h' : BinaryForms.IsIntegerStepWithin y' ρ') (hc : StepCondition_4 y y') (z : A.M.F) (r : ℕ)
    (t : ℚ) :
    d.logBound_16 (y ⊞₂ y') z (ρ + ρ') r t = d.logBound_16 y z ρ r t + d.logBound_16 y' z ρ' r t := by
  simp only [ArakelovDegree.logBound_16]
  exact iocIdentity_11 h h' hc fun S =>
    d.supportGtLog (ArithmeticGaussianGeometry.subInProof_37 z r) (matrixInProof_110 t r) S - FiniteMassSubmoduleSystem.rank S * (z.firstMoment * Real.log |(t : ℝ)|)

theorem scalarColumnImageIdentity_10 (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.scalarColumnImage ℓ (L2Filtration.ofLatticeElement U) (L2Filtration.ofLatticeElement U') = A.localJoinDefect ℓ U U' := by
  have hU : StepLogCondition (L2Filtration.ofLatticeElement U : A.M.F) 1 ((1 : ℕ) : ℝ) := supportMonomialIff.2 (ceilNonposCastOne U)
  have hU' : StepLogCondition (L2Filtration.ofLatticeElement U' : A.M.F) 1 ((1 : ℕ) : ℝ) := supportMonomialIff.2 (ceilNonposCastOne U')
  rw [ArithmeticGaussianGeometry.scalarColumnImageEqIoc ℓ one_pos hU hU']
  simp only [StepLogCondition.stepEqIcc one_pos hU hU']
  simp only [Nat.cast_one, div_one, Nat.floor_one, mul_one, one_mul]
  rw [show Finset.Ioc (-2 : ℤ) 2 = {-1, 0, 1, 2} by decide,
    show Finset.Icc (-(1 : ℤ)) 1 = {-1, 0, 1} by decide]
  have r1 : (A.pl ℓ).T.rel (A.realize ℓ (⊤ : A.M.Sub Unit)) (A.realize ℓ ⊤ ⊔ A.realize ℓ U) = 0 :=
    (A.pl ℓ).T.rel_eq_zero_of_le le_sup_left
  have r2 :
      (A.pl ℓ).T.rel (A.realize ℓ (⊤ : A.M.Sub Unit)) (A.realize ℓ U' ⊔ (A.realize ℓ ⊤ ⊔ A.realize ℓ U)) = 0 :=
    (A.pl ℓ).T.rel_eq_zero_of_le (le_sup_left.trans le_sup_right)
  have addBound : ∀ S : A.M.Sub Unit, (A.pl ℓ).T.rel (A.realize ℓ S) (A.realize ℓ S) = 0 := fun S =>
    (A.pl ℓ).T.rel_eq_zero_of_le le_rfl
  simp [L2Filtration.stepEqBot_2]
  rw [r1, r2, ite_eq_left (by norm_num), ArithmeticGaussianGeometry.subEqBot, bot_sup_eq, bot_sup_eq, addBound, sup_comm U' U,
    sup_comm (A.realize ℓ U') (A.realize ℓ U)]
  simp [ArithmeticGaussianGeometry.localJoinDefect]

theorem primesLogEqDeg {U U' : A.M.Sub Unit} (h : A.IsStepGenerated U) (h' : A.IsStepGenerated U') (t : ℝ≥0) (c c' : ℝ) :
    d.primesLog ((t • L2Filtration.ofLatticeElement U).shift c) ((t • L2Filtration.ofLatticeElement U').shift c') =
      t * (d.deg (U ⊔ U') + d.deg (U ⊓ U') -
      d.deg U - d.deg U' - ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ U U') := by
  have prodMulDistribHprod : (t • L2Filtration.ofLatticeElement U).shift c ⊞₂ (t • L2Filtration.ofLatticeElement U').shift c' =
      (t • (L2Filtration.ofLatticeElement (U ⊔ U') ⊞₂ L2Filtration.ofLatticeElement (U ⊓ U'))).shift (c' + c) := by
    rw [L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq (t • L2Filtration.ofLatticeElement U) ((t • L2Filtration.ofLatticeElement U').shift c'),
      L2Filtration.natAbsIdentity_2, L2Filtration.natAbsIdentity, RadialMetricAction.boxMidIdentityEq (t • L2Filtration.ofLatticeElement U') (t • L2Filtration.ofLatticeElement U),
      ← RadialMetricAction.boxIdentity, L2Filtration.iInfMonoEq]
  have hsup := ArithmeticGaussianGeometry.submoduleSystemSup h h'
  have hinf := ArithmeticGaussianGeometry.submoduleSystemInf h h'
  have hD : d.D ((t • L2Filtration.ofLatticeElement U).shift c ⊞₂ (t • L2Filtration.ofLatticeElement U').shift c') =
      -(t * (d.deg (U ⊔ U') + d.deg (U ⊓ U'))) := by
    rw [prodMulDistribHprod, d.natAbsEqMul_2,
      addBound_47 d (ArithmeticGaussianGeometry.IsFiniteStepGenerated.adjoinEqTop hsup) (ArithmeticGaussianGeometry.IsFiniteStepGenerated.adjoinEqTop hinf) (ceilNonposCastOne _) (ceilNonposCastOne _)
      (stepCondition_14 inf_le_sup), d.degIdentity, d.degIdentity]
    ring
  have hcol : ∀ ℓ : Nat.Primes,
      A.scalarColumnImage ℓ ((t • L2Filtration.ofLatticeElement U).shift c) ((t • L2Filtration.ofLatticeElement U').shift c') =
      t * A.localJoinDefect ℓ U U' := fun ℓ => by rw [ArithmeticGaussianGeometry.scalarColumnImageIdentity_6, ArithmeticGaussianGeometry.scalarColumnImageIdentity_5, scalarColumnImageIdentity_10]
  simp only [ArakelovDegree.primesLog, hD, d.natAbsEqMul_2, d.degIdentity, hcol, mul_left_comm _ (t : ℝ), tsum_mul_left]
  ring

theorem distBound_29 (xEqZero : A.IsFiniteStepGenerated y) (hy : BinaryForms.IsIntegerStepWithin y ρ) (a : ℝ≥0) : ∃ w, A.IsFiniteStepGenerated w ∧ d.D w ≤ d.D y ∧
    dist w (y.truncate a).shiftByNegFirstMoment ≤ 2 ∧ BinaryForms.IsIntegerStepWithin w (2 * ⌈(a : ℝ)⌉₊) ∧ StepCondition_5 w y := by
  have hm := TransIsBigOCeilLtAddOneTheory.matrixIdentity_7 A
  set n := ⌈(a : ℝ)⌉₊
  have hx : BinaryForms.IsIntegerStepWithin (y.truncate n) n := TransIsBigOCeilLtAddOneTheory.lowCeilLe hy n
  set m := (y.truncate n).firstMoment with hMEqAdd
  have hmn : |m| ≤ n := TransIsBigOCeilLtAddOneTheory.subZeroLattice hm hx.existsComputableEffectiveCase (Nat.cast_nonneg _)
  have k₁ : -m ≤ (⌈-m⌉ : ℤ) := Int.le_ceil _
  have k₂ : ((⌈-m⌉ : ℤ) : ℝ) < -m + 1 := Int.ceil_lt_add_one _
  refine ⟨(y.truncate n).shift (⌈-m⌉ : ℤ), (xEqZero.inlConditionLeDist n).natAbsInProof _, ?_, ?_, ?_,
    (stepCondition_21 y n).natAbsInProof _⟩
  · rw [TransIsBigOCeilLtAddOneTheory.natAbsIdentity_5]; exact d.negLeNegIntegralMonoLe xEqZero n
  · have e₁ : dist ((y.truncate n).shift (⌈-m⌉ : ℤ)) (y.truncate n).shiftByNegFirstMoment ≤ 1 := by
      rw [← L2Filtration.natAbsIdentity_6 hm (y.truncate n) (⌈-m⌉ : ℤ), TransIsBigOCeilLtAddOneTheory.distIdentity_7 hm]
      simp only [L2Filtration.natAbsEqAdd, hm, mul_one, ← hMEqAdd]
      rw [abs_le]; constructor <;> linarith
    have e₂ : dist (y.truncate n).shiftByNegFirstMoment (y.truncate a).shiftByNegFirstMoment ≤ 1 := by
      refine (L2Filtration.distBound_2 hm _ _).trans ((TransIsBigOCeilLtAddOneTheory.distLeSub hm y _ _).trans ?_)
      have c₁ : (a : ℝ) ≤ n := Nat.le_ceil _
      have c₂ : (n : ℝ) < a + 1 := Nat.ceil_lt_add_one a.coe_nonneg
      push_cast
      rw [abs_le]; constructor <;> linarith
    linarith [dist_triangle ((y.truncate n).shift (⌈-m⌉ : ℤ)) (y.truncate n).shiftByNegFirstMoment (y.truncate a).shiftByNegFirstMoment]
  · refine (hx.natAbsInProof _).lamInProof_2 ?_
    rw [abs_le] at hmn
    have v₁ : -(n : ℤ) ≤ ⌈-m⌉ := by exact_mod_cast (show -(n : ℝ) ≤ (⌈-m⌉ : ℤ) by linarith)
    have v₂ : ⌈-m⌉ < (n : ℤ) + 1 := by exact_mod_cast (show ((⌈-m⌉ : ℤ) : ℝ) < n + 1 by linarith)
    omega

end HyperbolicUniformPointsCondition

end ArithmeticProofFramework.Ultralimits.InfLeSupIsModularLatticeTheory

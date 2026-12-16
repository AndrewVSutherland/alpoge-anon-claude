module

public import P.GaloisReductionEstimates.LocalResidueTowers.RedDataGt
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory.Quot

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory

namespace SupportMonomialCondition

theorem zModIdentity_311 {P M N : ℕ} [NeZero N] (hP : 0 < P) (hN : N = P * M) {Y q : ℤ} (hY : Y / P = q) :
    ((((Y : ZMod N).val / P : ℕ)) : ZMod M) = (q : ZMod M) := by
  subst hN
  have hAddLeZ : (P : ℤ) ≠ 0 := by exact_mod_cast hP.ne'
  have hvImpl : (((Y : ZMod (P * M)).val : ℕ) : ℤ) = Y % ((P * M : ℕ) : ℤ) := ZMod.val_intCast Y
  rw [← Int.cast_natCast, Int.natCast_div, hvImpl, ← hY, ZMod.intCast_eq_intCast_iff_dvd_sub]
  have h1 : Y / (P : ℤ) = Y % ((P * M : ℕ) : ℤ) / P + M * (Y / ((P * M : ℕ) : ℤ)) := by
    have e : Y = Y % ((P * M : ℕ) : ℤ) + (P : ℤ) * (M * (Y / ((P * M : ℕ) : ℤ))) := by
      rw [Int.emod_def]
      push_cast
      ring
    conv_lhs => rw [e]
    exact Int.add_mul_ediv_left _ _ hAddLeZ
  rw [h1]
  exact ⟨Y / ((P * M : ℕ) : ℤ), by ring⟩

theorem zModEqZ {n : ℕ} [NeZero n] {z : ℤ} (h0 : 0 ≤ z) (h1 : z < n) :
    (((z : ZMod n).val : ℕ) : ℤ) = z := by
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 h1]

theorem sumBound_4 {ι : Type} (s : Finset ι) (B : ι → MixedSampleSpace → Prop) :
    eventProbability (fun ω => ∃ i ∈ s, B i ω) ≤ ∑ i ∈ s, eventProbability (B i) := by
  have h : {ω | ∃ i ∈ s, B i ω} = ⋃ i ∈ s, {ω | B i ω} := by
    ext ω
    simp
  unfold eventProbability
  rw [h]
  exact MeasureTheory.measureReal_biUnion_finset_le s _

variable {S : LogCondition_3} {D : Type} [Fintype D] [DecidableEq D] (L : RedData S D)

theorem valueNonneg_422 (j : ℕ) (ω : MixedSampleSpace) (c : D) : 0 ≤ L.posOfNeZero j ω c := by
  unfold RedData.posOfNeZero
  split_ifs <;> positivity

theorem addIdentity_448 (j : ℕ) (hj : j < S.r) (ω : MixedSampleSpace) (c : D) :
    L.posOfNeZero (j + 1) ω c = ((L.A ω ⟨j, hj⟩ c).val : ℤ) := by
  rw [RedData.posOfNeZero, dif_neg (Nat.succ_ne_zero j), dif_pos (by omega)]
  rfl

theorem signTypeDvdOfEmodEqZeroEq (j : ℕ) (ω : MixedSampleSpace) (c : D) (h0 : 0 ≤ L.posOfNeZero (j + 1) ω c + mulEqSubmonoid (j + 1) * L.T (j + 1) ω c)
    (h1 : L.posOfNeZero (j + 1) ω c + mulEqSubmonoid (j + 1) * L.T (j + 1) ω c < S.N (j + 1)) :
    mapDivAlgebraMapEq S.P (S.AlgSpanBoundCondition j) (L.X' j ω) c = L.H j ω c := by
  have hP : (0 : ℤ) < S.P := by exact_mod_cast SubSumMatrixCases.valuePos_11 S
  obtain ⟨t, ht⟩ : ∃ t, t = signType S.P j (L.posOfNeZero j ω c) (L.T j ω c) := ⟨_, rfl⟩
  have hdvd : (S.P : ℤ) ∣ L.T j ω c - t := by
    refine Int.dvd_of_emod_eq_zero ?_
    rw [ht, Int.sub_emod, SubSumMatrixCases.signTypeIdentity_3, sub_self, Int.zero_emod]
  have hT' : L.T (j + 1) ω c = (L.T j ω c - t) / S.P := by
    rw [ht]
    rfl
  have tendstoFilter_6 : L.T j ω c = t + S.P * L.T (j + 1) ω c := by
    rw [hT', Int.mul_ediv_cancel' hdvd]
    ring
  have hsg : mulEqSubmonoid (j + 1) = - mulEqSubmonoid j := by simp [mulEqSubmonoid, pow_succ]
  have hcell : (L.posOfNeZero j ω c + mulEqSubmonoid j * t) / S.P = L.posOfNeZero j ω c / S.P := by
    rw [ht]
    exact SubSumMatrixCases.signTypeIdentity_5 S j _ _
  have hvImpl : (((L.X (j + 1) ω c).val : ℕ) : ℤ) = L.posOfNeZero (j + 1) ω c + mulEqSubmonoid (j + 1) * L.T (j + 1) ω c :=
    zModEqZ (n := S.N (j + 1)) h0 h1
  have hv' : (((L.X (j + 1) ω c).val : ℕ) : ZMod (S.N j)) =
      ((L.posOfNeZero (j + 1) ω c + mulEqSubmonoid (j + 1) * L.T (j + 1) ω c : ℤ) : ZMod (S.N j)) := by
    rw [← Int.cast_natCast, hvImpl]
  have hY : L.posOfNeZero j ω c + mulEqSubmonoid j * L.T j ω c + (S.P : ℤ) * (L.posOfNeZero (j + 1) ω c + mulEqSubmonoid (j + 1) * L.T (j + 1) ω c) =
      L.posOfNeZero j ω c + mulEqSubmonoid j * t + S.P * L.posOfNeZero (j + 1) ω c := by
    rw [tendstoFilter_6, hsg]
    ring
  have hX' : L.X' j ω c = ((L.posOfNeZero j ω c + mulEqSubmonoid j * t + S.P * L.posOfNeZero (j + 1) ω c : ℤ) : ZMod (S.N j)) := by
    rw [show L.X' j ω c = L.X j ω c + (S.P : ZMod (S.N j)) * (((L.X (j + 1) ω c).val : ℕ) : ZMod (S.N j)) from rfl,
      hv', ← hY]
    show ((L.posOfNeZero j ω c + mulEqSubmonoid j * L.T j ω c : ℤ) : ZMod (S.N j)) + _ = _
    push_cast
    ring
  have hq : (L.posOfNeZero j ω c + mulEqSubmonoid j * t + S.P * L.posOfNeZero (j + 1) ω c) / S.P = L.posOfNeZero j ω c / S.P + L.posOfNeZero (j + 1) ω c := by
    rw [Int.add_mul_ediv_left _ _ hP.ne', hcell]
  show ((((L.X' j ω c).val / S.P : ℕ)) : ZMod (S.AlgSpanBoundCondition j)) =
    ((L.posOfNeZero j ω c / S.P + L.posOfNeZero (j + 1) ω c : ℤ) : ZMod (S.AlgSpanBoundCondition j))
  rw [hX']
  exact zModIdentity_311 (SubSumMatrixCases.valuePos_11 S) (SubSumMatrixCases.mulIdentity_180 S j) hq

theorem coordGt (j : ℕ) (hj : j < S.r) (c : D) : IsUniformLocal fun ω => L.A ω ⟨j, hj⟩ c := by
  let f : (expIdentity D S.Ω × expIdentity D S.cardOnePoint × ((i : Fin S.r) → expIdentity D (S.N (i + 1))) × (Fin S.r → expIdentity D S.ForAllDataFrameCondition)) →+
      ZMod (S.N (j + 1)) :=
    { toFun := fun x => x.2.2.1 ⟨j, hj⟩ c, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y =>
    ⟨(0, 0, Pi.single (M := fun i : Fin S.r => expIdentity D (S.N (i + 1))) ⟨j, hj⟩ (Pi.single c y), 0), by simp [f]⟩
  exact IsUniformLocal.comp L.valuationIdentity_2 (cardEqFintypeCardCardSubtype f hf)

theorem addBound_738 (j : ℕ) (hj : j < S.r) (c : D) :
    eventProbability (fun ω => (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω) ≤
      2 * (S.Ω : ℝ) / S.N (j + 1) := by
  rw [ExportDependsOnTheory.filterIdentityUnivGt (coordGt L j hj c)
    (fun y : ZMod (S.N (j + 1)) => y.val < S.Ω ∨ S.N (j + 1) ≤ y.val + S.Ω)]
  unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
  rw [ZMod.card]
  have hN : (0 : ℝ) < S.N (j + 1) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  rw [div_le_div_iff_of_pos_right hN]
  have hcard : (Finset.univ.filter fun y : ZMod (S.N (j + 1)) => y.val < S.Ω ∨ S.N (j + 1) ≤ y.val + S.Ω).card ≤
      2 * S.Ω := by
    calc _ ≤ (Finset.range S.Ω ∪ Finset.Ico (S.N (j + 1) - S.Ω) (S.N (j + 1))).card := by
          apply Finset.card_le_card_of_injOn ZMod.val
          · intro y hy
            have := ZMod.val_lt y
            simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy
            simp only [Finset.coe_union, Finset.coe_range, Finset.coe_Ico, Set.mem_union, Set.mem_Iio,
              Set.mem_Ico, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
            omega
          · intro y _ y' _ h
            exact ZMod.val_injective _ h
      _ ≤ (Finset.range S.Ω).card + (Finset.Ico (S.N (j + 1) - S.Ω) (S.N (j + 1))).card := Finset.card_union_le _ _
      _ ≤ 2 * S.Ω := by
          rw [Finset.card_range, Nat.card_Ico]
          omega
  have hUnivEqHcard : ((Finset.univ.filter fun y : ZMod (S.N (j + 1)) => y.val < S.Ω ∨ S.N (j + 1) ≤ y.val + S.Ω).card : ℝ) ≤
      2 * S.Ω := by exact_mod_cast hcard
  convert hUnivEqHcard

end SupportMonomialCondition

open SupportMonomialCondition

variable {S : LogCondition_3} {D : Type} [Fintype D] [DecidableEq D] (L : RedData S D)

theorem cardBound_109 (j : ℕ) (hj : j < S.r) :
    eventProbability (fun ω => mapDivAlgebraMapEq S.P (S.AlgSpanBoundCondition j) (L.X' j ω) ≠ L.H j ω) ≤
      2 * (Fintype.card D : ℝ) * S.Ω / S.N (j + 1) := by
  have hsub : ∀ ω, mapDivAlgebraMapEq S.P (S.AlgSpanBoundCondition j) (L.X' j ω) ≠ L.H j ω → ∃ c ∈ (Finset.univ : Finset D),
      (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω := by
    intro ω hNeInProof
    by_contra hno
    simp only [Finset.mem_univ, true_and, not_exists, not_or, not_lt, not_le] at hno
    apply hNeInProof
    funext c
    obtain ⟨hA1, hA2⟩ := hno c
    have hA1' : (S.Ω : ℤ) ≤ ((L.A ω ⟨j, hj⟩ c).val : ℤ) := by exact_mod_cast hA1
    have hA2Impl : ((L.A ω ⟨j, hj⟩ c).val : ℤ) + S.Ω < S.N (j + 1) := by exact_mod_cast hA2
    have hs : |mulEqSubmonoid (j + 1) * L.T (j + 1) ω c| ≤ S.Ω := by
      rw [abs_mul, show |mulEqSubmonoid (j + 1)| = 1 by simp [mulEqSubmonoid], one_mul]
      exact SubSumMatrixCases.redDataLe L (j + 1) ω c
    obtain ⟨hs1, hs2Impl⟩ := abs_le.mp hs
    apply signTypeDvdOfEmodEqZeroEq L j ω c <;> rw [addIdentity_448 L j hj ω c] <;> linarith
  calc eventProbability (fun ω => mapDivAlgebraMapEq S.P (S.AlgSpanBoundCondition j) (L.X' j ω) ≠ L.H j ω)
      ≤ eventProbability (fun ω => ∃ c ∈ (Finset.univ : Finset D),
          (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω) := AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe hsub
    _ ≤ ∑ c : D, eventProbability (fun ω => (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω) :=
        sumBound_4 _ (fun c ω => (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω)
    _ ≤ ∑ _c : D, 2 * (S.Ω : ℝ) / S.N (j + 1) := Finset.sum_le_sum fun c _ => addBound_738 L j hj c
    _ = 2 * (Fintype.card D : ℝ) * S.Ω / S.N (j + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory.Quot

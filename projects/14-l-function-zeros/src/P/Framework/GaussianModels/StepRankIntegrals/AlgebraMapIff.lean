module
public import P.Framework.GaussianModels.StepRankIntegrals.ExistsIsLUB
import P.Framework.GaussianModels.StepRankIntegrals.TendstoGtAtTop2

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.SubalgebraIsFractionRingCondition
open ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] {A : ℝ → T.Sub ι}

def algebraMapIff (A : ℝ → T.Sub ι) (a c : ℝ) : Set (T.Sub ι) :=
  insert (T.scale (-a) (T.o.pow ι)) ((fun b => T.scale (-b) (A b)) '' Set.Iic c)

theorem upperBoundsIff {a c : ℝ} {U : T.Sub ι} :
    U ∈ upperBounds (algebraMapIff A a c) ↔ T.scale (-a) (T.o.pow ι) ≤ U ∧ ∀ b ≤ c, T.scale (-b) (A b) ≤ U := by
  simp [algebraMapIff, upperBounds_insert, mem_upperBounds]

theorem upperBoundsMembership (hA : ∀ b, T.IsPure (A b)) {a c d : ℝ} (ha : a ≤ d) (hc : c ≤ d) :
    T.scale (-d) (T.o.pow ι) ∈ upperBounds (algebraMapIff A a c) :=
  upperBoundsIff.2 ⟨subAddCancelSubNonnegLe (neg_le_neg ha) hSSIdentityMem, fun b hb =>
    ((monotoneInProof _ (hA b).1 hSSIdentityMem).2 (hA b).2.1).trans (subAddCancelSubNonnegLe (neg_le_neg (hb.trans hc)) hSSIdentityMem)⟩

theorem existsIsLUB_4 (hA : ∀ b, T.IsPure (A b)) (a c : ℝ) : ∃ N ∈ T.L ι, IsLUB (algebraMapIff A a c) N := by
  refine existsIsLUB (φ := -a) ?_ (Set.mem_insert _ _) (hSTendstoMem _ (T.pow_mem ι))
    (upperBoundsMembership hA (le_max_left a c) (le_max_right a c))
  rintro _ (rfl | ⟨b, -, rfl⟩)
  exacts [toRealAddMem _, T.scale_mem_C _ _ (hA b).1]

section Window
variable {a : ℝ} {N : ℝ → T.Sub ι}

theorem monotoneInProof_32 (hN : ∀ c, IsLUB (algebraMapIff A a c) (N c)) : Monotone N := fun _ _ h =>
  (hN _).mono (hN _) (Set.insert_subset_insert (Set.image_mono (Set.Iic_subset_Iic.2 h)))

theorem eNNRealLeRel_5 (hA : ∀ b, T.IsPure (A b)) (hN : ∀ c, IsLUB (algebraMapIff A a c) (N c)) {x y : ℝ} (hx : a ≤ x)
    (h : x ≤ y) : ENNReal.ofReal ((y - x) * T.localRank (A y)) ≤ T.rel (N y) (N x) := by
  have e : T.scale (-x) (T.o.pow ι) = T.scale (-y) (T.scale (y - x) (T.o.pow ι)) := by rw [addIdentity_61]; ring_nf
  calc ENNReal.ofReal ((y - x) * T.localRank (A y)) = T.rel (T.scale (-y) (A y)) (T.scale (-x) (T.o.pow ι)) := by
        rw [e, relEqENNReal _ (hA y).1 (toRealAddMem _), relIdentity_17 (hA y) (sub_nonneg.2 h),
          relEqENNReal_6 (hA y) (sub_nonneg.2 h)]
    _ ≤ T.rel (N y) (N x) := (T.relBound_3 ((hN y).1 (Set.mem_insert_of_mem _ ⟨y, le_rfl, rfl⟩)) _).trans
        (T.relBound _ ((hN x).2 (upperBoundsMembership hA hx le_rfl)))

theorem relLeENNReal_8 (hA : ∀ b, T.IsPure (A b)) (anti : Antitone A) (hN : ∀ c, IsLUB (algebraMapIff A a c) (N c)) {x y : ℝ}
    (h : x ≤ y) : T.rel (N y) (N x) ≤ ENNReal.ofReal ((y - x) * T.localRank (A x)) := by
  have term : ∀ b ≤ x, T.scale (-b) (A b) ≤ N x := fun b hb => (hN x).1 (Set.mem_insert_of_mem _ ⟨b, hb, rfl⟩)
  have up : N y ≤ N x ⊔ T.scale (-y) (A x) := (hN y).2 <| upperBoundsIff.2
    ⟨((hN x).1 (Set.mem_insert _ _)).trans le_sup_left, fun b hb => (le_or_gt b x).elim
      (fun hbx => (term b hbx).trans le_sup_left) fun hxb => le_sup_of_le_right <|
        ((monotoneInProof _ (hA b).1 (hA x).1).2 (anti hxb.le)).trans (subAddCancelSubNonnegLe (neg_le_neg hb) (hA x).1)⟩
  have e : T.scale (-x) (A x) = T.scale (-y) (T.scale (y - x) (A x)) := by rw [← singleEqMul _ _ (hA x).1]; ring_nf
  calc T.rel (N y) (N x) ≤ T.rel (N x ⊔ T.scale (-y) (A x)) (N x) := T.relBound_3 up _
    _ = T.rel (T.scale (-y) (A x)) (N x) := T.relIdentity_7 _ _
    _ ≤ T.rel (T.scale (-y) (A x)) (T.scale (-x) (A x)) := T.relBound _ (term x le_rfl)
    _ = _ := by rw [e, relEqENNReal _ (hA x).1 (T.scale_mem_C _ _ (hA x).1), relEqENNReal_6 (hA x) (sub_nonneg.2 h)]

theorem antitoneGt_7 (hA : ∀ b, T.IsPure (A b)) (anti : Antitone A) : Antitone fun b => T.localRank (A b) := fun b _ h =>
  ENNReal.toReal_mono (relDistinct_2 (hA b).2.1 zero_le_one) (T.relBound_3 (anti h) _)

theorem integralIdentityEqCard_2 (hA : ∀ b, T.IsPure (A b)) (anti : Antitone A) (hL : ∀ c, N c ∈ T.L ι)
    (hN : ∀ c, IsLUB (algebraMapIff A a c) (N c)) {c : ℝ} (hc : a ≤ c) :
    T.toLatticeSystem.logIndex (N c) = a * Fintype.card ι + ∫ b in a..c, T.localRank (A b) := by
  have hNa : N a = T.scale (-a) (T.o.pow ι) :=
    (hN a).unique (IsGreatest.isLUB ⟨Set.mem_insert _ _, upperBoundsMembership hA le_rfl le_rfl⟩)
  have key : T.toLatticeSystem.logIndex (N c) - T.toLatticeSystem.logIndex (N a) = _ :=
    subEqIntegral (antitoneGt_7 hA anti) hc fun x y hx h => by
      have l₁ := eNNRealLeRel_5 hA hN hx h
      have l₂ := relLeENNReal_8 hA anti hN h
      rw [relEqENNReal_12 (hL y) (hL x) (monotoneInProof_32 hN h)] at l₁ l₂
      exact ⟨(ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (integralIdentityBound (hL y) (hL x) (monotoneInProof_32 hN h)))).1 l₁,
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.2 h) ENNReal.toReal_nonneg)).1 l₂⟩
  rw [hNa, integralIdentityIdentity_6 _ (T.pow_mem ι), LatticeSystem.integralIdentityEqZero] at key
  linarith
end Window

theorem stepEqIoc {a c m : ℝ} (ha : a ≤ 0) (hc : 0 ≤ c) (anti : Antitone fun b : ℝ => if b < 0 then m else 0) :
    ∫ b in a..c, (if b < 0 then m else 0) = -a * m := by
  have h₁ : ∫ b in (0 : ℝ)..c, (if b < 0 then m else 0) = ∫ b in (0 : ℝ)..c, 0 :=
    intervalIntegral.integral_congr fun x hx => by simp [(Set.uIcc_of_le hc ▸ hx).1]
  rw [← intervalIntegral.integral_add_adjacent_intervals anti.intervalIntegrable anti.intervalIntegrable, h₁,
    intervalIntegral.integral_of_le ha, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun (g := fun _ => m) measurableSet_Ioo fun x hx => by simp [hx.2]]
  simp [ha]

theorem isLUBEqIoi (hA : ∀ b, T.IsPure (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.localRank (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) {a : ℝ} (ha : a ≤ 0) :
    ∃ M ∈ T.L ι, IsLUB (insert (T.scale (-a) (T.o.pow ι)) (Set.range fun b => T.scale (-b) (A b))) M ∧
      T.toLatticeSystem.logIndex M = ∫ b in Set.Ioi a, (T.localRank (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose N hL hN using existsIsLUB_4 hA a
  have step : Antitone fun b : ℝ => if b < 0 then (Fintype.card ι : ℝ) else 0 := fun b b' h => by
    dsimp only; split_ifs <;> first | exact le_rfl | positivity | linarith
  obtain ⟨M, hM, lub, integralIdentity⟩ := isLUBEqV (fun n : ℕ => hL n) (fun _ _ h => monotoneInProof_32 hN (Nat.cast_le.2 h))
    ((intervalIntegral_tendsto_integral_Ioi a int.integrableOn tendsto_natCast_atTop_atTop).congr fun n => by
      rw [intervalIntegral.integral_sub (antitoneGt_7 hA anti).intervalIntegrable step.intervalIntegrable,
        stepEqIoc ha n.cast_nonneg step, integralIdentityEqCard_2 hA anti hL hN (ha.trans n.cast_nonneg)]
      ring)
  have ub : upperBounds (Set.range fun n : ℕ => N n) =
      upperBounds (insert (T.scale (-a) (T.o.pow ι)) (Set.range fun b => T.scale (-b) (A b))) := by
    ext U; refine ⟨fun hU => ?_, fun hU => ?_⟩
    · rintro _ (rfl | ⟨b, rfl⟩)
      exacts [((hN 0).1 (Set.mem_insert _ _)).trans (by simpa using hU (Set.mem_range_self 0)),
        ((hN _).1 (Set.mem_insert_of_mem _ ⟨b, Nat.le_ceil b, rfl⟩)).trans (hU (Set.mem_range_self _))]
    · rintro _ ⟨n, rfl⟩
      exact (hN n).2 fun x hx => hU (Set.insert_subset_insert (Set.image_subset_range _ _) hx)
  exact ⟨M, hM, by unfold IsLUB; rw [← ub]; exact lub, integralIdentity⟩

theorem rangeEqCard (hA : ∀ b, T.IsPure (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.localRank (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.SubSubConditionCondition (Set.range fun b => T.scale (-b) (A b)) n ∧
      T.toLatticeSystem.logIndex n = ∫ b, (T.localRank (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose M hM lub integralIdentity using fun k : ℕ => isLUBEqIoi hA anti int (neg_nonpos.2 k.cast_nonneg)
  have hAntitoneEqLub : Antitone M := fun k k' h => (lub k').2 <| by
    rintro _ (rfl | hx)
    exacts [(subAddCancelSubNonnegLe (by simpa using h) hSSIdentityMem).trans ((lub k).1 (Set.mem_insert _ _)),
      (lub k).1 (Set.mem_insert_of_mem _ hx)]
  have U : (⋃ k : ℕ, Set.Ioi (-(k : ℝ))) = Set.univ :=
    Set.iUnion_eq_univ_iff.2 fun x => (exists_nat_gt (-x)).imp fun n hn => by simp; linarith
  have lim := tendsto_setIntegral_of_monotone (s := fun k : ℕ => Set.Ioi (-(k : ℝ))) (fun _ => measurableSet_Ioi)
    (fun _ _ h => Set.Ioi_subset_Ioi (by simpa using h)) int.integrableOn
  rw [U, setIntegral_univ] at lim
  obtain ⟨n, hn, ballContinuousAt, hLimIntegralIdentity⟩ := isGLBEqV hM hAntitoneEqLub (lim.congr fun k => (integralIdentity k).symm)
  refine ⟨n, hn, ⟨T.L_le_C ι hn, ?_, fun B hB ub => sBound (T.L_le_C ι hn) hB fun k => ?_⟩, hLimIntegralIdentity⟩
  · rintro _ ⟨b, rfl⟩
    exact ballContinuousAt.2 (by rintro _ ⟨k, rfl⟩; exact (lub k).1 (Set.mem_insert_of_mem _ ⟨b, rfl⟩))
  refine (ballContinuousAt.1 ⟨k, rfl⟩).trans ((lub k).2 ?_)
  rintro _ (rfl | hx)
  exacts [by rw [neg_neg]; exact le_sup_right, (ub _ hx).trans le_sup_left]

end ArithmeticProofFramework.SubalgebraIsFractionRingCondition

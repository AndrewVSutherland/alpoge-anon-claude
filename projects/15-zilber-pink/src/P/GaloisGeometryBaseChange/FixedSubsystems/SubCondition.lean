module
public import P.GaloisReductionEstimates.CoordinateRenamings.Matrix
public import P.Framework.SubmoduleSystems.CAT0Geometry.ValueEqZero

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem valueEqZero_686 {Λ : Type*} [CompleteRankLattice Λ] (x : L2Filtration Λ) (a b : ℝ) (hab : a < b) :
    ∃ c ∈ Set.Ioo a b, x.rankMeasure {c} = 0 := by
  have hNeInProof : MeasureTheory.volume (Set.Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
  obtain ⟨c, hc, hc'⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae hNeInProof
    (MeasureTheory.ae_restrict_of_ae (L2Filtration.InfEqLeftStepTheory.valueEqZero_141 x))
  exact ⟨c, hc, hc'⟩

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

def SubgroupEquivActCondition (S : h.W.M.Sub Unit) : Prop := ∀ g : renamingGroup MixedAlphabetIndex, (h.W.act.hom g).app Unit S = S

structure SubFixedNeBotHiiData (k : ℕ) (A : Fin k → h.W.M.Sub Unit) : Prop where
  fixed : ∀ j, h.SubgroupEquivActCondition (A j)
  ne_bot : ∀ j, A j ≠ ⊥
  sum : ∀ T : h.W.M.Sub Unit, ∑ j, FiniteMassSubmoduleSystem.rank (T ⊓ A j) = FiniteMassSubmoduleSystem.rank T
  disjointSpan : ∀ i j, i ≠ j → A i ⊓ A j = ⊥
  atom : ∀ S, h.SubgroupEquivActCondition S → ∀ j, A j ⊓ S = ⊥ ∨ A j ⊓ S = A j

theorem actIdentity_11 (g : renamingGroup MixedAlphabetIndex) :
    (h.W.act.hom g).app Unit ⊤ = ⊤ ∧ (h.W.act.hom g).app Unit ⊥ = ⊥ := by
  have e : ∀ a, (h.W.act.hom g).app Unit ((0 : h.W.M.F).step a) = (0 : h.W.M.F).step a := fun a => by
    rw [← GaussianGeometry.stepEqAct, GaussianGeometry.existsFilter]
  have e0 := e 0
  have e1 := e 1
  rw [L2Filtration.stepEqBot, if_pos le_rfl] at e0
  rw [L2Filtration.stepEqBot, if_neg (by norm_num)] at e1
  exact ⟨e0, e1⟩

theorem actIdentity_14 (g : renamingGroup MixedAlphabetIndex) (S : h.W.M.Sub Unit) :
    g • (L2Filtration.ofLatticeElement S : h.W.M.F) = L2Filtration.ofLatticeElement ((h.W.act.hom g).app Unit S) := by
  obtain ⟨ht, hb⟩ := h.actIdentity_11 g
  apply L2Filtration.ext
  funext a
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.stepEqAct]
  by_cases h0 : a ≤ 0
  · rw [L2Filtration.stepEqTop _ h0, L2Filtration.stepEqTop _ h0, ht]
  · by_cases h1 : a ≤ 1
    · rw [L2Filtration.stepEqS _ (lt_of_not_ge h0) h1, L2Filtration.stepEqS _ (lt_of_not_ge h0) h1]
    · rw [L2Filtration.stepEqBot_3 _ (lt_of_not_ge h1), L2Filtration.stepEqBot_3 _ (lt_of_not_ge h1), hb]

theorem iffActIdentityStep (S : h.W.M.Sub Unit) : h.SubgroupEquivActCondition S ↔ IsRenamingInvariant (L2Filtration.ofLatticeElement S : h.W.M.F) := by
  constructor
  · intro hS g
    rw [h.actIdentity_14, hS g]
  · intro hS g
    have e := congrArg (fun y : h.W.M.F => y.step 1) ((h.actIdentity_14 g S).symm.trans (hS g))
    simpa only [L2Filtration.stepEqS _ one_pos le_rfl] using e

theorem stepInProof_12 (p : h.W.M.F) (hp : IsRenamingInvariant p) (a : ℝ) : h.SubgroupEquivActCondition (p.step a) := fun g => by
  rw [← GaussianGeometry.stepEqAct, ← GaussianGeometry.arithmeticActionLeftMulMatrix, hp g]

theorem actAppIdentity {S T : h.W.M.Sub Unit} (hS : h.SubgroupEquivActCondition S) (hT : h.SubgroupEquivActCondition T) :
    h.SubgroupEquivActCondition (S ⊓ T) := fun g => by
  have k : FiniteMassSubmoduleSystem.SubAppCondition (h.W.act.hom g) := h.W.rank_act g
  have e := k.appIdentity_17 (ι := Unit) (fun b : Bool => cond b S T)
  rw [iInf_bool_eq, iInf_bool_eq] at e
  simpa [hS g, hT g] using e

theorem subEqOne_6 : FiniteMassSubmoduleSystem.rank (⊤ : h.W.M.Sub Unit) = 1 := by
  rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, h.W.mass, Fintype.card_unit]; norm_num

theorem valueNonneg_249 (S : h.W.M.Sub Unit) : 0 ≤ FiniteMassSubmoduleSystem.rank S := by
  have := FiniteMassSubmoduleSystem.strictMono_rank.monotone (bot_le : (⊥ : h.W.M.Sub Unit) ≤ S)
  rwa [FiniteMassSubmoduleSystem.rank_bot] at this

theorem valuePos_144 (S : h.W.M.Sub Unit) (h0 : S ≠ ⊥) : 0 < FiniteMassSubmoduleSystem.rank S := by
  have := FiniteMassSubmoduleSystem.strictMono_rank (bot_lt_iff_ne_bot.2 h0)
  rwa [FiniteMassSubmoduleSystem.rank_bot] at this

theorem matrixNonneg_39 (S : h.W.M.Sub Unit) (y : h.W.M.F) (hy : ∀ a ≤ 0, y.step a = ⊤) :
    0 ≤ conePairing (L2Filtration.ofLatticeElement S) y := by
  rw [L2Filtration.stepIdentity_3]
  apply MeasureTheory.integral_nonneg
  intro a
  simp only [Pi.zero_apply]
  by_cases ha : a ≤ 0
  · simp only [hy a ha, inf_top_eq, if_pos ha, sub_self, le_refl]
  · rw [if_neg ha, sub_zero, FiniteMassSubmoduleSystem.subCardEq]
    exact h.valueNonneg_249 _

theorem cardBound_76 (S : h.W.M.Sub Unit) (hS : h.SubgroupEquivActCondition S) (h0 : S ≠ ⊥) :
    1 / (Fintype.card h.D : ℝ) ≤ FiniteMassSubmoduleSystem.rank S := by
  have hp : IsRenamingInvariant (L2Filtration.ofLatticeElement S : h.W.M.F) := (h.iffActIdentityStep S).1 hS
  have e := h.matrixEqCard_4 (L2Filtration.ofLatticeElement S) hp (L2Filtration.ofLatticeElement S)
  rw [finsum_eq_sum_of_fintype, L2Filtration.matrixIdentityEq, FiniteMassSubmoduleSystem.subCardEq] at e
  have hnn : ∀ σ ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 0 ≤ conePairing (L2Filtration.ofLatticeElement S) (h.isAlgebraicInProof_6 σ (L2Filtration.ofLatticeElement S)) :=
    fun σ _ => h.matrixNonneg_39 S _ fun a ha => by
      rw [isAlgebraicInProof_6, L2Filtration.stepIdentity_2, L2Filtration.stepEqTop _ ha]; exact h.overSpecEqTop σ
  have h1 : conePairing (L2Filtration.ofLatticeElement S) (h.isAlgebraicInProof_6 1 (L2Filtration.ofLatticeElement S)) = FiniteMassSubmoduleSystem.rank S := by
    rw [(h.isAlgebraicIdentity_2 1 1 _).2, L2Filtration.matrixIdentity_29, inf_idem, FiniteMassSubmoduleSystem.subCardEq]
  have hle := Finset.single_le_sum hnn (Finset.mem_univ (1 : L ≃ₐ[ℚ] L))
  rw [h1, e] at hle
  have hpos := h.valuePos_144 S h0
  have h2 : 1 ≤ (Fintype.card h.D : ℝ) * FiniteMassSubmoduleSystem.rank S := by
    by_contra hc
    push_neg at hc
    nlinarith
  have hc : (0 : ℝ) < Fintype.card h.D := by
    by_contra hc
    push_neg at hc
    nlinarith
  exact (div_le_iff₀' hc).2 h2

theorem subIdentity_178 (S : h.W.M.Sub Unit) (hS : h.SubgroupEquivActCondition S) :
    ∃ S', h.SubgroupEquivActCondition S' ∧ S ⊓ S' = ⊥ ∧ ∀ T : h.W.M.Sub Unit, T = (T ⊓ S) ⊔ (T ⊓ S') := by
  have hp : IsRenamingInvariant (L2Filtration.ofLatticeElement S : h.W.M.F) := (h.iffActIdentityStep S).1 hS
  obtain ⟨p', hp', ihInProof_2, hsum⟩ := h.xEqZero_7 _ hp
  obtain ⟨a, ⟨ha0, ha1Impl⟩, hla⟩ := valueEqZero_686 (L2Filtration.ofLatticeElement S : h.W.M.F) 0 1 one_pos
  have hstepImpl : (L2Filtration.ofLatticeElement S : h.W.M.F).step a = S := L2Filtration.stepEqS _ ha0 ha1Impl.le
  refine ⟨p'.step (-a), h.stepInProof_12 p' hp' _, ?_, fun T => ?_⟩
  · have hc := ihInProof_2.isComplLinearMap hla
    rw [hstepImpl] at hc
    exact hc.inf_eq_bot
  · have hk : L2Filtration.PairingsCancelAt (L2Filtration.ofLatticeElement S) p' T := hsum (L2Filtration.ofLatticeElement T)
    have e := (ihInProof_2.sEqStep_2 T).1 hk a hla
    rwa [hstepImpl] at e


def SubCondition_8 (k : ℕ) (A : Fin k → h.W.M.Sub Unit) : Prop :=
  (∀ j, h.SubgroupEquivActCondition (A j)) ∧ (∀ j, A j ≠ ⊥) ∧ (∀ T : h.W.M.Sub Unit, ∑ j, FiniteMassSubmoduleSystem.rank (T ⊓ A j) = FiniteMassSubmoduleSystem.rank T) ∧
    ∀ i j, i ≠ j → A i ⊓ A j = ⊥

theorem kLeCard {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.SubCondition_8 k A) : k ≤ Fintype.card h.D := by
  obtain ⟨hf, hb, hs, -⟩ := hA
  have e := hs ⊤
  simp only [top_inf_eq] at e
  rw [h.subEqOne_6] at e
  have hle : ∑ _j : Fin k, (1 / (Fintype.card h.D : ℝ)) ≤ ∑ j, FiniteMassSubmoduleSystem.rank (A j) :=
    Finset.sum_le_sum fun j _ => h.cardBound_76 _ (hf j) (hb j)
  rw [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast Fintype.card_pos_iff.2 h.b.index_nonempty
  rw [mul_one_div, div_le_one hd] at hle
  exact_mod_cast hle

theorem existsSubSubCondition {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.SubCondition_8 k A) (j : Fin k)
    (S : h.W.M.Sub Unit) (hS : h.SubgroupEquivActCondition S) (h1 : A j ⊓ S ≠ ⊥) (h2 : A j ⊓ S ≠ A j) :
    ∃ B : Fin (k + 1) → h.W.M.Sub Unit, h.SubCondition_8 (k + 1) B := by
  classical
  obtain ⟨hf, hb, hs, hd⟩ := hA
  obtain ⟨S', hS', hMaxIdentity_7, hsplit⟩ := h.subIdentity_178 S hS
  have hle : ∀ i, Function.update A j (A j ⊓ S) i ≤ A i := fun i => by
    by_cases hi : i = j
    · subst hi; rw [Function.update_self]; exact inf_le_left
    · rw [Function.update_of_ne hi]
  have hlg : ∀ T : h.W.M.Sub Unit,
      FiniteMassSubmoduleSystem.rank (T ⊓ A j) = FiniteMassSubmoduleSystem.rank (T ⊓ (A j ⊓ S)) + FiniteMassSubmoduleSystem.rank (T ⊓ (A j ⊓ S')) := by
    intro T
    have e := hsplit (T ⊓ A j)
    have hbot : (T ⊓ A j ⊓ S) ⊓ (T ⊓ A j ⊓ S') = ⊥ :=
      eq_bot_iff.2 (le_trans (inf_le_inf inf_le_right inf_le_right) hMaxIdentity_7.le)
    have m := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf (T ⊓ A j ⊓ S) (T ⊓ A j ⊓ S')
    rw [← e, hbot, FiniteMassSubmoduleSystem.rank_bot, add_zero] at m
    rw [m, inf_assoc, inf_assoc]
  have key : ∀ i, (A j ⊓ S') ⊓ Function.update A j (A j ⊓ S) i = ⊥ := by
    intro i
    by_cases hi : i = j
    · subst hi
      rw [Function.update_self]
      refine eq_bot_iff.2 (le_trans (inf_le_inf inf_le_right inf_le_right) ?_)
      rw [inf_comm]; exact hMaxIdentity_7.le
    · exact eq_bot_iff.2 (le_trans (inf_le_inf inf_le_left (hle i)) (hd j i (Ne.symm hi)).le)
  refine ⟨Fin.cons (A j ⊓ S') (Function.update A j (A j ⊓ S)), ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [Fin.cons_zero] using h.actAppIdentity (hf j) hS'
    · simp only [Fin.cons_succ]
      by_cases hi : i = j
      · subst hi; rw [Function.update_self]; exact h.actAppIdentity (hf i) hS
      · rw [Function.update_of_ne hi]; exact hf i
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      intro e
      have e' := hsplit (A j)
      rw [e, sup_bot_eq] at e'
      exact h2 e'.symm
    · simp only [Fin.cons_succ]
      by_cases hi : i = j
      · subst hi; rw [Function.update_self]; exact h1
      · rw [Function.update_of_ne hi]; exact hb i
  · intro T
    have e1 : ∑ i, FiniteMassSubmoduleSystem.rank (T ⊓ Function.update A j (A j ⊓ S) i) =
        FiniteMassSubmoduleSystem.rank (T ⊓ (A j ⊓ S)) + ∑ i ∈ Finset.univ.erase j, FiniteMassSubmoduleSystem.rank (T ⊓ A i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have e2 := hs T
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hlg T] at e2
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [e1]
    linarith
  · intro i i' hii'
    induction i using Fin.cases with
    | zero =>
      induction i' using Fin.cases with
      | zero => exact absurd rfl hii'
      | succ i' => simpa only [Fin.cons_zero, Fin.cons_succ] using key i'
    | succ i =>
      induction i' using Fin.cases with
      | zero => simpa only [Fin.cons_zero, Fin.cons_succ, inf_comm] using key i
      | succ i' =>
        simp only [Fin.cons_succ]
        have hNeInProof : i ≠ i' := fun e => hii' (by rw [e])
        exact eq_bot_iff.2 (le_trans (inf_le_inf (hle i) (hle i')) (hd i i' hNeInProof).le)

theorem existsCardSub : ∃ k ≤ Fintype.card h.D, ∃ A : Fin k → h.W.M.Sub Unit, h.SubFixedNeBotHiiData k A := by
  classical
  have hd : 1 ≤ Fintype.card h.D := Fintype.card_pos_iff.2 h.b.index_nonempty
  have hP1 : ∃ A : Fin 1 → h.W.M.Sub Unit, h.SubCondition_8 1 A := by
    refine ⟨fun _ => ⊤, fun _ g => (h.actIdentity_11 g).1, fun _ e => ?_, fun T => by simp, ?_⟩
    · have e0 : (⊤ : h.W.M.Sub Unit) = ⊥ := e
      have e' := h.subEqOne_6
      rw [e0, FiniteMassSubmoduleSystem.rank_bot] at e'
      norm_num at e'
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
  obtain ⟨A, hA⟩ := Nat.findGreatest_spec (P := fun k => ∃ A : Fin k → h.W.M.Sub Unit, h.SubCondition_8 k A) hd hP1
  refine ⟨_, Nat.findGreatest_le _, A, ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2, fun S hS j => ?_⟩⟩
  by_contra hc
  push_neg at hc
  obtain ⟨B, hB⟩ := h.existsSubSubCondition hA j S hS hc.1 hc.2
  have := Nat.le_findGreatest (P := fun k => ∃ A : Fin k → h.W.M.Sub Unit, h.SubCondition_8 k A)
    (h.kLeCard hB) ⟨B, hB⟩
  omega

theorem stepEqBot_16 {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.SubFixedNeBotHiiData k A) (q : h.W.M.F) (hq : IsRenamingInvariant q)
    (h0 : ∀ j, conePairing (L2Filtration.ofLatticeElement (A j)) q = 0) (a : ℝ) (ha : 0 < a) : q.step a = ⊥ := by
  have rangeInProof_117 : ∀ j, q.step a ⊓ A j = ⊥ := by
    intro j
    rw [inf_comm]
    rcases hA.atom _ (h.stepInProof_12 q hq a) j with e | e
    · exact e
    · exfalso
      have hAle : A j ≤ q.step a := by rw [← e]; exact inf_le_right
      have hpos := h.valuePos_144 _ (hA.ne_bot j)
      have hint := L2Filtration.integrableGtStep (A j) q
      have hic : MeasureTheory.Integrable ((Set.Ioc 0 a).indicator fun _ => FiniteMassSubmoduleSystem.rank (A j)) :=
        (MeasureTheory.integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
          measurableSet_Ioc
      have hmono : ∫ b, (Set.Ioc 0 a).indicator (fun _ => FiniteMassSubmoduleSystem.rank (A j)) b ≤
          ∫ b, (val (A j ⊓ q.step b) - if b ≤ 0 then val (A j) else 0) := by
        refine MeasureTheory.integral_mono hic hint fun b => ?_
        simp only [Set.indicator_apply, Set.mem_Ioc]
        by_cases hb : b ≤ a
        · have hm : A j ⊓ q.step b = A j := inf_eq_left.2 (hAle.trans (q.anti hb))
          rw [hm]
          by_cases hb0Impl : b ≤ 0
          · rw [if_pos hb0Impl, if_neg (fun hh => absurd hh.1 (not_lt.2 hb0Impl)), sub_self]
          · rw [if_neg hb0Impl, if_pos ⟨lt_of_not_ge hb0Impl, hb⟩, sub_zero, FiniteMassSubmoduleSystem.subCardEq]
        · have hb0Impl : ¬ b ≤ 0 := fun hh => hb (hh.trans ha.le)
          rw [if_neg (fun hh => hb hh.2), if_neg hb0Impl, sub_zero, FiniteMassSubmoduleSystem.subCardEq]
          exact h.valueNonneg_249 _
      rw [MeasureTheory.integral_indicator_const _ measurableSet_Ioc, ← L2Filtration.stepIdentity_3, h0 j,
        MeasureTheory.measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ha.le, smul_eq_mul] at hmono
      nlinarith
  have e := hA.sum (q.step a)
  simp only [rangeInProof_117, FiniteMassSubmoduleSystem.rank_bot, Finset.sum_const_zero] at e
  by_contra hNeInProof
  exact (h.valuePos_144 _ hNeInProof).ne e

theorem pEqZero_14 {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.SubFixedNeBotHiiData k A) (p : h.W.M.F) (hp : IsRenamingInvariant p)
    (h0 : ∀ j, conePairing p (L2Filtration.ofLatticeElement (A j)) = 0) : p = 0 := by
  obtain ⟨p', hp', ihInProof_2, hsum⟩ := h.xEqZero_7 p hp
  have h0Impl : ∀ j, conePairing (L2Filtration.ofLatticeElement (A j)) p = 0 := fun j => by rw [matrixIdentity]; exact h0 j
  have h1 : ∀ j, conePairing (L2Filtration.ofLatticeElement (A j)) p' = 0 := fun j => by linarith [hsum (L2Filtration.ofLatticeElement (A j)), h0Impl j]
  have hpos := h.stepEqBot_16 hA p hp h0Impl
  have injectivePos_2 := h.stepEqBot_16 hA p' hp' h1
  have hneg : ∀ a < 0, p.step a = ⊤ := by
    intro a ha
    obtain ⟨c, ⟨hac, hc0⟩, hlc⟩ := valueEqZero_686 p a 0 ha
    have hc := ihInProof_2.isComplLinearMap hlc
    rw [injectivePos_2 (-c) (by linarith)] at hc
    have htop : p.step c = ⊤ := by simpa using hc.sup_eq_top
    exact top_le_iff.1 (by rw [← htop]; exact p.anti hac.le)
  apply L2Filtration.ext
  funext a
  rw [L2Filtration.stepEqBot]
  split_ifs with ha
  · rcases ha.lt_or_eq with ha | ha
    · exact hneg a ha
    · rw [ha, p.left 0]
      exact le_antisymm le_top (le_iInf₂ fun b hb => (hneg b hb).ge)
  · exact hpos a (lt_of_not_ge ha)

theorem matrixConditionLePolynomialIff {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.SubFixedNeBotHiiData k A) (x y : h.W.M.F) :
    (IsPolarToInvariants x ↔ ∀ j, conePairing x (L2Filtration.ofLatticeElement (A j)) = 0) ∧
      (∀ j, conePairing (x ⊞₂ y) (L2Filtration.ofLatticeElement (A j)) = conePairing x (L2Filtration.ofLatticeElement (A j)) + conePairing y (L2Filtration.ofLatticeElement (A j))) ∧
      ∀ j, |conePairing x (L2Filtration.ofLatticeElement (A j))| ≤ radius (polynomialIff x) := by
  have hfix : ∀ j, IsRenamingInvariant (L2Filtration.ofLatticeElement (A j) : h.W.M.F) := fun j => (h.iffActIdentityStep _).1 (hA.fixed j)
  have hpr : IsRenamingInvariant (polynomialIff x) := (h.polynomialIffIdentity_3 x x 0 1).1
  refine ⟨⟨fun hx j => (h.matrixConditionIffPolynomialIff x).1 hx _ (hfix j), fun hx => (h.matrixConditionIffPolynomialIff x).2 fun p hp => ?_⟩,
    fun j => (h.matrixIdentity_144 _ (hfix j) x y).1, fun j => ?_⟩
  · have hz : polynomialIff x = 0 := h.pEqZero_14 hA (polynomialIff x) hpr fun j => by
      rw [← h.matrixIdentity_226 x _ (hfix j)]; exact hx j
    rw [h.matrixIdentity_226 x p hp, hz, matrixIdentity, matrixEqZero]
  · rw [h.matrixIdentity_226 x _ (hfix j)]
    have hn : radius (L2Filtration.ofLatticeElement (A j) : h.W.M.F) ≤ 1 := by
      have e : radius (L2Filtration.ofLatticeElement (A j) : h.W.M.F) ^ 2 ≤ 1 := by
        rw [← matrixEqPow, L2Filtration.matrixIdentity_29, inf_idem, FiniteMassSubmoduleSystem.subCardEq, ← h.subEqOne_6]
        exact FiniteMassSubmoduleSystem.strictMono_rank.monotone le_top
      nlinarith [valueNonneg (L2Filtration.ofLatticeElement (A j) : h.W.M.F)]
    calc |conePairing (polynomialIff x) (L2Filtration.ofLatticeElement (A j))| ≤ radius (polynomialIff x) * radius (L2Filtration.ofLatticeElement (A j) : h.W.M.F) := matrixLeMul _ _
      _ ≤ radius (polynomialIff x) * 1 := mul_le_mul_of_nonneg_left hn (valueNonneg _)
      _ = radius (polynomialIff x) := mul_one _

end Ext

end ZeroFreeHalfPlane.Field

module
public import P.IntegralSubmoduleSystems.ScalarRestriction.SublatticeSub

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

variable {O : Type} [CommRing O] {D : Type} [Fintype D]


namespace PureSupRightCommTheory

theorem yMembership_24 {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] (X : ℕ → T.Sub ι) (Y : T.Sub ι)
    (hX : ∀ n, X n ∈ T.C ι) (h : Tendsto (fun n => T.rel (X n) Y + T.rel Y (X n)) atTop (𝓝 0)) :
    Y ∈ T.C ι := by
  have ho : T.o.pow ι ∈ T.C ι := ClosedSubmoduleSystem.hSSIdentityMem
  have hw : ∀ A A' P : T.Sub ι, T.rel (A ⊔ P) (A' ⊔ P) ≤ T.rel A A' := fun A A' P => by
    rw [relIdentity_48 A (le_sup_right : P ≤ A' ⊔ P)]
    exact relBound_26 A le_sup_left
  have hIcoInclusion : ∀ N : ℕ, Y ⊔ T.scale N (T.o.pow ι) ∈ T.L ι := by
    intro N
    refine T.closed (fun n => X n ⊔ T.scale N (T.o.pow ι)) _ (fun n => T.sup_scale_mem_L N _ (hX n)) ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
      (fun n => add_le_add (hw _ _ _) (hw _ _ _))
  have hcomp : ∀ n : ℕ, Y ⊔ T.scale n (T.o.pow ι) =
      (Y ⊔ T.scale (n + 1 : ℕ) (T.o.pow ι)) ⊔ T.scale n (T.o.pow ι) := by
    intro n
    rw [sup_assoc, sup_eq_right.2 (ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by exact_mod_cast Nat.le_succ n) ho)]
  obtain ⟨Y', hY', hHYLimit⟩ := T.limit (fun n => Y ⊔ T.scale n (T.o.pow ι)) hIcoInclusion hcomp
  have hTendstoNhdsZero_2 : ∀ n : ℕ, Y' ⊔ T.scale n (T.o.pow ι) = Y ⊔ T.scale n (T.o.pow ι) := hHYLimit
  have hb1 : ∀ n, T.rel Y' (X n) ≤ T.rel Y (X n) := fun n => by
    rw [T.rel_eq_iSup_rel_sup_scale Y' hY' (X n) (hX n)]
    refine iSup_le fun φ => ?_
    rw [sup_right_comm, hTendstoNhdsZero_2 φ, sup_right_comm, sup_assoc, relIdentity_67]
    exact relBound_26 Y le_sup_left
  have hb2 : ∀ n, T.rel (X n) Y' ≤ T.rel (X n) Y := fun n => by
    rw [T.rel_eq_iSup_rel_sup_scale (X n) (hX n) Y' hY']
    refine iSup_le fun φ => ?_
    rw [sup_assoc, hTendstoNhdsZero_2 φ, relIdentity_67]
    exact relBound_26 (X n) le_sup_left
  have h1 : T.rel Y' Y ≤ 0 := ge_of_tendsto' h fun n =>
    calc T.rel Y' Y ≤ T.rel Y' (X n) + T.rel (X n) Y := T.relBound_2 _ _ _
      _ ≤ T.rel Y (X n) + T.rel (X n) Y := add_le_add (hb1 n) le_rfl
      _ = T.rel (X n) Y + T.rel Y (X n) := add_comm _ _
  have h2 : T.rel Y Y' ≤ 0 := ge_of_tendsto' h fun n =>
    calc T.rel Y Y' ≤ T.rel Y (X n) + T.rel (X n) Y' := T.relBound_2 _ _ _
      _ ≤ T.rel Y (X n) + T.rel (X n) Y := add_le_add le_rfl (hb2 n)
      _ = T.rel (X n) Y + T.rel Y (X n) := add_comm _ _
  have e : Y = Y' := le_antisymm (T.strict (le_antisymm h2 bot_le)) (T.strict (le_antisymm h1 bot_le))
  rw [e]
  exact hY'

end PureSupRightCommTheory

namespace NeTopOfLeNeTopAddNeTopTheory
variable {T : ClosedSubmoduleSystem} {ω : Module.Basis D ℤ O} {f : ℕ} {isoInProof_2 : ClosedBasisSubIsoData T ω f} {B : ClosedBasisSubPureData T ω f}

theorem tendstoRelMem (hf : 0 < f) {ι : Type} [Fintype ι] (A : ℕ → isoInProof_2.Q.toSubmoduleSystem.Sub ι) (A' : isoInProof_2.Q.toSubmoduleSystem.Sub ι)
    (hA : ∀ n, A n ∈ sublatticeSub_2 isoInProof_2 B ι)
    (h : Tendsto (fun n => isoInProof_2.Q.rel (A n) A' + isoInProof_2.Q.rel A' (A n)) atTop (𝓝 0)) : A' ∈ sublatticeSub_2 isoInProof_2 B ι := by
  have hT : Tendsto (fun n => T.rel (isoInProof_2.J ι (A n)) (isoInProof_2.J ι A') + T.rel (isoInProof_2.J ι A') (isoInProof_2.J ι (A n)))
      atTop (𝓝 0) := by
    simp_rw [isoInProof_2.hRelIdentity_3, ← mul_add]
    simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.natCast_ne_top f))
  have hC : isoInProof_2.J ι A' ∈ T.C (ι × D) := PureSupRightCommTheory.yMembership_24 _ _ (fun n => (hA n).1.1) hT
  have hIn : B.subalgebraInProof (isoInProof_2.J ι A') := by
    show Tendsto (fun φ : ℝ => T.rel (isoInProof_2.J ι A') (T.scale (-φ) (B.u ι))) atTop (𝓝 0)
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 hT) (ε / 2) (ENNReal.half_pos hε.ne')).exists
    filter_upwards [(ENNReal.tendsto_nhds_zero.1 (hA n).1.2) (ε / 2) (ENNReal.half_pos hε.ne')] with φ hφ
    calc T.rel (isoInProof_2.J ι A') (T.scale (-φ) (B.u ι))
        ≤ T.rel (isoInProof_2.J ι A') (isoInProof_2.J ι (A n)) + T.rel (isoInProof_2.J ι (A n)) (T.scale (-φ) (B.u ι)) := T.relBound_2 _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (le_add_self.trans hn) hφ
      _ = ε := ENNReal.add_halves ε
  obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 hT) 1 zero_lt_one).exists
  refine ⟨⟨hC, hIn⟩, ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(hA n).2, ?_⟩)
    (T.relBound_2 _ (isoInProof_2.J ι (A n)) _)⟩
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans hn)

theorem existsSublatticeSub_2 (hf : 0 < f) {ι : Type} [Fintype ι] (S : ℕ → isoInProof_2.Q.toSubmoduleSystem.Sub ι) (hS : ∀ n, S n ∈ sublatticeSub_2 isoInProof_2 B ι)
    (h : ∀ n : ℕ, S n = S (n + 1) ⊔ subInProof_43 isoInProof_2 (n : ℝ) ((isoInProof_2.subInProof_41 B).pow ι)) :
    ∃ S' ∈ sublatticeSub isoInProof_2 B ι, ∀ n : ℕ, S' ⊔ subInProof_43 isoInProof_2 (n : ℝ) ((isoInProof_2.subInProof_41 B).pow ι) = S n := by
  classical
  have ho : T.o.pow (ι × D) ∈ T.C (ι × D) := ClosedSubmoduleSystem.hSSIdentityMem
  have hu := B.subringClosure (κ := ι)
  have hu' := B.pureMem (κ := ι)
  have hLeSupRightIdentity_4 : B.u' ι ≤ T.o.pow (ι × D) := (le_sup_right : B.u' ι ≤ B.u ι ⊔ B.u' ι).trans (B.sup ι).le
  have hXC : ∀ n, isoInProof_2.J ι (S n) ∈ T.C (ι × D) := fun n => (hS n).1.1
  have hSubalgebraIdentity_33 : ∀ n, B.subalgebraInProof (isoInProof_2.J ι (S n)) := fun n => (hS n).1.2
  have hX : ∀ n : ℕ, isoInProof_2.J ι (S n) = isoInProof_2.J ι (S (n + 1)) ⊔ T.scale n (B.u ι) := fun n => by
    rw [h n, isoInProof_2.leAntisymmLeIffLeEq, hAEq]
  have hanti : ∀ n, isoInProof_2.J ι (S n) ≤ isoInProof_2.J ι (S 0) := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ k ih => exact (le_sup_left.trans (hX k).ge).trans ih
  have hAevalIdentity_19 : ∀ N : ℕ, isoInProof_2.J ι (S N) ⊔ T.scale N (B.u' ι) ∈ T.L (ι × D) := by
    intro N
    have hClosedBallMembership_2 : isoInProof_2.J ι (S N) ⊔ T.scale N (B.u' ι) ∈ T.C (ι × D) := (T.C _).sup_mem (hXC N) (T.scale_mem_C _ _ hu')
    refine (ClosedSubmoduleSystem.relIff hClosedBallMembership_2).2 ?_
    rw [← B.sup ι]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩) (relBound_39 _ _ _)
    · exact ne_top_of_le_ne_top (hS N).2 (relBound_26 _ le_sup_left)
    · refine ne_top_of_le_ne_top ?_ (relBound_26 _ le_sup_right)
      rw [(B.pure' ι).relEqENNReal (Nat.cast_nonneg N)]
      exact ENNReal.ofReal_ne_top
  have hcomp : ∀ n : ℕ, isoInProof_2.J ι (S n) ⊔ T.scale n (B.u' ι) =
      (isoInProof_2.J ι (S (n + 1)) ⊔ T.scale (n + 1 : ℕ) (B.u' ι)) ⊔ T.scale n (T.o.pow (ι × D)) := by
    intro n
    rw [B.appIdentity_8, hX n]
    have hle : T.scale ((n + 1 : ℕ) : ℝ) (B.u' ι) ≤ T.scale n (B.u' ι) :=
      ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by exact_mod_cast Nat.le_succ n) hu'
    apply le_antisymm
    · exact sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
        (le_sup_right.trans le_sup_right)
    · exact sup_le (sup_le (le_sup_left.trans le_sup_left) (hle.trans le_sup_right))
        (sup_le (le_sup_right.trans le_sup_left) le_sup_right)
  obtain ⟨U, boundInProof_9, hIccMembership⟩ := T.limit (fun N => isoInProof_2.J ι (S N) ⊔ T.scale N (B.u' ι)) hAevalIdentity_19 hcomp
  have hTendstoNhdsZero : ∀ n : ℕ, U ⊔ T.scale n (T.o.pow (ι × D)) = isoInProof_2.J ι (S n) ⊔ T.scale n (B.u' ι) := hIccMembership
  have hU0Impl : U ≤ isoInProof_2.J ι (S 0) := by
    refine ClosedSubmoduleSystem.sBound boundInProof_9 (hXC 0) fun φ => ?_
    calc U ≤ U ⊔ T.scale φ (T.o.pow (ι × D)) := le_sup_left
      _ = isoInProof_2.J ι (S φ) ⊔ T.scale φ (B.u' ι) := hTendstoNhdsZero φ
      _ ≤ isoInProof_2.J ι (S 0) ⊔ T.scale φ (T.o.pow (ι × D)) :=
        sup_le_sup (hanti φ) ((ClosedSubmoduleSystem.monotoneInProof _ hu' ho).2 hLeSupRightIdentity_4)
  have hSubalgebraIdentity_76 : B.subalgebraInProof U := ClosedBasisSubPureData.subalgebraInProof.mono B (hSubalgebraIdentity_33 0) hU0Impl
  have hSubConditionIdentity_2 : SubCondition_2 T ω U := fun a => by
    have hSubConditionIdentity : ∀ φ : ℕ, SubCondition_2 T ω (isoInProof_2.J ι (S φ) ⊔ T.scale φ (B.u' ι)) := fun φ =>
      unfoldSubmoduleSystem_2 T ω (isoInProof_2.leIffLe _) (unfoldClosed hu' (B.subCondition_3 ι) _)
    refine ClosedSubmoduleSystem.sBound (T.map_mem_C _ _ boundInProof_9) boundInProof_9 fun φ => ?_
    calc subInProof_36 T ω a U ≤ subInProof_36 T ω a (isoInProof_2.J ι (S φ) ⊔ T.scale φ (B.u' ι)) :=
          SubmoduleSystem.Sub.monoIdentity _ (le_sup_left.trans (hTendstoNhdsZero φ).le)
      _ ≤ isoInProof_2.J ι (S φ) ⊔ T.scale φ (B.u' ι) := hSubConditionIdentity φ a
      _ = U ⊔ T.scale φ (T.o.pow (ι × D)) := (hTendstoNhdsZero φ).symm
  have hUn : ∀ n : ℕ, U ⊔ T.scale n (B.u ι) = isoInProof_2.J ι (S n) := by
    intro n
    have hSubalgebraIdentity_52 : B.subalgebraInProof (U ⊔ T.scale n (B.u ι)) :=
      ClosedBasisSubPureData.subalgebraInProof.submoduleEqTop B hSubalgebraIdentity_76 (ClosedBasisSubPureData.subalgebraInProof.finrankEqSubmodule B hu (ClosedBasisSubPureData.subalgebraInProof_74 B) _)
    have he : U ⊔ T.scale n (B.u ι) ⊔ T.scale n (B.u' ι) = isoInProof_2.J ι (S n) ⊔ T.scale n (B.u' ι) := by
      rw [sup_assoc, ← B.appIdentity_8, hTendstoNhdsZero]
    have h1 := ClosedBasisSubPureData.relIdentity_59 B hSubalgebraIdentity_52 (hSubalgebraIdentity_33 n) (n : ℝ)
    have h2 := ClosedBasisSubPureData.relIdentity_59 B (hSubalgebraIdentity_33 n) hSubalgebraIdentity_52 (n : ℝ)
    rw [he, T.rel_eq_zero_of_le (le_refl (isoInProof_2.J ι (S n) ⊔ T.scale n (B.u' ι)))] at h1 h2
    exact le_antisymm (T.strict h1.symm) (T.strict h2.symm)
  have hJImpl : isoInProof_2.J ι (isoInProof_2.logIdealSub_2 U) = U := isoInProof_2.sIdentity_21 hSubConditionIdentity_2
  refine ⟨isoInProof_2.logIdealSub_2 U, ?_, fun n => ?_⟩
  · refine ⟨?_, ?_⟩ <;> rw [hJImpl]
    exacts [boundInProof_9, hSubalgebraIdentity_76]
  · apply (isoInProof_2.J ι).injective
    rw [isoInProof_2.leAntisymmLeIffLeEq, hAEq, hJImpl, hUn n]

end NeTopOfLeNeTopAddNeTopTheory

end ZeroFreeHalfPlane.Field

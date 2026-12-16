module
public import P.Framework.GaussianModels.StepRankIntegrals.SMembership
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.RelInfComm

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework

namespace SubmoduleSystem.Sub
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

open Classical in
def smul (q : R) (S : M.Sub ι) : M.Sub ι := S.map (q • 1)

theorem smulEqMatrix [DecidableEq ι] (q : R) (S : M.Sub ι) : S.smul q = S.map (q • (1 : Matrix ι ι R)) :=
  aEqB fun y => by simp [smul, Sub.map, actIdentity]
theorem smulIff {q : R} {S : M.Sub ι} {y} : y ∈ (S.smul q).1 ↔ ∃ x ∈ S.1, q • x = y := by
  simp [smul, Sub.map, actIdentity]
theorem smulLeS (q : R) (S : M.Sub ι) : S.smul q ≤ S := fun y hy => by
  obtain ⟨x, hx, rfl⟩ := smulIff.1 hy; exact S.1.smul_mem q hx
theorem smulIdentity_12 (q : R) (S S' : M.Sub ι) : (S ⊔ S').smul q = S.smul q ⊔ S'.smul q :=
  Subtype.ext (Submodule.map_sup S.1 S'.1 _)
theorem smulEqS (S : M.Sub ι) : S.smul 1 = S := aEqB fun y => by simp [smulIff]
theorem smulIdentity_13 (p q : R) (S : M.Sub ι) : S.smul (p * q) = (S.smul q).smul p :=
  aEqB fun y => by simp [smulIff, mul_smul]
theorem smulIdentity_8 (q : R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).smul q = (S.smul q).map t :=
  aEqB fun y => by simp [smulIff]
theorem directSumSubmodulesEqSmul (q : R) (S : M.Sub ι) (B : M.Sub κ) : (S.directSum B).smul q = (S.smul q).directSum (B.smul q) := by
  refine aEqB fun y => ⟨fun hy => ?_, fun ⟨h₁, h₂⟩ => ?_⟩
  · obtain ⟨x, ⟨h₁, h₂⟩, rfl⟩ := smulIff.1 hy
    exact ⟨smulIff.2 ⟨_, h₁, rfl⟩, smulIff.2 ⟨_, h₂, rfl⟩⟩
  · obtain ⟨a, ha, singleIdentity⟩ := smulIff.1 h₁
    obtain ⟨b, hb, evalIdentity⟩ := smulIff.1 h₂
    exact smulIff.2 ⟨Sum.elim a b, ⟨ha, hb⟩, funext (Sum.rec (congrFun singleIdentity) (congrFun evalIdentity))⟩
theorem smulIdentity_11 (q : R) (U : M.Sub Unit) : (U.pow ι).smul q = (U.smul q).pow ι := by
  refine aEqB fun y => ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := smulIff.1 hy
    exact aevalMemSubmodule_3.2 fun i => smulIff.2 ⟨_, aevalMemSubmodule_3.1 hx i, rfl⟩
  · choose a ha e using fun i => smulIff.1 (aevalMemSubmodule_3.1 hy i)
    exact smulIff.2 ⟨fun i => a i (), aevalMemSubmodule_3.2 ha, funext fun i => congrFun (e i) ()⟩
theorem comapSubmoduleEqSmul [DecidableEq κ] {q : R} (t : Matrix κ ι R) {S : M.Sub ι} {B : M.Sub κ}
    (h : (S.map t ⊔ B) ⊓ comap (q • (1 : Matrix κ κ R)) ⊥ = ⊥) :
    (S ⊓ B.comap t).smul q = S.smul q ⊓ (B.smul q).comap t := by
  refine aEqB fun y => ⟨fun hy => ?_, fun ⟨hy, hy'⟩ => ?_⟩
  · obtain ⟨x, ⟨hx, hx'⟩, rfl⟩ := smulIff.1 hy
    exact ⟨smulIff.2 ⟨x, hx, rfl⟩, smulIff.2 ⟨_, hx', (map_smul _ q x).symm⟩⟩
  obtain ⟨x, hx, rfl⟩ := smulIff.1 hy
  obtain ⟨b, hb, evalIdentity⟩ := smulIff.1 hy'
  have hz : arithmeticAction M.W t x - b ∈ (⊥ : M.Sub κ).1 :=
    h ▸ ⟨sub_mem (Submodule.mem_sup_left ⟨x, hx, rfl⟩) (Submodule.mem_sup_right hb), by simp [actIdentity, smul_sub, evalIdentity]⟩
  exact smulIff.2 ⟨x, ⟨hx, show arithmeticAction M.W t x ∈ B.1 from sub_eq_zero.1 (subIff_3.1 hz) ▸ hb⟩, rfl⟩
theorem sLeSmul {p q : R} (h : IsCoprime p q) (S : M.Sub ι) : S ≤ S.smul p ⊔ S.smul q := by
  obtain ⟨a, b, e⟩ := h
  refine fun x hx => addIff_3.2 ⟨_, smulIff.2 ⟨a • x, S.1.smul_mem a hx, rfl⟩, _,
    smulIff.2 ⟨b • x, S.1.smul_mem b hx, rfl⟩, ?_⟩
  rw [smul_smul, smul_smul, ← add_smul, mul_comm p, mul_comm q, e, one_smul]
end SubmoduleSystem.Sub

namespace ClosedSubmoduleSystem
open SubmoduleSystem.Sub
variable {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι} {q : ℤ} {t : ℝ}

theorem smulMembership (q : ℤ) (hS : S ∈ T.C ι) : S.smul q ∈ T.C ι := T.map_mem_C _ _ hS
theorem smulIdentity (t : ℝ) (q : ℤ) (hS : S ∈ T.C ι) : T.scale t (S.smul q) = (T.scale t S).smul q := mapMatrixEqUnits t _ hS
private theorem relBound_78 (q : ℤ) (X Y : T.Sub ι) : T.rel (X.smul q) (Y.smul q) ≤ T.rel X Y := by
  classical
  rw [smulEqMatrix, smulEqMatrix, T.toMeasuredSubmoduleSystem.relIdentity_21]; exact T.toMeasuredSubmoduleSystem.relBound _ le_sup_left

variable (T q t) in
structure LocSubmoduleCondition_2 (S : T.Sub ι) : Prop where
  mem : S ∈ T.C ι
  eq : S.smul q = T.scale t S

namespace LocSubmoduleCondition_2
theorem finrankEqSubmodule (h : T.LocSubmoduleCondition_2 q t S) (s : ℝ) : T.LocSubmoduleCondition_2 q t (T.scale s S) :=
  ⟨T.scale_mem_C s S h.mem, by rw [← smulIdentity s q h.mem, h.eq, ← singleEqMul _ _ h.mem, ← singleEqMul _ _ h.mem, add_comm]⟩
theorem submoduleEqTop (h : T.LocSubmoduleCondition_2 q t S) (h' : T.LocSubmoduleCondition_2 q t S') : T.LocSubmoduleCondition_2 q t (S ⊔ S') :=
  ⟨(T.C ι).supClosed h.mem h'.mem, by rw [smulIdentity_12, h.eq, h'.eq, supMemHSEq t h.mem h'.mem]⟩
theorem map (h : T.LocSubmoduleCondition_2 q t S) (g : Matrix κ ι ℤ) : T.LocSubmoduleCondition_2 q t (S.map g) :=
  ⟨T.map_mem_C g S h.mem, by rw [smulIdentity_8, h.eq, mapMatrixEqUnits t g h.mem]⟩
theorem directSumSubmodules (h : T.LocSubmoduleCondition_2 q t S) {B : T.Sub κ} (h' : T.LocSubmoduleCondition_2 q t B) : T.LocSubmoduleCondition_2 q t (S.directSum B) :=
  ⟨T.directSum_mem_C S h.mem B h'.mem, by rw [directSumSubmodulesEqSmul, h.eq, h'.eq, directSumSubmodulesIdentity_7 t h.mem h'.mem]⟩
theorem pow {U : T.Sub Unit} (h : T.LocSubmoduleCondition_2 q t U) (ι : Type) [Fintype ι] : T.LocSubmoduleCondition_2 q t (U.pow ι) :=
  ⟨ClosedSubmoduleSystem.comapLinearMap h.mem, by rw [SubmoduleSystem.Sub.smulIdentity_11, h.eq, univIdentitySupIdentityEq t h.mem]⟩

variable (ho : T.LocSubmoduleCondition_2 q t T.o)
include ho
theorem comapSubmoduleEqBot_7 [DecidableEq ι] (h : T.LocSubmoduleCondition_2 q t S) : S ⊓ SubmoduleSystem.Sub.comap (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  refine le_bot_iff.1 (sBound (T.inf_comap_mem_C _ S h.mem ⊥ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => ?_)
  have hP := (ho.pow ι).finrankEqSubmodule φ
  have hA := h.submoduleEqTop hP
  have e := T.toMeasuredSubmoduleSystem.relIdentity_8 (q • (1 : Matrix ι ι ℤ)) (le_sup_right : T.scale φ (T.o.pow ι) ≤ S ⊔ _)
  rw [← smulEqMatrix, ← smulEqMatrix, hA.eq, hP.eq, relEqENNReal t hA.mem hP.mem] at e
  have fin := relDistinct_6 (isomMem φ h.mem) (hSTendstoMem φ (T.pow_mem ι))
  have z := (ENNReal.add_right_inj fin).1 (e.symm.trans (add_zero _).symm)
  exact (inf_le_inf_right _ le_sup_left).trans ((T.strict z).trans le_sup_right)
theorem comapSubmodule_2 (h : T.LocSubmoduleCondition_2 q t S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (h' : T.LocSubmoduleCondition_2 q t B) :
    T.LocSubmoduleCondition_2 q t (S ⊓ B.comap g) := by
  classical
  refine ⟨T.inf_comap_mem_C g S h.mem B h'.mem, ?_⟩
  rw [comapSubmoduleEqSmul g (comapSubmoduleEqBot_7 ho ((h.map g).submoduleEqTop h')), h.eq, h'.eq, comapSubmoduleIdentity_8 t g h.mem h'.mem]
theorem eval {A : Type} {U : A → T.Sub Unit} (hU : ∀ a, T.LocSubmoduleCondition_2 q t (U a)) (e : GenDirectSumSubmodulesMatrixSubCases ℤ A ι) :
    T.LocSubmoduleCondition_2 q t (e.eval U) := by
  induction e with
  | gen a => exact hU a
  | directSumSubmodules e e' ih ih' => exact ih.directSumSubmodules ih'
  | map g _ e ih => exact ih.map g
  | elimFromRows g e e' ih ih' => exact comapSubmodule_2 ho ih g ih'
theorem leAntisymmGen {A : Type} {U : A → T.Sub Unit} (gen : T.toLatticeSystem.GeneralPositionImpl U) (hU : ∀ a, T.LocSubmoduleCondition_2 q t (U a))
    (hS : S ∈ T.L ι) : T.LocSubmoduleCondition_2 q t S := by
  have hC := T.L_le_C ι hS
  refine ⟨hC, le_antisymm (T.toCompleteMeasuredSubmoduleSystem.aLeB_3 fun ε hε => ?_)
    (T.toCompleteMeasuredSubmoduleSystem.aLeB_3 fun ε hε => ?_)⟩ <;> obtain ⟨e, he⟩ := gen.2 ι S hS ε hε
  · have hE := eval ho hU e
    refine (T.relBound_2 _ ((e.eval U).smul q) _).trans ((add_le_add (relBound_78 q S _) ?_).trans he.le)
    rw [hE.eq, relEqENNReal t hE.mem hC]
  · have hE := eval ho hU e
    refine (T.relBound_2 _ ((e.eval U).smul q) _).trans ((add_le_add ?_ (relBound_78 q _ S)).trans he.le)
    rw [hE.eq, relEqENNReal t hC hE.mem]
theorem smulGen {A : Type} {U : A → T.Sub Unit} (gen : T.toLatticeSystem.GeneralPositionImpl U) (hU : ∀ a, T.LocSubmoduleCondition_2 q t (U a))
    (hS : S ∈ T.C ι) : T.LocSubmoduleCondition_2 q t S := by
  have hW : ∀ ψ : ℝ, T.subInProof ψ (S.smul q) = T.subInProof ψ (T.scale t S) := fun ψ => by
    have hP := (ho.pow ι).finrankEqSubmodule (ψ - t)
    have hw := (leAntisymmGen ho gen hU (isomMem (ψ - t) hS)).eq
    unfold subInProof at hw ⊢
    rwa [smulIdentity_12, hP.eq, supMemHSEq t hS hP.mem, ← singleEqMul _ _ hSSIdentityMem, add_sub_cancel] at hw
  exact ⟨hS, le_antisymm (sBound (smulMembership q hS) (T.scale_mem_C t S hS) fun φ => hW φ ▸ isAdmissibleReflLe _ _)
    (sBound (T.scale_mem_C t S hS) (smulMembership q hS) fun φ => hW φ ▸ isAdmissibleReflLe _ _)⟩
end LocSubmoduleCondition_2

theorem tendstoGtRel_11 (hS : S ∈ T.C ι) (φ : ℝ) :
    Tendsto (fun k : ℕ => T.rel (T.scale k S) (T.scale φ (T.o.pow ι))) atTop (𝓝 0) := by
  have tendstoGtCoeff := T.tails _ (isomMem 0 hS)
  have tl' : Tendsto (fun ψ : ℝ => T.rel (T.subInProof 0 S) (T.scale (-ψ) (T.o.pow ι))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendstoGtCoeff (fun _ => zero_le) fun _ => le_self_add
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tl'.comp (tendsto_atTop_add_const_right _ (-φ) tendsto_natCast_atTop_atTop)) (fun _ => zero_le) fun k => ?_
  have e : T.scale φ (T.o.pow ι) = T.scale k (T.scale (-((k : ℝ) + -φ)) (T.o.pow ι)) := by
    rw [← singleEqMul _ _ hSSIdentityMem]; congr 1; ring
  show _ ≤ T.rel (T.subInProof 0 S) (T.scale (-((k : ℝ) + -φ)) (T.o.pow ι))
  rw [e, relEqENNReal _ hS (T.scale_mem_C _ _ hSSIdentityMem)]
  exact T.toMeasuredSubmoduleSystem.relBound_3 (isAdmissibleReflLe 0 S) _

section Prime
variable {ℓ : ℕ} (h : ∀ {ι : Type} [Fintype ι], ∀ S ∈ T.C ι, S.smul (ℓ : ℤ) = T.scale 1 S)
include h
theorem smulIdentity_16 (hS : S ∈ T.C ι) (k : ℕ) : S.smul ((ℓ : ℤ) ^ k) = T.scale k S := by
  induction k with
  | zero => simp [SubmoduleSystem.Sub.smulEqS, sIdentity hS]
  | succ k ih =>
    rw [pow_succ', SubmoduleSystem.Sub.smulIdentity_13, ih, h _ (T.scale_mem_C _ _ hS), ← singleEqMul _ _ hS]
    congr 1; push_cast; ring
theorem smulEqS_2 (hq : IsCoprime q ℓ) (hS : S ∈ T.C ι) : S.smul q = S := by
  refine le_antisymm (smulLeS q S) (sBound hS (smulMembership q hS) fun φ => T.strict ?_)
  refine le_antisymm (ge_of_tendsto' (tendstoGtRel_11 hS φ) fun k => ?_) zero_le
  calc T.rel S (T.subInProof φ (S.smul q)) ≤ T.rel (S.smul q ⊔ T.scale k S) (S.smul q ⊔ T.scale φ (T.o.pow ι)) :=
        T.toMeasuredSubmoduleSystem.relBound_3 (by rw [← smulIdentity_16 h hS k]; exact sLeSmul hq.pow_right S) _
    _ ≤ T.rel (S.smul q) (S.smul q) + T.rel (T.scale k S) (T.scale φ (T.o.pow ι)) := T.toMeasuredSubmoduleSystem.relBound_9 _ _ _ _
    _ = _ := by rw [T.toMeasuredSubmoduleSystem.relEqZero_2, zero_add]
theorem padicValIntDvdHq (hℓ : ℓ.Prime) : T.SubmoduleSystemSubCondition ℓ := by
  intro ι _ _ S hS q hq
  have hp := Nat.prime_iff_prime_int.mp hℓ
  obtain ⟨r, hr, hnd⟩ := (FiniteMultiplicity.of_prime_left hp hq).exists_eq_pow_mul_and_not_dvd
  rw [← smulEqMatrix, padicValInt.of_ne_one_ne_zero, ← smulIdentity_16 h hS]
  nth_rw 1 [hr]
  rw [SubmoduleSystem.Sub.smulIdentity_13, smulEqS_2 h (hp.coprime_iff_not_dvd.2 hnd).symm hS]
end Prime
end ClosedSubmoduleSystem

end ArithmeticProofFramework

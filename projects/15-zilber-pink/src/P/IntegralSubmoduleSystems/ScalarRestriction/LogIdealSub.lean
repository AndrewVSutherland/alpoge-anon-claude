module
public import P.IntegralSubmoduleSystems.ScalarRestriction.ClosedBasisSubIsoData
public import P.IntegralSubmoduleSystems.ScalarRestriction.SIdentity2

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

section leIffLe_3
variable {R : Type} [CommRing R] {M : MeasuredSubmoduleSystem.{0} R} {ι : Type} [Fintype ι]

theorem relIdentity_67 (A B : M.toSubmoduleSystem.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  have h := M.rel_map (1 : Matrix ι ι R) A B
  simpa only [SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.comapIffValuation_4] using h

theorem relBound_30 {A A' : M.toSubmoduleSystem.Sub ι} (h : A ≤ A') (B : M.toSubmoduleSystem.Sub ι) : M.rel A B ≤ M.rel A' B := by
  calc M.rel A B ≤ M.rel A A' + M.rel A' B := M.relBound_2 A A' B
    _ = M.rel A' B := by rw [M.rel_eq_zero_of_le h, zero_add]

theorem relBound_26 (A : M.toSubmoduleSystem.Sub ι) {B B' : M.toSubmoduleSystem.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  calc M.rel A B' ≤ M.rel A B + M.rel B B' := M.relBound_2 A B B'
    _ = M.rel A B := by rw [M.rel_eq_zero_of_le h, add_zero]

theorem relBound_39 (A A' B : M.toSubmoduleSystem.Sub ι) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B := by
  rw [← relIdentity_67 (A ⊔ A') B, sup_assoc, M.rel_add (le_sup_right : B ≤ A' ⊔ B) le_sup_right,
    relIdentity_67, relIdentity_67]
  exact add_le_add (relBound_26 A le_sup_right) le_rfl

theorem relBound_43 (A B B' : M.toSubmoduleSystem.Sub ι) : M.rel A (B ⊓ B') ≤ M.rel A B + M.rel A B' := by
  rw [← M.rel_inf A (B ⊓ B')]
  calc M.rel A (A ⊓ (B ⊓ B')) ≤ M.rel A (A ⊓ B) + M.rel (A ⊓ B) (A ⊓ (B ⊓ B')) := M.relBound_2 _ _ _
    _ = M.rel A B + M.rel (A ⊓ B) B' := by rw [M.rel_inf, ← inf_assoc, M.rel_inf]
    _ ≤ M.rel A B + M.rel A B' := add_le_add le_rfl (relBound_30 inf_le_left B')

theorem relIdentity_48 (A : M.toSubmoduleSystem.Sub ι) {B C : M.toSubmoduleSystem.Sub ι} (h : B ≤ C) : M.rel (A ⊔ B) C = M.rel A C := by
  rw [← relIdentity_67 (A ⊔ B) C, sup_assoc, sup_eq_right.2 h, relIdentity_67]

end leIffLe_3

theorem subtypeSubmoduleSystemEq {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} {ι : Type} [Fintype ι] {a c : M.Sub ι} (b : M.Sub ι)
    (h : a ≤ c) : (a ⊔ b) ⊓ c = a ⊔ b ⊓ c := by
  apply Subtype.ext
  simp only [SubmoduleSystem.Sub.subMatrixEq, SubmoduleSystem.Sub.subMatrixEq_2]
  exact sup_inf_assoc_of_le _ (SubmoduleSystem.Sub.iffIffConst.1 h)

section Stable
variable (T : ClosedSubmoduleSystem) (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ]

theorem unfoldSubmoduleSystem_2 {S S' : T.Sub (κ × D)} (h : SubCondition_2 T ω S) (h' : SubCondition_2 T ω S') :
    SubCondition_2 T ω (S ⊔ S') := fun a => by
  unfold subInProof_36 subInProof_33 at *
  rw [SubmoduleSystem.Sub.subDirectSumSubmodules]
  exact sup_le_sup (h a) (h' a)

theorem unfoldLeInf {S S' : T.Sub (κ × D)} (h : SubCondition_2 T ω S) (h' : SubCondition_2 T ω S') :
    SubCondition_2 T ω (S ⊓ S') := fun a => by
  unfold subInProof_36 subInProof_33 at *
  exact le_inf ((SubmoduleSystem.Sub.monoIdentity _ inf_le_left).trans (h a)) ((SubmoduleSystem.Sub.monoIdentity _ inf_le_right).trans (h' a))

theorem subInProof_183 : SubCondition_2 T ω (⊥ : T.Sub (κ × D)) := fun a => by
  unfold subInProof_36 subInProof_33; rw [SubmoduleSystem.Sub.subEqBot_2]

end Stable

namespace ClosedBasisSubIsoData
variable {T : ClosedSubmoduleSystem} {ω : Module.Basis D ℤ O} {f : ℕ} (isoInProof_2 : ClosedBasisSubIsoData T ω f) {κ : Type} [Fintype κ]

theorem leIffLe [DecidableEq κ] (A : isoInProof_2.Q.toSubmoduleSystem.Sub κ) : SubCondition_2 T ω (isoInProof_2.J κ A) :=
  (isoInProof_2.subInProof_94 (isoInProof_2.J κ A)).1 ⟨A, rfl⟩

theorem sIdentity_88 [DecidableEq κ] {S : T.Sub (κ × D)} (h : SubCondition_2 T ω S) : ∃ A, isoInProof_2.J κ A = S :=
  (isoInProof_2.subInProof_94 S).2 h

theorem leAntisymmLeIffLeEq (A B : isoInProof_2.Q.toSubmoduleSystem.Sub κ) : isoInProof_2.J κ (A ⊔ B) = isoInProof_2.J κ A ⊔ isoInProof_2.J κ B := by
  classical
  obtain ⟨X, hX⟩ := isoInProof_2.sIdentity_88 (unfoldSubmoduleSystem_2 T ω (isoInProof_2.leIffLe A) (isoInProof_2.leIffLe B))
  apply le_antisymm
  · rw [← hX]
    refine (isoInProof_2.J κ).le_iff_le.2 (sup_le ((isoInProof_2.J κ).le_iff_le.1 ?_) ((isoInProof_2.J κ).le_iff_le.1 ?_)) <;> rw [hX]
    exacts [le_sup_left, le_sup_right]
  · exact sup_le ((isoInProof_2.J κ).monotone le_sup_left) ((isoInProof_2.J κ).monotone le_sup_right)

theorem leAntisymmLeInfEq (A B : isoInProof_2.Q.toSubmoduleSystem.Sub κ) : isoInProof_2.J κ (A ⊓ B) = isoInProof_2.J κ A ⊓ isoInProof_2.J κ B := by
  classical
  obtain ⟨X, hX⟩ := isoInProof_2.sIdentity_88 (unfoldLeInf T ω (isoInProof_2.leIffLe A) (isoInProof_2.leIffLe B))
  apply le_antisymm
  · exact le_inf ((isoInProof_2.J κ).monotone inf_le_left) ((isoInProof_2.J κ).monotone inf_le_right)
  · rw [← hX]
    refine (isoInProof_2.J κ).le_iff_le.2 (le_inf ((isoInProof_2.J κ).le_iff_le.1 ?_) ((isoInProof_2.J κ).le_iff_le.1 ?_)) <;> rw [hX]
    exacts [inf_le_left, inf_le_right]

theorem botIdentity_28 : isoInProof_2.J κ ⊥ = ⊥ := by
  classical
  obtain ⟨X, hX⟩ := isoInProof_2.sIdentity_88 (subInProof_183 T ω (κ := κ))
  exact le_antisymm (((isoInProof_2.J κ).monotone bot_le).trans hX.le) bot_le

open Classical in
def logIdealSub_2 (S : T.Sub (κ × D)) : isoInProof_2.Q.toSubmoduleSystem.Sub κ := if h : ∃ A, isoInProof_2.J κ A = S then h.choose else ⊥

theorem sIdentity_21 [DecidableEq κ] {S : T.Sub (κ × D)} (h : SubCondition_2 T ω S) : isoInProof_2.J κ (isoInProof_2.logIdealSub_2 S) = S := by
  have h' := isoInProof_2.sIdentity_88 h
  unfold logIdealSub_2
  rw [dif_pos h']
  exact h'.choose_spec

theorem idealIdentity_5 (hf : 0 < f) (A B : isoInProof_2.Q.toSubmoduleSystem.Sub κ) :
    isoInProof_2.Q.rel A B = (f : ℝ≥0∞)⁻¹ * T.rel (isoInProof_2.J κ A) (isoInProof_2.J κ B) := by
  have h0 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf.ne'
  rw [isoInProof_2.hRelIdentity_3, ← mul_assoc, ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top f), one_mul]

theorem relIff_3 (hf : 0 < f) (A B : isoInProof_2.Q.toSubmoduleSystem.Sub κ) :
    isoInProof_2.Q.rel A B ≠ ∞ ↔ T.rel (isoInProof_2.J κ A) (isoInProof_2.J κ B) ≠ ∞ := by
  have h0 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf.ne'
  rw [isoInProof_2.hRelIdentity_3]
  constructor
  · intro h
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top f) h
  · intro h h'
    exact h (by rw [h', ENNReal.mul_top h0])

theorem tendstoGtRel {α : Type} {l : Filter α} (hf : 0 < f) (A B : α → isoInProof_2.Q.toSubmoduleSystem.Sub κ)
    (h : Tendsto (fun a => T.rel (isoInProof_2.J κ (A a)) (isoInProof_2.J κ (B a))) l (𝓝 0)) :
    Tendsto (fun a => isoInProof_2.Q.rel (A a) (B a)) l (𝓝 0) := by
  simp_rw [isoInProof_2.idealIdentity_5 hf]
  have := ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.inv_ne_top.2 (show (f : ℝ≥0∞) ≠ 0 by exact_mod_cast hf.ne')))
  simpa using this

end ClosedBasisSubIsoData

end ZeroFreeHalfPlane.Field

module
public import P.IntegralSubmoduleSystems.ScalarRestriction.SupInsertSub

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem comapSubmoduleEqSub_6 {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) (A : M.Sub ι) :
    A.comap s = (A ⊓ (⊥ : M.Sub ι).comap (1 - s * t)).map t := by
  ext y
  simp only [SubmoduleSystem.Sub.comapSubmoduleEqComap, SubmoduleSystem.Sub.arithmeticActionIdentity_14, SubmoduleSystem.Sub.subMatrixEq, SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_comap,
    Submodule.mem_map, Submodule.mem_inf, Submodule.mem_bot]
  constructor
  · intro hy
    refine ⟨arithmeticAction M.W s y, ⟨hy, ?_⟩, ?_⟩
    · rw [arithmeticActionIdentity_8, arithmeticActionEqEval, ← arithmeticActionIdentity_4, arithmeticActionIdentity_4 t s, h, arithmeticActionEqEval, sub_self]
    · rw [arithmeticActionIdentity_4, h, arithmeticActionEqEval]
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    rw [arithmeticActionIdentity_8, arithmeticActionEqEval, sub_eq_zero] at hx0
    rw [arithmeticActionIdentity_4, ← hx0]
    exact hx

theorem ClosedBasisSubPureData.relDistinct_20 {T : ClosedSubmoduleSystem} {ω : Module.Basis D ℤ O} {f : ℕ} (B : ClosedBasisSubPureData T ω f) {κ : Type}
    [Fintype κ] {X : T.Sub (κ × D)} (h : B.subalgebraInProof X) : T.rel X (B.u κ) ≠ ∞ := by
  obtain ⟨φ, hφ, hConstantCoeffEqZero⟩ := ((h.eventually (gt_mem_nhds zero_lt_one)).and (eventually_ge_atTop (0 : ℝ))).exists
  have h2 : T.rel (T.scale (-φ) (B.u κ)) (B.u κ) ≠ ∞ := by
    have e := ClosedSubmoduleSystem.relEqENNReal φ (T.scale_mem_C (-φ) _ (B.subringClosure (κ := κ))) (B.subringClosure (κ := κ))
    rw [← ClosedSubmoduleSystem.singleEqMul _ _ B.subringClosure, add_neg_cancel, ClosedSubmoduleSystem.sIdentity B.subringClosure] at e
    rw [← e, (B.pure κ).relEqENNReal hConstantCoeffEqZero]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_lt hφ, h2⟩) (T.relBound_2 _ _ _)

namespace NeTopOfLeNeTopAddNeTopTheory
variable {T : ClosedSubmoduleSystem} {ω : Module.Basis D ℤ O} {f : ℕ} (isoInProof_2 : ClosedBasisSubIsoData T ω f) (B : ClosedBasisSubPureData T ω f)

def sublatticeSub (κ : Type) [Fintype κ] : Sublattice (isoInProof_2.Q.toSubmoduleSystem.Sub κ) where
  carrier := {A | isoInProof_2.J κ A ∈ T.C (κ × D) ∧ B.subalgebraInProof (isoInProof_2.J κ A)}
  supClosed' := fun A hA A' hA' => by
    refine ⟨?_, ?_⟩ <;> rw [isoInProof_2.leAntisymmLeIffLeEq]
    exacts [(T.C _).sup_mem hA.1 hA'.1, ClosedBasisSubPureData.subalgebraInProof.submoduleEqTop B hA.2 hA'.2]
  infClosed' := fun A hA A' hA' => by
    refine ⟨?_, ?_⟩ <;> rw [isoInProof_2.leAntisymmLeInfEq]
    exacts [(T.C _).inf_mem hA.1 hA'.1, ClosedBasisSubPureData.subalgebraInProof.mono B hA.2 inf_le_left]

def sublatticeSub_2 (κ : Type) [Fintype κ] : Sublattice (isoInProof_2.Q.toSubmoduleSystem.Sub κ) where
  carrier := {A | A ∈ sublatticeSub isoInProof_2 B κ ∧ T.rel (B.u κ) (isoInProof_2.J κ A) ≠ ∞}
  supClosed' := fun A hA A' hA' => by
    refine ⟨(sublatticeSub isoInProof_2 B κ).sup_mem hA.1 hA'.1, ?_⟩
    rw [isoInProof_2.leAntisymmLeIffLeEq]
    exact ne_top_of_le_ne_top hA.2 (relBound_26 _ le_sup_left)
  infClosed' := fun A hA A' hA' => by
    refine ⟨(sublatticeSub isoInProof_2 B κ).inf_mem hA.1 hA'.1, ?_⟩
    rw [isoInProof_2.leAntisymmLeInfEq]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA.2, hA'.2⟩) (relBound_43 _ _ _)

def subInProof_43 (r : ℝ) {κ : Type} [Fintype κ] (A : isoInProof_2.Q.toSubmoduleSystem.Sub κ) : isoInProof_2.Q.toSubmoduleSystem.Sub κ := isoInProof_2.logIdealSub_2 (T.scale r (isoInProof_2.J κ A))

variable {isoInProof_2 B}

theorem sIdentityEq_3 {κ : Type} [Fintype κ] {A : isoInProof_2.Q.toSubmoduleSystem.Sub κ} (hA : A ∈ sublatticeSub isoInProof_2 B κ) (r : ℝ) :
    isoInProof_2.J κ (subInProof_43 isoInProof_2 r A) = T.scale r (isoInProof_2.J κ A) := by
  classical
  exact isoInProof_2.sIdentity_21 (unfoldClosed hA.1 (isoInProof_2.leIffLe A) r)

theorem sublatticeSubMembership {κ : Type} [Fintype κ] {A : isoInProof_2.Q.toSubmoduleSystem.Sub κ} (hA : A ∈ sublatticeSub isoInProof_2 B κ) (r : ℝ) :
    subInProof_43 isoInProof_2 r A ∈ sublatticeSub isoInProof_2 B κ := by
  refine ⟨?_, ?_⟩ <;> rw [sIdentityEq_3 hA]
  exacts [T.scale_mem_C _ _ hA.1, ClosedBasisSubPureData.subalgebraInProof.finrankEqSubmodule B hA.1 hA.2 r]

theorem sublatticeSubMembership_6 (κ : Type) [Fintype κ] : (isoInProof_2.subInProof_41 B).pow κ ∈ sublatticeSub isoInProof_2 B κ := by
  refine ⟨?_, ?_⟩ <;> rw [isoInProof_2.leAntisymmUnivEq]
  exacts [B.subringClosure, ClosedBasisSubPureData.subalgebraInProof_74 B]

theorem sublatticeSubMembership_2 (κ : Type) [Fintype κ] : (isoInProof_2.subInProof_41 B).pow κ ∈ sublatticeSub_2 isoInProof_2 B κ :=
  ⟨sublatticeSubMembership_6 κ, by rw [isoInProof_2.leAntisymmUnivEq, T.rel_eq_zero_of_le le_rfl]; exact ENNReal.zero_ne_top⟩

theorem hAEq (κ : Type) [Fintype κ] (r : ℝ) :
    isoInProof_2.J κ (subInProof_43 isoInProof_2 r ((isoInProof_2.subInProof_41 B).pow κ)) = T.scale r (B.u κ) := by
  rw [sIdentityEq_3 (sublatticeSubMembership_6 κ), isoInProof_2.leAntisymmUnivEq]

end NeTopOfLeNeTopAddNeTopTheory

end ZeroFreeHalfPlane.Field

module
public import P.IntegralSubmoduleSystems.ScalarRestriction.SublatticeSub

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace NeTopOfLeNeTopAddNeTopTheory
variable {T : ClosedSubmoduleSystem} {ω : Module.Basis D ℤ O} {f : ℕ} {isoInProof_2 : ClosedBasisSubIsoData T ω f} {B : ClosedBasisSubPureData T ω f}

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem hAEq_2 (κ : Type) [Fintype κ] : isoInProof_2.J κ ((isoInProof_2.subInProof_41 B).pow κ) = B.u κ := isoInProof_2.leAntisymmUnivEq B κ

theorem castEq_3 (t : Matrix κ ι ℤ) (A : isoInProof_2.Q.toSubmoduleSystem.Sub ι) :
    isoInProof_2.J κ (A.map t) = (isoInProof_2.J ι A).map (idealMemAdjoin ω (toidealMvPowerSeries t)) := isoInProof_2.castInProof_5 t A

theorem comapSubmoduleIdentity_108 (t : Matrix κ ι ℤ) (A : isoInProof_2.Q.toSubmoduleSystem.Sub κ) :
    isoInProof_2.J ι (A.comap t) = (isoInProof_2.J κ A).comap (idealMemAdjoin ω (toidealMvPowerSeries t)) := isoInProof_2.matrixSub_13 t A

theorem sIdentityEq_7 {A : isoInProof_2.Q.toSubmoduleSystem.Sub κ} (hA : isoInProof_2.J κ A ∈ T.C (κ × D)) (r : ℝ) :
    isoInProof_2.J κ (subInProof_43 isoInProof_2 r A) = T.scale r (isoInProof_2.J κ A) := by
  classical
  exact isoInProof_2.sIdentity_21 (unfoldClosed hA (isoInProof_2.leIffLe A) r)

theorem comapSubmoduleBound_13 (t : Matrix κ ι ℤ) : B.u ι ≤ (B.u κ).comap (idealMemAdjoin ω (toidealMvPowerSeries t)) :=
  SubmoduleSystem.Sub.comapSubmoduleIff.1 (B.op (toidealMvPowerSeries t))

theorem subMemSublatticeSub : (⊥ : isoInProof_2.Q.toSubmoduleSystem.Sub κ) ∈ sublatticeSub isoInProof_2 B κ := by
  refine ⟨?_, ?_⟩ <;> rw [isoInProof_2.botIdentity_28]
  exacts [T.bot_mem' _, ClosedBasisSubPureData.subalgebraSub B]

theorem sublatticeSubMembership_15 (t : Matrix κ ι ℤ) : ∀ S ∈ sublatticeSub isoInProof_2 B ι, S.map t ∈ sublatticeSub isoInProof_2 B κ := by
  intro S hS
  refine ⟨?_, ?_⟩ <;> rw [castEq_3]
  exacts [T.map_mem_C _ _ hS.1, ClosedBasisSubPureData.subalgebraInProof.optionEquivLeftEqAeval_3 B hS.2 (toidealMvPowerSeries t)]

theorem sublatticeSubMembership_11 (t : Matrix κ ι ℤ) : ∀ S ∈ sublatticeSub isoInProof_2 B ι, ∀ S' ∈ sublatticeSub isoInProof_2 B κ, S ⊓ S'.comap t ∈ sublatticeSub isoInProof_2 B ι := by
  intro S hS S' hS'
  refine ⟨?_, ?_⟩ <;> rw [isoInProof_2.leAntisymmLeInfEq, comapSubmoduleIdentity_108]
  exacts [T.inf_comap_mem_C _ _ hS.1 _ hS'.1, ClosedBasisSubPureData.subalgebraInProof.mono B hS.2 inf_le_left]

theorem relDistinct_29 (hf : 0 < f) : ∀ A ∈ sublatticeSub_2 isoInProof_2 B κ,
    isoInProof_2.Q.rel A ((isoInProof_2.subInProof_41 B).pow κ) ≠ ∞ ∧ isoInProof_2.Q.rel ((isoInProof_2.subInProof_41 B).pow κ) A ≠ ∞ := by
  intro A hA
  rw [isoInProof_2.relIff_3 hf, isoInProof_2.relIff_3 hf, hAEq_2]
  exact ⟨B.relDistinct_20 hA.1.2, hA.2⟩

theorem comapSubmoduleMembership_5 (t : Matrix κ ι ℤ) : ∀ A ∈ sublatticeSub_2 isoInProof_2 B ι, ∀ A' ∈ sublatticeSub_2 isoInProof_2 B κ, A ⊓ A'.comap t ∈ sublatticeSub_2 isoInProof_2 B ι := by
  intro A hA A' hA'
  refine ⟨sublatticeSubMembership_11 t A hA.1 A' hA'.1, ?_⟩
  rw [isoInProof_2.leAntisymmLeInfEq, comapSubmoduleIdentity_108]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA.2, ?_⟩) (relBound_43 _ _ _)
  exact ne_top_of_le_ne_top hA'.2 ((relBound_30 (comapSubmoduleBound_13 t) _).trans (MeasuredSubmoduleSystem.relBound_8 _ _ _ _))

theorem hASublatticeSubMem (t : Matrix κ ι ℤ) : ∀ A ∈ sublatticeSub_2 isoInProof_2 B ι, ∀ A' ∈ sublatticeSub_2 isoInProof_2 B κ, A.map t ⊔ A' ∈ sublatticeSub_2 isoInProof_2 B κ := by
  intro A hA A' hA'
  refine ⟨(sublatticeSub isoInProof_2 B κ).sup_mem (sublatticeSubMembership_15 t A hA.1) hA'.1, ?_⟩
  rw [isoInProof_2.leAntisymmLeIffLeEq]
  exact ne_top_of_le_ne_top hA'.2 (relBound_26 _ le_sup_right)

theorem comapSubmoduleMembership_4 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : t * s = 1) :
    (∀ A ∈ sublatticeSub_2 isoInProof_2 B ι, A.map t ∈ sublatticeSub_2 isoInProof_2 B κ) ∧ ∀ A ∈ sublatticeSub_2 isoInProof_2 B ι, A.comap s ∈ sublatticeSub_2 isoInProof_2 B κ := by
  refine ⟨fun A hA => ⟨sublatticeSubMembership_15 t A hA.1, ?_⟩, fun A hA => ⟨?_, ?_⟩⟩
  · have hle : (isoInProof_2.subInProof_41 B).pow κ ≤ ((isoInProof_2.subInProof_41 B).pow ι).map t := by
      calc (isoInProof_2.subInProof_41 B).pow κ = ((isoInProof_2.subInProof_41 B).pow κ).map (t * s) := by rw [h, SubmoduleSystem.Sub.matrixEqS]
        _ = (((isoInProof_2.subInProof_41 B).pow κ).map s).map t := (SubmoduleSystem.Sub.hIdentity _ _ _).symm
        _ ≤ ((isoInProof_2.subInProof_41 B).pow ι).map t := SubmoduleSystem.Sub.monoIdentity _ (by
          rw [← (isoInProof_2.J ι).le_iff_le, castEq_3, hAEq_2, hAEq_2]
          exact B.op (toidealMvPowerSeries s))
    have h1 := relBound_30 ((isoInProof_2.J κ).monotone hle) (isoInProof_2.J κ (A.map t))
    rw [hAEq_2, castEq_3, castEq_3, hAEq_2] at h1
    rw [castEq_3]
    exact ne_top_of_le_ne_top hA.2 (h1.trans (MeasuredSubmoduleSystem.relBound_5 _ _ _ _))
  · rw [comapSubmoduleEqSub_6 h]
    exact sublatticeSubMembership_15 t _ (sublatticeSubMembership_11 _ A hA.1 ⊥ subMemSublatticeSub)
  · rw [comapSubmoduleIdentity_108]
    exact ne_top_of_le_ne_top hA.2 ((relBound_30 (comapSubmoduleBound_13 s) _).trans (MeasuredSubmoduleSystem.relBound_8 _ _ _ _))

theorem sublatticeSubBound (κ : Type) [Fintype κ] : sublatticeSub_2 isoInProof_2 B κ ≤ sublatticeSub isoInProof_2 B κ := fun _ hA => hA.1

theorem sBound_19 (t : ℝ) (ht : 0 ≤ t) : ∀ S ∈ sublatticeSub isoInProof_2 B κ, subInProof_43 isoInProof_2 t S ≤ S := by
  intro S hS
  rw [← (isoInProof_2.J κ).le_iff_le, sIdentityEq_3 hS]
  exact T.scale_le t ht _ hS.1

theorem subIdentity_152 (t φ : ℝ) : ∀ S ∈ sublatticeSub isoInProof_2 B κ, subInProof_43 isoInProof_2 t S ⊔ subInProof_43 isoInProof_2 φ ((isoInProof_2.subInProof_41 B).pow κ) =
    subInProof_43 isoInProof_2 t (S ⊔ subInProof_43 isoInProof_2 (φ - t) ((isoInProof_2.subInProof_41 B).pow κ)) := by
  intro S hS
  have ho := sublatticeSubMembership_6 (isoInProof_2 := isoInProof_2) (B := B) κ
  have hs : S ⊔ subInProof_43 isoInProof_2 (φ - t) ((isoInProof_2.subInProof_41 B).pow κ) ∈ sublatticeSub isoInProof_2 B κ := (sublatticeSub isoInProof_2 B κ).sup_mem hS (sublatticeSubMembership ho _)
  apply (isoInProof_2.J κ).injective
  rw [isoInProof_2.leAntisymmLeIffLeEq, sIdentityEq_3 hS, sIdentityEq_3 ho, sIdentityEq_3 hs, isoInProof_2.leAntisymmLeIffLeEq, sIdentityEq_3 ho, hAEq_2,
    ClosedSubmoduleSystem.supMemHSEq _ hS.1 (T.scale_mem_C _ _ B.subringClosure), ← ClosedSubmoduleSystem.singleEqMul _ _ B.subringClosure, add_sub_cancel]

theorem sublatticeSub_8 (φ : ℝ) : ∀ S ∈ sublatticeSub isoInProof_2 B κ, S ⊔ subInProof_43 isoInProof_2 φ ((isoInProof_2.subInProof_41 B).pow κ) ∈ sublatticeSub_2 isoInProof_2 B κ := by
  intro S hS
  refine ⟨(sublatticeSub isoInProof_2 B κ).sup_mem hS (sublatticeSubMembership (sublatticeSubMembership_6 κ) _), ?_⟩
  rw [isoInProof_2.leAntisymmLeIffLeEq, hAEq]
  exact ne_top_of_le_ne_top (relDistinct_30 φ) (relBound_26 _ le_sup_right)

theorem injectiveSublatticeSubEq (r : ℝ) {A A' : isoInProof_2.Q.toSubmoduleSystem.Sub κ} (hA : A ∈ sublatticeSub isoInProof_2 B κ) (hA' : A' ∈ sublatticeSub isoInProof_2 B κ) :
    subInProof_43 isoInProof_2 r (A ⊔ A') = subInProof_43 isoInProof_2 r A ⊔ subInProof_43 isoInProof_2 r A' := by
  apply (isoInProof_2.J κ).injective
  rw [sIdentityEq_3 ((sublatticeSub isoInProof_2 B κ).sup_mem hA hA'), isoInProof_2.leAntisymmLeIffLeEq, isoInProof_2.leAntisymmLeIffLeEq, sIdentityEq_3 hA, sIdentityEq_3 hA', ClosedSubmoduleSystem.supMemHSEq _ hA.1 hA'.1]

theorem injectiveCastEqEq (r : ℝ) (t : Matrix κ ι ℤ) {A : isoInProof_2.Q.toSubmoduleSystem.Sub ι} (hA : A ∈ sublatticeSub isoInProof_2 B ι) :
    subInProof_43 isoInProof_2 r (A.map t) = (subInProof_43 isoInProof_2 r A).map t := by
  apply (isoInProof_2.J κ).injective
  rw [sIdentityEq_3 (sublatticeSubMembership_15 t A hA), castEq_3, castEq_3, sIdentityEq_3 hA, ClosedSubmoduleSystem.mapMatrixEqUnits _ _ hA.1]

theorem comapSubmoduleIdentity_70 (r : ℝ) (t : Matrix κ ι ℤ) {A : isoInProof_2.Q.toSubmoduleSystem.Sub ι} (hA : A ∈ sublatticeSub isoInProof_2 B ι)
    {A' : isoInProof_2.Q.toSubmoduleSystem.Sub κ} (hA' : A' ∈ sublatticeSub isoInProof_2 B κ) :
    subInProof_43 isoInProof_2 r (A ⊓ A'.comap t) = subInProof_43 isoInProof_2 r A ⊓ (subInProof_43 isoInProof_2 r A').comap t := by
  apply (isoInProof_2.J ι).injective
  rw [sIdentityEq_3 (sublatticeSubMembership_11 t A hA A' hA'), isoInProof_2.leAntisymmLeInfEq, isoInProof_2.leAntisymmLeInfEq, comapSubmoduleIdentity_108, comapSubmoduleIdentity_108, sIdentityEq_3 hA, sIdentityEq_3 hA',
    ClosedSubmoduleSystem.comapSubmoduleIdentity_8 _ _ hA.1 hA'.1]

theorem subEqBot_23 (r : ℝ) : subInProof_43 isoInProof_2 r (⊥ : isoInProof_2.Q.toSubmoduleSystem.Sub κ) = ⊥ := by
  apply (isoInProof_2.J κ).injective
  rw [sIdentityEq_7 (by rw [isoInProof_2.botIdentity_28]; exact T.bot_mem' _), isoInProof_2.botIdentity_28, ClosedSubmoduleSystem.subEqBot_4]

theorem comapSubmoduleIdentity_83 [DecidableEq ι] [DecidableEq κ] (r : ℝ) {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : t * s = 1) {A : isoInProof_2.Q.toSubmoduleSystem.Sub ι} (hA : A ∈ sublatticeSub isoInProof_2 B ι) :
    subInProof_43 isoInProof_2 r (A.comap s) = (subInProof_43 isoInProof_2 r A).comap s := by
  rw [comapSubmoduleEqSub_6 h, comapSubmoduleEqSub_6 h, injectiveCastEqEq r t (sublatticeSubMembership_11 _ A hA ⊥ subMemSublatticeSub),
    comapSubmoduleIdentity_70 r _ hA subMemSublatticeSub, subEqBot_23]

theorem directSumSubmodulesIdentity_18 (r : ℝ) {A : isoInProof_2.Q.toSubmoduleSystem.Sub ι} (hA : A ∈ sublatticeSub isoInProof_2 B ι) {A' : isoInProof_2.Q.toSubmoduleSystem.Sub κ}
    (hA' : A' ∈ sublatticeSub isoInProof_2 B κ) : subInProof_43 isoInProof_2 r (A.directSum A') = (subInProof_43 isoInProof_2 r A).directSum (subInProof_43 isoInProof_2 r A') := by
  classical
  have hC : isoInProof_2.J (ι ⊕ κ) (A.directSum A') ∈ T.C ((ι ⊕ κ) × D) := by
    rw [isoInProof_2.subInProof_139]
    exact T.map_mem_C _ _ (T.directSum_mem_C _ hA.1 _ hA'.1)
  apply (isoInProof_2.J (ι ⊕ κ)).injective
  rw [sIdentityEq_7 hC, isoInProof_2.subInProof_139, isoInProof_2.subInProof_139, sIdentityEq_3 hA, sIdentityEq_3 hA',
    ClosedSubmoduleSystem.mapMatrixEqUnits _ _ (T.directSum_mem_C _ hA.1 _ hA'.1), ClosedSubmoduleSystem.directSumSubmodulesIdentity_7 _ hA.1 hA'.1]

theorem sublatticeSubIdentity_8 (s t : ℝ) (κ : Type) [Fintype κ] (A : sublatticeSub_2 isoInProof_2 B κ) :
    sublatticeSub_4 isoInProof_2 B (s + t) κ A = sublatticeSub_4 isoInProof_2 B s κ (sublatticeSub_4 isoInProof_2 B t κ A) := by
  apply Subtype.ext
  rw [sublatticeSubIdentity_7, sublatticeSubIdentity_7, sublatticeSubIdentity_7, neg_add, addIdentity_453 _ _ A.2.1]

theorem relIdentity_88 (hf : 0 < f) (s : ℝ) (κ : Type) [Fintype κ] (A A' : sublatticeSub_2 isoInProof_2 B κ) :
    isoInProof_2.Q.rel (sublatticeSub_4 isoInProof_2 B s κ A).1 (sublatticeSub_4 isoInProof_2 B s κ A').1 = isoInProof_2.Q.rel A.1 A'.1 := by
  rw [sublatticeSubIdentity_7, sublatticeSubIdentity_7, isoInProof_2.idealIdentity_5 hf, isoInProof_2.idealIdentity_5 hf, sIdentityEq_3 A.2.1, sIdentityEq_3 A'.2.1,
    ClosedSubmoduleSystem.relEqENNReal _ A.2.1.1 A'.2.1.1]

theorem sublatticeSubEqENNReal (hf : 0 < f) (s : ℝ) (κ : Type) [Fintype κ] (hs : 0 ≤ s) :
    (isoInProof_2.subInProof_41 B).pow κ ≤ (sublatticeSub_4 isoInProof_2 B s κ ⟨_, sublatticeSubMembership_2 κ⟩).1 ∧
    isoInProof_2.Q.rel (sublatticeSub_4 isoInProof_2 B s κ ⟨_, sublatticeSubMembership_2 κ⟩).1 ((isoInProof_2.subInProof_41 B).pow κ) = ENNReal.ofReal (s * Fintype.card κ) := by
  rw [sublatticeSubIdentity_7]
  have hm : T.scale (-s) (B.u κ) ∈ T.C (κ × D) := T.scale_mem_C _ _ B.subringClosure
  have e : B.u κ = T.scale s (T.scale (-s) (B.u κ)) := by
    rw [← ClosedSubmoduleSystem.singleEqMul _ _ B.subringClosure, add_neg_cancel, ClosedSubmoduleSystem.sIdentity B.subringClosure]
  refine ⟨?_, ?_⟩
  · rw [← (isoInProof_2.J κ).le_iff_le, hAEq, hAEq_2]
    calc B.u κ = T.scale s (T.scale (-s) (B.u κ)) := e
      _ ≤ T.scale (-s) (B.u κ) := T.scale_le s hs _ hm
  · rw [isoInProof_2.idealIdentity_5 hf, hAEq, hAEq_2]
    have e2 : T.rel (T.scale (-s) (B.u κ)) (B.u κ) = T.rel (B.u κ) (T.scale s (B.u κ)) := by
      rw [← ClosedSubmoduleSystem.relEqENNReal s hm B.subringClosure, ← e]
    rw [e2, (B.pure κ).relEqENNReal hs, B.rk]
    have h0 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf.ne'
    rw [show s * ((f : ℝ) * (Fintype.card κ : ℝ)) = (f : ℝ) * (s * Fintype.card κ) by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← mul_assoc,
      ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top f), one_mul]

end NeTopOfLeNeTopAddNeTopTheory

end ZeroFreeHalfPlane.Field

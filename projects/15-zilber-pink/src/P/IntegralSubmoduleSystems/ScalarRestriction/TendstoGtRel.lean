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

theorem sublatticeSubEqRel (hf : 0 < f) {ι : Type} [Fintype ι] : ∀ S ∈ sublatticeSub isoInProof_2 B ι, ∀ S' ∈ sublatticeSub isoInProof_2 B ι,
    isoInProof_2.Q.rel S S' = ⨆ φ : ℕ, isoInProof_2.Q.rel (S ⊔ S' ⊔ subInProof_43 isoInProof_2 (φ : ℝ) ((isoInProof_2.subInProof_41 B).pow ι))
      (S' ⊔ subInProof_43 isoInProof_2 (φ : ℝ) ((isoInProof_2.subInProof_41 B).pow ι)) := by
  intro S hS S' hS'
  have key : ∀ φ : ℕ, T.rel (isoInProof_2.J ι S ⊔ isoInProof_2.J ι S' ⊔ T.scale (φ : ℝ) (T.o.pow (ι × D)))
      (isoInProof_2.J ι S' ⊔ T.scale (φ : ℝ) (T.o.pow (ι × D))) =
      T.rel (isoInProof_2.J ι (S ⊔ S' ⊔ subInProof_43 isoInProof_2 (φ : ℝ) ((isoInProof_2.subInProof_41 B).pow ι)))
        (isoInProof_2.J ι (S' ⊔ subInProof_43 isoInProof_2 (φ : ℝ) ((isoInProof_2.subInProof_41 B).pow ι))) := by
    intro φ
    have hu : B.subalgebraInProof (T.scale (φ : ℝ) (B.u ι)) := ClosedBasisSubPureData.subalgebraInProof.finrankEqSubmodule B B.subringClosure (ClosedBasisSubPureData.subalgebraInProof_74 B) _
    rw [isoInProof_2.leAntisymmLeIffLeEq, isoInProof_2.leAntisymmLeIffLeEq, isoInProof_2.leAntisymmLeIffLeEq, hAEq, B.appIdentity_8]
    simp only [← sup_assoc]
    exact B.relIdentity_59 (ClosedBasisSubPureData.subalgebraInProof.submoduleEqTop B (ClosedBasisSubPureData.subalgebraInProof.submoduleEqTop B hS.2 hS'.2) hu)
      (ClosedBasisSubPureData.subalgebraInProof.submoduleEqTop B hS'.2 hu) _
  rw [isoInProof_2.idealIdentity_5 hf S S', T.rel_eq_iSup_rel_sup_scale (isoInProof_2.J ι S) hS.1 (isoInProof_2.J ι S') hS'.1, ENNReal.mul_iSup]
  refine iSup_congr fun φ => ?_
  rw [isoInProof_2.idealIdentity_5 hf, key φ]

theorem tendstoGtRel_17 (hf : 0 < f) {ι : Type} [Fintype ι] : ∀ A ∈ sublatticeSub_2 isoInProof_2 B ι, Tendsto (fun φ : ℝ =>
    isoInProof_2.Q.rel A (subInProof_43 isoInProof_2 (-φ) ((isoInProof_2.subInProof_41 B).pow ι)) + isoInProof_2.Q.rel (subInProof_43 isoInProof_2 φ ((isoInProof_2.subInProof_41 B).pow ι)) A) atTop (𝓝 0) := by
  intro A hA
  have hXC : isoInProof_2.J ι A ∈ T.C (ι × D) := hA.1.1
  have hXI : B.subalgebraInProof (isoInProof_2.J ι A) := hA.1.2
  have hZC : isoInProof_2.J ι A ⊔ B.u' ι ∈ T.C (ι × D) := (T.C _).sup_mem hXC B.pureMem
  have hLocIdentity_6 : isoInProof_2.J ι A ⊔ B.u' ι ∈ T.L (ι × D) := by
    rw [ClosedSubmoduleSystem.relIff hZC, ← B.sup ι]
    refine ne_top_of_le_ne_top ?_ (relBound_39 _ _ _)
    rw [T.rel_eq_zero_of_le (le_sup_right : B.u' ι ≤ isoInProof_2.J ι A ⊔ B.u' ι), add_zero]
    exact ne_top_of_le_ne_top hA.2 (relBound_26 _ le_sup_left)
  have h2 : Tendsto (fun φ : ℝ => T.rel (T.scale φ (B.u ι)) (isoInProof_2.J ι A)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails _ hLocIdentity_6)
      (fun _ => zero_le) (fun φ => ?_)
    show T.rel (T.scale φ (B.u ι)) (isoInProof_2.J ι A) ≤ _
    calc T.rel (T.scale φ (B.u ι)) (isoInProof_2.J ι A)
        = T.rel (T.scale φ (B.u ι) ⊔ T.scale 0 (B.u' ι)) (isoInProof_2.J ι A ⊔ T.scale 0 (B.u' ι)) :=
          (B.relIdentity_59 (ClosedBasisSubPureData.subalgebraInProof.finrankEqSubmodule B B.subringClosure (ClosedBasisSubPureData.subalgebraInProof_74 B) φ) hXI 0).symm
      _ = T.rel (T.scale φ (B.u ι)) (isoInProof_2.J ι A ⊔ B.u' ι) := by
          rw [ClosedSubmoduleSystem.sIdentity B.pureMem, relIdentity_48 _ le_sup_right]
      _ ≤ T.rel (T.scale φ (T.o.pow (ι × D))) (isoInProof_2.J ι A ⊔ B.u' ι) := by
          apply relBound_30
          rw [B.appIdentity_8]
          exact le_sup_left
      _ ≤ _ := le_add_self
  have h1 : Tendsto (fun φ : ℝ => T.rel (isoInProof_2.J ι A) (T.scale (-φ) (B.u ι))) atTop (𝓝 0) := hXI
  have e1 := isoInProof_2.tendstoGtRel hf (fun _ : ℝ => A) (fun φ : ℝ => subInProof_43 isoInProof_2 (-φ) ((isoInProof_2.subInProof_41 B).pow ι))
    (by simpa only [hAEq] using h1)
  have e2 := isoInProof_2.tendstoGtRel hf (fun φ : ℝ => subInProof_43 isoInProof_2 φ ((isoInProof_2.subInProof_41 B).pow ι)) (fun _ : ℝ => A)
    (by simpa only [hAEq] using h2)
  simpa only [add_zero] using e1.add e2

end NeTopOfLeNeTopAddNeTopTheory

end ZeroFreeHalfPlane.Field

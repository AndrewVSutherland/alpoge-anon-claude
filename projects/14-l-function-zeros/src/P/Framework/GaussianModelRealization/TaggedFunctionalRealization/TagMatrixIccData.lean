module

public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Reindex
import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.TagInfLe

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure TagMatrixIccData (r : CardMonoCondition E E) : Prop where
  matrixInProof_95 : r.LocSubmoduleCondition_2
  tagMatrix : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E)
    (m : Matrix κ (Option ι) ℚ)
    (ξ finiteIndexInProof : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N b (fun o => o.elim ⟨(1 - θ) • ξ + θ • finiteIndexInProof, (1 - θ) * β + θ * β'⟩ a) m : ℝ) ≤
      (r.N b (fun o => o.elim ⟨ξ, β⟩ a) m : ℝ) ^ (1 - θ) *
        (r.N b (fun o => o.elim ⟨finiteIndexInProof, β'⟩ a) m : ℝ) ^ θ
  tagMatrix_2 : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E)
    (m : Matrix (Option κ) ι ℚ)
    (ζ ζ' : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N (fun o => o.elim ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * β + θ * β'⟩ b) a m : ℝ) ≤
      (r.N (fun o => o.elim ⟨ζ, β⟩ b) a m : ℝ) ^ (1 - θ) *
        (r.N (fun o => o.elim ⟨ζ', β'⟩ b) a m : ℝ) ^ θ
  pair : ∀ ξ ζ, r.ackMembership ⟨ζ, 0⟩ ⟨ξ, 0⟩ = Real.exp (‖ξ - ζ‖ ^ 2 / 2)

private theorem wLeX {w y z x θ : ℝ} (h : w ≤ y ^ (1 - θ) * z ^ θ) (hx : 0 ≤ x)
    (hy : y = x) (hz : z = x) : w ≤ x := by
  rwa [hy, hz, ← Real.rpow_add' hx (by norm_num), sub_add_cancel, Real.rpow_one] at h

namespace TagMatrixIccData
variable {r : CardMonoCondition E E} (h : TagMatrixIccData r) (ρ : PreorderSubMonotoneTagData r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem matrixGeneralLinearGroup : TagMatrixIccData r.matrixGeneralLinearGroup := by
  have e : ∀ {ι : Type} (t : Tag E) (a : ι → Tag E),
      Tag.existsCharZeroIsAlgClosed ∘ (fun o : Option ι => o.elim t a) = fun o => o.elim t.existsCharZeroIsAlgClosed (Tag.existsCharZeroIsAlgClosed ∘ a) :=
    fun _ _ => funext fun o => by cases o <;> rfl
  refine ⟨h.matrixInProof_95.matrixGeneralLinearGroup, fun b a M ξ finiteIndexInProof β β' θ hθ => ?_, fun b a M ζ ζ' β β' θ hθ => ?_,
    fun ξ ζ => ?_⟩
  · simpa only [PreorderMatrixColTagData.tagIdentity, e, Tag.existsCharZeroIsAlgClosed, mul_neg, neg_add] using
      h.tagMatrix_2 (Tag.existsCharZeroIsAlgClosed ∘ a) (Tag.existsCharZeroIsAlgClosed ∘ b) M.transpose ξ finiteIndexInProof (-β) (-β') θ hθ
  · simpa only [PreorderMatrixColTagData.tagIdentity, e, Tag.existsCharZeroIsAlgClosed, mul_neg, neg_add] using
      h.tagMatrix (Tag.existsCharZeroIsAlgClosed ∘ a) (Tag.existsCharZeroIsAlgClosed ∘ b) M.transpose ζ ζ' (-β) (-β') θ hθ
  · simpa only [PreorderMatrixColTagData.ackMembership, PreorderMatrixColTagData.tagIdentity, Function.comp_def, Tag.existsCharZeroIsAlgClosed, neg_zero,
      Matrix.transpose_one, norm_sub_rev] using h.pair ζ ξ

theorem ackMembershipEqExp (ξ ζ : E) (c d : ℝ) :
    r.ackMembership ⟨ζ, d⟩ ⟨ξ, c⟩ = Real.exp (c - d + ‖ξ - ζ‖ ^ 2 / 2) := by
  have z : ∀ (x : E) (t : ℝ), (fun _ : Unit => (⟨x, t⟩ : Tag E)) = Tag.up t ∘ fun _ => ⟨x, 0⟩ :=
    fun x t => funext fun _ => Tag.ext rfl (zero_add t).symm
  have hp := h.pair ξ ζ
  rw [PreorderMatrixColTagData.ackMembership] at hp
  rw [PreorderMatrixColTagData.ackMembership, z ξ c, h.matrixInProof_95.col, z ζ d, h.matrixInProof_95.row, hp, ← Real.exp_add,
    ← Real.exp_add]
  congr 1
  ring

theorem addLeLow (ξ finiteIndexInProof : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    ρ.U ⟨(1 - θ) • ξ + θ • finiteIndexInProof, (1 - θ) * c + θ * c'⟩ ≤ ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨finiteIndexInProof, c'⟩ ⊔ ρ.low b := by
  have hx := wLeX (h.tagMatrix b ![(⟨ξ, c⟩ : Tag E), ⟨finiteIndexInProof, c'⟩] (fun _ _ => 1) ξ finiteIndexInProof c c' θ hθ)
    (IsModularLatticeSupLeSupRightTheory.matrixNonneg_24 r b _) (IsModularLatticeSupLeSupRightTheory.matrixIdentity_325 ρ b ![⟨ξ, c⟩, ⟨finiteIndexInProof, c'⟩] 0)
    (IsModularLatticeSupLeSupRightTheory.matrixIdentity_325 ρ b ![⟨ξ, c⟩, ⟨finiteIndexInProof, c'⟩] 1)
  rw [← IsModularLatticeSupLeSupRightTheory.tagEq_2]
  refine (IsModularLatticeSupLeSupRightTheory.subInProof_129 ρ.M).aBound_3 ?_ ?_
  · show ρ.M.rel _ _ ≤ ρ.M.rel _ _
    rw [← IsModularLatticeSupLeSupRightTheory.elimIdentity_27, ρ.relEqENNReal_7, ρ.relEqENNReal_7]
    exact ENNReal.ofReal_le_ofReal hx
  · show ρ.M.rel _ _ ≠ ⊤
    rw [ρ.relEqENNReal_7]
    exact ENNReal.ofReal_ne_top

theorem addBound_219 (ζ ζ' : E) (d d' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (a : ι → Tag E) :
    ρ.K ⟨ζ, d⟩ ⊓ ρ.K ⟨ζ', d'⟩ ⊓ ρ.high a ≤
      ρ.K ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * d + θ * d'⟩ := by
  have hx := wLeX (h.tagMatrix_2 ![(⟨ζ, d⟩ : Tag E), ⟨ζ', d'⟩] a (fun _ _ => 1) ζ ζ' d d' θ hθ)
    (IsModularLatticeSupLeSupRightTheory.matrixNonneg_24 r _ a) (IsModularLatticeSupLeSupRightTheory.matrixIdentity_356 ρ ![⟨ζ, d⟩, ⟨ζ', d'⟩] a 0)
    (IsModularLatticeSupLeSupRightTheory.matrixIdentity_356 ρ ![⟨ζ, d⟩, ⟨ζ', d'⟩] a 1)
  rw [← IsModularLatticeSupLeSupRightTheory.lowIdentity_12]
  show OrderDual.toDual _ ≤
    OrderDual.toDual (ρ.low ![(⟨ζ, d⟩ : Tag E), ⟨ζ', d'⟩]) ⊔ OrderDual.toDual (ρ.high a)
  refine (IsModularLatticeSupLeSupRightTheory.subInProof_129 ρ.M).evalIdentity_3.aBound_3 ?_ ?_ <;>
    dsimp only [IsModularLatticeSupLeSupRightTheory.LatticeRelOfLeOfDualData.evalIdentity_3, IsModularLatticeSupLeSupRightTheory.subInProof_129, _root_.ofDual_sup,
      OrderDual.ofDual_toDual]
  · rw [← IsModularLatticeSupLeSupRightTheory.lowIdentity_9, ρ.relEqENNReal_7, ρ.relEqENNReal_7]
    exact ENNReal.ofReal_le_ofReal hx
  · rw [ρ.relEqENNReal_7]
    exact ENNReal.ofReal_ne_top

private def subInProof_152 : IsModularLatticeSupLeSupRightTheory.NormedAddCommGroupInnerProductData_2 E (ρ.Sub Unit) where
  __ := IsModularLatticeSupLeSupRightTheory.subInProof_129 ρ.M
  U := ρ.U
  K := ρ.K
  monotoneInProof_7 := ρ.monotoneInProof_7
  monotoneInProof_10 := ρ.monotoneInProof_10
  pair ξ ζ c d := (ρ.relEqENNReal_3 _ _).trans (by rw [h.ackMembershipEqExp])
  addLeLow ξ finiteIndexInProof c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact h.addLeLow ρ ξ finiteIndexInProof c c' hθ b
  addBound_219 ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    exact h.addBound_219 ρ ζ ζ' d d' hθ a
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := IsModularLatticeSupLeSupRightTheory.relEqOfReal h.matrixInProof_95 ρ c (fun _ : Unit => u) b
    simp only [PreorderSubMonotoneTagData.high, univ_unique, sup_singleton, Function.comp_apply] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c :=
    IsModularLatticeSupLeSupRightTheory.relIdentity_40 (IsModularLatticeSupLeSupRightTheory.pullEqMul_2 h.matrixInProof_95 c) ρ
      (ρ.pull (IsModularLatticeSupLeSupRightTheory.tagInProof_5 E c) (IsModularLatticeSupLeSupRightTheory.tagInProof_5 E c)) u₀ u₁ u k b i hi

private def subInProof_159 : IsModularLatticeSupLeSupRightTheory.NormedAddCommGroupInnerProductData_2 E (ρ.Sub Unit)ᵒᵈ where
  __ := (IsModularLatticeSupLeSupRightTheory.subInProof_129 ρ.M).evalIdentity_3
  U t := OrderDual.toDual (ρ.K t.existsCharZeroIsAlgClosed)
  K t := OrderDual.toDual (ρ.U t.existsCharZeroIsAlgClosed)
  monotoneInProof_7 _ _ h := ρ.monotoneInProof_10 ⟨h.1.symm, neg_le_neg h.2⟩
  monotoneInProof_10 _ _ h := ρ.monotoneInProof_7 ⟨h.1.symm, neg_le_neg h.2⟩
  pair ξ ζ c d := (ρ.relEqENNReal_3 _ _).trans
    (by rw [Tag.existsCharZeroIsAlgClosed, Tag.existsCharZeroIsAlgClosed, h.ackMembershipEqExp, norm_sub_rev]; congr 2; ring)
  addLeLow ξ finiteIndexInProof c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact (h.addBound_219 ρ ξ finiteIndexInProof (-c) (-c') hθ (Tag.existsCharZeroIsAlgClosed ∘ b)).trans
      (ρ.monotoneInProof_10 ⟨rfl, by simp only [Tag.existsCharZeroIsAlgClosed]; linarith⟩)
  addBound_219 ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    have := h.addLeLow ρ ζ ζ' (-d) (-d') hθ (Tag.existsCharZeroIsAlgClosed ∘ a)
    rw [(by ring : (1 - θ) * -d + θ * -d' = -((1 - θ) * d + θ * d'))] at this
    exact this
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := IsModularLatticeSupLeSupRightTheory.relEqOfReal_2 h.matrixInProof_95 ρ (-c) (Tag.existsCharZeroIsAlgClosed ∘ b) (fun _ : Unit => u.existsCharZeroIsAlgClosed)
    simp only [PreorderSubMonotoneTagData.low, univ_unique, inf_singleton, Function.comp_apply, neg_neg,
      ← IsModularLatticeSupLeSupRightTheory.tagNegAddEq] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c := by
    have := IsModularLatticeSupLeSupRightTheory.relIdentity_44 (IsModularLatticeSupLeSupRightTheory.pullEqMul_2 h.matrixInProof_95 (-c)) ρ
      (ρ.pull (IsModularLatticeSupLeSupRightTheory.tagInProof_5 E (-c)) (IsModularLatticeSupLeSupRightTheory.tagInProof_5 E (-c)))
      u₀.existsCharZeroIsAlgClosed u₁.existsCharZeroIsAlgClosed u.existsCharZeroIsAlgClosed k.existsCharZeroIsAlgClosed (Tag.existsCharZeroIsAlgClosed ∘ b) i ⟨hi.1.symm, neg_le_neg hi.2⟩
    simp only [Function.comp_def, IsModularLatticeSupLeSupRightTheory.tagNegAddEq]
    exact this

theorem tendstoGtRel_7 (ξ finiteIndexInProof : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    Tendsto (fun R : ℝ => ρ.M.rel ((ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓ (ρ.U ⟨finiteIndexInProof, c'⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓
        (ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨finiteIndexInProof, c'⟩))
      (ρ.U ⟨(1 - θ) • ξ + θ • finiteIndexInProof, (1 - θ) * c + θ * c'⟩ ⊔ ρ.low b)) atTop (𝓝 0) :=
  (subInProof_152 h ρ).tendstoGtRel_3 ξ finiteIndexInProof c c' hθ ⟨κ, inferInstance, b, rfl⟩

theorem lowBound_6 (ξ e : E) (c β : ℝ) (b : κ → Tag E) :
    ρ.U ⟨ξ, c⟩ ≤ (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ + e, c - β⟩ ⊔ ρ.low b) ⊔
      (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ - e, c + β⟩ ⊔ ρ.low b) :=
  (subInProof_152 h ρ).split ξ e c β ⟨κ, inferInstance, b, rfl⟩

theorem addBound_230 (ζ e : E) (d β : ℝ) (a : ι → Tag E) :
    (ρ.high a ⊓ ρ.K ⟨ζ + e, d - β⟩ ⊔ ρ.K ⟨ζ, d⟩) ⊓ (ρ.high a ⊓ ρ.K ⟨ζ - e, d + β⟩ ⊔ ρ.K ⟨ζ, d⟩) ≤
      ρ.K ⟨ζ, d⟩ := by
  have hn : ∀ t : Tag E, t.existsCharZeroIsAlgClosed.existsCharZeroIsAlgClosed = t := fun t => Tag.ext rfl (neg_neg t.h)
  have H := (subInProof_159 h ρ).split ζ e (-d) (-β) (B := OrderDual.toDual (ρ.high a))
    ⟨ι, inferInstance, Tag.existsCharZeroIsAlgClosed ∘ a, by
      show univ.inf (OrderDual.toDual ∘ ρ.U ∘ a) = _
      exact Finset.inf_congr rfl fun i _ =>
        congrArg (fun t => OrderDual.toDual (ρ.U t)) (hn (a i)).symm⟩
  simp only [subInProof_159, Tag.existsCharZeroIsAlgClosed, neg_neg, sub_neg_eq_add, neg_add', ← _root_.toDual_inf,
    ← _root_.toDual_sup, OrderDual.toDual_le_toDual] at H
  rw [sup_comm (ρ.high a ⊓ ρ.K ⟨ζ + e, d - β⟩),
    sup_inf_assoc_of_le _ (le_sup_right : ρ.K ⟨ζ, d⟩ ≤ ρ.high a ⊓ ρ.K ⟨ζ - e, d + β⟩ ⊔ _)]
  refine sup_le le_rfl (le_trans (le_inf (inf_le_left.trans (le_sup_of_le_right (inf_comm _ _).le))
    ((le_inf inf_le_right (inf_le_left.trans inf_le_left)).trans ?_)) H)
  exact (sup_inf_assoc_of_le _ inf_le_left).le.trans
    (sup_le (le_sup_of_le_right (inf_comm _ _).le) le_sup_left)

end TagMatrixIccData
end ArithmeticProofFramework.FlatRealization

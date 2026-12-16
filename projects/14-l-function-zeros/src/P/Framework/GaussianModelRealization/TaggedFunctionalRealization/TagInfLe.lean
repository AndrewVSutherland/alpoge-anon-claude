module

public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Reindex
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Split2

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsModularLatticeSupLeSupRightTheory

def subInProof_129 (M : CompleteMeasuredSubmoduleSystem.{0} ℚ) : LatticeRelOfLeOfDualData (M.toSubmoduleSystem.Sub Unit) where
  rel := M.rel
  of_le := M.rel_eq_zero_of_le
  inf := M.rel_inf
  sup A B := by simpa only [SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.comapIffValuation_4] using M.rel_map 1 A B
  add := M.rel_add
  strict := M.strict

private theorem matrixEqOne_131 : (Matrix.of fun _ _ => (1 : ℚ) : Matrix Unit Unit ℚ) = 1 := by
  ext; simp

private theorem matrixEqUniv {ι : Type} [Fintype ι] {M : SubmoduleSystem.{0} ℚ} (U : ι → M.Sub Unit) :
    detNeZero_2 (Matrix.of fun (_ : Unit) _ => (1 : ℚ)) U = univ.sup U := by
  simp only [detNeZero_2, SubmoduleSystem.Sub.columnImage, Matrix.of_apply, matrixEqOne_131, SubmoduleSystem.Sub.matrixEqS]

private theorem matrixEqUniv_2 {κ : Type} [Fintype κ] {M : SubmoduleSystem.{0} ℚ} (K : κ → M.Sub Unit) :
    mvPolynomialIffEval (Matrix.of fun _ (_ : Unit) => (1 : ℚ)) K = univ.inf K :=
  Finset.inf_congr rfl fun k _ =>
    (congrArg (fun t : Matrix Unit Unit ℚ => (K k).comap t) matrixEqOne_131).trans (SubmoduleSystem.Sub.comapIffValuation_4 _)

section uniformMordellCountSharpEqRoot
variable {C R : Type} [Preorder C] [Preorder R] {r r' : PreorderMatrixColTagData C R} {ι κ infinitePlaceInProof : Type}
  [Fintype ι] [Fintype κ] [Fintype infinitePlaceInProof]

private theorem lowIdentityTagGt (ρ : PreorderSubMonotoneTagData r) (u : C) : ρ.high (fun _ : Unit => u) = ρ.U u := by
  simp [PreorderSubMonotoneTagData.high]

private theorem lowIdentity_4 (ρ : PreorderSubMonotoneTagData r) (k : R) : ρ.low (fun _ : Unit => k) = ρ.K k := by
  simp [PreorderSubMonotoneTagData.low]

theorem lowInProof_5 (ρ : PreorderSubMonotoneTagData r) (ρ' : PreorderSubMonotoneTagData r') (b₀ : infinitePlaceInProof → R) (a : ι → C) (b : κ → R) :
    ρ.SubInfinitePlaceBasicTagCases ρ' b₀ Unit (ρ.high a ⊓ ρ.low b ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.low b ⊔ ρ'.low b₀) := by
  have h := PreorderSubMonotoneTagData.SubInfinitePlaceBasicTagCases.basic (ρ := ρ) (ρ' := ρ') (b₀ := b₀) a b
    (Matrix.of fun (_ : Unit) _ => (1 : ℚ)) (Matrix.of fun _ (_ : Unit) => (1 : ℚ))
    (1 : Matrix Unit Unit ℚ)
  simp only [matrixEqUniv, matrixEqUniv_2, SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.nIdentity] at h
  exact h

theorem lowInProof_7 (ρ : PreorderSubMonotoneTagData r) (ρ' : PreorderSubMonotoneTagData r') (b₀ : infinitePlaceInProof → R) (u : C) :
    ρ.SubInfinitePlaceBasicTagCases ρ' b₀ Unit (ρ.U u ⊔ ρ.low b₀) (ρ'.U u ⊔ ρ'.low b₀) := by
  simpa [lowIdentityTagGt, PreorderSubMonotoneTagData.low] using
    lowInProof_5 ρ ρ' b₀ (fun _ : Unit => u) (Empty.elim : Empty → R)

theorem lowInProof_8 (ρ : PreorderSubMonotoneTagData r) (ρ' : PreorderSubMonotoneTagData r') (b₀ : infinitePlaceInProof → R) (a : ι → C) (k : R) :
    ρ.SubInfinitePlaceBasicTagCases ρ' b₀ Unit (ρ.high a ⊓ ρ.K k ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.K k ⊔ ρ'.low b₀) := by
  simpa only [lowIdentity_4] using lowInProof_5 ρ ρ' b₀ a (fun _ : Unit => k)

theorem elimIdentity_27 (ρ : PreorderSubMonotoneTagData r) (u : C) (a : ι → C) :
    ρ.high (fun o : Option ι => o.elim u a) = ρ.U u ⊔ ρ.high a := by
  simp [PreorderSubMonotoneTagData.high, univ_option, Finset.insertNone, Function.comp_def]

theorem lowIdentity_9 (ρ : PreorderSubMonotoneTagData r) (k : R) (b : κ → R) :
    ρ.low (fun o : Option κ => o.elim k b) = ρ.K k ⊓ ρ.low b := by
  simp [PreorderSubMonotoneTagData.low, univ_option, Finset.insertNone, Function.comp_def]

theorem tagEq_2 (ρ : PreorderSubMonotoneTagData r) (u u' : C) : ρ.high ![u, u'] = ρ.U u ⊔ ρ.U u' := by
  simp [PreorderSubMonotoneTagData.high, Finset.univ_fin2]

theorem lowIdentity_12 (ρ : PreorderSubMonotoneTagData r) (k k' : R) : ρ.low ![k, k'] = ρ.K k ⊓ ρ.K k' := by
  simp [PreorderSubMonotoneTagData.low, Finset.univ_fin2]

theorem matrixNonneg_24 (r : PreorderMatrixColTagData C R) (b : κ → R) (a : ι → C) : 0 ≤ r.matrixInProof_112 b a :=
  NNReal.coe_nonneg _

theorem matrixIdentity_325 (ρ : PreorderSubMonotoneTagData r) (b : κ → R) (a : ι → C) (i : ι) :
    r.matrixInProof_112 b (fun o : Option ι => o.elim (a i) a) = r.matrixInProof_112 b a := by
  have hi : ρ.U (a i) ≤ ρ.high a := Finset.le_sup (f := ρ.U ∘ a) (Finset.mem_univ i)
  have h := ρ.relEqENNReal_7 (fun o : Option ι => o.elim (a i) a) b
  rw [elimIdentity_27, sup_eq_right.2 hi, ρ.relEqENNReal_7] at h
  exact ((ENNReal.ofReal_eq_ofReal_iff (matrixNonneg_24 _ _ _) (matrixNonneg_24 _ _ _)).1 h).symm

theorem matrixIdentity_356 (ρ : PreorderSubMonotoneTagData r) (b : κ → R) (a : ι → C) (k : κ) :
    r.matrixInProof_112 (fun o : Option κ => o.elim (b k) b) a = r.matrixInProof_112 b a := by
  have hk : ρ.low b ≤ ρ.K (b k) := Finset.inf_le (f := ρ.K ∘ b) (Finset.mem_univ k)
  have h := ρ.relEqENNReal_7 a (fun o : Option κ => o.elim (b k) b)
  rw [lowIdentity_9, inf_eq_right.2 hk, ρ.relEqENNReal_7] at h
  exact ((ENNReal.ofReal_eq_ofReal_iff (matrixNonneg_24 _ _ _) (matrixNonneg_24 _ _ _)).1 h).symm

variable (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
  r'.N b a m = 1 * r.N b a m) (ρ : PreorderSubMonotoneTagData r) (ρ' : PreorderSubMonotoneTagData r')
include hN

theorem relIdentity_40 (u₀ u₁ u : C) (k : R) (b : κ → R) (i : κ) (hi : b i ≤ k) :
    ρ'.M.rel ((ρ'.U u₀ ⊔ ρ'.low b) ⊓ (ρ'.U u₁ ⊔ ρ'.low b)) (ρ'.U u ⊔ ρ'.K k) =
      ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b)) (ρ.U u ⊔ ρ.K k) := by
  have key {r₀ : PreorderMatrixColTagData C R} (σ : PreorderSubMonotoneTagData r₀) :
      σ.M.rel ((σ.U u₀ ⊔ σ.low b) ⊓ (σ.U u₁ ⊔ σ.low b)) (σ.U u ⊔ σ.K k) =
        σ.M.rel ((σ.U u₀ ⊔ σ.low b) ⊓ (σ.U u₁ ⊔ σ.low b))
          (σ.U u ⊔ σ.low b ⊔ (σ.high ![u₀, u] ⊓ σ.K k ⊔ σ.low b)) :=
    (subInProof_129 σ.M).relIdentity_22
      (by rw [tagEq_2]; exact inf_le_left.trans (sup_le_sup_right le_sup_left _))
      (by rw [tagEq_2]; exact le_sup_right)
      ((Finset.inf_le (f := σ.K ∘ b) (Finset.mem_univ i)).trans (σ.monotoneInProof_10 hi))
  rw [key ρ', key ρ, PreorderSubMonotoneTagData.SubInfinitePlaceBasicTagCases.idealIdentity_5 hN ((lowInProof_7 ρ ρ' b u₀).inf (lowInProof_7 ρ ρ' b u₁))
    ((lowInProof_7 ρ ρ' b u).sup (lowInProof_8 ρ ρ' b ![u₀, u] k)), ENNReal.coe_one, one_mul]

theorem relIdentity_44 (k₀ k₁ k : R) (u : C) (a : ι → C) (i : ι) (hi : u ≤ a i) :
    ρ'.M.rel (ρ'.K k ⊓ ρ'.U u) (ρ'.K k₀ ⊓ ρ'.high a ⊔ ρ'.K k₁ ⊓ ρ'.high a) =
      ρ.M.rel (ρ.K k ⊓ ρ.U u) (ρ.K k₀ ⊓ ρ.high a ⊔ ρ.K k₁ ⊓ ρ.high a) := by
  have key {r₀ : PreorderMatrixColTagData C R} (σ : PreorderSubMonotoneTagData r₀) :
      σ.M.rel (σ.K k ⊓ σ.U u) (σ.K k₀ ⊓ σ.high a ⊔ σ.K k₁ ⊓ σ.high a) =
        σ.M.rel (σ.high (fun _ : Unit => u) ⊓ σ.K k ⊔ σ.low fun _ : Unit => k₀)
          (σ.high a ⊓ σ.K k₀ ⊔ σ.low (fun _ : Unit => k₀) ⊔
            (σ.high a ⊓ σ.K k₁ ⊔ σ.low fun _ : Unit => k₀)) := by
    rw [lowIdentityTagGt, lowIdentity_4, inf_comm (σ.U u), inf_comm (σ.high a), inf_comm (σ.high a),
      ← sup_sup_distrib_right]
    exact (subInProof_129 σ.M).relIdentity_37 (S := σ.high a)
      (inf_le_right.trans
        ((σ.monotoneInProof_7 hi).trans (Finset.le_sup (f := σ.U ∘ a) (Finset.mem_univ i))))
      (sup_le inf_le_right inf_le_right) le_sup_left
  rw [key ρ', key ρ, PreorderSubMonotoneTagData.SubInfinitePlaceBasicTagCases.idealIdentity_5 hN (lowInProof_8 ρ ρ' _ _ k)
    ((lowInProof_8 ρ ρ' _ a k₀).sup (lowInProof_8 ρ ρ' _ a k₁)), ENNReal.coe_one, one_mul]
end uniformMordellCountSharpEqRoot

def tagInProof_5 (C : Type) (c : ℝ) : Tag C →o Tag C :=
  ⟨Tag.up c, fun _ _ h => ⟨h.1, add_le_add_left h.2 c⟩⟩

theorem tagNegAddEq {C : Type} (c : ℝ) (t : Tag C) : (t.up c).existsCharZeroIsAlgClosed = t.existsCharZeroIsAlgClosed.up (-c) :=
  Tag.ext rfl (neg_add _ _)

variable {C R : Type} {r : CardMonoCondition C R} (h : r.LocSubmoduleCondition_2) (ρ : PreorderSubMonotoneTagData r) {ι κ : Type} [Fintype ι]
  [Fintype κ]
include h

theorem pullEqMul_2 (c : ℝ) (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) :
    (r.pull (tagInProof_5 C c) (tagInProof_5 R c)).N b a m = 1 * r.N b a m := by
  show r.N (Tag.up c ∘ b) (Tag.up c ∘ a) m = 1 * r.N b a m
  rw [one_mul]
  apply NNReal.eq
  rw [h.row, h.col, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

theorem relEqOfReal (c : ℝ) (a : ι → Tag C) (b : κ → Tag R) :
    ρ.M.rel (ρ.high (Tag.up c ∘ a)) (ρ.low b) =
      .ofReal (Real.exp c) * ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.relEqENNReal_7, ρ.relEqENNReal_7, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact congrArg _ (h.col b a _ c)

theorem relEqOfReal_2 (c : ℝ) (a : ι → Tag C) (b : κ → Tag R) :
    ρ.M.rel (ρ.high a) (ρ.low (Tag.up c ∘ b)) =
      .ofReal (Real.exp (-c)) * ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.relEqENNReal_7, ρ.relEqENNReal_7, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact congrArg _ (h.row b a _ c)

end ArithmeticProofFramework.FlatRealization.IsModularLatticeSupLeSupRightTheory

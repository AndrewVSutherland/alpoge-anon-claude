module

public import P.Framework.GaussianModelRealization.FlatEvaluations.MatrixGeneralLinearGroup
public import P.Framework.GaussianModelRealization.FlatEvaluations.Local
import P.Framework.GaussianModelRealization.FlatEvaluations.HyperfilterLeAtTopFinSumFinEquiv
import P.Framework.GaussianModelRealization.FlatEvaluations.EqvEvalIff
import P.Framework.GaussianModelRealization.FlatEvaluations.MoveComapSubmodule
import P.Framework.GaussianModelRealization.FlatEvaluations.FlatEvaluationComparison

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

private theorem atTopInProof_28 {ι : Type} [Finite ι] {x : ι → PartitionPath BinaryIndex}
    (hx : ∀ i, (x i).IsNonnegativeFiltration) : ∀ᶠ I in atTop, ∀ i, TagCondition I (x i) :=
  eventually_all.2 fun i => (hx i).1.elim fun J hJImpl =>
    (eventually_ge_atTop J).mono fun _ hJI => TagCondition.mono ⟨hx i, hJImpl⟩ hJI

variable {F : Flat} {r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h : TagMatrixCondition_4 F r)
include h

theorem TagMatrixCondition_4.move {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (PartitionPath BinaryIndex))
    (a : ι → Tag (PartitionPath BinaryIndex)) (m : Matrix κ ι ℚ) (g : Equiv.Perm (SampleSpace BinaryIndex))
    (hb : ∀ k, (b k).c.IsNonnegativeFiltration) (ha : ∀ i, (a i).c.IsNonnegativeFiltration) (hg : IsRenaming g) :
    r.N (Tag.map (PartitionPath.move g) ∘ b) (Tag.map (PartitionPath.move g) ∘ a) m = r.N b a m := by
  obtain ⟨J, hJImpl⟩ := hg
  obtain ⟨I, hJI, hbIImpl, haI⟩ :=
    ((eventually_ge_atTop J).and ((atTopInProof_28 hb).and (atTopInProof_28 ha))).exists
  have hg := renamingInProof hJImpl hJI
  refine NNReal.coe_injective (tendsto_nhds_unique (h I _ _ m (fun k => (hbIImpl k).move hg)
    fun i => (haI i).move hg) ((h I b a m hbIImpl haI).congr fun j => ?_))
  obtain ⟨e, he⟩ := elimInrIffLab hg j
  have hp := fun x => ImageUnivEquivFactorsThroughTheory.moveComapSubmodule (I := I) (j := j) he x
  refine Eq.trans (le_antisymm ?_ ?_) (comapSubmoduleIdentity_15 F e ..)
  · exact (matrixComapSubmodule (fun _ => (hp _).2.up le_rfl) (fun _ => (hp _).2.up le_rfl) m).sumLeCard F
      one_pos
  · exact (matrixComapSubmodule (fun _ => (hp _).1.up le_rfl) (fun _ => (hp _).1.up le_rfl) m).sumLeCard F
      one_pos

private theorem TagMatrixCondition_4.ackMembershipPos {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} (hx : TagCondition I x) (y : ℝ≥0)
    (β : ℝ) : 0 < r.ackMembership ⟨PartitionPath.zero, 0⟩ ⟨aevalIffEvalIff x y, β⟩ := by
  obtain ⟨q, ξ, r', hr', -, hN⟩ := h.differentialEqAevalAeval I (fun _ => x) (fun _ => hx.1) hx.valueNonnegMatrix
  have hz : aevalIffEvalIff x ((0 : ℝ≥0) : ℝ) = PartitionPath.zero := ite_eq_left le_rfl
  have hcol := hr'.matrixInProof_95.col (fun _ : Unit => ⟨((0 : ℝ≥0) : ℝ) • ξ true, 0⟩)
    (fun _ : Unit => ⟨(y : ℝ) • ξ true, 0⟩) 1 β
  simp only [Function.comp_def, Tag.up, zero_add] at hcol
  rw [PreorderMatrixColTagData.ackMembership, ← hz, hN (fun _ : Unit => (true, 0, 0)) (fun _ => (true, y, β)) 1, hcol]
  exact mul_pos (Real.exp_pos _)
    ((Real.exp_pos _).trans_eq (hr'.pair ((y : ℝ) • ξ true) ((0 : ℝ≥0) • ξ true)).symm)

private theorem TagMatrixCondition_4.aevalIffPos {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ]
    [Fintype κ] {s : FilteredColumnSystem BinaryIndex ρ κ} {I : Finset BinaryIndex} (hs : s.IsAdmissible (TagCondition I)) {a : ℝ} (ha : 0 ≤ a) :
    0 < aevalIff_22 r s a := by
  classical
  obtain ⟨k⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 k
  let p : Matrix Unit ρ ℚ := .of fun _ k' => if k' = k then 1 else 0
  let q : Matrix κ Unit ℚ := .of fun i' _ => if i' = i then 1 else 0
  have hpq : (1 : Matrix Unit Unit ℚ) = p * (s.v.map (↑) : Matrix ρ κ ℚ) * q := by
    ext; simp [p, q, Matrix.mul_apply, hi]
  refine (h.ackMembershipPos (hs.1 i) ⟨a, ha⟩ (a * s.β i)).trans_le ?_
  rw [PreorderMatrixColTagData.ackMembership, hpq]
  refine NNReal.coe_le_coe.2 ((r.col _ (fun i => ⟨aevalIffEvalIff (s.x i) a, a * s.β i⟩) _ _ q
    fun i' _ hq => ?_).trans (r.row _ _ _ _ p fun _ _ _ => le_rfl))
  cases (ite_ne_right_iff.1 hq).1
  exact le_rfl

theorem TagMatrixCondition_4.tendstoGtElimDistinct (hF : F.IsPositivelyHomogeneous) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ]
    [Fintype κ] (s : FilteredColumnSystem BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (hs : s.IsAdmissible (LocalImpl I E))
    {L : ℝ} (hL : 0 < L) : Tendsto (fun j => (polynomialGNonneg F.toTensorValuation (inlInr_8 E j L)).sSupInProof_2
      (tendstoGtElimDistinct s I E j) (inlInProof_12 s I E j) - L * submoduleRatFunc I j) elimDistinct
      (𝓝 (L * Real.log (aevalIff_22 r s (1 / L)))) := by
  have hon (i) : TagCondition I (s.x i) := ⟨(hs.1 i).1, (hs.1 i).2.1⟩
  have hpos := h.aevalIffPos ⟨hon, hs.2⟩ (one_div_pos.2 hL).le
  have hE : ∀ e ∈ E, 0 < e := (hs.1 (hs.2 (Classical.arbitrary ρ)).choose).2.2.1
  have hP : Tendsto (fun j => (ImageUnivEquivFactorsThroughTheory.adjoinIdentityCMFieldProperties s I j L fun i => singleIdentity_5 (s.x i)).ex F L) elimDistinct
      (𝓝 (aevalIff_22 r s (1 / L))) :=
    (h I (fun _ : ρ => ⟨PartitionPath.zero, 0⟩) (fun i => ⟨aevalIffEvalIff (s.x i) (1 / L), 1 / L * s.β i⟩) _
      (fun _ => aevalIff_10 I) fun i => (hon i).aevalIffEvalIff _).congr
      fun j => (ImageUnivEquivFactorsThroughTheory.singleIdentityEqAdjoinIdentity I j F hL hF fun i => (hon i).1.1).symm
  have hw : Tendsto (fun j => (∑ e ∈ E, e) * derivMemW j) elimDistinct (𝓝 0) := by
    simpa using (FlatRecTheory.tendstoAtTop_2.const_mul (∑ e ∈ E, e)).mono_left Nat.hyperfilter_le_atTop
  have hupImpl := hP.mul ((hw.mul_const (7 * (Real.log (Fintype.card κ) + Real.log (Fintype.card ρ)) +
    Real.pi * Real.log (Fintype.card κ))).div_const L).rexp
  rw [zero_mul, zero_div, Real.exp_zero, mul_one] at hupImpl
  have hW : Tendsto (fun j => (ImageUnivEquivFactorsThroughTheory.inlInrInl s I E j L).ex F L) elimDistinct
      (𝓝 (aevalIff_22 r s (1 / L))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hP hupImpl
      (fun j => ImageUnivEquivFactorsThroughTheory.singleIdentityBound_2 I j F hL fun i => (hs.1 i).2.2) fun j =>
      ImageUnivEquivFactorsThroughTheory.singleIdentityBound I j F hL (fun i => (hon i).1.1) hE
        (mul_nonneg (sum_nonneg fun e he => (hE e he).le) (FlatRecTheory.valuePos_10 j).le) fun e he =>
        mul_le_mul_of_nonneg_right (single_le_sum (fun e he => (hE e he).le) he)
          (FlatRecTheory.valuePos_10 j).le
  refine ((hW.log hpos.ne').const_mul L).congr' ?_
  filter_upwards [hW.eventually_const_lt hpos] with j hj
  rw [kroneckerMapTraceEnd.expIdentity_20 F L fun h0 => hj.ne' (kroneckerMapTraceEnd.valueEqZero_147 F L h0), Real.log_exp,
    mul_div_cancel₀ _ hL.ne']
  rfl

end ArithmeticProofFramework.FlatRealization

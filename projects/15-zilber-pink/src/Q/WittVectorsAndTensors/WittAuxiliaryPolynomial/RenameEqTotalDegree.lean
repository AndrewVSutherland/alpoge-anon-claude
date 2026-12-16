module
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.CenterInvariant2
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.MvPolynomial2
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.AlgebraMapLeMul
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ConstantCoeffEqZero
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.SupportedXMemSupported

@[expose] public section

noncomputable section
namespace WittVectorDegrees
open MvPolynomial
open scoped Polynomial ENNReal

namespace LeWeightOfNeZeroExistsRenameEqOfTheory

theorem renameEqTotalDegree {p n D : ℕ} (hp : D < p) {k : Type*} [Field k] {H : MvPolynomial (V n) k}
    (hH : PolynomialCondition (depInProof_15 p) D H) : ∃ H₀ : MvPolynomial (Fin n) k,
      rename (fun i => ((i, 0) : V n)) H₀ = H ∧ H₀.totalDegree ≤ D := by
  have hp0 : 0 < p := by omega
  obtain ⟨H₀, memSpanPair⟩ := exists_rename_eq_of_vars_subset_range H _ (Prod.mk_left_injective 0)
    fun v hvImpl => by
      obtain ⟨d, hd, hValuationPolynomial⟩ := (mem_vars_iff_mem_support v).1 hvImpl
      have h1 := Finsupp.le_weight_of_ne_zero' (depInProof_15 p) (Finsupp.mem_support_iff.1 hValuationPolynomial)
      refine ⟨v.1, Prod.ext rfl (by_contra fun h => ?_)⟩
      have := Nat.le_self_pow (Ne.symm h) p
      have := hH d hd
      simp only [depInProof_15] at h1
      omega
  refine ⟨H₀, memSpanPair, le_trans (b := H.totalDegree) ?_
    (Finset.sup_le fun a ha => (Finset.sum_le_sum fun v _ => ?_).trans (hH a ha))⟩
  · simpa [← memSpanPair, rename_rename, Function.comp_def, ← Function.id_def] using
      totalDegree_rename_le Prod.fst H
  · simpa [depInProof_15] using Nat.le_mul_of_pos_right (a v) (pow_pos hp0 v.2)

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k]

end LeWeightOfNeZeroExistsRenameEqOfTheory
open LeWeightOfNeZeroExistsRenameEqOfTheory

end WittVectorDegrees

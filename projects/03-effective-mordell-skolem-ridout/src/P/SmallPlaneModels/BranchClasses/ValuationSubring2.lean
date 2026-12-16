module
public import P.SmallPlaneModels.DifferentialsAndResidues.ValuationSubring2

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

variable (k) in
def valuationSubringInProof_71 (x : F) (n : ℕ) (t γ : F) (i : ℕ) : valuationSubringInProof k F → F :=
  valuationSubringInProof_10 t (-(γ * (t ^ (i + 1))⁻¹ * derivationRatFunc k x t * (derivationRatFunc k x t ^ n)⁻¹))

theorem valuationSubringMembership_6 (x : F) (n : ℕ) (t γ : F) (i : ℕ) : valuationSubringInProof_71 k x n t γ i ∈ submoduleValuationSubring k F := by
  exact valuationSubringInProof_48 t _

theorem valuationSubringEqCoeff_5 {x t : F} (hx : CoeffSubfieldCondition k x) (ht : CoeffSubfieldCondition k t) {n : ℕ}
    {h h' γ : F} (hh : h = h' * derivationRatFunc k x t ^ n) {Q : k[X]}
    (hQ : Algebra.trace k⟮t⟯ F (h' * γ) = aeval (AdjoinSimple.gen k t) Q) (i : ℕ) :
    valuationSubringInProof_13 k x (h • valuationSubringInProof_71 k x n t γ i) = Q.coeff i := by
  have hD : derivationRatFunc k x t ≠ 0 := (iffMulIdentityOneIdentity hx).1 ht
  have htrImpl : Algebra.trace k⟮t⟯ F (-(h' * γ)) = aeval (AdjoinSimple.gen k t) (-Q) := by
    rw [map_neg, hQ, map_neg]
  have e : h * -(γ * (t ^ (i + 1))⁻¹ * derivationRatFunc k x t * (derivationRatFunc k x t ^ n)⁻¹) =
      -(h' * γ) * (t ^ (i + 1))⁻¹ * derivationRatFunc k x t := by
    rw [hh]
    field_simp
  rw [valuationSubringInProof_71, valuationSubringIdentity_27, e, valuationSubringEqCoeff_2 hx ht htrImpl, coeff_neg, neg_neg]

variable (p : ℕ) [Fact p.Prime] [CharP F p]

theorem valuationSubringEqCoeff {x t : F} (hx : CoeffSubfieldCondition k x) (ht : CoeffSubfieldCondition k t) {n M : ℕ}
    (hM : M + p = p * n + 1) {h h' γ : F} (hh : h = h' * derivationRatFunc k x t ^ M) {Q : k[X]}
    (hQ : Algebra.trace k⟮t⟯ F (h' * γ ^ p) = aeval (AdjoinSimple.gen k t) Q) (i : ℕ) :
    valuationSubringInProof_13 k x (h • valuationSubringInProof_71 k x n t γ i ^ p) = Q.coeff (p * (i + 1) - 1) := by
  have hD : derivationRatFunc k x t ≠ 0 := (iffMulIdentityOneIdentity hx).1 ht
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have htrImpl : Algebra.trace k⟮t⟯ F (-(h' * γ ^ p)) = aeval (AdjoinSimple.gen k t) (-Q) := by
    rw [map_neg, hQ, map_neg]
  have hclosedInProof_2 : derivationRatFunc k x t ^ M * derivationRatFunc k x t ^ p = derivationRatFunc k x t ^ (p * n) * derivationRatFunc k x t := by
    rw [← pow_add, hM, pow_succ]
  have e : h * (-(γ * (t ^ (i + 1))⁻¹ * derivationRatFunc k x t * (derivationRatFunc k x t ^ n)⁻¹)) ^ p =
      -(h' * γ ^ p) * (t ^ (p * (i + 1) - 1 + 1))⁻¹ * derivationRatFunc k x t := by
    rw [hh, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (mul_ne_zero hp (Nat.succ_ne_zero i))),
      mul_comm p (i + 1), pow_mul, neg_pow, neg_one_pow_char F p, mul_pow, mul_pow, mul_pow,
      inv_pow, inv_pow, ← pow_mul (derivationRatFunc k x t) n p, ← pow_mul t, mul_comm n p]
    generalize (t ^ ((i + 1) * p))⁻¹ = s
    have hDn : derivationRatFunc k x t ^ (p * n) ≠ 0 := pow_ne_zero _ hD
    field_simp
    linear_combination (-(h' * γ ^ p)) * s * hclosedInProof_2
  rw [valuationSubringInProof_71, powEqValuationSubring _ _ hp, valuationSubringIdentity_27, e, valuationSubringEqCoeff_2 hx ht htrImpl, coeff_neg, neg_neg]

theorem valuationSubringIdentity_22 {x : F} (hx : CoeffSubfieldCondition k x) {ι : Type} [Fintype ι]
    {α : ι → valuationSubringInProof k F → F} (hα : ∀ l, α l ∈ submoduleValuationSubring k F) (c : ι → k) (h : F) :
    valuationSubringInProof_13 k x (h • ∑ l, c l • α l) = ∑ l, c l * valuationSubringInProof_13 k x (h • α l) := by
  have hmem : ∀ l ∈ Finset.univ, c l • h • α l ∈ submoduleValuationSubring k F := fun l _ =>
    smulMemMem_2 ((submoduleValuationSubring k F).smul_mem h (hα l)) (c l)
  rw [Finset.smul_sum]
  simp_rw [smul_comm h]
  rw [valuationSubringIdentity_11 hx _ hmem]
  exact Finset.sum_congr rfl fun l _ => valuationSubringIdentity_14 hx ((submoduleValuationSubring k F).smul_mem h (hα l)) (c l)

theorem valuationSubringIdentity_24 {x : F} (hx : CoeffSubfieldCondition k x) {ι : Type} [Fintype ι]
    {α : ι → valuationSubringInProof k F → F} (hα : ∀ l, α l ∈ submoduleValuationSubring k F) (c : ι → k) (h : F) :
    valuationSubringInProof_13 k x (h • (∑ l, c l • α l) ^ p) = ∑ l, c l ^ p * valuationSubringInProof_13 k x (h • α l ^ p) := by
  have e : (∑ l, c l • α l) ^ p = ∑ l, c l ^ p • α l ^ p := by
    funext P
    simp only [Pi.pow_apply, Finset.sum_apply, Pi.smul_apply]
    rw [sum_pow_char]
    exact Finset.sum_congr rfl fun l _ => smul_pow _ _ _
  rw [e]
  exact valuationSubringIdentity_22 hx (fun l => powMembership_16 (hα l) p) _ h

end Arithmetic.CurveReduction

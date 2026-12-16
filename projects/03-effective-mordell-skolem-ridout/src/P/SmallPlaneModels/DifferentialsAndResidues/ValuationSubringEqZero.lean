module
public import P.SmallPlaneModels.DifferentialsAndResidues.ValuationSubring3
public import P.SmallPlaneModels.DifferentialsAndResidues.WithZeroBound
public import P.SmallPlaneModels.DifferentialsAndResidues.FEqPow
public import P.SmallPlaneModels.DifferentialsAndResidues.FinrankEqGenus

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

variable {p : ℕ} [Fact p.Prime] [CharP F p] {x : F} (hx : CoeffSubfieldCondition k x) {n M : ℕ}
  (hM : M + p = p * n + 1) {α β : valuationSubringInProof k F → F}
include hx hM

theorem valuationSubringIdentity_29 (hα : α ∈ submoduleValuationSubring k F) (hβ : β ∈ submoduleValuationSubring k F)
    (h : ∀ f ∈ submoduleInProof_62 k x n, valuationSubringInProof_13 k x (f • α) = valuationSubringInProof_13 k x (f • β)) :
    ∀ f ∈ submoduleInProof_62 k x M, valuationSubringInProof_13 k x (f • α ^ p) = valuationSubringInProof_13 k x (f • β ^ p) := by
  intro f hf
  have hW : supportValuationSubring k x - (1 - (n : ℤ)) • supportValuationSubring k x = (n : ℤ) • supportValuationSubring k x := by
    rw [sub_smul, one_smul, sub_sub_cancel]
  obtain ⟨pairIdentity, hb⟩ := subMembership_19 hx ((1 - (n : ℤ)) • supportValuationSubring k x)
    (sub_mem hα hβ) (fun g hg => by
      have hg' : g ∈ submoduleInProof_62 k x n := by
        show g ∈ pImpl _
        rw [← hW]
        exact hg
      rw [smul_sub, valuationSubringIdentity_6 hx ((submoduleValuationSubring k F).smul_mem g hα) ((submoduleValuationSubring k F).smul_mem g hβ), h g hg',
        sub_self])
  set b := α - β - fun _ => pairIdentity with hBEqMatrix
  have hpowImpl : α ^ p = β ^ p + (fun _ => pairIdentity ^ p) + b ^ p := by
    funext P
    simp only [Pi.pow_apply, Pi.add_apply, hBEqMatrix, Pi.sub_apply]
    rw [← add_pow_char, ← add_pow_char]
    congr 1
    ring
  have hM' : (M : ℤ) + (p : ℤ) * (1 - n) = 1 := by
    have := congrArg (Nat.cast (R := ℤ)) hM
    push_cast at this
    linarith
  have hbpImpl : f • b ^ p ∈ AdImpl (supportValuationSubring k x) := by
    have hb' : b ^ p ∈ AdImpl (((p : ℤ) * (1 - n)) • supportValuationSubring k x) := by
      intro P
      have h1 := hb P
      simp only [Finsupp.smul_apply, smul_eq_mul] at h1 ⊢
      simp only [Pi.pow_apply, map_pow]
      calc P.1 (b P) ^ p ≤ (WithZero.exp ((1 - (n : ℤ)) * supportValuationSubring k x P)) ^ p := by gcongr
        _ = WithZero.exp ((p : ℤ) * (1 - n) * supportValuationSubring k x P) := by
          rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_assoc]
    have := matEqMul hf hb'
    rwa [← add_smul, hM', one_smul] at this
  have e1 : f • α ^ p = f • β ^ p + ((fun _ => f * pairIdentity ^ p) + f • b ^ p) := by
    rw [hpowImpl]
    funext P
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [e1, valuationSubringIdentity_10 hx ((submoduleValuationSubring k F).smul_mem f (powMembership_16 hβ p))
      (add_mem (smulDefSmulMemMem _) ⟨_, hbpImpl⟩), valuationSubringIdentity_10 hx (smulDefSmulMemMem _) ⟨_, hbpImpl⟩, valuationSubringEqZero hx,
    valuationSubringEqZero_2 hx hbpImpl, add_zero, add_zero]

theorem valuationSubringEqZero_5 (hg : 2 ≤ genusImpl k F) (hn : 2 ≤ n) (hα : α ∈ submoduleValuationSubring k F)
    (h : ∀ f ∈ submoduleInProof_62 k x M, valuationSubringInProof_13 k x (f • α ^ p) = 0) :
    ∀ f ∈ submoduleInProof_62 k x n, valuationSubringInProof_13 k x (f • α) = 0 := by
  intro f hf
  obtain ⟨hdegImpl, -⟩ := degreeEqGenus hx
  have hM' : (M : ℤ) + p = p * n + 1 := by exact_mod_cast hM
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hW : supportValuationSubring k x - (1 - (M : ℤ)) • supportValuationSubring k x = (M : ℤ) • supportValuationSubring k x := by
    rw [sub_smul, one_smul, sub_sub_cancel]
  obtain ⟨hh, permInProof_12⟩ := subMembership_19 hx ((1 - (M : ℤ)) • supportValuationSubring k x)
    (powMembership_16 hα p) (fun g hg => h g (by
      show g ∈ pImpl _
      rw [← hW]
      exact hg))
  have hvalImpl : ∀ P : valuationSubringInProof k F, P.1 (α P ^ p - hh) ≤
      WithZero.exp ((p : ℤ) * ((1 - n) * supportValuationSubring k x P)) := by
    intro P
    have h1 := permInProof_12 P
    simp only [Pi.sub_apply, Pi.pow_apply, Finsupp.smul_apply, smul_eq_mul] at h1
    convert h1 using 2
    linear_combination (supportValuationSubring k x P) * hM'
  have hD : derivationRatFunc k x hh ∈ pImpl (((p : ℤ) * (1 - n) + 1) • supportValuationSubring k x) := by
    refine Submodule.mem_comap.2 fun P => ?_
    have h3 := withZeroBound_5 hx P p (hvalImpl P)
    rw [map_sub, powEqZero_3 p, zero_sub, Valuation.map_neg] at h3
    simp only [LinearMap.pi_apply, LinearMap.id_apply, Finsupp.smul_apply, smul_eq_mul]
    convert h3 using 2
    ring
  have hneg : (((p : ℤ) * (1 - n) + 1) • supportValuationSubring k x).degree < 0 := by
    rw [map_zsmul, hdegImpl, smul_eq_mul]
    have hg' : (2 : ℤ) ≤ genusImpl k F := by exact_mod_cast hg
    have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
    have hA : (p : ℤ) * (1 - n) + 1 < 0 := by nlinarith
    exact mul_neg_of_neg_of_pos hA (by omega)
  have hD0 : derivationRatFunc k x hh = 0 := by
    rw [botIdentity_4 hneg] at hD
    exact (Submodule.mem_bot k).1 hD
  obtain ⟨c, hc⟩ := fEqPow_2 p hx hD0
  have gam_3 : (α - fun _ => c) ∈ AdImpl ((1 - (n : ℤ)) • supportValuationSubring k x) := by
    intro P
    have h1 := hvalImpl P
    rw [hc, ← sub_pow_char, map_pow] at h1
    simp only [Pi.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    rcases eq_or_ne (α P - c) 0 with h0 | h0
    · simp [h0]
    rw [valuationSubringInProof.subtypeIdentity P h0] at h1 ⊢
    rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul] at h1
    rw [WithZero.exp_le_exp]
    have hp : (0 : ℤ) < p := by omega
    nlinarith
  have hfaImpl : f • (α - fun _ => c) ∈ AdImpl (supportValuationSubring k x) := by
    have := matEqMul hf gam_3
    rwa [← add_smul, add_sub_cancel, one_smul] at this
  have e : f • α = f • (α - fun _ => c) + fun _ => f * c := by
    funext P
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [e, valuationSubringIdentity_10 hx ⟨_, hfaImpl⟩ (smulDefSmulMemMem _), valuationSubringEqZero_2 hx hfaImpl,
    valuationSubringEqZero hx, add_zero]

end Arithmetic.CurveReduction

module
public import P.SmallPlaneModels.DifferentialsAndResidues.ValuationSubring3
public import P.SmallPlaneModels.DifferentialsAndResidues.AdjoinSimpleFinsumCongr
public import P.SmallPlaneModels.DifferentialsAndResidues.AevalEqCoeff

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

open Classical in
def valuationSubringInProof_10 (t f : F) : valuationSubringInProof k F → F := fun P => if P.1 t ≤ 1 then 0 else f

theorem valuationSubringInProof_48 (t f : F) : (valuationSubringInProof_10 t f : valuationSubringInProof k F → F) ∈ submoduleValuationSubring k F := by
  refine finsuppOnFinsetMem ?_
  rcases eq_or_ne t 0 with rfl | ht
  · exact Set.finite_empty.subset fun P hP => hP (by simp [valuationSubringInProof_10])
  · exact (rangeStep_2 (k := k) ht).subset fun P hP h1 => hP (by simp [valuationSubringInProof_10, h1])

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem valuationSubringIdentity_27 (h t f : F) : h • (valuationSubringInProof_10 t f : valuationSubringInProof k F → F) = valuationSubringInProof_10 t (h * f) := by
  funext P
  by_cases hP : P.1 t ≤ 1 <;> simp [valuationSubringInProof_10, hP]

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem powEqValuationSubring (t f : F) {n : ℕ} (hn : n ≠ 0) :
    (valuationSubringInProof_10 t f : valuationSubringInProof k F → F) ^ n = valuationSubringInProof_10 t (f ^ n) := by
  funext P
  by_cases hP : P.1 t ≤ 1 <;> simp [valuationSubringInProof_10, hP, hn]

theorem valuationSubringEqCoeff_3 {t : F} (ht : CoeffSubfieldCondition k t) {f : F} {N B : k[X]}
    (hB : B.Monic) (hf : Algebra.trace k⟮t⟯ F f =
      aeval (AdjoinSimple.gen k t) N / aeval (AdjoinSimple.gen k t) B) :
    valuationSubringInProof_13 k t (valuationSubringInProof_10 t f) = -(N %ₘ B).coeff (B.natDegree - 1) := by
  classical
  let _ : submoduleInProof_4 k k⟮t⟯ := submoduleRestrictScalars ht
  set ξ := AdjoinSimple.gen k t with hξ
  have top : k⟮ξ⟯ = ⊤ := (lift_inj _ _).1 (by rw [lift_adjoin_simple, lift_top]; rfl)
  obtain ⟨e, e1, e2⟩ := valuationIdentityEqAlgebraMap top
  have pole : ∀ b : valuationSubringInProof k k⟮t⟯, ¬ b.1 ξ ≤ 1 ↔ b = e none := by
    intro b
    obtain ⟨o, rfl⟩ := e.surjective b
    cases o with
    | none => simp only [iff_true]; rw [← valuationSubringInProof.vAddIffValuation, e1]; omega
    | some a =>
      have hNeInProof : e (some a) ≠ e none := by simp
      have h0 := congrArg (fun D : Dv k k⟮t⟯ => D (e (some a))) (e2 0)
      simp [valuationIdentityIdentity_3] at h0
      simp only [hNeInProof, iff_false, not_not]
      rw [← valuationSubringInProof.vAddIffValuation, h0, Finsupp.single_apply]
      split_ifs <;> omega
  have hoverImpl : ∀ Q : valuationSubringInProof k F, (intermediateFieldInProof_15 t).finrankBound Q = e none ↔ ¬ Q.1 t ≤ 1 := by
    intro Q
    rw [← pole, ← (overFinrankBound (intermediateFieldInProof_15 t) Q ξ)]
    rfl
  have hsum := letIInProof_5 ht f (e none)
  rw [hf, aevalEqCoeff_12 (intermediateFieldAdjoinSimple ht) e1 N hB] at hsum
  rw [← hsum, valuationSubringInProof_13]
  refine finsum_congr fun Q => ?_
  rw [finsum_eq_if, valuationSubringInProof_10]
  by_cases h : Q.1 t ≤ 1
  · have h' : ¬ (intermediateFieldInProof_15 t).finrankBound Q = e none := fun e => (hoverImpl Q).1 e h
    simp only [h, h', ↓reduceIte]
    simpa using algebraMapEqMul ht Q 0 0
  · simp only [h, (hoverImpl Q).2 h, ↓reduceIte]

theorem valuationSubringEqCoeff_2 {x t : F} (hx : CoeffSubfieldCondition k x) (ht : CoeffSubfieldCondition k t) {f : F} {Q : k[X]}
    (hf : Algebra.trace k⟮t⟯ F f = aeval (AdjoinSimple.gen k t) Q) (n : ℕ) :
    valuationSubringInProof_13 k x (valuationSubringInProof_10 t (f * (t ^ (n + 1))⁻¹ * derivationRatFunc k x t)) = -Q.coeff n := by
  have e1 : (valuationSubringInProof_10 t (f * (t ^ (n + 1))⁻¹ * derivationRatFunc k x t) : valuationSubringInProof k F → F) =
      derivationRatFunc k x t • (valuationSubringInProof_10 t (f * (t ^ (n + 1))⁻¹) : valuationSubringInProof k F → F) := by
    rw [valuationSubringIdentity_27, mul_comm (derivationRatFunc k x t)]
  rw [e1, ← valuationSubringIdentity_17 hx ht]
  have hB : ((X : k[X]) ^ (n + 1)).Monic := monic_X_pow _
  have tr : Algebra.trace k⟮t⟯ F (f * (t ^ (n + 1))⁻¹) =
      aeval (AdjoinSimple.gen k t) Q / aeval (AdjoinSimple.gen k t) ((X : k[X]) ^ (n + 1)) := by
    have h1 : (t ^ (n + 1))⁻¹ = algebraMap k⟮t⟯ F ((AdjoinSimple.gen k t ^ (n + 1))⁻¹) := by
      rw [map_inv₀, map_pow, AdjoinSimple.algebraMap_gen]
    rw [h1, mul_comm, ← Algebra.smul_def, LinearMap.map_smul, hf, smul_eq_mul, aeval_X_pow,
      div_eq_inv_mul]
  rw [valuationSubringEqCoeff_3 ht hB tr, natDegree_X_pow, Nat.add_sub_cancel]
  congr 1
  conv_rhs => rw [← modByMonic_add_div Q ((X : k[X]) ^ (n + 1))]
  rw [coeff_add, coeff_X_pow_mul']
  simp

end Arithmetic.CurveReduction

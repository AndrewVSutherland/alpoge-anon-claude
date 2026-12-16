import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

theorem vertexPre : ArithmeticConditionCondition_38 := by
  intro hm hF hL L Ω F _ _ _ _ _ _ t ht hg X b S M hM a a' i v
  have hz : X.D (M.z v) ≠ 0 := (hm.vertex L Ω F t ht X b S M hM.pre v).2.2
  set w := (X.D (M.z v))⁻¹ with hw
  have hw0 : w ≠ 0 := inv_ne_zero hz
  have e : ∀ (n : ℤ) q, q / X.D (M.z v) ^ n = w ^ n * q := fun n q => by rw [hw, inv_zpow, div_eq_inv_mul]
  have aevalEqPolynomial : ∀ f, M.v v ((w • X.D) f) ≤ M.v v f :=
    hM.aevalEqPolynomial v ((w • X.D).restrictScalars ℤ) (fun c => by simp) (by simp [hw, hz])
  have evalGtElim : ∀ (j : ℕ) f, M.v v ((w • X.D)^[j] f) ≤ M.v v f := fun j f => by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact Function.iterate_succ_apply' _ j f ▸ (aevalEqPolynomial _).trans ih
  refine ⟨fun s hs hvImpl => ?_, fun I _ q q' hq hq' hvImpl => valuationBoundIffEval.2 fun j hj => ?_⟩
  · have hs' : (w ^ a) ⊗ₜ[Ω] (w ^ a') * s ∈ sumsImpl Ω {f | M.v v f ≤ 1} {f | M.v v f ≤ 1} :=
      mulMemSums (fun f hf => e a f ▸ hf) (fun f hf => e a' f ▸ hf) hs
    rw [EtaleCoordinates.mvPolynomialEqEval_2, e, zpow_add₀ hw0, zpow_add₀ hw0, zpow_natCast, ← (hL Ω F X.D w _ _ i s hvImpl).2]
    refine addSubgroupClosureInduction (p := fun s => M.v v (idealIdentity (w • X.D) i s) ≤ 1) (fun f hf q hq => ?_) (by simp)
      (fun s t hs ht => ?_) (fun s hs => ?_) hs'
    · rw [idealIdentityEqPow, map_mul]
      exact mul_le_one' hf ((evalGtElim i q).trans hq)
    · rw [map_add]
      exact (Valuation.map_add _ _ _).trans (max_le hs ht)
    · rwa [map_neg, Valuation.map_neg]
  · have hRedIdentity_10 : ∀ (j : ℕ) f, M.v v f ≤ 1 → M.red v ((w • X.D)^[j] f) = (S.X v).D^[j] (M.red v f) := fun j f hf => by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih,
          ← (hF L Ω F t ht hg X b S M hM).1 v _ ((evalGtElim j f).trans hf), EtaleCoordinates.ratFuncEqTop, e, zpow_one]
        rfl
    have h0 := valuationBoundIffEval.1 (hL Ω F X.D w (w ^ a) (w ^ a') i _ hvImpl).1 j hj
    simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, map_sum, idealIdentityEqPow, ← e] at h0
    have h1 := congrArg (M.red v) h0
    rw [hM.toValuationAlgebraMapInjRedData.redEqZero, (hM.toValuationAlgebraMapInjRedData.polynomialIdentityEqIsLocalRing _ _ fun l _ => ?_).1] at h1
    · rw [map_sum, ← h1]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [idealIdentityEqPow, hM.polynomialIdentityIdentity _ _ _ (hq l) ((evalGtElim j _).trans (hq' l)), hRedIdentity_10 j _ (hq' l)]
      rfl
    · rw [map_mul]
      exact mul_le_one' (hq l) ((evalGtElim j _).trans (hq' l))

end Arithmetic.FunctionFieldCurves.SlopeInequality

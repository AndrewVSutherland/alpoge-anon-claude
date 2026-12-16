import P.TranscendenceValuations.FunctionFieldHeights.IntermediateFieldBound
import P.TranscendenceValuations.FunctionFieldHeights.FinrankPos
import P.TranscendenceValuations.UltraproductPlaces.Trans
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit
open MvPolynomial IntermediateField Filter FunctionFieldHeights ENNReal
noncomputable section
variable {S : EvenAevalIdentityValuationData AlgebraicClosureCarrier} {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω]
namespace SubringAppAlgCoeMkData
variable (T : SubringAppAlgCoeMkData S Ω) {u n m : ℕ}
theorem powIdentity_738 {K L : Type} [Field K] [Field L] [Algebra AlgebraicClosureCarrier K] [Algebra AlgebraicClosureCarrier L] (φ : K →ₐ[AlgebraicClosureCarrier] L) (J : ℕ)
    (y : S.ι → K) : S.eNNRealIdentity^[J] (φ ∘ y) = φ ∘ S.eNNRealIdentity^[J] y := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact funext fun i => (comp_aeval_apply _ φ _).symm
theorem powIdentity_461 (u J : ℕ) : S.eNNRealIdentity^[J] (T.w (u + J)) = T.w u := by
  induction J with
  | zero => rfl
  | succ J ih => rw [Function.iterate_succ_apply, ← add_assoc, T.app, ih]
theorem subringIdentity_45 {M L : Type} [Field M] [Field L] [Algebra AlgebraicClosureCarrier M] [Algebra AlgebraicClosureCarrier L] (v : M →ₐ[AlgebraicClosureCarrier] Ω) (φ : M →ₐ[AlgebraicClosureCarrier] L)
    {J : ℕ} (y y₀ : S.ι → M) (h1 : v ∘ y = T.w (u + J)) (h0 : v ∘ y₀ = T.w u) :
    S.subringInProof_3 (φ ∘ y) ∧ S.eNNRealIdentity^[J] (φ ∘ y) = φ ∘ y₀ := by
  constructor
  · intro P hP
    have h : aeval (v ∘ y) P = 0 := by rw [h1]; exact T.on (u + J) hP
    have : aeval y P = 0 := (map_eq_zero v).1 ((comp_aeval_apply y v P).trans h)
    exact (comp_aeval_apply y φ P).symm.trans (by rw [this, map_zero])
  · rw [powIdentity_738]
    congr 1
    refine Function.Injective.comp_left (g := v) v.injective ?_
    show v ∘ _ = v ∘ _
    rw [← powIdentity_738, h1, h0, T.powIdentity_461]
theorem relfinrankIdentity_2 (u J : ℕ) : (T.polynomialMvPolynomial_6 u).relfinrank (T.polynomialMvPolynomial_6 (u + J)) = S.d ^ J * (T.Φ u).relfinrank (T.Φ (u + J)) ∧
    0 < (T.polynomialMvPolynomial_6 u).relfinrank (T.polynomialMvPolynomial_6 (u + J)) ∧ (T.polynomialMvPolynomial_6 u).relfinrank (T.polynomialMvPolynomial_6 (u + J)) ≤ S.d ^ (J * S.n) := by
  have h0 : ∀ u, T.s u 0 ≠ 0 := fun u h => by simpa [h] using T.dual u 0 0
  have hle := T.leInductionLeRflLe_2 (Nat.le_add_right u J)
  constructor
  · have hc : T.s u 0 / T.s (u + J) 0 ^ (S.d ^ J) ∈ T.Φ (u + J) := by
      have := T.transcendentalNeZero_2 (u := u) (g := T.s u 0) (e := 1) (by simp [IsIntegralAdjoinCondition_2, h0]) J
      rw [IsIntegralAdjoinCondition_2, mul_one] at this
      exact_mod_cast this
    have := ValuationHeightToolkit.J.relfinrankIdentity (T.leInductionLeRflLe (Nat.le_add_right u J)) (T.trdegIdentity_6 u) (T.trdegIdentity_6 _) _ (T.transcendentalIdentity (u + J)).1 _ hc
      (div_ne_zero (h0 u) (pow_ne_zero _ (h0 _))) (S.d ^ J) (pow_pos (by have := S.two_le; omega) J)
    rwa [div_mul_cancel₀ _ (pow_ne_zero _ (h0 _)), (T.transcendentalIdentity u).2, (T.transcendentalIdentity _).2] at this
  · haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier Ω).injective
    have e : extendScalars hle = adjoin (T.polynomialMvPolynomial_6 u) (Set.range (T.w (u + J))) := by
      refine le_antisymm (show T.polynomialMvPolynomial_6 (u + J) ≤ (adjoin (T.polynomialMvPolynomial_6 u) (Set.range (T.w (u + J)))).restrictScalars AlgebraicClosureCarrier from
        adjoin_le_iff.2 ?_) (adjoin_le_iff.2 fun x hx => subset_adjoin AlgebraicClosureCarrier _ (.inl hx))
      rintro x (hx | hx)
      · exact subset_adjoin (T.polynomialMvPolynomial_6 u) _ hx
      · exact (adjoin (T.polynomialMvPolynomial_6 u) (Set.range (T.w (u + J)))).algebraMap_mem ⟨x, subset_adjoin AlgebraicClosureCarrier _ (.inr hx)⟩
    rw [relfinrank_eq_finrank_of_le hle, e]
    let z : S.ι → AlgebraicClosure Ω := fun i => algebraMap Ω _ (T.w u i)
    refine (ValuationHeightToolkit.J.finrankPos (T.w (u + J)) (fun i => ?_) _ (S.sMembership J z) fun φ => ?_).imp_right
      (·.trans (S.aevalEqEncard J z))
    · exact (IsAlgebraic.tower_top_of_subalgebra_le (B := (T.polynomialMvPolynomial_6 u).toSubalgebra)
        (Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact T.submoduleSpanMem u a))
        (IsIntegral.isAlgebraic ((T.isIntegralIffPolynomial _ u _).1 (T.dNeAdd (u + J) i)))).isIntegral (K := T.polynomialMvPolynomial_6 u)
    · exact (T.subringIdentity_45 ((adjoin (T.polynomialMvPolynomial_6 u) (Set.range (T.w (u + J)))).val.restrictScalars AlgebraicClosureCarrier) (φ.restrictScalars AlgebraicClosureCarrier)
        (fun i => ⟨T.w (u + J) i, subset_adjoin _ _ ⟨i, rfl⟩⟩)
        (fun i => algebraMap (T.polynomialMvPolynomial_6 u) _ ⟨T.w u i, subset_adjoin AlgebraicClosureCarrier _ (.inl ⟨i, rfl⟩)⟩) rfl rfl).imp_right
        (·.trans (funext fun i => φ.commutes _))
end SubringAppAlgCoeMkData
end
end ValuationHeightToolkit

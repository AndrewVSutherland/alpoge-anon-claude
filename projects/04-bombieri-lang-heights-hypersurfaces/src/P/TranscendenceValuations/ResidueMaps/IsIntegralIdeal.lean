import P.TranscendenceValuations.ReductionModPrimes.ValuationOver
import P.TranscendenceValuations.CartierOperators.CenterInvariant
import P.TranscendenceValuations.CartierOperators.IsIntegralIdeal
set_option autoImplicit false

noncomputable section
namespace UniformBoundedness.RelativeReductionModP
open IsLocalRing Filter ValuationHeightToolkit FunctionFieldHeights UniformBoundedness.RelativeReductionModP.M
open UniformBoundedness.ReductionModP (submoduleInProof_2)
open UniformBoundedness.ReductionModP.M (valuationBound_13 submoduleEqResidue zModIff valuationBound_15 valueEqZero_399)
theorem M.notAevalOneNeZero {V : ℕ → ValuationSubring AlgebraicClosureCarrier} (hV : ∀ p : ℕ, p.Prime → (V p).valuation p < 1) : MvPolynomialMonicCondition_2 V := fun σ _ P i => by
  have := Fintype.ofFinite σ
  obtain ⟨n, n0, h⟩ := irreducibleGt i
  refine (eventually_gt_atTop n).mono fun p l q t e => ?_
  obtain ⟨t', e1, e2⟩ := subtypeEqIsLocalRing (V p) P fun m => by rw [← e, MvPolynomial.coeff_map]; exact (t.coeff m).2
  rw [MvPolynomial.map_injective _ Subtype.val_injective (e.trans e1.symm), e2]
  exact h p q (Nat.not_dvd_of_pos_of_lt n0 l) _ (hV p q)
theorem M.coeffIffRange (k K : Type) [Field k] [Field K] [Algebra k K] [r : subringPadicAlgCl k K] : CardMonoCondition k K := ⟨r.fg, r.reg⟩
theorem isIntegralIdeal {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] : CharZeroCardCondition k := by
  obtain ⟨_, V, _, _, hV⟩ := isDedekindDomainNeIsIntegral k
  refine ⟨fun K _ _ => valuationSubringInProof_5 k V K, valuationBound_13 (.of_forall fun p q => (matrixValuationSubring subsingletonElimInProof_2 q (hV p q)).1.lt),
    fun K _ _ _ a => valuationBound_13 ((zModIff (powIdentityIsTranscendenceBasis (coeffIffRange k K)).2 a).mono fun p h q => h _ (matrixValuationSubring (coeffIffRange k K) q (hV p q)).1),
    fun K K' _ _ _ _ _ _ α => valuationBound_13 ((valuationEqValuationSubring (coeffIffRange k K) (notAevalOneNeZero hV) (coeffIffRange k K') α).mono fun p h q => h q (hV p q)),
    fun K K' ι _ _ _ _ _ _ _ _ _ g hg => valuationBound_13 ?_, fun K ι _ _ _ _ z hz => valuationBound_13 ?_⟩
  · obtain ⟨f, b⟩ := powIdentityIsTranscendenceBasis (coeffIffRange k K')
    have := Fintype.ofFinite ι
    filter_upwards [valuationBound_62 (coeffIffRange k K') (notAevalOneNeZero hV) b (coeffIffRange k K) hg, eventually_all.2 fun i => zModIff b (g i)] with p h m q o
    have G := matrixValuationSubring (coeffIffRange k K') q (hV p q)
    lift g to ι → valuationSubringInProof_5 k V K' p using fun i => m i _ G.1
    exact Fintype.linearIndependent_iff.2 fun c e => valueEqZero_399 o.boundedDegreeRename_2.1 (β := o.β) (fun a k => ((congrArg o.β (submoduleEqResidue _ a)).symm.trans
      (o.boundedDegreeRename_2.2 a)).trans (submoduleEqResidue _ ⟨_, k⟩)) (fun c _ l i => (h _ G c i).trans_lt l) c ((Finset.sum_congr rfl fun i _ =>
        congrArg (o.β (c i) * ·) (submoduleEqResidue _ (g i)).symm).trans e)
  · obtain ⟨f, b⟩ := powIdentityIsTranscendenceBasis (coeffIffRange k K)
    filter_upwards [valuationBound_15 b (AlgebraicIndependent.restrictScalars (R := ℤ) Int.cast_injective hz)] with p h q o
    replace h := h _ (matrixValuationSubring (coeffIffRange k K) q (hV p q)).1
    lift z to ι → valuationSubringInProof_5 k V K p using h.mem
    rw [show (submoduleInProof_2 (valuationSubringInProof_5 k V K p) ∘ fun i => (z i : K)) = _ from funext fun i => submoduleEqResidue _ (z i)]
    let _ : Algebra (ResidueField (valuationSubringInProof_5 k V k p)) (ResidueField (valuationSubringInProof_5 k V K p)) := o.β.toAlgebra
    exact algebraicIndependentResidueField h _
end UniformBoundedness.RelativeReductionModP

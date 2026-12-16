import P.TranscendenceValuations.CartierOperators.PerfectFieldValuation
import P.TranscendenceValuations.CartierOperators.ComapSubmodule
import P.TranscendenceValuations.CartierOperators.MvPolynomialOptionEquivPolynomialAdjoinMapAlgEquiv
set_option autoImplicit false

noncomputable section
namespace UniformBoundedness.ReductionModP
open MvPolynomial Filter IsLocalRing ValuationHeightToolkit FunctionFieldHeights M
theorem M.notAevalOneNeZero : MvPolynomialMonicCondition_2 := optionEquivLeftSurjective fun σ _ P i => by
  have := Fintype.ofFinite σ
  refine (irreducibleGt i).imp fun n h => ⟨h.1, fun p q l V v => (congrArg Irreducible ?_).mp (h.2 p q l V v)⟩
  rw [mvPolynomialInProof_256, support_map_of_injective _ (Int.castRingHom AlgebraicClosureCarrier).injective_int]
  conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_monomial, coeff_map]
  exact congrArg _ ((dif_pos (intCast_mem V _)).trans (map_intCast (residue V) _))
theorem M.coeffIffRange (K : Type) [Field K] [r : subringPadicAlgCl K] : SubfieldClosureRegResidueFieldData K := finiteToSetEqTopIff r.fg r.reg
theorem M.submoduleEqResidue {K : Type} [Field K] (O : ValuationSubring K) (a : O) : submoduleInProof_2 O a = residue O a := dif_pos a.2
theorem M.valuationBound_13 {P : ℕ → Prop} (h : ∀ᶠ p in atTop, p.Prime → P p) : ∀ᶠ p in filterInProof, P p := eventually_inf_principal.2 h
theorem isIntegralIdeal : CharZeroCardCondition := by
  refine ⟨@W, valuationBound_13 (.of_forall fun p q => (valuationLtIsAlgebraic instEqTopIffSubfieldClass q).lt), fun K _ _ a => valuationBound_13 ((zModIff (powIdentityIsTranscendenceBasis_2 (coeffIffRange K)).2 a).mono fun p h q => h _ (valuationLtIsAlgebraic (coeffIffRange K) q)),
    fun K K' _ _ _ _ α => valuationBound_13 (comapIdentity_4 (coeffIffRange K) notAevalOneNeZero (coeffIffRange K') α), fun K K' ι _ _ _ _ _ _ g hg => valuationBound_13 ?_, fun K ι _ _ _ z hz => valuationBound_13 ?_⟩
  · obtain ⟨f, b⟩ := powIdentityIsTranscendenceBasis_2 (coeffIffRange K')
    have := Fintype.ofFinite ι
    filter_upwards [adjoinEqTop (coeffIffRange K') notAevalOneNeZero b (coeffIffRange K) hg, eventually_all.2 fun i => zModIff b (g i)] with p h m q o
    lift g to ι → W K' p using fun i => m i _ (valuationLtIsAlgebraic (coeffIffRange K') q)
    exact Fintype.linearIndependent_iff.2 fun c e => valueEqZero_399 o.boundedDegreeRename_2.1 (β := o.β) (fun a k => ((congrArg o.β (submoduleEqResidue _ a)).symm.trans
      (o.boundedDegreeRename_2.2 a)).trans (submoduleEqResidue _ ⟨_, k⟩)) (h _ (valuationLtIsAlgebraic (coeffIffRange K') q)) c ((Finset.sum_congr rfl fun i _ =>
        congrArg (o.β (c i) * ·) (submoduleEqResidue _ (g i)).symm).trans e)
  · obtain ⟨f, b⟩ := powIdentityIsTranscendenceBasis_2 (coeffIffRange K)
    filter_upwards [valuationBound_15 b (AlgebraicIndependent.restrictScalars (R := ℤ) Int.cast_injective hz)] with p h q o
    replace h := h _ (valuationLtIsAlgebraic (coeffIffRange K) q)
    lift z to ι → W K p using h.mem
    rw [show (submoduleInProof_2 (W K p) ∘ fun i => (z i : K)) = _ from funext fun i => submoduleEqResidue _ (z i)]
    exact @subgroupInProof_8.finrankBound _ _ _ _ _ _ h _ (valuationLtIsAlgebraic instEqTopIffSubfieldClass q).charPIsLocalRing o.β.toAlgebra
end UniformBoundedness.ReductionModP

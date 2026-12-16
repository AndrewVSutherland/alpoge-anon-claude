module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.InlInr

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem SubmoduleZModCondition.reindexImpl {sc : UltrafilterTendstoAtTopRepData} (hω : w.subalgebraInProof sc.ω) {ν ν' : Type} [Fintype ν] [DecidableEq ν]
    [Fintype ν'] [DecidableEq ν'] (e : ν ≃ ν') {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : ∀ i, MeasurableCondition sc.n (a i)) {V : ν → MixedSampleSpace → 𝓞 L} {x : w.W.M.F} (h : w.SubmoduleZModCondition sc a V x) :
    w.SubmoduleZModCondition sc (fun i => a (e.symm i.1, i.2)) (fun β => V (e.symm β)) x := by
  classical
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ h2 le_rfl ?_⟩
  intro P _ hQ E hE
  obtain ⟨squarefreeInProof_10, hMaxEqBy⟩ := hE
  let e' : ν' × (L ≃ₐ[ℚ] L) ≃ ν × (L ≃ₐ[ℚ] L) := Equiv.prodCongr e.symm (Equiv.refl _)
  have hEImpl : IsUniformLocal fun o k => E (e'.symm k) o := IsUniformLocal.reindexImpl (by convert squarefreeInProof_10) e'.symm.injective
  have hp' : ∀ α τ', eventProbability (fun o => E (e'.symm (α, τ')) o ≠ w.fractionRingAlgebraMap P sc.n (τ' • V α o)) ≤ sc.τ := by
    intro α τ'
    have := hMaxEqBy (e α) τ'
    simpa [e', Equiv.apply_symm_apply] using this
  have hd := hQ (fun k => E (e'.symm k)) ⟨by convert hEImpl, hp'⟩
  have hb := ZeroFreeHalfPlane.HpIndepTheory.spanIdentity_51 w.derivationInProof P sc.n e' hs hEImpl
  simp only [Equiv.symm_apply_apply] at hb
  have hb' : (boxSum Finset.univ fun i : ν' × (L ≃ₐ[ℚ] L) => w.derivationInProof.coneImpl P sc.n (a (e.symm i.1, i.2)) (E i)) =
      boxSum Finset.univ fun k => w.derivationInProof.coneImpl P sc.n (a k) (E (e'.symm k)) := hb
  exact (congrArg (dist (w.polynomialIdentity P x)) hb').le.trans hd

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl

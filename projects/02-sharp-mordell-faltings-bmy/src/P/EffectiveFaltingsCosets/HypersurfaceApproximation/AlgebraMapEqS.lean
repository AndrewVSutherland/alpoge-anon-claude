module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.AevalIdentity

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace AlgebraMapCondition_3
open MvPolynomial Arithmetic.V.EffectiveForm

private theorem aevalEqZero_151 {γ K F : Type} [Field K] [CharZero K] [Field F] [CharZero F]
    {w : γ → K} {w' : γ → F} (h : Specialises w w') (q : MvPolynomial γ ℚ) (hq : aeval w q = 0) :
    aeval w' q = 0 := by
  obtain ⟨N, q', hN, hq'⟩ := dNeMvPolynomial q
  have h1 : aeval w q' = 0 := by
    have := congrArg (aeval w) hq'
    rwa [aeval_map_algebraMap, map_mul, aeval_C, map_intCast, hq, mul_zero] at this
  have h2 := congrArg (aeval w') hq'
  rw [aeval_map_algebraMap, h q' h1, map_mul, aeval_C, map_intCast] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (by exact_mod_cast hN)

theorem algebraMapEqS {γ k L : Type} [Field k] [CharZero k] [Field L] [CharZero L] {c : γ → k} (hc : gen c = ⊤)
    {W : γ → L} (h₁ : Specialises c W) (h₂ : Specialises W c) : ∃ ψ : k →+* L, ∀ j, ψ (c j) = W j := by
  let traceEqZero : MvPolynomial γ ℚ →ₐ[ℚ] k := aeval c
  let fWImpl : MvPolynomial γ ℚ →ₐ[ℚ] L := aeval W
  let T := traceEqZero.range
  let f : MvPolynomial γ ℚ →+* T := traceEqZero.rangeRestrict.toRingHom
  have hf : Function.Surjective f := traceEqZero.rangeRestrict_surjective
  have hkerImpl : RingHom.ker f ≤ RingHom.ker fWImpl.toRingHom := by
    intro q hq
    rw [RingHom.mem_ker] at hq ⊢
    exact aevalEqZero_151 h₁ q (congrArg Subtype.val hq)
  let matrixInProof_953 : T →+* L := f.liftOfSurjective hf ⟨fWImpl.toRingHom, hkerImpl⟩
  have hEvalEqZero_2 : ∀ q, matrixInProof_953 (f q) = fWImpl q := fun q => f.liftOfSurjective_comp_apply hf _ q
  have hinj : Function.Injective matrixInProof_953 := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨q, rfl⟩ := hf t
    rw [hEvalEqZero_2] at ht
    exact Subtype.ext (aevalEqZero_151 h₂ q ht)
  haveI : IsFractionRing T k := IsFractionRing.of_field T k fun z => by
    have hz : z ∈ gen c := hc ▸ IntermediateField.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
    rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  refine ⟨IsFractionRing.lift hinj, fun j => ?_⟩
  have hj : c j = algebraMap T k (f (X j)) := by simp [f, traceEqZero]
  rw [hj, IsFractionRing.lift_algebraMap, hEvalEqZero_2]
  simp [fWImpl]

end AlgebraMapCondition_3
end Corollaries.LogCotangent

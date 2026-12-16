import P.FunctionFieldValuations.GaussValuationExtensions.AevalEqRange
import P.FunctionFieldValuations.GaussValuationExtensions.ValuationIdentityEqOne
import P.FunctionFieldValuations.GaussValuationExtensions.ValuationIdentityEqOne2

noncomputable section
namespace Arithmetic.FunctionFieldValuations.WithZeroIsAlgClosedTheory_3
open AlgebraicFunctionFields.V

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharZero k] [submoduleInProof_4 k F]

def ArithmeticCondition_6 (E : Dv k F) (S : Finset (valuationSubringInProof k F)) (τ : valuationSubringInProof k F → F) (α β : k) (z₀ z₁ : F) : Prop :=
  z₀ ∈ pImpl E ∧ z₁ ∈ pImpl E ∧ z₀ ≠ 0 ∧ (∀ P, P.1 z₀ = WithZero.exp (E P) ∨ P.1 z₁ = WithZero.exp (E P)) ∧
  (∀ P ∈ S, P.ev (z₀ / τ P) = 1 - α ∧ P.ev (z₁ / τ P) = 1 - β ∧
    P.valuationIdentity (z₁ / z₀ - algebraMap k F ((1 - β) / (1 - α))) = 1) ∧
  (∀ P : valuationSubringInProof k F, |P.valuationIdentity (z₁ / z₀)| ≤ 1) ∧ (natDegreeBound k (z₁ / z₀))⁻.degree = E.degree ∧ Transcendental k (z₁ / z₀)

theorem injectiveGt (hJImpl : FunctionFieldValuations.ExpSymSubmoduleValuationSubringData) (hH : FunctionFieldValuations.PairSpaceCondition_2) {E : Dv k F} {S : Finset (valuationSubringInProof k F)} {τ : valuationSubringInProof k F → F}
    (hτ : ∀ P ∈ S, P.1 (τ P) = WithZero.exp (E P)) (hE : 2 * (genusImpl k F : ℤ) + 2 * S.card + 1 ≤ E.degree) :
    ∃ T : Finset k, ∀ α β, α ∉ T → β ∉ T → α ≠ β → α ≠ 1 → β ≠ 1 → ∃ z₀ z₁, ArithmeticCondition_6 E S τ α β z₀ z₁ := by
  obtain ⟨y₀, hy₀, y₁, hy₁, y0Impl, mvPolynomialCondInr, matrixNeZero⟩ := comapEqValuation hJImpl hτ hE
  have hpos : 0 < E.degree := by omega
  have hg := transcendentalInProof_26 y0Impl mvPolynomialCondInr hpos
  obtain ⟨T, hT⟩ := valuationIdentityEqOne_7 hH hg
  refine ⟨T, fun α β hα hβ hαβ hα1 hAddBound_15 => ⟨y₁ - α • y₀, y₁ - β • y₀, ?_⟩⟩
  have mem : ∀ a : k, y₁ - a • y₀ ∈ pImpl E := fun a => sub_mem hy₁ (Submodule.smul_mem _ _ hy₀)
  have ne : ∀ a : k, y₁ - a • y₀ ≠ 0 := fun a => by
    rw [subEqAlgebraMap y0Impl]
    exact mul_ne_zero y0Impl fun h => hg (by rw [sub_eq_zero.1 h]; exact isAlgebraic_algebraMap a)
  have elimInProof_5 := subEqWithZero hy₀ hy₁ y0Impl mvPolynomialCondInr hαβ
  have tendstoGtAtTop_2 := transcendentalInProof_26 (ne α) elimInProof_5 hpos
  have z1Impl : y₁ - β • y₀ ≠ 0 := fun h => tendstoGtAtTop_2 (by rw [h, zero_div]; exact isAlgebraic_zero)
  refine ⟨mem α, mem β, ne α, elimInProof_5, fun P hP => ⟨subIdentity_146 (hτ P hP) (matrixNeZero P hP).1 (matrixNeZero P hP).2 α,
    subIdentity_146 (hτ P hP) (matrixNeZero P hP).1 (matrixNeZero P hP).2 β, valuationIdentityEqOne_8 (hτ P hP) (matrixNeZero P hP).1 (matrixNeZero P hP).2 hα1 hαβ⟩,
    fun P => ?_, ?_, tendstoGtAtTop_2⟩
  · have analyticAtInProof := mulLeDim hy₀ y0Impl mvPolynomialCondInr hg (hT α hα) P
    have l1 := mulLeDim hy₀ y0Impl mvPolynomialCondInr hg (hT β hβ) P
    have m0 := (valuationIdentityIff_3 (ne α)).1 (mem α) P
    have m1 := (valuationIdentityIff_3 z1Impl).1 (mem β) P
    rw [valuationIdentityIdentity_2 (ne α) z1Impl, abs_le]
    constructor <;> omega
  · rw [addIdentity_298 (mem α) (mem β) (ne α) z1Impl elimInProof_5, map_add, pderivLeTotalDegree, zero_add]

end Arithmetic.FunctionFieldValuations.WithZeroIsAlgClosedTheory_3

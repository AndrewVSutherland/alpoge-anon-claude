module
public import P.GaloisReductionEstimates.RationalBoxSums.Quantitative
public import P.GaloisReductionEstimates.RationalBoxSums.IsRatLeSpan
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.PsiLeSupp

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem logIsRat (hI : ValuationSubringDistCondition w.toSubmoduleMaskElimMaskData) {Γ castAddSubmodule : Type} [Fintype Γ] [Fintype castAddSubmodule] (Θ : valuationSubringInProof L → Type)
    [∀ p, Fintype (Θ p)] [∀ p, Nonempty (Θ p)] (Ps : Finset (valuationSubringInProof L))
    (castAddInProof : (MixedSampleSpace → Γ) → w.W.M.F) (hBj : Eqv castAddInProof) (castAddInProof_8 : ∀ X, IsUniformLocal X → IsPolarToInvariants (castAddInProof X))
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hy₀ : ∀ X, IsUniformLocal X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (castAddInProof X) ≤ ε' ∧ radius (polynomialIff y₀) ≤ δ) (hζ : ∀ X, IsUniformLocal X → radius (castAddInProof X) ≤ ζ)
    (t : valuationSubringInProof L → (MixedSampleSpace → Γ × castAddSubmodule) → w.W.M.F) (ht : ∀ p, IsCenteredEquivariant (t p))
    (htp : ∀ p E, IsUniformLocal E → QuantitativeCondition w.toSubmoduleMaskElimMaskData (t p E))
    (r : (p : valuationSubringInProof L) → (MixedSampleSpace → Θ p) → w.W.M.F) (hr : ∀ p, Eqv (r p))
    (hr0 : ∀ p G, IsUniformLocal G → IsPolarToInvariants (r p G)) (γ ϱ : valuationSubringInProof L → ℝ)
    (hγ : ∀ p ∈ Ps, ∀ (X : MixedSampleSpace → Γ) (Rx : MixedSampleSpace → castAddSubmodule) (G : MixedSampleSpace → Θ p), IsUniformLocal (pairVariables (pairVariables X Rx) G) →
      γ p ≤ (w.surjectiveIffValuation p).b (castAddInProof X) ((w.surjectiveIffValuation p).isUnitIffEval (t p (pairVariables X Rx) ⊞₂ r p G)))
    (hLamBound_3 : ∀ p ∈ Ps, ∀ (X : MixedSampleSpace → Γ) (Rx : MixedSampleSpace → castAddSubmodule) (G : MixedSampleSpace → Θ p), IsUniformLocal (pairVariables (pairVariables X Rx) G) →
      radius (t p (pairVariables X Rx) ⊞₂ r p G) ≤ ϱ p ∧ radius (r p G) ≤ ϱ p)
    {N : ℕ} (hN : 1 ≤ N) (elimInProof_4 : Fin N → MixedSampleSpace → Γ) (submoduleInProof_680 : Fin N → MixedSampleSpace → castAddSubmodule)
    (hU : IsUniformLocal fun ω i => (elimInProof_4 i ω, submoduleInProof_680 i ω))
    (I : Fin N → Finset MixedAlphabetIndex) (hIn : ∀ i, DependsOn (pairVariables (elimInProof_4 i) (submoduleInProof_680 i)) (I i : Set MixedAlphabetIndex))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) (ν : w.CharZeroInjectiveCondition) (hν : ν.supp = Ps)
    (hMem_29 : ∀ p ∈ Ps, ν.n p = (w.surjectiveIffValuation p).isUnitIffEval (boxSum Finset.univ fun i => t p (pairVariables (elimInProof_4 i) (submoduleInProof_680 i)))) :
    let S : ℝ := N * (R + 2)
    let powLeAdd : ℝ := N * w.algebraMapInProof * S * Real.log (2 * S / δ)
    ∃ y : w.W.M.F, w.IsRat y (2 * S) (N * D + powLeAdd) ∧
      dist y (boxSum Finset.univ fun i => castAddInProof (elimInProof_4 i)) ≤ √N * ε' + 5 * N * δ ∧
      w.suppLog ν y ≤ N * D - ∑ p ∈ Ps, w.logCard p *
        (N * (γ p - ε' * ϱ p) - (√N * (ζ + ε') + 32 * N ^ 2 * δ) * ϱ p) + powLeAdd := by
  intro S powLeAdd
  obtain ⟨y, x, hValueNonneg_43, hy, -, hyb, hb, hx0, hxb, hxn, distInProof_17⟩ := isRatLeSpan w hI Θ Ps castAddInProof hBj castAddInProof_8 hy₀ hζ t ht
    htp r hr hr0 γ ϱ hγ hLamBound_3 hN elimInProof_4 submoduleInProof_680 hU I hIn hId ν hMem_29
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hSqrtEqMulNonneg : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
  have hMulEqMulSelfSqrt_2 : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt (by positivity)
  have hSqrtEqBy_2 : √(N : ℝ) ≤ N := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  set ε₁ : ℝ := ε' + √(N : ℝ) * δ with hε₁
  have hMulNonnegIdentity_14 : ε' ≤ ε₁ := by rw [hε₁]; have := mul_nonneg hSqrtEqMulNonneg hδ.le; linarith
  have hDistEqBy_10 : dist (boxSum Finset.univ y) (boxSum Finset.univ fun i => castAddInProof (elimInProof_4 i)) ≤ √(N : ℝ) * ε₁ := by
    rw [hε₁, mul_add, ← mul_assoc, hMulEqMulSelfSqrt_2]; exact hyb
  have hAbvIdentity_2 : ∀ p ∈ Ps, ∀ i, γ p - ε₁ * ϱ p ≤ (w.surjectiveIffValuation p).b (y i) ((w.surjectiveIffValuation p).isUnitIffEval (x p)) := by
    intro p hp i
    have := hxb p hp i
    have := mul_le_mul_of_nonneg_right hMulNonnegIdentity_14 (hValueNonneg_43 p hp)
    linarith
  obtain ⟨v, hvImpl, hValuationPolynomial, rationalInProof_3⟩ := algebraMapLog w hN Ps ν hν hR hδ hδ1 γ ϱ hValueNonneg_43 _ y hy hDistEqBy_10 hb x hx0 hAbvIdentity_2 hxn distInProof_17
  refine ⟨v, hvImpl, ?_, ?_⟩
  · have : √(N : ℝ) * ε₁ + 4 * N * δ = √(N : ℝ) * ε' + 5 * N * δ := by
      rw [hε₁, mul_add, ← mul_assoc, hMulEqMulSelfSqrt_2]; ring
    linarith
  · refine rationalInProof_3.trans ?_
    have htermImpl : ∀ p ∈ Ps, w.logCard p * (N * (γ p - ε' * ϱ p) - (√(N : ℝ) * (ζ + ε') + 32 * N ^ 2 * δ) * ϱ p) ≤
        w.logCard p * (N * (γ p - ε₁ * ϱ p) - (√(N : ℝ) * (ζ + ε₁) + 16 * N ^ 2 * δ) * ϱ p) := by
      intro p hp
      have hl : 0 ≤ w.logCard p :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (p.1.P.2.one_lt).le)) (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ hl
      have hValueNonneg_54 := hValueNonneg_43 p hp
      have hSqrtEqPowLePowRight : (N : ℝ) * √(N : ℝ) ≤ N ^ 2 := by nlinarith
      have hNN : (N : ℝ) ≤ N ^ 2 := by nlinarith
      have hk : 0 ≤ δ * ϱ p := mul_nonneg hδ.le hValueNonneg_54
      have e1 : N * (γ p - ε₁ * ϱ p) - (√(N : ℝ) * (ζ + ε₁) + 16 * N ^ 2 * δ) * ϱ p =
          N * (γ p - ε' * ϱ p) - (√(N : ℝ) * (ζ + ε') + 32 * N ^ 2 * δ) * ϱ p
            + (16 * N ^ 2 - N * √(N : ℝ) - N) * (δ * ϱ p) := by
        rw [hε₁]; linear_combination (-(δ * ϱ p)) * hMulEqMulSelfSqrt_2
      rw [e1]
      have : 0 ≤ (16 * N ^ 2 - N * √(N : ℝ) - N) * (δ * ϱ p) :=
        mul_nonneg (by nlinarith) hk
      linarith
    have := Finset.sum_le_sum htermImpl
    linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl

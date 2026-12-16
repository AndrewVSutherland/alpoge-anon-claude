module

public import P.GaloisReductionEstimates.RationalBoxSums.Quantitative2
public import P.GaloisReductionEstimates.RationalBoxSums.IsRatLeSpan2
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.PsiLeSupp

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry

variable (w : PairMemDomUpperData)

theorem logIsRat (hI : ValuationSubringDistCondition w.A) {Γ castAddSubmodule : Type} [Fintype Γ] [Fintype castAddSubmodule] (Θ : Nat.Primes → Type)
    [∀ P, Fintype (Θ P)] [∀ P, Nonempty (Θ P)] (Ps : Finset Nat.Primes)
    (castAddInProof : (MixedSampleSpace → Γ) → w.A.M.F) (hBj : Eqv castAddInProof) (castAddInProof_8 : ∀ X, IsUniformLocal X → (castAddInProof X).firstMoment = 0)
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hy₀ : ∀ X, IsUniformLocal X → ∃ y₀, IsRat w.d y₀ R D ∧ dist y₀ (castAddInProof X) ≤ ε') (hζ : ∀ X, IsUniformLocal X → radius (castAddInProof X) ≤ ζ)
    (t : Nat.Primes → (MixedSampleSpace → Γ × castAddSubmodule) → w.A.M.F) (ht : ∀ P, IsCenteredEquivariant (t P))
    (htp : ∀ P E, IsUniformLocal E → QuantitativeCondition w.A (t P E))
    (r : (P : Nat.Primes) → (MixedSampleSpace → Θ P) → w.A.M.F) (hr : ∀ P, Eqv (r P))
    (hr0 : ∀ P G, IsUniformLocal G → (r P G).firstMoment = 0) (γ ϱ : Nat.Primes → ℝ)
    (hγ : ∀ P ∈ Ps, ∀ (X : MixedSampleSpace → Γ) (Rx : MixedSampleSpace → castAddSubmodule) (G : MixedSampleSpace → Θ P), IsUniformLocal (pairVariables (pairVariables X Rx) G) →
      γ P ≤ (w.A.pl P).b (castAddInProof X) ((w.A.pl P).isUnitIffEval (t P (pairVariables X Rx) ⊞₂ r P G)))
    (hLamBound_3 : ∀ P ∈ Ps, ∀ (X : MixedSampleSpace → Γ) (Rx : MixedSampleSpace → castAddSubmodule) (G : MixedSampleSpace → Θ P), IsUniformLocal (pairVariables (pairVariables X Rx) G) →
      radius (t P (pairVariables X Rx) ⊞₂ r P G) ≤ ϱ P ∧ radius (r P G) ≤ ϱ P)
    {N : ℕ} (hN : 1 ≤ N) (elimInProof_4 : Fin N → MixedSampleSpace → Γ) (submoduleInProof_680 : Fin N → MixedSampleSpace → castAddSubmodule)
    (hU : IsUniformLocal fun ω i => (elimInProof_4 i ω, submoduleInProof_680 i ω))
    (I : Fin N → Finset MixedAlphabetIndex) (hIn : ∀ i, DependsOn (pairVariables (elimInProof_4 i) (submoduleInProof_680 i)) (I i : Set MixedAlphabetIndex))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) (ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition w.A) (hν : ν.supp = Ps)
    (hMem_29 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).isUnitIffEval (boxSum Finset.univ fun i => t P (pairVariables (elimInProof_4 i) (submoduleInProof_680 i)))) :
    let S : ℝ := N * (R + 2)
    let powLeAdd : ℝ := N * 2000 * S * Real.log (2 * S / δ)
    ∃ y : w.A.M.F, IsRat w.d y (2 * S) (N * D + powLeAdd) ∧
      dist y (boxSum Finset.univ fun i => castAddInProof (elimInProof_4 i)) ≤ √N * ε' + 4 * N * δ ∧
      w.d.suppLog ν y ≤ N * D - ∑ P ∈ Ps, Real.log P *
        (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P) + powLeAdd := by
  obtain ⟨y, x, hValueNonneg_43, hy, hyb, hb, hx0, hxb, hxn, distInProof_17⟩ := isRatLeSpan w hI Θ Ps castAddInProof hBj castAddInProof_8 hy₀ hζ t ht
    htp r hr hr0 γ ϱ hγ hLamBound_3 hN elimInProof_4 submoduleInProof_680 hU I hIn hId ν hMem_29
  exact algebraMapLog w hN Ps ν hν hR hδ hδ1 γ ϱ hValueNonneg_43 _ y hy hyb hb x hx0 hxb hxn distInProof_17

end ZeroFreeHalfPlane

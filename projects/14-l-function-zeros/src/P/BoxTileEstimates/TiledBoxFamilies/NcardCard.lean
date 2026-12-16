module

public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound4
public import P.GaloisPrimeEstimates.ScaleParameters.IsRatLeSuppLog
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
public import P.GaloisReductionEstimates.RationalBoxSums.LogIsRat2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry

variable (w : PairMemDomUpperData)

theorem ncardCard (hI : ValuationSubringDistCondition w.A) {Γ castAddSubmodule : Type} [Fintype Γ] [Fintype castAddSubmodule] (Θ : Nat.Primes → Type)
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
    (hU : IsUniformLocal fun ω i => (elimInProof_4 i ω, submoduleInProof_680 i ω)) (ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition w.A) (hν : ν.supp = Ps)
    (hMem_29 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).isUnitIffEval (boxSum Finset.univ fun i => t P (pairVariables (elimInProof_4 i) (submoduleInProof_680 i)))) :
    let S : ℝ := N * (R + 2)
    let powLeAdd : ℝ := N * 2000 * S * Real.log (2 * S / δ)
    ∃ y : w.A.M.F, IsRat w.d y (2 * S) (N * D + powLeAdd) ∧
      dist y (boxSum Finset.univ fun i => castAddInProof (elimInProof_4 i)) ≤ √N * ε' + 4 * N * δ ∧
      w.d.suppLog ν y ≤ N * D - ∑ P ∈ Ps, Real.log P *
        (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P) + powLeAdd := by
  intro S powLeAdd
  obtain ⟨hIndepEqAlgebraicIndependent, hENNRealBound⟩ := (iffCardSubmoduleIndep (E := fun i => pairVariables (elimInProof_4 i) (submoduleInProof_680 i))).mp hU
  obtain ⟨g, I, hId, hIn⟩ := hENNRealBound.pairwiseGtDisjoint
  have hU' : IsUniformLocal fun ω i => (moveVar g (elimInProof_4 i) ω, moveVar g (submoduleInProof_680 i) ω) := hU.locInProof g
  have hMoveIdentity_4 : ∀ P ∈ Ps, (CastRingHomSeparableCondition.move ν g).n P =
      (w.A.pl P).isUnitIffEval (boxSum Finset.univ fun i => t P (pairVariables (moveVar g (elimInProof_4 i)) (moveVar g (submoduleInProof_680 i)))) := by
    intro P hP
    show g • ν.n P = _
    rw [hMem_29 P hP, ← ((w.A.placeEq P g _ 0 (ν.n P)).1), ← GaussianGeometry.arithmeticActionLeftMulMatrix, spanIdentity_2]
    congr 2
    funext i
    exact (ht P).eqv g _ (hIndepEqAlgebraicIndependent i)
  obtain ⟨y', hToExt_16, hCastAdd_6, hCastAdd_5⟩ := logIsRat w hI Θ Ps castAddInProof hBj castAddInProof_8 hR hδ hδ1 hy₀ hζ t ht htp r hr hr0 γ ϱ
    hγ hLamBound_3 hN (fun i => moveVar g (elimInProof_4 i)) (fun i => moveVar g (submoduleInProof_680 i)) hU' I hIn hId (CastRingHomSeparableCondition.move ν g) hν hMoveIdentity_4
  refine ⟨g⁻¹ • y', IsRat.g w.bGt hToExt_16 g⁻¹, ?_, ?_⟩
  · have hB : g • boxSum Finset.univ (fun i => castAddInProof (elimInProof_4 i)) = boxSum Finset.univ fun i => castAddInProof (moveVar g (elimInProof_4 i)) := by
      rw [spanIdentity_2]
      congr 1
      funext i
      exact hBj g (elimInProof_4 i) (indepIff.mp (hIndepEqAlgebraicIndependent i)).1
    rw [← dist_smul g, smul_inv_smul, hB]
    exact hCastAdd_6
  · have hfin : w.A.IsFiniteStepGenerated (g⁻¹ • y') := (IsRat.g w.bGt hToExt_16 g⁻¹).fin
    rw [← CastRingHomSeparableCondition.suppLogIdentity w.d ν g hfin, ← GaussianGeometry.arithmeticActionLeftMulMatrix, smul_inv_smul]
    exact hCastAdd_5

end ZeroFreeHalfPlane

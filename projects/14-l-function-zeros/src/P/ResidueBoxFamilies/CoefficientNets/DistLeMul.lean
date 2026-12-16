module
public import P.ResidueBoxFamilies.CoefficientNets.ArtinLSeries
public import P.LogMeasureWeights.LatticeResidueCounting.DistLeMul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.NatCastCardFilterExpectEqSumDivTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem distLeMul_37 {Γ Δ Θ carrierInProof Ω : Type} [Fintype Γ] [Fintype Δ] [DecidableEq Ω] {act : Γ → Δ → Γ}
    (hact : ∀ d, Function.Bijective fun a => act a d) (φ : Γ → Θ) (ψ : Δ → carrierInProof) (V : Γ → Δ → Ω)
    (b : carrierInProof → Ω → Θ → Θ) (hb : ∀ e u, Function.Injective (b e u))
    (hφ : ∀ a d, φ (act a d) = b (ψ d) (V a d) (φ a)) (dimInProof_29 : Ω) (t : Finset Ω) (ht : ∀ a d, V a d ∈ t)
    {τ h : ℝ} (isSymmInProof_32 : 0 ≤ τ)
    (hτ : ((Finset.univ.filter fun p : Γ × Δ => V p.1 p.2 ≠ dimInProof_29).card : ℝ) ≤
      τ * (Fintype.card Γ * Fintype.card Δ))
    (hh : Real.log t.card ≤ h) (A : MixedSampleSpace → Γ) (X : MixedSampleSpace → Δ) (modInProof : IsUniformLocal fun o => (A o, X o)) :
    dist (entropyFiltration w.A.toGaussianGeometry (fun o => φ (A o)) ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun o => ψ (X o)))
      (entropyFiltration w.A.toGaussianGeometry (fun o => φ (act (A o) (X o))) ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun o => ψ (X o))) ≤
      2 * toFunToLex τ h := by
  classical
  have hActIdentity_2 : ArithmeticProofFramework.ResidueGeometry.IsUniformLocal (ArithmeticProofFramework.ResidueGeometry.pairVariables A X) := modInProof
  have hL : ArithmeticProofFramework.ResidueGeometry.Loc fun o => (A o, X o) := modInProof.1
  have hActIdentity_3 : ArithmeticProofFramework.ResidueGeometry.IsUniformLocal (ArithmeticProofFramework.ResidueGeometry.pairVariables (fun o => act (A o) (X o)) X) :=
    ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.mvPolynomialDvdAeval hActIdentity_2 fun d => Equiv.ofBijective _ (hact d)
  have hI1 : ArithmeticProofFramework.ResidueGeometry.Indep (fun o => φ (A o)) (fun o => ψ (X o)) :=
    (ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.pEqZero hActIdentity_2).mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
  have hI2 : ArithmeticProofFramework.ResidueGeometry.Indep (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)) :=
    (ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.pEqZero hActIdentity_3).mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
  rw [← (ArithmeticProofFramework.ResidueGeometry.entropyFiltration_pair_and_orthogonal_of_indep (W := w.A.toGaussianGeometry) hI1).1,
    ← (ArithmeticProofFramework.ResidueGeometry.entropyFiltration_pair_and_orthogonal_of_indep (W := w.A.toGaussianGeometry) hI2).1]
  have hLogDerivIdealSheafIterateLePow : ArithmeticProofFramework.ResidueGeometry.Loc (ArithmeticProofFramework.ResidueGeometry.pairVariables (fun o => φ (A o)) (fun o => ψ (X o))) :=
    hL.comp fun p => (φ p.1, ψ p.2)
  have hBaseVariants : ArithmeticProofFramework.ResidueGeometry.Loc
      (ArithmeticProofFramework.ResidueGeometry.pairVariables (fun o => φ (act (A o) (X o))) (fun o => ψ (X o))) :=
    hL.comp fun p => (φ (act p.1 p.2), ψ p.2)
  have hLU : ArithmeticProofFramework.ResidueGeometry.Loc fun o => V (A o) (X o) := hL.comp fun p => V p.1 p.2
  have hπ : (ArithmeticProofFramework.ResidueGeometry.eventProbability fun o => V (A o) (X o) ≠ dimInProof_29) ≤ τ := by
    have e := ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.indepGtExpectCongrGt hActIdentity_2 (fun p : Γ × Δ => V p.1 p.2 ≠ dimInProof_29)
    rw [show (ArithmeticProofFramework.ResidueGeometry.eventProbability fun o => V (A o) (X o) ≠ dimInProof_29) = _ from e,
      Finset.expect_eq_sum_div_card]
    simp only [Finset.card_univ, Fintype.card_prod]
    push_cast
    refine div_le_of_le_mul₀ (by positivity) isSymmInProof_32 ?_
    convert hτ using 3
    rw [Finset.natCast_card_filter]
    exact Finset.sum_congr rfl fun p _ => by congr
  have k1Impl := ZeroFreeHalfPlane.subLePow hLU hBaseVariants (fun _ => dimInProof_29) t (fun o => ht _ _) isSymmInProof_32 hπ hh
  have k2Impl := ZeroFreeHalfPlane.subLePow hLU hLogDerivIdealSheafIterateLePow (fun _ => dimInProof_29) t (fun o => ht _ _) isSymmInProof_32 hπ hh
  have m1 := ArithmeticProofFramework.ResidueGeometry.logIdentityCardBoundLe (ArithmeticProofFramework.ResidueGeometry.Loc.evalEqZero hLU hBaseVariants)
    (Z' := ArithmeticProofFramework.ResidueGeometry.pairVariables (ArithmeticProofFramework.ResidueGeometry.pairVariables (fun o => φ (A o)) (fun o => ψ (X o)))
      (ArithmeticProofFramework.ResidueGeometry.pairVariables (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) (by
      intro o o' h
      simp only [ArithmeticProofFramework.ResidueGeometry.pairVariables, Prod.mk.injEq] at h ⊢
      obtain ⟨hu, h1, h2⟩ := h
      refine ⟨⟨?_, h2⟩, h1, h2⟩
      rw [hφ, hφ, hu, h2] at h1
      exact hb _ _ h1)
  have prodEqMul := ArithmeticProofFramework.ResidueGeometry.logIdentityCardBoundLe (ArithmeticProofFramework.ResidueGeometry.Loc.evalEqZero hLU hLogDerivIdealSheafIterateLePow)
    (Z' := ArithmeticProofFramework.ResidueGeometry.pairVariables (ArithmeticProofFramework.ResidueGeometry.pairVariables (fun o => φ (A o)) (fun o => ψ (X o)))
      (ArithmeticProofFramework.ResidueGeometry.pairVariables (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) (by
      intro o o' h
      simp only [ArithmeticProofFramework.ResidueGeometry.pairVariables, Prod.mk.injEq] at h ⊢
      obtain ⟨hu, h1, h2⟩ := h
      refine ⟨⟨h1, h2⟩, ?_, h2⟩
      rw [hφ, hφ, hu, h1, h2])
  have hk0Impl : 0 ≤ toFunToLex τ h := Real.sqrt_nonneg _
  have e1 : √(ArithmeticProofFramework.ResidueGeometry.H (ArithmeticProofFramework.ResidueGeometry.pairVariables
        (ArithmeticProofFramework.ResidueGeometry.pairVariables (fun o => φ (A o)) (fun o => ψ (X o)))
        (ArithmeticProofFramework.ResidueGeometry.pairVariables (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) -
      ArithmeticProofFramework.ResidueGeometry.H (ArithmeticProofFramework.ResidueGeometry.pairVariables (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) ≤
      toFunToLex τ h :=
    (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq hk0Impl)
  have e2 : √(ArithmeticProofFramework.ResidueGeometry.H (ArithmeticProofFramework.ResidueGeometry.pairVariables
        (ArithmeticProofFramework.ResidueGeometry.pairVariables (fun o => φ (A o)) (fun o => ψ (X o)))
        (ArithmeticProofFramework.ResidueGeometry.pairVariables (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) -
      ArithmeticProofFramework.ResidueGeometry.H (ArithmeticProofFramework.ResidueGeometry.pairVariables (fun o => φ (A o)) (fun o => ψ (X o)))) ≤
      toFunToLex τ h :=
    (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq hk0Impl)
  have hd := ArithmeticProofFramework.ResidueGeometry.dist_entropyFiltration_le_sqrt_condEntropy_add (W := w.A.toGaussianGeometry) hLogDerivIdealSheafIterateLePow hBaseVariants
  linarith

end ArtinLSeries.CoefficientNets.NatCastCardFilterExpectEqSumDivTheory

module
public import P.EffectiveVojtaInequality.RestrictionOfScalars.NumberFieldPolynomialCondition
public import P.EffectiveVojtaInequality.RestrictionOfScalars.ArithmeticCondition
public import P.EffectiveVojtaInequality.RestrictionOfScalars.ArithmeticCondition2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField

theorem blockSizeInProof_13 (h1 : NumberFieldFinrankCondition_95) (h2 : NumberFieldPolynomialCondition_20) (h3 : NumberFieldPolynomialCondition_9) (h4 : NumberFieldPolynomialCondition_11) (h5 : NumberFieldPolynomialCondition_19) (h6Impl : NumberFieldPolynomialCondition_15) :
    BlockSizeCardCondition blockSize := by
  classical
  refine ⟨powLeBlockSize, ?_⟩
  intro d ι κ _ _ n s k J₀ Q hι hκ hd hn0Impl hn hs hC
  intro F _ _ hF J z ρ u g τ γ M hJ₀ isCoprimeIdeal_4 hz hρ hu hM hNormBound_4
  obtain ⟨θ, f, Δ, co, hT⟩ := h1 F d hF
  obtain ⟨Nf, hNdImpl, hNBound_5, hNe⟩ := h2 F d θ f Δ co hT
  have hQPos : (0 : ℝ) < (((Q + 1) * blockSize k : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.mul_pos (Nat.succ_pos Q) (blockSizePos k))
  obtain ⟨ρ', hNatDegreeStrictBound_2, continuousInProof_99, hErrEqMulLeMulOfNonnegRight⟩ := h3 F d k θ f Δ co hT ι κ ρ (J / (((Q + 1) * blockSize k : ℕ) : ℝ))
    (fun i => (hρ i).1) (fun i a => (le_div_iff₀' hQPos).2 ((hρ i).2.1 a))
  obtain ⟨p, hp, integerInProof_22, hpk, hvan⟩ := h5 F d ι κ n s k J₀ Q θ f Δ co Nf ρ' J z ρ u g τ γ M hT hι hκ hd hn0Impl hn hs
    hNdImpl hNBound_5 hNe hNatDegreeStrictBound_2 continuousInProof_99 hErrEqMulLeMulOfNonnegRight hC hJ₀ isCoprimeIdeal_4 hz hρ hu hM hNormBound_4
  have hΔ : ¬ (p : ℤ) ∣ Δ := fun h => integerInProof_22 (dvd_mul_of_dvd_right h M)
  obtain ⟨σ, hσ⟩ := h4 F d θ f Δ co hT p hΔ
  refine ⟨p, hp, σ, fun h => integerInProof_22 (dvd_mul_of_dvd_left h Δ),
    lt_of_le_of_lt (le_trans (Nat.le_self_pow two_ne_zero k) (powLeBlockSize k)) hpk, hσ, ?_⟩
  exact h6Impl F d ι κ n s k θ f Δ co Nf ρ' z ρ u g τ γ p σ hT hd hn0Impl hNe (fun i => (hρ i).1) hErrEqMulLeMulOfNonnegRight hΔ hσ hvan

theorem blockSizeInProof_8 (t0 : ArithmeticCondition_298) (t1 : NumberFieldFinrankCondition_201) (t2 : NumberFieldFinrankCondition_205) (t3Impl : NumberFieldPolynomialCondition_10) (univPiFinset : NumberFieldPolynomialCondition_12)
    (n1 : NumberFieldPolynomialCondition_20) (r1 : NumberFieldPolynomialCondition_9) (e0 : ArithmeticCondition_316) (e1 : PrimePolynomialCondition_4) (a1 : NumberFieldPolynomialCondition_19)
    (x0 : PrimeConditionCondition_17) (x1 : PrimeWittVectorCondition_23) (x2Impl : PrimeWittVectorCondition_25) (powBoundInProof_2 : PrimeCharPCondition_112) (powBoundInProof_8 : PrimeCondition_25) (valuePos_6 : PrimeSubmoduleDepCondition_5) (powBoundAddBoundLe : PrimeWittVectorCondition_33)
    (mulLePow_7 : NumberFieldPolynomialCondition_13) (powBoundInProof_43 : NumberFieldPolynomialCondition_21) : BlockSizeCardCondition blockSize :=
  blockSizeInProof_13 (t0 t1 t2 t3Impl univPiFinset) n1 r1 (e0 e1) a1 (x0 x1 x2Impl powBoundInProof_2 powBoundInProof_8 valuePos_6 powBoundAddBoundLe mulLePow_7 powBoundInProof_43)

end Arithmetic

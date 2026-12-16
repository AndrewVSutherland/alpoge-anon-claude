import P.GaussianGeometryEstimates.ShearFamilies.ArithmeticCondition2
import P.GaussianGeometryMethod.RandomIntegerVariables.Polynomial

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory.filterInProof.CoeIntIsUnitIffIsCoprimePrimeIffTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.Ultralimits.PrimesMassTheory ArithmeticProofFramework.Ultralimits.IndexOfDiscreteTheory
  Arithmetic.E.InlCondition Arithmetic.E.PminBigOperatorsTheory

theorem updateGt {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω) {α γ : σ} (hNeInProof : α ≠ γ)
    {b : ZMod (p ^ n)}
    (hb : IsUnit b) (c : ZMod (p ^ n)) :
    IsUniformLocal fun ω δ => Function.update E α (fun ω => b * E α ω + c * E γ ω) δ ω := by
  have := hE.comp (cardEqFintypeCardCardSubtype (polynomialInProof_8 α γ b c) (surjectivePolynomial hNeInProof hb c))
  convert this using 1
  funext ω δ
  by_cases hδ : δ = α
  · subst hδ
    simp [polynomialInProof_8]
  · simp [polynomialInProof_8, hδ]

theorem dsimpZMod : NumberFieldFinrankCondition_14 := by
  intro p _ _ W n ζ κ κ₁ l σ _ _ α γ a k e e₀ b E N s₁ s₂ u x hζ hcb hn hNeInProof hk hE hN hs₂ hu hx
  dsimp only
  have hp : ((s₂ : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have isUnit : IsUnit ((s₂ : ℤ) : ZMod (p ^ n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).coprime_iff_not_dvd.2 hs₂).pow_left
  have bound := hcb E (fun v => ((N v : ℤ) : ZMod (p ^ n))) ((s₂ : ℤ) : ZMod (p ^ n))
      ((s₁ : ℤ) : ZMod (p ^ n))
    (((s₁ : ℤ) : ZMod p) / ((s₂ : ℤ) : ZMod p)) hE (by simpa only [zModIdentity_37 hn] using hN) isUnit
    (by rw [zModIdentity_37 hn, zModIdentity_37 hn, div_mul_cancel₀ _ hp])
  simp only [zModIdentity_37 hn] at bound
  have hinj : Function.Injective fun v => onePointAlgebraicClosure (((N v : ℤ) : ZMod p)) := injectiveGtZMod.comp hN
  have hSizeNonneg : ∀ v, IsUniformLocal fun ω δ =>
      Function.update E α (fun ω => E α ω + ((N v : ℤ) : ZMod (p ^ n)) * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using updateGt hE hNeInProof isUnit_one ((N v : ℤ) : ZMod (p ^ n))
  have hUs := updateGt hE hNeInProof isUnit ((s₁ : ℤ) : ZMod (p ^ n))
  have hZMod_11 := sqEqSqValueNonnegEq_2 hζ hUs hE a
  set z : Fin k → W.M.F := fun v =>
    ζ (Function.update E α fun ω => E α ω + ((N v : ℤ) : ZMod (p ^ n)) * E γ ω) a with hz
  set s := onePointAlgebraicClosure (((s₁ : ℤ) : ZMod p) / ((s₂ : ℤ) : ZMod p)) with hs
  set h := evalIdentity_7 (K := AlgebraicClosure (ZMod p)) p (fun v => onePointAlgebraicClosure (((N v : ℤ) : ZMod p))) z s with hh
  have evalBoundInProof := distBound_22 W.mass p hinj u z s
  have normLeMul := distBound_22 W.mass p hinj z z s
  have hAddBound_20 : RadialMetricAction.radius h ≤ k * RadialMetricAction.radius (ζ E a) := normLeMul.2.trans_eq (by
    rw [Finset.sum_congr rfl fun v _ => sqEqSqValueNonnegEq_2 hζ (hSizeNonneg v) hE a, Finset.sum_const,
        Finset.card_fin,
      nsmul_eq_mul])
  have hsum : ∑ v, dist (u v) (z v) ≤ k * e₀ := by
    refine (Finset.sum_le_sum fun v _ => hu v).trans_eq ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have isOpenMemTarget : dist x h ≤ k * e₀ + b := by
    have t := dist_triangle x (evalIdentity_7 (K := AlgebraicClosure (ZMod p)) p
        (fun v => onePointAlgebraicClosure (((N v : ℤ) : ZMod p))) u s) h
    linarith [evalBoundInProof.1]
  have matrixInProof : k * RadialMetricAction.radius (ζ E a) ^ 2 -
      (eNNRealLeMetric n κ (fun j => a (α, j)) - eNNRealLeMetric n κ (fun j => a (γ, j)) + e) ≤
      RadialMetricAction.conePairing h (ζ (Function.update E α fun ω =>
          ((s₂ : ℤ) : ZMod (p ^ n)) * E α ω + ((s₁ : ℤ) : ZMod (p ^ n)) * E γ ω) a) := by
    have := bound
    linarith
  have notBallCountable := powLeMatrix_10 hk hAddBound_20 hZMod_11 matrixInProof isOpenMemTarget
  refine ⟨notBallCountable.1, notBallCountable.2, ?_⟩
  have t := dist_triangle x h 0
  change dist x 0 ≤ _
  have e1 : RadialMetricAction.radius h = dist h 0 := rfl
  linarith

end Arithmetic.E.PminBigOperatorsTheory.filterInProof.CoeIntIsUnitIffIsCoprimePrimeIffTheory

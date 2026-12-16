module
public import P.BoxTileEstimates.RationalApproximation.FilterIndicator
public import P.BoxTileEstimates.RationalApproximation.PolynomialIffGt
public import P.BoxTileEstimates.RationalApproximation.ZModLeE
public import P.BoxTileEstimates.RationalApproximation.ZModLeAdd
public import P.ResidueConePoints.TransvectionCones.AppIncGt
public import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
public import P.ResidueGeometry.TowerStepDistances.AevalIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem polynomialIffLeAdd_2 (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) (hΛ : (sc.G * sc.T) ^ 280 ≤ sc.ω.Λ) {τ' : ℝ} (hτ : 0 < τ') (tendstoAtTop_25 : τ' ≤ sc.τ)
    (cardInProof_127 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {y : FamImpl w (∀ α, ZMod (q α))} {ε o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (hyR : FamilyOperations.RationalPointInProof y sc.G sc.G o)
    {yp : ∀ P : Nat.Primes, (MixedSampleSpace → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} (isAlgebraicInProof_148 : ∀ P, Eqv (yp P))
    (hy : ArithmeticSearchHeightsCondition sc τ' y yp ε) :
    sc.ω.EvalGtNcardCondition (ε + ResidueFamilyEstimates.oneInProof sc 1) fun P =>
      ∀ E : MixedSampleSpace → σ → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal E → radius (polynomialIff (yp P E)) ≤ ε + 4 * o + ResidueFamilyEstimates.oneInProof sc 1 := by
  classical
  obtain ⟨Z, hZImpl, -⟩ := isRatLeSqrt ((∀ α, ZMod (q α)) × (∀ α, ZMod (q α))) (Z := fun _ : MixedSampleSpace => (0 : ℕ))
    ⟨∅, by intro x y _; rfl⟩
  set A : MixedSampleSpace → ∀ α, ZMod (q α) := fun o => (Z o).1 with gam_3
  set X : MixedSampleSpace → ∀ α, ZMod (q α) := fun o => (Z o).2 with hDerivativeIdentity_3
  have modInProof : IsUniformLocal fun o => (A o, X o) := hZImpl
  have hX : IsUniformLocal X := submoduleHASubmodule modInProof
  have hM := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (DistSmulCoreTheory.zModLeE isAlgebraicInProof_148 hy)
    (ExistsLeOfExpectLeExpectSumCommTheory.polynomialIffGt hT hΛ hX (y.mean X hX) (y.fix X hX) ho (hyR X hX))
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hM le_rfl ?_
  rintro P errInProof_14 ⟨hg, hr⟩ E hE
  obtain ⟨-, ContainsSpecialLinearCharZero, SubmonoidSubmoduleCondition, hEE, -, hEX, -⟩ := SubtypeProdEquivProdMulModLeftTheory.zModLeAdd_2 ((P : ℕ) ^ sc.n) modInProof
  have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P errInProof_14).2
  have hm : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hPY _
  have hY0Impl : (0 : ℝ) ≤ sc.Y ^ sc.n := (Nat.cast_nonneg _).trans hm
  have hmqImpl : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ τ' := fun α => by
    have hq0Impl : (0 : ℝ) < q α := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    rw [div_le_iff₀ hq0Impl]
    nlinarith [hq α]
  have hCore_4 : IsUniformLocal SubmonoidSubmoduleCondition := submoduleHASubmodule hEE
  have hd := hg X hX SubmonoidSubmoduleCondition hCore_4 fun α => (hEX α).trans (hmqImpl α)
  rw [ENNRealIsDenseTheory.conjHEEq_2 (isAlgebraicInProof_148 P) hE hCore_4]
  have h0 : (w.core P).evalEqZero_2 0 = 0 := by
    simpa [boxSum] using ZeroFreeHalfPlane.spanIdentity_10 (w.core P) (∅ : Finset Unit) fun _ => 0
  have hn : radius (polynomialIff (yp P SubmonoidSubmoduleCondition)) = radius (polynomialIff ((w.core P).evalEqZero_2 (yp P SubmonoidSubmoduleCondition))) := by
    rw [← ZeroFreeHalfPlane.polynomialIffIdentity_5]
    unfold radius
    rw [← h0, (w.core P).isometryInProof.dist_eq]
  rw [hn]
  have hl := ShareDistSmulTheory.distBound_16 ((w.core P).evalEqZero_2 (yp P SubmonoidSubmoduleCondition)) (w.A.reduceFiltration P (y.Y X))
  rw [dist_comm] at hd
  linarith

end ArtinLSeries.FullImpl

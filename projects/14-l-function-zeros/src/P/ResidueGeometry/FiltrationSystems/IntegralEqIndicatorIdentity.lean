module

public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MassSucc
public import P.ResidueGeometry.FiltrationSystems.HasDerivAtBddEvalBoundCosData
import all P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MassSucc

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open ResidueGeometry RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W)
  {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, IsBoundedWeight p (γ α))
  {E : σ → MixedSampleSpace → ZMod p} (hE : IsUniformLocal fun ω α => E α ω)
include hγ hE

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : L2Filtration.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.weightedFiltration (γ α) (E α)))
include rep

private theorem sumEqZero_23 (j : σ) {F : ℝ → ℝ} (hF : MeasurableBddCosData F) :
    ∫ ω, X j ω * F (∑ i, X i ω - X j ω) ∂ν = 0 := by
  have valuationIdentity_2 := hE.reindexImpl (Subtype.val_injective (p := (· ≠ j)))
  have fix := D.submoduleMatrixGt_3 (fun i : {i // i ≠ j} => hγ i) valuationIdentity_2
  exact D.integralEqZero (hγ j) (hE.ackMembership j) valuationIdentity_2.1 fix fix
    (D.matrixEqZero_20 (hγ j) hE (fun i : {i // i ≠ j} => i.2) fix)
    (D.matrixEqZero_20 (hγ j) hE (fun i => i.2) fix)
    (rep j) (D.repGtSum rep j) (D.repGtSum rep j) (F := fun z => F z.1)
    (hF.measurableGtENNReal.comp measurable_fst)
    (hF.integrableGtGaussianReal (D.submatrixFlat (hγ j) (hE.ackMembership j) (rep j)).integrableInProof
      (D.sumGt_9 hγ hE rep j).measurableGtENNReal)
private theorem sumEqIndicatorIdentity (hp : 3 ≤ p) (j : σ) {F : ℝ → ℝ} (hF : MeasurableBddCosData F) :
    ∫ ω, X j ω ^ 2 * F (∑ i, X i ω - X j ω) ∂ν =
      radius (D.weightedFiltration (γ j) (E j)) ^ 2 * ∫ ω, F (∑ i, X i ω - X j ω) ∂ν := by
  have V := (D.sumGt_9 hγ hE rep j).measurableGtENNReal
  refine L2Filtration.Flat.integralIdentity_5 (rep j) (D.repGtSum rep j) (fun a => ?_) hF.measurableGtENNReal
    (hF.integrableGtGaussianReal ((D.submatrixFlat (hγ j) (hE.ackMembership j) (rep j)).pow 2).integrableInProof V) (hF.integrableInProof V)
  exact D.stepIdentity_17 (fun i : {i // i ≠ j} => hγ i)
    (hE.reindexImpl (Equiv.optionSubtypeNe j).injective) a hp (hγ j)
private theorem indicatorIdentityFlat (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : HasDerivAtBddEvalBoundCosData f f' L) :
    |∫ ω, (∑ i, X i ω) * f (∑ i, X i ω) ∂ν -
        (∑ j, radius (D.weightedFiltration (γ j) (E j)) ^ 2) * ∫ ω, f' (∑ i, X i ω) ∂ν| ≤
      L * ∑ j, (∫ t, |t| ^ 3 ∂(D.weightedFiltration (γ j) (E j)).rankMeasure +
        radius (D.weightedFiltration (γ j) (E j)) ^ 2 * ∫ t, |t| ∂(D.weightedFiltration (γ j) (E j)).rankMeasure) := by
  have key := h.infinitePlaceLeLogHeight (fun α => D.submatrixFlat (hγ α) (hE.ackMembership α) (rep α)) (fun _ => sq_nonneg _)
    (fun j => sumEqZero_23 D hγ hE rep j h.bdd) (fun j => sumEqIndicatorIdentity D hγ hE rep hp j h.cosInProof)
  simpa only [fun j => L2Filtration.Flat.integralEqSSup (rep j) (F := fun t => |t| ^ 3) (by fun_prop),
    fun j => L2Filtration.Flat.integralEqSSup (rep j) (F := fun t => |t|) (by fun_prop)] using key
end Flat

private theorem integralEqSum {N q : ℕ} (hq : q = p ^ (2 * N)) :
    ∃ (E' : (Σ _ : σ, Fin q) → MixedSampleSpace → ZMod p)
    (_ : IsUniformLocal fun ω j => E' j ω) (ν : Measure ((Σ _ : σ, Fin q) → ℝ)) (_ : IsFiniteMeasure ν)
    (Φ : L2Filtration.Flat (W.M.Sub Unit) ν), (∀ j, Φ.Rep (fun ω => ω j) (D.weightedFiltration (γ j.1) (E' j))) ∧
      ∀ F : ℝ → ℝ, Measurable F →
        ∫ s, F s ∂(D.boundedDegreeMembership γ E).rankMeasure = ∫ ω, F (((p : ℝ) ^ N)⁻¹ * ∑ j, ω j) ∂ν := by
  obtain ⟨E', hEImpl⟩ := zModGt_7 p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ :=
    D.existsSubalgebraAlgebraicIndependent (fun _ => q) (fun _ => hq ▸ pow_pos (Fact.out : p.Prime).pos _) hE hEImpl
  obtain ⟨ν, fin, Φ, rep⟩ := D.isFiniteMeasureGtIndicatorIdentity hEImpl id (fun j => γ j.1) fun j => hγ j.1
  have root : (((NNReal.sqrt q)⁻¹ : ℝ≥0) : ℝ) = ((p : ℝ) ^ N)⁻¹ := by
    rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, hq, Nat.cast_pow, pow_mul',
      Real.sqrt_sq (by positivity)]
  have left : FiniteMassSubmoduleSystem.mapFiltration φ hφ (boxSum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩)) = D.boundedDegreeMembership γ E := by
    rw [spanIdentity_16]
    exact congrArg _ (funext fun α => (hx α ⟨γ α, hγ α⟩).1)
  have right : Φ.Rep (fun ω => ∑ α, ((p : ℝ) ^ N)⁻¹ * ∑ l, ω ⟨α, l⟩)
      (FiniteMassSubmoduleSystem.mapFiltration ψ hψ (boxSum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩))) := by
    rw [spanIdentity_16]
    refine repGtSpan _ fun α => ?_
    simp only [(hx α ⟨γ α, hγ α⟩).2, D.indicatorIdentityIdentity_3 (hγ α) (hEImpl.ackMembership _) hq, ← root]
    exact Φ.smul _ (repGtSpan _ fun l => rep ⟨α, l⟩)
  refine ⟨E', hEImpl, ν, fin, Φ, rep, fun F hF => ?_⟩
  rw [← left, coneIdentity_3, ← coneIdentity_3 ψ hψ, L2Filtration.Flat.integralEqSSup right hF]
  simp only [← Finset.mul_sum, Fintype.sum_sigma]
private theorem indicatorIdentity_13 (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : HasDerivAtBddEvalBoundCosData f f' L) (N : ℕ) :
    |∫ s, s * f s ∂(D.boundedDegreeMembership γ E).rankMeasure -
        (∑ α, radius (D.weightedFiltration (γ α) (E α)) ^ 2) * ∫ s, f' s ∂(D.boundedDegreeMembership γ E).rankMeasure| ≤
      ((p : ℝ) ^ N)⁻¹ * (L * ∑ α, (∫ t, |t| ^ 3 ∂(D.weightedFiltration (γ α) (E α)).rankMeasure +
        radius (D.weightedFiltration (γ α) (E α)) ^ 2 * ∫ t, |t| ∂(D.weightedFiltration (γ α) (E α)).rankMeasure)) := by
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ (2 * N) := ⟨_, rfl⟩
  obtain ⟨E', hEImpl, ν, _, Φ, rep, law⟩ := integralEqSum D hγ hE hq
  set u : ℝ := ((p : ℝ) ^ N)⁻¹ with hu
  have hu0 : 0 ≤ u := by positivity
  have submoduleEqM : u ^ 2 * q = 1 := by
    rw [hu, hq, inv_pow, ← pow_mul, Nat.cast_pow, mul_comm N 2]
    exact inv_mul_cancel₀ (by positivity)
  have bGt : ∀ j : Σ _ : σ, Fin q, (D.weightedFiltration (γ j.1) (E' j)).rankMeasure = (D.weightedFiltration (γ j.1) (E j.1)).rankMeasure :=
    fun j => D.indicatorIdentityIdentity_6 hγ j.1 (hEImpl.ackMembership j) (hE.ackMembership j.1)
  have hc : ∀ j : Σ _ : σ, Fin q,
      radius (D.weightedFiltration (γ j.1) (E' j)) ^ 2 = radius (D.weightedFiltration (γ j.1) (E j.1)) ^ 2 := fun j => by
    rw [L2Filtration.powEqIntegral, L2Filtration.powEqIntegral, bGt]
  have main := indicatorIdentityFlat D (fun j => hγ j.1) hEImpl rep hp (h.evalIff u)
  beta_reduce at main
  simp only [hc, bGt, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, integral_const_mul] at main
  rw [law (fun s => s * f s) (measurable_id.mul h.bdd.measurableGtENNReal), law _ h.cosInProof.measurableGtENNReal]
  simp only [mul_assoc, integral_const_mul, ← Finset.mul_sum, Fintype.sum_sigma] at main ⊢
  have fin : ∀ A B C R : ℝ, |A - q * (C * (u * B))| ≤ u ^ 2 * (L * (q * R)) →
      |u * A - C * B| ≤ u * (L * R) := fun A B C R hm => by
    have key : u * A - C * B = u * (A - q * (C * (u * B))) := by linear_combination (C * B) * submoduleEqM
    rw [key, abs_mul, abs_of_nonneg hu0]
    exact (mul_le_mul_of_nonneg_left hm hu0).trans_eq (by linear_combination u * L * R * submoduleEqM)
  exact fin _ _ _ _ main
theorem integralEqIndicatorIdentity (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : HasDerivAtBddEvalBoundCosData f f' L) :
    ∫ s, s * f s ∂(D.boundedDegreeMembership γ E).rankMeasure =
      (∑ α, radius (D.weightedFiltration (γ α) (E α)) ^ 2) * ∫ s, f' s ∂(D.boundedDegreeMembership γ E).rankMeasure := by
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' (x := atTop) ?_ fun N =>
    indicatorIdentity_13 D hγ hE hp h N))
  have one : (1 : ℝ) < p := Nat.one_lt_cast.2 (by omega)
  convert (tendsto_pow_atTop_atTop_of_one_lt one).inv_tendsto_atTop.mul_const _ using 2
  simp
end ArithmeticProofFramework.PrimePowerModules

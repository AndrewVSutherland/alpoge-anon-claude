module

public import P.PrimeDigitModels.DigitModelConstruction.UnivIciIndicatorIdentity

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (IntegrableDoubleFactorialCondition actIndEq)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W)
namespace PrimeDigitModel
variable {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, IsBoundedWeight p (γ α))
  {E : σ → MixedSampleSpace → ZMod p} (hE : IsUniformLocal fun ω α => E α ω)
include hγ hE

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : L2Filtration.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.weightedFiltration (γ α) (E α)))
include rep
omit [W.IsDense] [IsFiniteMeasure ν] hγ hE in
private theorem repGtSum (j : σ) :
    Φ.Rep (fun ω => ∑ i, X i ω - X j ω) (D.boundedDegreeMembership (fun i : {i // i ≠ j} => γ i) fun i => E i) := by
  have e : (fun ω => ∑ i, X i ω - X j ω) = fun ω => ∑ i : {i // i ≠ j}, X i ω := funext fun ω => by
    rw [← Finset.sum_erase_eq_sub (Finset.mem_univ j)]
    exact Finset.sum_subtype _ (by simp) _
  rw [e]
  exact repGtSpan _ fun i => rep i
private theorem sumGt_9 (j : σ) : MeasureMeasurableIntIsFiniteData ν fun ω => ∑ i, X i ω - X j ω :=
  (MeasureMeasurableIntIsFiniteData.mprInProof _ fun i _ => D.submatrixFlat (hγ i) (hE.ackMembership i) (rep i)).intermediateFieldGt
    (D.submatrixFlat (hγ j) (hE.ackMembership j) (rep j))
private theorem comapSubmodule_5 (j : σ) (n : ℕ) : ∫ ω, X j ω * (∑ i, X i ω - X j ω) ^ n ∂ν = 0 := by
  have hR := hE.reindexImpl (τ := {i // i ≠ j}) Subtype.val_injective
  have xEqZero := D.submoduleMatrixGt_3 (fun i : {i // i ≠ j} => hγ i) hR
  have matrixIndicatorIdentity := D.matrixEqZero_20 (hγ j) hE (i := Subtype.val) (fun t => t.2) xEqZero
  have r := D.repGtSum rep j
  exact D.integralEqZero (hγ j) (hE.ackMembership j) hR.1 xEqZero xEqZero matrixIndicatorIdentity matrixIndicatorIdentity (rep j) r r
    (F := (·.1 ^ n)) (by fun_prop)
    ((D.submatrixFlat (hγ j) (hE.ackMembership j) (rep j)).mul ((D.sumGt_9 hγ hE rep j).pow n)).integrableInProof
private theorem sumLeDist_2 (hp : 3 ≤ p) (j : σ) (n : ℕ) :
    ∫ ω, X j ω ^ 2 * (∑ i, X i ω - X j ω) ^ n ∂ν =
    radius (D.weightedFiltration (γ j) (E j)) ^ 2 * ∫ ω, (∑ i, X i ω - X j ω) ^ n ∂ν := by
  have hO := D.sumGt_9 hγ hE rep j
  exact L2Filtration.Flat.integralIdentity_5 (rep j) (D.repGtSum rep j) (fun a => D.stepIdentity_17
    (fun i : {i // i ≠ j} => hγ i) (hE.reindexImpl (Equiv.optionSubtypeNe j).injective) a hp (hγ j))
    (F := (· ^ n)) (by fun_prop)
    (((D.submatrixFlat (hγ j) (hE.ackMembership j) (rep j)).pow 2).mul (hO.pow n)).integrableInProof (hO.pow n).integrableInProof
private theorem sumLeIndicatorIdentity (hp : 3 ≤ p) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∫ ω, (∑ i, X i ω) ^ (2 * m + 2) ∂ν ≤ (2 * m + 1) * ((1 + δ) ^ (2 * m) *
      ((∑ j, ∫ ω, X j ω ^ 2 ∂ν) * ∫ ω, (∑ i, X i ω) ^ (2 * m) ∂ν) +
        (1 + δ⁻¹) ^ (2 * m) * ∑ j, ∫ ω, X j ω ^ (2 * m + 2) ∂ν) :=
  sumBound_39 (fun j => D.submatrixFlat (hγ j) (hE.ackMembership j) (rep j))
    (fun j => integral_nonneg fun ω => sq_nonneg _) hδ m (D.comapSubmodule_5 hγ hE rep) fun j =>
      L2Filtration.Flat.powEqFinrank (rep j) ▸ D.sumLeDist_2 hγ hE rep hp j (2 * m)
end Flat

theorem integrableGtPow_3 (n : ℕ) : Integrable (fun t : ℝ => t ^ n) (D.boundedDegreeMembership γ E).rankMeasure := by
  obtain ⟨ν, _, Φ, rep⟩ := D.isFiniteMeasureGtIndicatorIdentity hE (·) γ hγ
  exact (L2Filtration.Flat.integrableIff (repGtSpan _ rep) (by fun_prop)).2
    ((MeasureMeasurableIntIsFiniteData.mprInProof _ fun i _ => D.submatrixFlat (hγ i) (hE.ackMembership i) (rep i)).pow n).integrableInProof
theorem indicatorIdentityLePow : ∑ α, radius (D.weightedFiltration (γ α) (E α)) ^ 2 ≤ radius (D.boundedDegreeMembership γ E) ^ 2 := by
  obtain ⟨ν, _, Φ, rep⟩ := D.isFiniteMeasureGtIndicatorIdentity hE (·) γ hγ
  have hX := fun α => D.submatrixFlat (hγ α) (hE.ackMembership α) (rep α)
  have hU := MeasureMeasurableIntIsFiniteData.mprInProof Finset.univ fun α _ => hX α
  rw [boundedDegreeMembership, L2Filtration.Flat.powEqFinrank (repGtSpan Finset.univ rep)]
  refine le_of_eq ?_
  calc ∑ α, radius (D.weightedFiltration (γ α) (E α)) ^ 2 = ∑ α, ∫ ω, ω α * ∑ i, ω i ∂ν :=
        Finset.sum_congr rfl fun α _ => ?_
    _ = _ := by
      rw [← integral_finsetSum _ fun α _ => ((hX α).mul hU).integrableInProof]
      simp only [← Finset.sum_mul, sq]
  rw [L2Filtration.Flat.powEqFinrank (rep α), eq_comm, ← sub_eq_zero,
    ← integral_sub ((hX α).mul hU).integrableInProof ((hX α).pow 2).integrableInProof]
  simpa [mul_sub, sq] using D.comapSubmodule_5 hγ hE rep α 1
omit [W.IsDense] [Fintype σ] [DecidableEq σ] hE in
private theorem indicatorIdentityIdentity_6 (α : σ) {e e' : MixedSampleSpace → ZMod p} (he : IsUniformLocal e) (heImpl : IsUniformLocal e') :
    (D.weightedFiltration (γ α) e).rankMeasure = (D.weightedFiltration (γ α) e').rankMeasure := by
  obtain ⟨g, hg⟩ := conj' he.1 heImpl.1 fun c => (he.2 c).trans (heImpl.2 c).symm
  rw [← hg, ← D.eqv (γ α) (hγ α) g e he]
  exact (actIndEq g _).1.symm
theorem integralLeIndicatorIdentity (hp : 3 ≤ p) (m N : ℕ) {t : ℝ} (ht : t = ((p : ℝ) ^ N)⁻¹) :
    ∫ s, s ^ (2 * m + 2) ∂(D.boundedDegreeMembership γ E).rankMeasure ≤ (2 * m + 1) * ((1 + t) ^ (2 * m) *
      ((∑ α, radius (D.weightedFiltration (γ α) (E α)) ^ 2) * ∫ s, s ^ (2 * m) ∂(D.boundedDegreeMembership γ E).rankMeasure) +
        (t ^ 2 + t) ^ (2 * m) * ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.weightedFiltration (γ α) (E α)).rankMeasure) := by
  have u0 : (0 : ℝ) < (p : ℝ) ^ N := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) N
  have t0 : 0 < t := ht ▸ inv_pos.2 u0
  generalize hq : p ^ (4 * N) = q
  obtain ⟨E', hEImpl⟩ := zModGt_7 p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ :=
    D.existsSubalgebraAlgebraicIndependent (fun _ => q) (fun _ => hq ▸ pow_pos (Fact.out : p.Prime).pos _) hE hEImpl
  generalize hc : (NNReal.sqrt q)⁻¹ = c
  have isAdicCompleteIdeal : (c : ℝ) = t ^ 2 := by
    rw [← hc, NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, ← hq, Nat.cast_pow, ht,
      show (p : ℝ) ^ (4 * N) = (((p : ℝ) ^ N) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity),
      inv_pow]
  have e1 : (c : ℝ) ^ 2 * q = 1 := by
    rw [isAdicCompleteIdeal, ht, ← hq, Nat.cast_pow, ← mul_inv_cancel₀ (pow_ne_zero 4 u0.ne')]
    ring
  have law := (coneIdentity_3 φ hφ (boxSum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩))).trans
    (coneIdentity_3 ψ hψ _).symm
  simp only [spanIdentity_16, hx, hc,
    D.indicatorIdentityIdentity_3 (hγ _) (hEImpl.ackMembership _) (n := 2 * N) (hq.symm.trans (by ring))] at law
  obtain ⟨ν, _, Φ, rep⟩ := D.isFiniteMeasureGtIndicatorIdentity hEImpl (·) (fun j => γ j.1) fun j => hγ j.1
  have schemeSetting : ∀ k : ℕ, ∫ s, s ^ k ∂(D.boundedDegreeMembership γ E).rankMeasure = ∫ ω, (∑ j, (c : ℝ) * ω j) ^ k ∂ν := fun k => by
    rw [boundedDegreeMembership, law, L2Filtration.Flat.integralEqSSup
      (repGtSpan _ fun α => Φ.smul c (repGtSpan _ fun l => rep ⟨α, l⟩)) (F := (· ^ k)) (by fun_prop)]
    simp only [Fintype.sum_sigma, Finset.mul_sum]
  have boundedDegreeRename_2 : ∀ (j : Σ _ : σ, Fin q) k, ∫ ω, ((c : ℝ) * ω j) ^ k ∂ν =
      (c : ℝ) ^ k * ∫ s, s ^ k ∂(D.weightedFiltration (γ j.1) (E j.1)).rankMeasure := fun j k => by
    rw [← D.indicatorIdentityIdentity_6 hγ j.1 (hEImpl.ackMembership j) (hE.ackMembership j.1), L2Filtration.Flat.integralEqSSup (rep j) (F := (· ^ k))
      (by fun_prop), ← integral_const_mul]
    simp only [mul_pow]
  have key := D.sumLeIndicatorIdentity (X := fun j (ω : _ → ℝ) => c * ω j) (fun j => (hγ j.1).smul c) hEImpl
    (fun j => by rw [D.smul (hγ j.1) (hEImpl.ackMembership j) c]; exact Φ.smul c (rep j)) hp t0 m
  simp only [boundedDegreeRename_2, Fintype.sum_sigma, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum] at key
  rw [← mul_assoc ((c : ℝ) ^ 2), e1, one_mul, ← mul_assoc ((c : ℝ) ^ (2 * m + 2)), show (c : ℝ) ^
    (2 * m + 2) * q = c ^ (2 * m) by linear_combination (c : ℝ) ^ (2 * m) * e1] at key
  simp only [schemeSetting, L2Filtration.powEqIntegral, Fintype.sum_sigma, ← Finset.mul_sum]
  refine key.trans_eq ?_
  rw [show t ^ 2 + t = (1 + t⁻¹) * c by
    rw [isAdicCompleteIdeal, add_mul, one_mul, sq, ← mul_assoc, inv_mul_cancel₀ t0.ne', one_mul], mul_pow]
  ring
theorem integralBound_6 (hp : 3 ≤ p) {m : ℕ} (hm : m ≠ 0) : ∫ s, s ^ (2 * m + 2) ∂(D.boundedDegreeMembership γ E).rankMeasure ≤
    (2 * m + 1) * (radius (D.boundedDegreeMembership γ E) ^ 2 * ∫ s, s ^ (2 * m) ∂(D.boundedDegreeMembership γ E).rankMeasure) := by
  have ht : Tendsto (fun N : ℕ => ((p : ℝ) ^ N)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  have key : ∀ a b r : ℝ, (∀ N : ℕ, a ≤ (fun t : ℝ => (2 * m + 1) * ((1 + t) ^ (2 * m) * b +
      (t ^ 2 + t) ^ (2 * m) * r)) ((p : ℝ) ^ N)⁻¹) → a ≤ (2 * m + 1) * b := fun a b r h =>
    (ge_of_tendsto' (((by fun_prop : Continuous fun t : ℝ => (2 * m + 1) * ((1 + t) ^ (2 * m) * b +
      (t ^ 2 + t) ^ (2 * m) * r)).tendsto 0).comp ht) h).trans_eq (by simp [hm])
  exact (key _ _ _ fun N => D.integralLeIndicatorIdentity hγ hE hp m N rfl).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (D.indicatorIdentityLePow hγ hE)
      (integral_nonneg fun s => (even_two_mul m).pow_nonneg s)) (by positivity))
theorem massSucc (hp : 3 ≤ p) : IntegrableDoubleFactorialCondition (D.boundedDegreeMembership γ E) := fun k => ⟨D.integrableGtPow_3 hγ hE _, by
  induction k with
  | zero => simp [(L2Filtration.rankMeasure_univ (D.boundedDegreeMembership γ E)).trans W.mass]
  | succ k ih =>
    rcases k with _ | k
    · simp [L2Filtration.powEqIntegral]
    refine (D.integralBound_6 hγ hE hp k.succ_ne_zero).trans <| (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ih (by positivity)) (by positivity)).trans_eq ?_
    rw [show 2 * (k + 1 + 1) - 1 = 2 * k + 1 + 2 by omega,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.doubleFactorial_add_two]
    push_cast
    ring⟩
end PrimeDigitModel

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry

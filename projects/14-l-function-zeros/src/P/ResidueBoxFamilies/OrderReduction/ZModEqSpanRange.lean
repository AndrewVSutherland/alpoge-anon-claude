module

public import P.LogMeasureWeights.ConePointAverages.DistLeCard
public import P.LogMeasureWeights.ConePointAverages.MatrixCondition
public import P.GaloisPrimeEstimates.ScaleParameters.MeasurableConditionSmul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Cone ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

theorem cardIdentity_107 (hW : IooCondition) {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c)
    (hac : ∀ i, ∀ μ ∈ windowRange p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (t : ℝ≥0) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ windowRange p, t * a m μ = t * c m μ ∨
      (2 * μ / N.card ≤ ((t * a m μ : ℝ≥0) : ℝ) - (t * c m μ : ℝ≥0) ∧
        ((t * a m μ : ℝ≥0) : ℝ) - (t * c m μ : ℝ≥0) ≤ μ))
    (hE : IsUniformLocal (pairVariables E₁ E₂)) {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : Indep (pairVariables E₁ E₂) Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedByStabilizer Z (y v)) (s : OnePoint (ZMod p)) :
    fibZMod p N (fun v => labSpanRange S n (t • a) (t • c) E₁ E₂ v ⊞₂ y v) s =
      (N.card : ℝ≥0) • labSpanRange S n (t • a - toNNRealInProof_6 N.card (t • a) (t • c))
          (t • c + toNNRealInProof_6 N.card (t • a) (t • c)) E₁ E₂ s ⊞₂ fibZMod p N y s := by
  have hAddLeA : ∀ i, ∀ μ ∈ windowRange p, (t • c) i μ ≤ (t • a) i μ ∧ (t • a) (i + 1) μ ≤ (t • c) i μ := by
    intro i μ hμ
    obtain ⟨h1, h2⟩ := hac i μ hμ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left h1 t.2, mul_le_mul_of_nonneg_left h2 t.2⟩
  exact cardIdentity_9 S hW (ha.smul t) (hc.smul t) hAddLeA hk hd hE hZImpl hy s

theorem zModEqSpanRange_2 {b e : ℕ → ℝ → ℝ≥0} (hb : MeasurableCondition n b) (he : MeasurableCondition n e)
    (hint : ∀ m, ∀ μ ∈ windowRange p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) (hE : IsUniformLocal (pairVariables E₁ E₂)) (wi : ℤ)
    (a : ℕ) (ha : (a : ZMod p) ≠ 0) :
    labSpanRange S n b e E₁ E₂ (((wi : ZMod p) + (a : ZMod p)⁻¹ : ZMod p) : OnePoint (ZMod p)) =
      spanRange S n b (fun ω => (a : ZMod (p ^ n)) * (E₁ ω + (wi : ZMod (p ^ n)) * E₂ ω) + E₂ ω) ⊞₂
        spanRange S n e E₂ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ (c : ℕ → ℝ → ℝ≥0) (F : MixedSampleSpace → ZMod (p ^ 0)), spanRange S 0 c F = 0 := by
      intro c F
      simp [spanRange, boxSum]
    simp only [labSpanRange, lab, h0]
  have hdvd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  have hc : ∀ x : ZMod (p ^ n), digitAt p 0 x = ZMod.castHom hdvd (ZMod p) x := by
    intro x
    rw [ZeroFreeHalfPlane.Cone.zModIdentity_8, ZMod.castHom_apply, ZMod.cast_eq_val]
  apply spanRangeIdentity_6 S hb he hint hE
  refine ⟨!![(a : ZMod (p ^ n)), (a : ZMod (p ^ n)) * (wi : ZMod (p ^ n)) + 1; 0, 1], ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    simp only [mul_one, mul_zero, sub_zero]
    apply ZeroFreeHalfPlane.Cone.isUnitInProof_10
    rw [hc, map_natCast]
    exact ha
  · funext ω
    simp [natDegreeNeEval, Fin.sum_univ_two]
    ring
  · funext ω
    simp [natDegreeNeEval, Fin.sum_univ_two]
  · refine ⟨Units.mk0 (a : ZMod p) ha, fun ω => ?_⟩
    have hai : (a : ZMod p) * (a : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ ha
    simp only [onePointZMod, hc, map_add, map_mul, map_natCast, map_intCast, Units.val_mk0, ZMod.natCast_zmod_val]
    linear_combination (-(ZMod.castHom hdvd (ZMod p) (E₂ ω))) * hai

end ArtinLSeries.BoxShearEstimates

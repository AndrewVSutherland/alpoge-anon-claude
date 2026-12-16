module
public import P.ResidueConePoints.PrimewiseSpans.OnePointZMod
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import P.ResidueConePoints.PrimewiseSpans.InlIdentity
public import P.ResidueConePoints.ProfileLinks.InsertUnionFoldr
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.UnivProductUnivToNNRealLeToNNRealTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones

theorem measurableInProof_8 {n r : ℕ} (a : ℝ≥0) {b c : ℕ → ℝ → ℝ≥0} (hb : ZeroFreeHalfPlane.MeasurableCondition n b) (hc : ZeroFreeHalfPlane.MeasurableCondition n c) :
    MeasurableConditionCondition n (a • artinLSeries_2 r b c) := by
  intro i
  obtain ⟨hbmImpl, ⟨B₁, hB₁⟩, hba, hbz⟩ := hb
  obtain ⟨hcmImpl, ⟨B₂, hB₂⟩, hca, hcz⟩ := hc
  refine ⟨fun m => ?_, ⟨a * (r * B₁ + B₂), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · have h1 := hbmImpl m
    have h2 := hcmImpl m
    show Measurable fun μ => a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * b m μ + c m μ)
    fun_prop
  · simp only [Pi.smul_apply, smul_eq_mul, artinLSeries_2]
    have hr : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r i
    gcongr
    · exact hB₁ m μ
    · exact hB₂ m μ
  · simp only [Pi.smul_apply, smul_eq_mul, artinLSeries_2]
    gcongr
    · exact hba m μ
    · exact hca m μ
  · funext μ
    simp [artinLSeries_2, hbz m hm, hcz m hm]

theorem matrixZModToNNReal_2 {n r : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : ZeroFreeHalfPlane.MeasurableCondition n b)
    (hc : ZeroFreeHalfPlane.MeasurableCondition n c) (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) :
    MeasurableConditionCondition n ((3 * a) • matrixZModToNNReal r a b c) := by
  intro i
  obtain ⟨hbmImpl, -, hba, hbz⟩ := hb
  obtain ⟨hcmImpl, ⟨B₂, hB₂⟩, hca, hcz⟩ := hc
  refine ⟨fun m => ?_, ⟨3 * a * (B₂ + ((r : ℝ) / 2 + |matrixZMod r i|).toNNReal), fun m μ => ?_⟩, fun m μ => ?_,
    fun m hm => ?_⟩
  · have h1 := hbmImpl m
    have h2 := hcmImpl m
    show Measurable fun μ => 3 * a * (c m μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * (a : ℝ))) * matrixZMod r i).toNNReal * b m μ)
    fun_prop
  · simp only [Pi.smul_apply, smul_eq_mul, matrixZModToNNReal]
    gcongr
    · exact hB₂ m μ
    · rcases hb01 m μ with h0 | h1
      · simp [h0]
      · rw [h1, mul_one]
        obtain ⟨hl, hu⟩ := hbs m μ (by rw [h1]; exact one_ne_zero)
        apply Real.toNNReal_le_toNNReal
        have ha' : (0 : ℝ) < a := by exact_mod_cast ha
        have hx0 : 0 ≤ 1 - 2 * μ / (3 * a) := by
          rw [sub_nonneg, div_le_one (by positivity)]
          linarith
        have hx1 : 1 - 2 * μ / (3 * a) ≤ 1 := by
          have : 0 ≤ 2 * μ / (3 * a) := by
            apply div_nonneg <;> linarith
          linarith
        have : (1 - 2 * μ / (3 * a)) * matrixZMod r i ≤ |matrixZMod r i| := by
          calc (1 - 2 * μ / (3 * a)) * matrixZMod r i ≤ |(1 - 2 * μ / (3 * a)) * matrixZMod r i| := le_abs_self _
            _ = |1 - 2 * μ / (3 * a)| * |matrixZMod r i| := abs_mul _ _
            _ ≤ 1 * |matrixZMod r i| := by
              gcongr
              rw [abs_of_nonneg hx0]
              exact hx1
            _ = |matrixZMod r i| := one_mul _
        linarith
  · simp only [Pi.smul_apply, smul_eq_mul, matrixZModToNNReal]
    gcongr
    · exact hca m μ
    · exact hba m μ
  · funext μ
    simp [matrixZModToNNReal, hbz m hm, hcz m hm]

theorem aevalIdentityEqCore (w : ZeroFreeHalfPlane.PairMemDomUpperData) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} {𝔅 : Type}
    [Fintype 𝔅] [DecidableEq 𝔅] {Z : MixedSampleSpace → 𝔅 → Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hZImpl : IsUniformLocal Z)
    (T : 𝔅 → FinSignTypeAttributeData r) (hT : ∀ β, MeasurableConditionCondition n (T β)) (t : ℤ) :
    w.lNeCard P n (fun x : 𝔅 × Fin (r + 1) => T x.1 x.2)
        (fun x ω => aevalIdentity_6 ((t : ℤ) : ZMod ((P : ℕ) ^ n)) (Z ω x.1) x.2) =
      (w.core P).evalEqZero_2 (boxSum Finset.univ fun β => coneAevalIdentity (w.sys P h7) n (T β) (fun ω => Z ω β) t) := by
  classical
  rw [ZeroFreeHalfPlane.PairMemDomUpperData.coreIdentity w P h7]
  congr 1
  set F : MixedSampleSpace → 𝔅 × Fin (r + 1) → ZMod ((P : ℕ) ^ n) :=
    fun ω x => aevalIdentity_6 ((t : ℤ) : ZMod ((P : ℕ) ^ n)) (Z ω x.1) x.2 with hF
  have hFu : IsUniformLocal F := by
    let f : (𝔅 → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) →+ (𝔅 × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := fun g x => aevalIdentity_6 ((t : ℤ) : ZMod ((P : ℕ) ^ n)) (g x.1) x.2
        map_zero' := by
          funext x
          simp [aevalIdentity_6]
        map_add' := fun g g' => by
          funext x
          simp [aevalIdentity_6, Matrix.mulVec_add] }
    have hf : Function.Surjective f := fun g =>
      ⟨fun β => aevalIdentity_6 (-((t : ℤ) : ZMod ((P : ℕ) ^ n))) (fun i => g (β, i)), by
        funext x
        show aevalIdentity_6 _ (aevalIdentity_6 _ _) x.2 = g x
        rw [aevalIdentity_6, aevalIdentity_6, Matrix.mulVec_mulVec, matrixIdentity_46, add_neg_cancel, matrixEqOne_7, Matrix.one_mulVec]⟩
    exact hZImpl.comp (ResidueGeometry.cardEqFintypeCardCardSubtype f hf)
  obtain ⟨ℒ, hfl, hmem, -, -⟩ := (w.sys P h7).matrixEqZero_5 (n := n) (E := fun x ω => F ω x) hFu
  unfold ZeroFreeHalfPlane.Cone.lNeCard coneAevalIdentity ZeroFreeHalfPlane.Cone.lNeCard
  rw [← Finset.univ_product_univ, ZeroFreeHalfPlane.Cone.FoldrConsFoldrTheory.spanIdentity_37 hfl]
  intro x
  exact hmem x _ (ZeroFreeHalfPlane.Cone.coneSpanRange _ (hT x.1 x.2))

end ArtinLSeries.GaloisConjugateShifts.UnivProductUnivToNNRealLeToNNRealTheory

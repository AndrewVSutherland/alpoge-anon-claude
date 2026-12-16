module
public import P.ResidueConePoints.DigitShiftInvariance.DistBound
public import P.ResidueConePoints.DigitShiftInvariance.IndicatorIdentityEqIntegral

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem insertLeIco {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} (c : Core W) (D : PrimeDigitModel c.W') {k : ℕ}
    (hk : 3 ≤ k) (hkp : k ≤ p) {f : ℝ → ℝ≥0} (hf : IsBoundedWeight p f) {l δ : ℝ} (hl : 1 ≤ l) (hδ : 0 ≤ δ)
    (hfl : ∀ μ, (f μ : ℝ) ≤ l) (hfμ : ∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ)
    (hsupp : ∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) (hf2 : ∫ μ, (f μ : ℝ) ^ 2 ∂logMeasure p ≤ 4 * l ^ 2)
    (finsuppSingle_53 : 4 * k * l * √(Real.log p) / p ≤ 1) {e₁ e₂ : MixedSampleSpace → ZMod p} (he : IsUniformLocal (pairVariables e₁ e₂))
    (z : Fin k → W.M.F) (E' : BinaryForms.Data W.M k) (hz : E'.z = z)
    (hg : ∀ v, E'.g v = intMatrixCast _ !![1, ((v : ℕ) : ℤ); 0, 1])
    (hzvImpl : ∀ v : Fin k, dist (z v) (c.evalEqZero_2 (D.weightedFiltration f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω)) ≤ δ)
    (Q : ℤ) (h : ℤ → W.M.F) (hQ : dist (h Q) ((E'.h W.mass).fiber ((Q : PrimeFieldClosure p), 1)) ≤ 1)
    (hvImpl : ∀ v : Fin k, dist (h (-((v : ℕ) : ℤ))) ((E'.h W.mass).fiber (((-((v : ℕ) : ℤ) : ℤ) : PrimeFieldClosure p), 1)) ≤ 1) :
    (∀ s ∈ insert Q ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)),
      dist (h s) ((k : ℝ≥0) • c.evalEqZero_2 (D.weightedFiltration (measurableNNReal k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
        D.weightedFiltration (f - measurableNNReal k f) e₂)) ≤ k * δ + 2) ∧
    ∑ v : Fin k, conePairing (z v) (h (-((v : ℕ) : ℤ))) - radius (h Q) ^ 2 ≤
      k * (∫ μ in Set.Ico (1 : ℝ) p, (2 * (measurableNNReal k f μ : ℝ) - f μ)) + 20 * (k : ℝ) ^ 2 * (δ + 2) * (l + δ + 2) := by
  classical
  have hp3 : 3 ≤ p := le_trans hk hkp
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hf' : IsBoundedWeight p (measurableNNReal k f) := HalfLeSelfIcoTheory.measurableInProof_6 k hf
  have hr : IsBoundedWeight p (f - measurableNNReal k f) := HalfLeSelfIcoTheory.measurableInProof_7 k hf
  have hm : D.m = logMeasure p := D.measureIdentity_2 hp3
  have hLogBound_36 : ∀ v : Fin k, (fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) =
      fun ω => e₁ ω + (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * e₂ ω := by
    intro v
    funext ω
    push_cast
    ring
  have valuationAlgebraMap_5 : ∀ s : ℤ, dist ((E'.h W.mass).fiber ((s : PrimeFieldClosure p), 1))
      ((k : ℝ≥0) • c.evalEqZero_2 (D.weightedFiltration (measurableNNReal k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
        D.weightedFiltration (f - measurableNNReal k f) e₂)) ≤ k * δ + 1 := by
    intro s
    have h1 := distBound_146 c hkp E' hg s fun v => D.weightedFiltration f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω
    rw [hz] at h1
    have hsum : ∑ v : Fin k, dist (z v) (c.evalEqZero_2 (D.weightedFiltration f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω)) ≤
        k * δ := by
      calc _ ≤ ∑ _v : Fin k, δ := Finset.sum_le_sum fun v _ => hzvImpl v
        _ = k * δ := by simp
    have hIcoInProof : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ := fun μ hμ => hfμ μ (by linarith [hμ.1])
    have hIcoMembership_3 : ∀ μ ∈ Set.Ico (1 : ℝ) p, 2 * l < μ → f μ = 0 := by
      intro μ _ hμ
      by_contra hNeInProof
      linarith [(hsupp μ hNeInProof).2]
    have h2 := distLeLog_7 D hk hkp hf hIcoInProof (show (0 : ℝ) ≤ 2 * l by linarith) hIcoMembership_3 he s
    have h3 : 2 * (k : ℝ) * (2 * l) * √(Real.log p) / p ≤ 1 := by
      have : 2 * (k : ℝ) * (2 * l) * √(Real.log p) / p = 4 * k * l * √(Real.log p) / p := by ring
      linarith
    have h4 : dist (c.evalEqZero_2 (hZImpl p (TranscendentalAevalCondition.existsIdealMvPolynomial k)
          (fun v => D.weightedFiltration f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s))
        ((k : ℝ≥0) • c.evalEqZero_2 (D.weightedFiltration (measurableNNReal k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
          D.weightedFiltration (f - measurableNNReal k f) e₂)) ≤ 1 := by
      rw [← c.isometryDistEqEq, c.isometryInProof.dist_eq]
      linarith
    linarith [dist_triangle ((E'.h W.mass).fiber ((s : PrimeFieldClosure p), 1)) (c.evalEqZero_2 (hZImpl p (TranscendentalAevalCondition.existsIdealMvPolynomial k)
          (fun v => D.weightedFiltration f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s))
        ((k : ℝ≥0) • c.evalEqZero_2 (D.weightedFiltration (measurableNNReal k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
          D.weightedFiltration (f - measurableNNReal k f) e₂))]
  have aevalInProof_80 : ∀ s ∈ insert Q ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)),
      dist (h s) ((k : ℝ≥0) • c.evalEqZero_2 (D.weightedFiltration (measurableNNReal k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
        D.weightedFiltration (f - measurableNNReal k f) e₂)) ≤ k * δ + 2 := by
    intro s hs
    rcases Finset.mem_insert.1 hs with hSMemQ | hs
    · rw [hSMemQ]
      linarith [dist_triangle (h Q) ((E'.h W.mass).fiber ((Q : PrimeFieldClosure p), 1))
        ((k : ℝ≥0) • c.evalEqZero_2 (D.weightedFiltration (measurableNNReal k f) (fun ω => e₁ ω + (Q : ZMod p) * e₂ ω) ⊞₂
          D.weightedFiltration (f - measurableNNReal k f) e₂)), valuationAlgebraMap_5 Q]
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hs
      linarith [hvImpl v, valuationAlgebraMap_5 (-((v : ℕ) : ℤ)), dist_triangle (h (-((v : ℕ) : ℤ)))
        ((E'.h W.mass).fiber (((-((v : ℕ) : ℤ) : ℤ) : PrimeFieldClosure p), 1))
        ((k : ℝ≥0) • c.evalEqZero_2 (D.weightedFiltration (measurableNNReal k f) (fun ω => e₁ ω + (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * e₂ ω) ⊞₂
          D.weightedFiltration (f - measurableNNReal k f) e₂))]
  refine ⟨aevalInProof_80, ?_⟩
  obtain ⟨T, hTdef⟩ : ∃ T : ℤ → c.W'.M.F, ∀ s : ℤ,
      T s = D.weightedFiltration (measurableNNReal k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂ D.weightedFiltration (f - measurableNNReal k f) e₂ :=
    ⟨_, fun _ => rfl⟩
  simp only [← hTdef] at aevalInProof_80
  have hint : ∀ g : ℝ → ℝ≥0, Measurable g → (∀ μ, g μ ≤ f μ) →
      Integrable (fun μ => (g μ : ℝ) ^ 2) (logMeasure p) := by
    intro g hgm hgf
    refine Integrable.mono' (integrable_const (l ^ 2)) (hgm.coe_nnreal_real.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ => ?_)
    have h1 : (g μ : ℝ) ≤ f μ := by exact_mod_cast hgf μ
    have h0 : (0 : ℝ) ≤ g μ := (g μ).2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [hfl μ]
  have i1Impl := hint _ hf'.1 (HalfLeSelfIcoTheory.maxLeTsubLeSelfLe k f)
  have i2Impl := hint _ hr.1 fun μ => (tsub_le_self : f μ - measurableNNReal k f μ ≤ f μ)
  have hsq : ∫ μ, (measurableNNReal k f μ : ℝ) ^ 2 ∂logMeasure p + ∫ μ, ((f - measurableNNReal k f) μ : ℝ) ^ 2 ∂logMeasure p ≤ 4 * l ^ 2 := by
    rw [← integral_add i1Impl i2Impl]
    refine le_trans (integral_mono (i1Impl.add i2Impl) (hint f hf.1 fun _ => le_rfl) fun μ => ?_) hf2
    have heImpl := HalfLeSelfIcoTheory.maxLeTsubLeSelfLe k f μ
    have h0 : (0 : ℝ) ≤ measurableNNReal k f μ := (measurableNNReal k f μ).2
    have h1 : (measurableNNReal k f μ : ℝ) ≤ f μ := by exact_mod_cast heImpl
    simp only [Pi.add_apply, Pi.sub_apply, NNReal.coe_sub heImpl]
    nlinarith
  have hPowIdentity_228 : ∀ s : ℤ, radius (T s) ^ 2 =
      ∫ μ, (measurableNNReal k f μ : ℝ) ^ 2 ∂logMeasure p + ∫ μ, ((f - measurableNNReal k f) μ : ℝ) ^ 2 ∂logMeasure p := by
    intro s
    rw [hTdef, HeadConsFlatTheory.indicatorIdentityEqIntegral_2 D he (s : ZMod p) hf' hr, hm]
  have hLogBound_39 : ∀ s : ℤ, radius (T s) ≤ 2 * l := by
    intro s
    have := hPowIdentity_228 s
    nlinarith [valueNonneg (T s)]
  have hNLeX : ∀ v : Fin k, radius (c.evalEqZero_2 (D.weightedFiltration f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω)) ≤ 2 * l := by
    intro v
    rw [(c.isometryDistEqEq_2 _ 0).2, hLogBound_36 v]
    have key : radius (D.weightedFiltration f fun ω => e₁ ω + (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * e₂ ω) ^ 2 ≤ 4 * l ^ 2 := by
      rw [← matrixEqPow, D.lowIdentity hf hf (HeadConsFlatTheory.zModInfty he ((((-((v : ℕ) : ℤ)) : ℤ) : ZMod p))).computableGt, hm]
      calc ∫ μ, ((f μ : ℝ) * f μ) ∂logMeasure p = ∫ μ, (f μ : ℝ) ^ 2 ∂logMeasure p := by simp only [sq]
        _ ≤ 4 * l ^ 2 := hf2
    nlinarith [valueNonneg (D.weightedFiltration f fun ω => e₁ ω + (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * e₂ ω)]
  have hMatrixGtZMod : ∀ v : Fin k, conePairing (c.evalEqZero_2 (D.weightedFiltration f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω))
      ((k : ℝ≥0) • c.evalEqZero_2 (T (-((v : ℕ) : ℤ)))) = k * ∫ μ, ((f μ : ℝ) * measurableNNReal k f μ) ∂logMeasure p := by
    intro v
    rw [matrixIdentity_2, (c.isometryDistEqEq_2 _ _).1, hLogBound_36 v, hTdef, HeadConsFlatTheory.matrixEqIntegral_7 D he _ hf hf' hr, hm,
      NNReal.coe_natCast]
  have logInProof_151 : radius ((k : ℝ≥0) • c.evalEqZero_2 (T Q)) ^ 2 =
      (k : ℝ) ^ 2 * (∫ μ, (measurableNNReal k f μ : ℝ) ^ 2 ∂logMeasure p + ∫ μ, ((f - measurableNNReal k f) μ : ℝ) ^ 2 ∂logMeasure p) := by
    rw [valuationIdentity_3, (c.isometryDistEqEq_2 _ 0).2, mul_pow, hPowIdentity_228, NNReal.coe_natCast]
  have hMulEqBy_94 : ∀ s : ℤ, radius ((k : ℝ≥0) • c.evalEqZero_2 (T s)) ≤ k * (2 * l) := by
    intro s
    rw [valuationIdentity_3, (c.isometryDistEqEq_2 _ 0).2, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left (hLogBound_39 s) (by positivity)
  have gen : ∀ (zzImpl hh X Y : W.M.F) (I : ℝ), conePairing X Y = I → dist zzImpl X ≤ δ → dist hh Y ≤ k * δ + 2 →
      radius X ≤ 2 * l → radius Y ≤ k * (2 * l) →
      conePairing zzImpl hh ≤ I + ((2 * l + δ) * (k * δ + 2) + k * (2 * l) * δ) := by
    intro zzImpl hh X Y I hI maxNonnegative_9 hLogEqBy_16 hByIdentity_124 hLogEqRpowNonneg
    have e1 := matrixLeDist zzImpl hh Y
    have e2 := matrixLeDist Y zzImpl X
    rw [matrixIdentity Y zzImpl, matrixIdentity Y X] at e2
    have hnz : radius zzImpl ≤ 2 * l + δ := by
      have : radius zzImpl ≤ radius X + dist zzImpl X := by
        unfold radius
        linarith [dist_triangle zzImpl X 0]
      linarith
    have p1 : radius zzImpl * dist hh Y ≤ (2 * l + δ) * (k * δ + 2) :=
      mul_le_mul hnz hLogEqBy_16 dist_nonneg (by linarith)
    have p2 : radius Y * dist zzImpl X ≤ k * (2 * l) * δ :=
      mul_le_mul hLogEqRpowNonneg maxNonnegative_9 dist_nonneg (by positivity)
    linarith
  have aevalIdentity_36 : ∀ hh Y : W.M.F, dist hh Y ≤ k * δ + 2 → radius Y ≤ k * (2 * l) →
      radius Y ^ 2 - radius hh ^ 2 ≤ 2 * (k * δ + 2) * (k * (2 * l)) := by
    intro hh Y hLogEqBy_16 hLogEqRpowNonneg
    have ha := valueNonneg Y
    have hb := valueNonneg hh
    have ht : radius Y - radius hh ≤ k * δ + 2 := by
      have : radius Y ≤ radius hh + dist Y hh := by
        unfold radius
        linarith [dist_triangle Y hh 0]
      rw [dist_comm] at this
      linarith
    have q1Impl := mul_le_mul_of_nonneg_left ht ha
    have q2Impl := mul_le_mul_of_nonneg_left hLogEqRpowNonneg (by positivity : (0 : ℝ) ≤ 2 * (k * δ + 2))
    nlinarith [sq_nonneg (radius Y - radius hh)]
  have hByIdentity_63 : ∀ v : Fin k, -((v : ℕ) : ℤ) ∈
      insert Q ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)) :=
    fun v => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have hSumLeN : ∑ v : Fin k, conePairing (z v) (h (-((v : ℕ) : ℤ))) ≤
      ∑ _v : Fin k, (k * ∫ μ, ((f μ : ℝ) * measurableNNReal k f μ) ∂logMeasure p +
        ((2 * l + δ) * (k * δ + 2) + k * (2 * l) * δ)) :=
    Finset.sum_le_sum fun v _ =>
      gen _ _ _ _ _ (hMatrixGtZMod v) (hzvImpl v) (aevalInProof_80 _ (hByIdentity_63 v)) (hNLeX v) (hMulEqBy_94 _)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hSumLeN
  have hNatDegreeEqLeAntisymm := aevalIdentity_36 (h Q) _ (aevalInProof_80 Q (Finset.mem_insert_self _ _)) (hMulEqBy_94 Q)
  rw [logInProof_151] at hNatDegreeEqLeAntisymm
  have transvectionInProof_6 := measurableNNRealEqIco k hf
  have hnum : (k : ℝ) * ((2 * l + δ) * (k * δ + 2) + k * (2 * l) * δ) + 2 * (k * δ + 2) * (k * (2 * l)) ≤
      20 * (k : ℝ) ^ 2 * (δ + 2) * (l + δ + 2) := by
    have hA : (k : ℝ) * δ + 2 ≤ k * (δ + 2) := by nlinarith
    have q1Impl : (k : ℝ) * (2 * l + δ) * (k * δ + 2) ≤ k * (2 * l + δ) * (k * (δ + 2)) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have q2Impl : (k * δ + 2) * (2 * (k * (2 * l))) ≤ (k * (δ + 2)) * (2 * (k * (2 * l))) :=
      mul_le_mul_of_nonneg_right hA (by positivity)
    have q3Impl : (2 * l + δ) * (δ + 2) + 2 * l * δ + 4 * l * (δ + 2) ≤ 20 * (δ + 2) * (l + δ + 2) := by
      nlinarith
    have q4Impl := mul_le_mul_of_nonneg_left q3Impl (sq_nonneg (k : ℝ))
    nlinarith
  linarith

end ZeroFreeHalfPlane

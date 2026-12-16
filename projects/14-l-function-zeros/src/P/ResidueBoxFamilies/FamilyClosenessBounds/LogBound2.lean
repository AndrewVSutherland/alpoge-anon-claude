module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.ContinuousCoeContinuousOnInvTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

section Cone

variable {E : Type*} [MetricSpace E] [RadialMetricAction E] [IsCompleteCAT0 E]

theorem distIdentity_172 (p : E) : radius p = dist p 0 := by
  rw [← distIdentity_4 (0 : E) p, xIdentity, dist_comm]

theorem addBound_119 (p r : E) : radius (p ⊞₂ r) ≤ radius p + radius r := by
  have h := distBound p r (0 : E) 0
  rw [boxEqTop] at h
  simpa only [← distIdentity_172] using h

theorem distDistIdentity (p r : E) :
    |radius p ^ 2 - radius r ^ 2| ≤ dist p r * (radius p + radius r) := by
  have h : |radius p - radius r| ≤ dist p r := by
    rw [distIdentity_172 p, distIdentity_172 r]
    exact abs_dist_sub_le p r 0
  have e : radius p ^ 2 - radius r ^ 2 = (radius p - radius r) * (radius p + radius r) := by ring
  rw [e, abs_mul, abs_of_nonneg (add_nonneg (valueNonneg _) (valueNonneg _))]
  exact mul_le_mul_of_nonneg_right h (add_nonneg (valueNonneg _) (valueNonneg _))

theorem distLeMatrix_21 (f g Θ : E) :
    dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) ^ 2 ≤ 2 * (conePairing (f ⊞₂ g) Θ - conePairing f Θ - conePairing g Θ) ∧
    |conePairing f (g ⊞₂ Θ) - conePairing f g - conePairing f Θ - (conePairing (f ⊞₂ g) Θ - conePairing f Θ - conePairing g Θ)| ≤
      dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) * (radius ((f ⊞₂ g) ⊞₂ Θ) + radius (f ⊞₂ (g ⊞₂ Θ))) / 2 := by
  have n1 := powEqMatrix (f ⊞₂ g) Θ
  have hIoiInProof := powEqMatrix f g
  have n2Impl := powEqMatrix f (g ⊞₂ Θ)
  have hIoiInProof_2 := powEqMatrix g Θ
  have i1Impl := matrixBound ((f ⊞₂ g) ⊞₂ Θ) f (g ⊞₂ Θ)
  have i2Impl := matrixBound f (f ⊞₂ g) Θ
  have e2 := ZeroSmulMetricSpaceTheory.matrixIdentity_31 f g
  have i3Impl := matrixBound (g ⊞₂ Θ) (f ⊞₂ g) Θ
  have i4Impl := matrixBound (g ⊞₂ Θ) f g
  have e4 := ZeroSmulMetricSpaceTheory.matrixIdentity_31 g Θ
  have e5 : conePairing Θ (g ⊞₂ Θ) = radius Θ ^ 2 + conePairing Θ g := by
    rw [boxMidIdentityEq g Θ]; exact ZeroSmulMetricSpaceTheory.matrixIdentity_31 Θ g
  have c1 := matrixIdentity ((f ⊞₂ g) ⊞₂ Θ) f
  have c2 := matrixIdentity ((f ⊞₂ g) ⊞₂ Θ) (g ⊞₂ Θ)
  have c3Impl := matrixIdentity (g ⊞₂ Θ) f
  have ofNatCond := matrixIdentity (g ⊞₂ Θ) g
  have ofNatCond_2 := matrixIdentity (g ⊞₂ Θ) Θ
  have dvdRflAlg := matrixIdentity Θ g
  have hd := integrableOnEqIoi ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ))
  refine ⟨by linarith, ?_⟩
  have hA : conePairing f (g ⊞₂ Θ) - conePairing f g - conePairing f Θ - (conePairing (f ⊞₂ g) Θ - conePairing f Θ - conePairing g Θ) =
      (radius (f ⊞₂ (g ⊞₂ Θ)) ^ 2 - radius ((f ⊞₂ g) ⊞₂ Θ) ^ 2) / 2 := by
    rw [n1, hIoiInProof, n2Impl, hIoiInProof_2]; ring
  rw [hA, abs_div, abs_two]
  have h3 := distDistIdentity (f ⊞₂ (g ⊞₂ Θ)) ((f ⊞₂ g) ⊞₂ Θ)
  rw [dist_comm, add_comm] at h3
  exact div_le_div_of_nonneg_right h3 (by norm_num)

theorem matrixValueNonneg (f g Θ : E) {K δ : ℝ} (hf : radius f ≤ K) (hg : radius g ≤ K) (hΘ : radius Θ ≤ K)
    (hδ : conePairing (f ⊞₂ g) Θ - conePairing f Θ - conePairing g Θ ≤ δ) :
    |conePairing (f ⊞₂ Θ) (g ⊞₂ Θ) - conePairing f g - conePairing f Θ - conePairing g Θ - radius Θ ^ 2| ≤
      δ + 3 * K * √(2 * δ) + (δ + K * √(2 * δ)) + 4 * K * √(2 * (δ + K * √(2 * δ))) := by
  have hK : 0 ≤ K := (valueNonneg f).trans hf
  obtain ⟨d1, a1⟩ := distLeMatrix_21 f g Θ
  obtain ⟨d2, a2⟩ := distLeMatrix_21 (g ⊞₂ Θ) f Θ
  have hValueNonneg : 0 ≤ conePairing (f ⊞₂ g) Θ - conePairing f Θ - conePairing g Θ := by
    have := matrixBound Θ f g
    rw [matrixIdentity Θ f, matrixIdentity Θ g, matrixIdentity Θ (f ⊞₂ g)] at this
    linarith
  have hs1 := Real.sqrt_nonneg (2 * δ)
  have hD1 : dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) ≤ √(2 * δ) := by
    rw [← Real.sqrt_sq (dist_nonneg (x := (f ⊞₂ g) ⊞₂ Θ) (y := f ⊞₂ (g ⊞₂ Θ)))]
    exact Real.sqrt_le_sqrt (by linarith)
  have hP1 : radius ((f ⊞₂ g) ⊞₂ Θ) ≤ 3 * K := by
    have := addBound_119 (f ⊞₂ g) Θ; have := addBound_119 f g; linarith
  have hP2 : radius (f ⊞₂ (g ⊞₂ Θ)) ≤ 3 * K := by
    have := addBound_119 f (g ⊞₂ Θ); have := addBound_119 g Θ; linarith
  have hQ1Impl : radius (((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) ≤ 4 * K := by
    have := addBound_119 ((g ⊞₂ Θ) ⊞₂ f) Θ; have := addBound_119 (g ⊞₂ Θ) f
    have := addBound_119 g Θ; linarith
  have hQ2Impl : radius ((g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ)) ≤ 4 * K := by
    have := addBound_119 (g ⊞₂ Θ) (f ⊞₂ Θ); have := addBound_119 g Θ
    have := addBound_119 f Θ; linarith
  have e1 : |conePairing f (g ⊞₂ Θ) - conePairing f g - conePairing f Θ| ≤ δ + 3 * K * √(2 * δ) := by
    have hm : dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) *
        (radius ((f ⊞₂ g) ⊞₂ Θ) + radius (f ⊞₂ (g ⊞₂ Θ))) ≤ √(2 * δ) * (6 * K) :=
      mul_le_mul hD1 (by linarith) (add_nonneg (valueNonneg _) (valueNonneg _)) hs1
    rw [abs_le] at a1 ⊢
    constructor <;> nlinarith [a1.1, a1.2]
  have hδ1 : conePairing ((g ⊞₂ Θ) ⊞₂ f) Θ - conePairing (g ⊞₂ Θ) Θ - conePairing f Θ ≤ δ + K * √(2 * δ) := by
    have i1Impl := matrixLeDist Θ (f ⊞₂ (g ⊞₂ Θ)) ((f ⊞₂ g) ⊞₂ Θ)
    have e1' : conePairing Θ ((f ⊞₂ g) ⊞₂ Θ) = radius Θ ^ 2 + conePairing Θ (f ⊞₂ g) := by
      rw [boxMidIdentityEq (f ⊞₂ g) Θ]; exact ZeroSmulMetricSpaceTheory.matrixIdentity_31 Θ (f ⊞₂ g)
    have e2' : conePairing Θ (g ⊞₂ Θ) = radius Θ ^ 2 + conePairing Θ g := by
      rw [boxMidIdentityEq g Θ]; exact ZeroSmulMetricSpaceTheory.matrixIdentity_31 Θ g
    have hdd : radius Θ * dist (f ⊞₂ (g ⊞₂ Θ)) ((f ⊞₂ g) ⊞₂ Θ) ≤ K * √(2 * δ) := by
      rw [dist_comm]; exact mul_le_mul hΘ hD1 dist_nonneg hK
    rw [boxMidIdentityEq (g ⊞₂ Θ) f, matrixIdentity (f ⊞₂ (g ⊞₂ Θ)) Θ, matrixIdentity (g ⊞₂ Θ) Θ, e2', matrixIdentity Θ g]
    rw [matrixIdentity Θ (f ⊞₂ g)] at e1'
    linarith
  have hMinLeLeftIdentity_3 : 0 ≤ conePairing ((g ⊞₂ Θ) ⊞₂ f) Θ - conePairing (g ⊞₂ Θ) Θ - conePairing f Θ := by
    have := matrixBound Θ (g ⊞₂ Θ) f
    rw [matrixIdentity Θ (g ⊞₂ Θ), matrixIdentity Θ f, matrixIdentity Θ ((g ⊞₂ Θ) ⊞₂ f)] at this
    linarith
  have hs2Impl := Real.sqrt_nonneg (2 * (δ + K * √(2 * δ)))
  have hD2Impl : dist (((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) ((g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ)) ≤ √(2 * (δ + K * √(2 * δ))) := by
    rw [← Real.sqrt_sq (dist_nonneg (x := ((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) (y := (g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ)))]
    exact Real.sqrt_le_sqrt (by linarith)
  have e2 : |conePairing (g ⊞₂ Θ) (f ⊞₂ Θ) - conePairing (g ⊞₂ Θ) f - conePairing (g ⊞₂ Θ) Θ| ≤
      (δ + K * √(2 * δ)) + 4 * K * √(2 * (δ + K * √(2 * δ))) := by
    have hm : dist (((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) ((g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ)) *
        (radius (((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) + radius ((g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ))) ≤
          √(2 * (δ + K * √(2 * δ))) * (8 * K) :=
      mul_le_mul hD2Impl (by linarith) (add_nonneg (valueNonneg _) (valueNonneg _)) hs2Impl
    rw [abs_le] at a2 ⊢
    constructor <;> nlinarith [a2.1, a2.2]
  have c1 := matrixIdentity (f ⊞₂ Θ) (g ⊞₂ Θ)
  have c2 := matrixIdentity (g ⊞₂ Θ) f
  have c3Impl : conePairing (g ⊞₂ Θ) Θ = radius Θ ^ 2 + conePairing g Θ := by
    rw [matrixIdentity, boxMidIdentityEq g Θ, ZeroSmulMetricSpaceTheory.matrixIdentity_31, matrixIdentity Θ g]
  rw [abs_le] at e1 e2 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

theorem matrixDist_2 (j c Θ : E) (hc : conePairing c Θ = 0) :
    |conePairing j Θ| ≤ (dist (j ⊞₂ Θ) (c ⊞₂ Θ) * (radius (j ⊞₂ Θ) + radius (c ⊞₂ Θ)) + |radius j ^ 2 - radius c ^ 2|) / 2 := by
  have h := distDistIdentity (j ⊞₂ Θ) (c ⊞₂ Θ)
  rw [powEqMatrix j Θ, powEqMatrix c Θ, hc] at h
  have e : radius j ^ 2 + radius Θ ^ 2 + 2 * conePairing j Θ - (radius c ^ 2 + radius Θ ^ 2 + 2 * 0) =
      2 * conePairing j Θ + (radius j ^ 2 - radius c ^ 2) := by ring
  rw [e] at h
  rw [abs_le] at h ⊢
  constructor <;> linarith [neg_abs_le (radius j ^ 2 - radius c ^ 2), le_abs_self (radius j ^ 2 - radius c ^ 2)]

end Cone

section EqSelfIffTrueSqrtEqZeroTheory

theorem integrableGtVolume_2 {c d : ℕ → ℝ → ℝ≥0} (hc : ∀ m, Measurable (c m)) (hd : ∀ m, Measurable (d m))
    (hc1 : ∀ m μ, c m μ ≤ 1) (hd1Impl : ∀ m μ, d m μ ≤ 1) {Y : ℝ} (hs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < Y)
    (m : ℕ) : Integrable (fun μ => (c m μ : ℝ) * d m μ / μ) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hg : Integrable ((Set.Ioo (1 : ℝ) Y).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioo).restrict
    exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (1 : ℝ) Y) =>
      (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  refine hg.mono' ?_ ?_
  · exact (((NNReal.continuous_coe.measurable.comp (hc m)).mul
      (NNReal.continuous_coe.measurable.comp (hd m))).div measurable_id).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : (0 : ℝ) < μ := hμ
    have hnn : 0 ≤ (c m μ : ℝ) * d m μ / μ := div_nonneg (mul_nonneg (c m μ).2 (d m μ).2) hμ0.le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    by_cases h : c m μ = 0
    · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
      exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (zero_lt_one.trans hx.1))) μ
    · rw [Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) Y from hs m μ h)]
      have h1 : (c m μ : ℝ) ≤ 1 := by exact_mod_cast hc1 m μ
      have h2 : (d m μ : ℝ) ≤ 1 := by exact_mod_cast hd1Impl m μ
      rw [div_eq_mul_inv]
      calc (c m μ : ℝ) * d m μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by gcongr
        _ = μ⁻¹ := by ring

theorem unfoldSumCongrEq (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : rangeIoi n a b = rangeIoi n b a := by
  unfold rangeIoi
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  funext μ
  ring

theorem addIdentity_568 {n : ℕ} {c a b : ℕ → ℝ → ℝ≥0}
    (hIntegrableGt : ∀ m, Integrable (fun μ => (c m μ : ℝ) * a m μ / μ) (volume.restrict (Set.Ioi (0 : ℝ))))
    (hIntegrableGt_2 : ∀ m, Integrable (fun μ => (c m μ : ℝ) * b m μ / μ) (volume.restrict (Set.Ioi (0 : ℝ)))) :
    rangeIoi n c ((1 / 2 : ℝ≥0) • (a + b)) = (rangeIoi n c a + rangeIoi n c b) / 2 := by
  unfold rangeIoi
  have key : ∀ m, ∫ μ in Set.Ioi (0 : ℝ), (c m μ : ℝ) * (((1 / 2 : ℝ≥0) • (a + b)) m μ : ℝ) / μ =
      1 / 2 * (∫ μ in Set.Ioi (0 : ℝ), (c m μ : ℝ) * a m μ / μ) +
        1 / 2 * (∫ μ in Set.Ioi (0 : ℝ), (c m μ : ℝ) * b m μ / μ) := by
    intro m
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hIntegrableGt m).const_mul _) ((hIntegrableGt_2 m).const_mul _)]
    congr 1
    funext μ
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_add]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun m _ => key m, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem logBound_81 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {Q : ℕ} [NeZero Q] {c : ℕ → ℝ → ℝ≥0}
    (J : w.AtTopMeasureCondition sc Q c) {Z : MixedSampleSpace → ZMod Q} (hZImpl : IsUniformLocal Z) : rangeIoi sc.n c c ≤ sc.n * Real.log sc.Y := by
  obtain ⟨P, errInProof_14, -⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists sc.ω (J.names Z hZImpl) sc.oneStrictBound_3
  have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.naturalInProof P errInProof_14
  have hHahnSeriesIdentity : 1 ≤ sc.Y := by linarith [(sc.existsComputableEffectiveCase P errInProof_14).2]
  have hs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h' =>
    ⟨(J.supp m μ h').1, by linarith [(J.supp m μ h').2, (sc.existsComputableEffectiveCase P errInProof_14).1, (sc.existsComputableEffectiveCase P errInProof_14).2]⟩
  exact rangeIoiLeLog J.of_applyInProof.1 J.le_one hHahnSeriesIdentity hs

end EqSelfIffTrueSqrtEqZeroTheory

end ArtinLSeries.ResidueFamilyEstimates.ContinuousCoeContinuousOnInvTheory

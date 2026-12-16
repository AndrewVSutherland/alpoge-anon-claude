import P.MilnorWoodMethod.NormalCrossingCharts.Isomorphic

noncomputable section

open Metric Set

namespace Arithmetic.MilnorWood.CoversAndRothBounds
open Hyperbolic (Space detIdentity)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private theorem isEvenlyCoveredToIsEvenlyCovered (U : SpaceMvPolynomialIsCoveringMapOnData X n) : U.ChartMvPolynomialChartAtSourceData id 1 := by
  refine ⟨fun x _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ _, isOpen_univ, isOpen_univ, (Homeomorph.prodPUnit (univ : Set X)).symm,
      fun _ => rfl⟩, fun x _ => ?_⟩
  simp

private theorem SpaceMvPolynomialIsCoveringMapOnData.bGt_13 (bGt : ModelCondition) {U V : SpaceMvPolynomialIsCoveringMapOnData X n} {J : X → ℂ} (hU : U.IsConnectedCondition)
    (hV : U.CoeffCondition_4 V J) {f : X → ℂ} (hf : U.OpensDifferentiableAtToMulData f) : V.OpensDifferentiableAtToMulData f :=
  ((bGt.change n X U V J hU hV).2.2.2 X id 1 (isEvenlyCoveredToIsEvenlyCovered U)).2.1 f hf

private theorem oneLeDetIdentity_2 {d : ℕ} (w : Space d) (l : Fin d) (h : w l = 1) : 1 ≤ detIdentity w := by
  unfold Hyperbolic.detIdentity
  calc (1 : ℝ) = ‖w l‖ ^ 2 := by simp [h]
    _ ≤ ∑ i, ‖w i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖w i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ l)

private theorem detIdentityLeCard {d : ℕ} (w : Space d) {C : ℝ} (h : ‖w‖ ≤ C) : detIdentity w ≤ d * C ^ 2 := by
  unfold Hyperbolic.detIdentity
  calc ∑ i, ‖w i‖ ^ 2 ≤ ∑ _i : Fin d, C ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm w i).trans h) 2
    _ = d * C ^ 2 := by simp

private theorem normIdentity_3 {d : ℕ} (t : ℂ) (w : Space d) : detIdentity (t • w) = ‖t‖ ^ 2 * detIdentity w := by
  simp only [Hyperbolic.detIdentity, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem logIdentity_183 (s : ℂ) (m : ℤ) : Real.log (‖s ^ m‖ ^ 2) = m * Real.log (‖s‖ ^ 2) := by
  rw [Real.log_pow, Real.log_pow, norm_zpow, Real.log_zpow]
  push_cast
  ring

private theorem logIdentity_118 {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) :
    Real.log (‖s * t‖ ^ 2) = Real.log (‖s‖ ^ 2) + Real.log (‖t‖ ^ 2) := by
  rw [norm_mul, mul_pow, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hs))
    (pow_ne_zero _ (norm_ne_zero_iff.mpr ht))]

theorem bGtMod : ExpConditionCondition_14 := by
  intro bGt n d N c X _ U y κ T σ a hU hy hA v
  have mod := bGt.detIdentityZeroLeOne n X U hU.1
  have mem : ∀ {B : X → ℝ}, U.LinearIndependentCondition B → B ∈ Submodule.span ℝ {B | U.LinearIndependentCondition B} :=
    fun h => Submodule.subset_span h
  have hα : U.LinearIndependentCondition U.α := mod.2.2.2.2.2.2.1
  have hψ : U.LinearIndependentCondition (maxLeRange y) := ⟨d + 2, fun i x => y x i, hy.2.2, fun x _ =>
    ⟨lt_of_lt_of_le one_pos (oneLeDetIdentity_2 (y x) 1 (hy.2.1 x).2.2), rfl⟩⟩
  have hκ : κ ∈ Submodule.span ℝ {B | U.LinearIndependentCondition B} := by
    have := Submodule.sub_mem _ (mem hA.free) (Submodule.smul_mem _ (c : ℝ) (mem hα))
    simpa using this
  have primeFactorsInProof_6 : U.ContinuousOnClosedBallCondition (U.gramEqDet y κ v) :=
    add_mem (add_mem (Submodule.smul_mem _ _ (mem hα)) (Submodule.smul_mem _ _ (mem hψ)))
      (Submodule.smul_mem _ _ hκ)
  refine ⟨primeFactorsInProof_6, (mod.2.2.2.2.2.2.2.2 _ primeFactorsInProof_6).1, fun γ => ?_⟩
  obtain ⟨hch, -, circleMapInProof_4⟩ := hA.covers.1 γ
  obtain ⟨C₁, h₁⟩ := hA.eqnCoord γ
  obtain ⟨C₃, h₃⟩ := hA.canonical γ
  obtain ⟨l, Y, C₂, -, hY, hYbEqLam⟩ := hA.monomial γ
  have hσ : DifferentiableOn ℂ (σ γ ∘ (T γ).ι) (T γ).mvPolynomialEqAdjoin :=
    SpaceMvPolynomialIsCoveringMapOnData.bGt_13 bGt hU hch (hA.differentiableAtGtTop γ) _ _ circleMapInProof_4
  have uniformPoints_2 : DifferentiableOn ℂ ((fun x => y x l) ∘ (T γ).ι) (T γ).mvPolynomialEqAdjoin :=
    (hch.2.2.2.1 _ (hy.2.2 l)).1 _ _ circleMapInProof_4
  have hJImpl : DifferentiableOn ℂ ((T γ).J ∘ (T γ).ι) (T γ).mvPolynomialEqAdjoin := hch.2.2.2.2.1.1 _ _ circleMapInProof_4
  have hProdFilterIdentity : Differentiable ℂ (divNatInProof (a γ) : Space n → ℂ) := by
    unfold divNatInProof
    fun_prop
  have hDivNeZeroIffDistinct : ∀ ζ ∈ (T γ).mvPolynomialEqAdjoin, divNatInProof (a γ) ζ ≠ 0 := fun ζ hζ => (div_ne_zero_iff.mp (h₃ ζ hζ).1).2
  have hu : DifferentiableOn ℂ (fun ζ => (T γ).J ((T γ).ι ζ) / divNatInProof (a γ) ζ) (T γ).mvPolynomialEqAdjoin :=
    (hJImpl.mul (hProdFilterIdentity.differentiableOn.inv hDivNeZeroIffDistinct)).congr fun ζ _ => by simp [div_eq_mul_inv]
  have hZpow : ∀ ζ ∈ (T γ).mvPolynomialEqAdjoin, y ((T γ).ι ζ) l ≠ 0 ∧ Y ζ l = 1 := by
    intro ζ hζ
    have h1 := congrFun (hY ζ hζ) 1
    have hl := congrFun (hY ζ hζ) l
    simp only [Pi.smul_apply, smul_eq_mul, (hy.2.1 _).2.2] at h1 hl
    have hNeInProof : y ((T γ).ι ζ) l ≠ 0 := fun h0 => by simp [h0] at h1
    exact ⟨hNeInProof, by
      have : y ((T γ).ι ζ) l * 1 = y ((T γ).ι ζ) l * Y ζ l := by rw [mul_one]; exact hl
      exact (mul_left_cancel₀ hNeInProof this).symm⟩
  set B₂ := Real.log ((d + 2 : ℕ) * C₂ ^ 2)
  have h₂ : ∀ ζ ∈ (T γ).mvPolynomialEqAdjoin, |maxLeRange y ((T γ).ι ζ) - Real.log (‖y ((T γ).ι ζ) l‖ ^ 2)| ≤ B₂ := by
    intro ζ hζ
    obtain ⟨hNeInProof, hHahnSeriesIdentity⟩ := hZpow ζ hζ
    have hpos : 0 < detIdentity (Y ζ) := lt_of_lt_of_le one_pos (oneLeDetIdentity_2 _ l hHahnSeriesIdentity)
    have hvalImpl : maxLeRange y ((T γ).ι ζ) - Real.log (‖y ((T γ).ι ζ) l‖ ^ 2) = Real.log (detIdentity (Y ζ)) := by
      have hn : detIdentity (y ((T γ).ι ζ)) = ‖y ((T γ).ι ζ) l‖ ^ 2 * detIdentity (Y ζ) := by rw [← normIdentity_3, ← hY ζ hζ]
      rw [maxLeRange, hn, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hNeInProof)) hpos.ne']
      ring
    rw [hvalImpl, abs_of_nonneg (Real.log_nonneg (oneLeDetIdentity_2 _ l hHahnSeriesIdentity))]
    exact Real.log_le_log hpos (detIdentityLeCard _ (hYbEqLam ζ hζ.1).1)
  refine ⟨fun ζ => σ γ ((T γ).ι ζ) ^ v.1 * y ((T γ).ι ζ) l ^ v.2.1 *
      ((T γ).J ((T γ).ι ζ) / divNatInProof (a γ) ζ) ^ v.2.2, ?_, |(v.1 : ℝ)| * C₁ + |(v.2.1 : ℝ)| * B₂ + |(v.2.2 : ℝ)| * C₃,
    fun ζ hζ => ?_⟩
  · exact ((hσ.zpow (Or.inl fun ζ hζ => (h₁ ζ hζ).1)).mul (uniformPoints_2.zpow (Or.inl fun ζ hζ => (hZpow ζ hζ).1))).mul
      (hu.zpow (Or.inl fun ζ hζ => (h₃ ζ hζ).1))
  obtain ⟨hs, e₁⟩ := h₁ ζ hζ
  obtain ⟨hu0, e₃⟩ := h₃ ζ hζ
  have ht := (hZpow ζ hζ).1
  have e₂ := h₂ ζ hζ
  simp only [Function.comp_apply] at hs e₁
  refine ⟨mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hs) (zpow_ne_zero _ ht)) (zpow_ne_zero _ hu0), ?_⟩
  rw [logIdentity_118 (mul_ne_zero (zpow_ne_zero _ hs) (zpow_ne_zero _ ht)) (zpow_ne_zero _ hu0),
    logIdentity_118 (zpow_ne_zero _ hs) (zpow_ne_zero _ ht), logIdentity_183, logIdentity_183, logIdentity_183]
  simp only [SpaceMvPolynomialIsCoveringMapOnData.gramEqDet, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc _ = |(v.1 : ℝ) * (U.α ((T γ).ι ζ) - Real.log (‖σ γ ((T γ).ι ζ)‖ ^ 2)) +
        (v.2.1 : ℝ) * (maxLeRange y ((T γ).ι ζ) - Real.log (‖y ((T γ).ι ζ) l‖ ^ 2)) +
        (v.2.2 : ℝ) * (κ ((T γ).ι ζ) - Real.log (‖(T γ).J ((T γ).ι ζ) / divNatInProof (a γ) ζ‖ ^ 2))| := by
        congr 1; ring
    _ ≤ _ := by
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul]
      gcongr

end Arithmetic.MilnorWood.CoversAndRothBounds

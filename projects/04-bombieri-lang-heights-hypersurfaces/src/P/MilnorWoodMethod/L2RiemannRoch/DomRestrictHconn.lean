import P.MilnorWoodMethod.L2RiemannRoch.SaturationPointCount

noncomputable section

namespace Arithmetic.MilnorWood.CountImpl

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space detIdentity)

namespace arithmeticCount

variable {X : Type} [TopologicalSpace X] {n : ℕ}

omit [TopologicalSpace X] in
theorem sumLeSumOfSubsetOfNonnegLogNonnegLe (U : SpaceMvPolynomialIsCoveringMapOnData X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x ≤ g' x) :
    U.eNNRealLeMetric g ≤ U.eNNRealLeMetric g' := by
  unfold SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric
  exact lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => h x.1 x.2.1

omit [TopologicalSpace X] in
theorem ordIdentity (U : SpaceMvPolynomialIsCoveringMapOnData X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x = g' x) :
    U.eNNRealLeMetric g = U.eNNRealLeMetric g' :=
  le_antisymm (sumLeSumOfSubsetOfNonnegLogNonnegLe U fun x hx => (h x hx).le) (sumLeSumOfSubsetOfNonnegLogNonnegLe U fun x hx => (h x hx).ge)

theorem hfMulApply (U : SpaceMvPolynomialIsCoveringMapOnData X n) {f g : X → ℂ} (hf : U.OpensDifferentiableAtToMulData f) (hg : U.OpensDifferentiableAtToMulData g) : U.OpensDifferentiableAtToMulData (f * g) :=
  fun O σ hσ => by
    show DifferentiableOn ℂ (fun y => f (σ y) * g (σ y)) O
    exact (hf O σ hσ).mul (hg O σ hσ)

def H (U : SpaceMvPolynomialIsCoveringMapOnData X n) : Submodule ℂ (X → ℂ) where
  carrier := {g | U.OpensDifferentiableAtToMulData g ∧ ∀ x ∉ U.Ω, g x = 0}
  add_mem' := fun {f g} hf hg => ⟨fun O σ hσ => by
      show DifferentiableOn ℂ (fun y => f (σ y) + g (σ y)) O
      exact (hf.1 O σ hσ).add (hg.1 O σ hσ),
    fun x hx => by simp [hf.2 x hx, hg.2 x hx]⟩
  zero_mem' := ⟨fun O σ _ => by
      show DifferentiableOn ℂ (fun _ => (0 : ℂ)) O
      exact differentiableOn_const 0,
    fun _ _ => rfl⟩
  smul_mem' := fun c f hf => ⟨fun O σ hσ => by
      show DifferentiableOn ℂ (fun y => c • f (σ y)) O
      exact (hf.1 O σ hσ).const_smul c,
    fun x hx => by simp [hf.2 x hx]⟩

theorem eqvIff {U : SpaceMvPolynomialIsCoveringMapOnData X n} {g : X → ℂ} : g ∈ H U ↔ U.OpensDifferentiableAtToMulData g ∧ ∀ x ∉ U.Ω, g x = 0 := Iff.rfl

theorem eNNRealIdentity_8 (z : ℂ) (t : ℝ) :
    ‖z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp t) = ENNReal.ofReal (‖z‖ ^ 2 * Real.exp t) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end arithmeticCount


theorem arithmeticCount : ModelConditionCondition_30 := by
  classical
  have sumLeSumOfSubsetOfNonnegLogNonnegLe := @Arithmetic.MilnorWood.CountImpl.arithmeticCount.sumLeSumOfSubsetOfNonnegLogNonnegLe
  have ordIdentity := @Arithmetic.MilnorWood.CountImpl.arithmeticCount.ordIdentity
  have hfMulApply := @Arithmetic.MilnorWood.CountImpl.arithmeticCount.hfMulApply
  have eqvIff := @Arithmetic.MilnorWood.CountImpl.arithmeticCount.eqvIff
  have eNNRealIdentity_8 := Arithmetic.MilnorWood.CountImpl.arithmeticCount.eNNRealIdentity_8
  unfold ModelConditionCondition_30 TopologicalSpaceDimCondition_3
  intro l sat n X _ U φ B hV hφ hB
  obtain ⟨hs, hconn⟩ := hV
  have hBt : U.ContinuousOnClosedBallCondition B := Submodule.subset_span hB
  obtain ⟨r, W, hInrIdentity_10, hW⟩ := hB
  have SL := l.fderivIdentity_2 n X U hs
  have ExpSpanBoundCondition := l.mass n X U hs
  have RelAevalAllRelData := l.sliceInProof n X U hs
  have hDomRestrict_2 := l.detIdentityZeroLeOne n X U hs
  have hcont : ∀ f, U.OpensDifferentiableAtToMulData f → ContinuousOn f U.Ω := SL.2.2.2.2.2.1
  have htc : ∀ ψ, U.ContinuousOnClosedBallCondition ψ → ContinuousOn ψ U.Ω := fun ψ h => (hDomRestrict_2.2.2.2.2.2.2.2.2 ψ h).1
  have primeFactorsInProof_6 : ∀ c : ℝ, U.ContinuousOnClosedBallCondition (φ + c • B) := fun c =>
    Submodule.add_mem _ hφ (Submodule.smul_mem _ c hBt)
  have hspanImpl : ∀ ψ, U.ContinuousOnClosedBallCondition ψ → (Submodule.span ℂ (U.countableLeIntermediateField ψ) : Set (X → ℂ)) = U.countableLeIntermediateField ψ := by
    intro ψ hψ
    exact ExpSpanBoundCondition.2.1 (fun x => ENNReal.ofReal (Real.exp (-ψ x)))
      (ENNReal.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (htc ψ hψ).neg))
  have hWleImpl : ∀ x i, ‖W i x‖ ^ 2 ≤ sNeMass W x := by
    intro x i
    simp only [Arithmetic.MilnorWood.sNeMass, detIdentity]
    exact Finset.single_le_sum (f := fun j => ‖W j x‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  have hWne : ∀ x ∈ U.Ω, ∃ i, W i x ≠ 0 := by
    intro x hx
    by_contra hc
    push Not at hc
    have := (hW x hx).1
    simp [Arithmetic.MilnorWood.sNeMass, detIdentity, hc] at this
  have hexpImpl : ∀ ψ ψ' : X → ℝ, (∀ x ∈ U.Ω, ψ' x = ψ x + B x) → ∀ x ∈ U.Ω,
      Real.exp (-ψ' x) = Real.exp (-ψ x) / sNeMass W x := by
    intro ψ ψ' hψ x hx
    rw [← Real.exp_log (hW x hx).1, ← (hW x hx).2, ← Real.exp_sub, hψ x hx]
    congr 1
    ring
  have hAddIdentity_204 : ∀ (ψ ψ' : X → ℝ) (i : Fin r) (f : X → ℂ), (∀ x ∈ U.Ω, ψ' x = ψ x + B x) →
      f ∈ U.countableLeIntermediateField ψ → W i * f ∈ U.countableLeIntermediateField ψ' := by
    intro ψ ψ' i f hψ hf
    refine ⟨hfMulApply U (hInrIdentity_10 i).1 hf.1, fun x hx => by simp [hf.2.1 x hx], ?_⟩
    refine lt_of_le_of_lt (sumLeSumOfSubsetOfNonnegLogNonnegLe U fun x hx => ?_) hf.2.2
    show ‖(W i * f) x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ' x)) ≤
      ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))
    rw [eNNRealIdentity_8, eNNRealIdentity_8]
    apply ENNReal.ofReal_le_ofReal
    have hs := (hW x hx).1
    rw [hexpImpl ψ ψ' hψ x hx, Pi.mul_apply, norm_mul, mul_pow]
    have h1 := hWleImpl x i
    have h2 : 0 ≤ ‖f x‖ ^ 2 * Real.exp (-ψ x) := by positivity
    calc ‖W i x‖ ^ 2 * ‖f x‖ ^ 2 * (Real.exp (-ψ x) / sNeMass W x)
        = ‖W i x‖ ^ 2 / sNeMass W x * (‖f x‖ ^ 2 * Real.exp (-ψ x)) := by ring
      _ ≤ 1 * (‖f x‖ ^ 2 * Real.exp (-ψ x)) := by
          gcongr
          rw [div_le_one hs]
          exact h1
      _ = ‖f x‖ ^ 2 * Real.exp (-ψ x) := one_mul _
  have hsum : ∀ (f : Fin r → X → ℂ) (ψ : X → ℝ), (∀ i, ContinuousOn (f i) U.Ω) →
      ContinuousOn ψ U.Ω →
      U.eNNRealLeMetric (fun x => ∑ i, ‖f i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))) =
        ∑ i, U.eNNRealLeMetric (fun x => ‖f i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))) := by
    intro f ψ hf hψ
    let _ : MeasurableSpace U.Ω := borel U.Ω
    have _ : BorelSpace U.Ω := ⟨rfl⟩
    obtain ⟨μ, -, -, hμ⟩ := ExpSpanBoundCondition.1.2.2.2
    have hm : ∀ i, Measurable (U.Ω.domRestrict fun x =>
        ‖f i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))) := by
      intro i
      have h1 : Measurable (U.Ω.domRestrict (f i)) := (hf i).domRestrict.measurable
      have h2 : Measurable (U.Ω.domRestrict ψ) := hψ.domRestrict.measurable
      exact (h1.enorm.pow_const 2).mul
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp h2.neg))
    have hms : Measurable (U.Ω.domRestrict fun x =>
        ∑ i, ‖f i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))) :=
      Finset.measurable_sum _ fun i _ => hm i
    rw [(hμ _ hms).2]
    simp_rw [fun i => (hμ _ (hm i)).2]
    exact lintegral_finsetSum _ fun i _ => hm i
  obtain ⟨x0, hx0⟩ := hconn.nonempty
  obtain ⟨j, hj⟩ := hWne x0 hx0
  have hidImpl : ∀ f : X → ℂ, ContinuousOn f U.Ω → (∀ x ∈ U.Ω, W j x * f x = 0) →
      ∀ x ∈ U.Ω, f x = 0 := by
    intro f hf h0 x hx
    have hclImpl := (SL.2.2.2.2.2.2.1 hconn.isPreconnected (W j) (hInrIdentity_10 j).1 ⟨x0, hx0, hj⟩).1
    exact Set.EqOn.of_subset_closure (f := f) (g := fun _ => (0 : ℂ)) (s := {x ∈ U.Ω | W j x ≠ 0})
      (fun y hy => (mul_eq_zero.1 (h0 y hy.1)).resolve_left hy.2) hf continuousOn_const
      (fun y hy => hy.1) hclImpl hx
  have hinj : ∀ ψ (y : X → ℂ), y ∈ U.countableLeIntermediateField ψ → W j * y = 0 → y = 0 := by
    intro ψ y hy h0
    funext x
    by_cases hx : x ∈ U.Ω
    · exact hidImpl y (hcont y hy.1) (fun z _ => congrFun h0 z) x hx
    · exact hy.2.1 x hx
  have hsatImpl : ∀ ψ ψ' : X → ℝ, U.ContinuousOnClosedBallCondition ψ' → (∀ x ∈ U.Ω, ψ' x = ψ x + B x) →
      ∀ g ∈ Arithmetic.MilnorWood.CountImpl.arithmeticCount.H U,
      (∀ i, ∃ h ∈ U.countableLeIntermediateField ψ', W j * h = W i * g) → ∃ u ∈ U.countableLeIntermediateField ψ, W j * u = g := by
    intro ψ ψ' hψ' hψ g hg hex
    choose h hh tendstoInProof_16 using hex
    have hcWImpl : ∀ i, ContinuousOn (W i) U.Ω := fun i => hcont _ (hInrIdentity_10 i).1
    have hch : ∀ i, ContinuousOn (h i) U.Ω := fun i => hcont _ (hh i).1
    have hcomm : ∀ i k, ∀ x ∈ U.Ω, W k x * h i x = W i x * h k x := by
      intro i k
      have := hidImpl (fun x => W k x * h i x - W i x * h k x)
        (((hcWImpl k).mul (hch i)).sub ((hcWImpl i).mul (hch k))) (fun x hx => by
          have e1 := congrFun (tendstoInProof_16 i) x
          have e2 := congrFun (tendstoInProof_16 k) x
          simp only [Pi.mul_apply] at e1 e2
          linear_combination (W k x) * e1 - (W i x) * e2)
      intro x hx
      exact sub_eq_zero.1 (this x hx)
    let u : X → ℂ := fun x =>
      if x ∈ U.Ω then (∑ i, (starRingEnd ℂ) (W i x) * h i x) / ((sNeMass W x : ℝ) : ℂ) else 0
    have hElimInrIdentity : ∀ i, ∀ x ∈ U.Ω, u x * W i x = h i x := by
      intro i x hx
      have hs : ((sNeMass W x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hW x hx).1.ne'
      have hsq : ((sNeMass W x : ℝ) : ℂ) = ∑ k, (starRingEnd ℂ) (W k x) * W k x := by
        simp only [Arithmetic.MilnorWood.sNeMass, detIdentity, Complex.conj_mul']
        push_cast
        rfl
      simp only [u, hx, ite_true]
      rw [div_mul_eq_mul_div, div_eq_iff hs, Finset.sum_mul, hsq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      linear_combination (-(starRingEnd ℂ) (W k x)) * hcomm i k x hx
    have hbu : W j * u = g := by
      funext x
      by_cases hx : x ∈ U.Ω
      · obtain ⟨i, hi⟩ := hWne x hx
        have e := congrFun (tendstoInProof_16 i) x
        simp only [Pi.mul_apply] at e ⊢
        apply mul_left_cancel₀ hi
        rw [← e, ← hElimInrIdentity i x hx]
        ring
      · simp [u, hx, (eqvIff.1 hg).2 x hx]
    have t2SpaceInProof_4 : U.OpensDifferentiableAtToMulData u := by
      intro O σ hσ ξ hξ
      have hO := hσ.1.mem_nhds hξ
      obtain ⟨i, hi⟩ := hWne (σ ξ) (hσ.2.2 ξ hξ).1
      have hWEqPolynomial := ((hInrIdentity_10 i).1 O σ hσ).differentiableAt hO
      have hNatDegreeEqPolynomial := ((hh i).1 O σ hσ).differentiableAt hO
      have logHeightLeFinrank : ∀ᶠ ζ in 𝓝 ξ, (u ∘ σ) ζ = h i (σ ζ) * (W i (σ ζ))⁻¹ := by
        filter_upwards [hO, hWEqPolynomial.continuousAt.eventually_ne hi] with ζ hζ hNeInProof
        have hne' : W i (σ ζ) ≠ 0 := hNeInProof
        show u (σ ζ) = h i (σ ζ) * (W i (σ ζ))⁻¹
        rw [← div_eq_mul_inv, eq_div_iff hne', hElimInrIdentity i _ (hσ.2.2 ζ hζ).1]
      exact ((hNatDegreeEqPolynomial.mul (hWEqPolynomial.inv hi)).congr_of_eventuallyEq logHeightLeFinrank).differentiableWithinAt
    have hptImpl : ∀ x ∈ U.Ω, ‖u x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x)) =
        ∑ i, ‖h i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ' x)) := by
      intro x hx
      simp only [eNNRealIdentity_8]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
      congr 1
      rw [hexpImpl ψ ψ' hψ x hx]
      have hs := (hW x hx).1
      have e : ∑ i, ‖h i x‖ ^ 2 = ‖u x‖ ^ 2 * sNeMass W x := by
        simp only [Arithmetic.MilnorWood.sNeMass, detIdentity, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hElimInrIdentity i x hx, norm_mul, mul_pow]
      rw [← Finset.sum_mul, e]
      field_simp
    refine ⟨u, ⟨t2SpaceInProof_4, fun x hx => by simp [u, hx], ?_⟩, hbu⟩
    exact ((ordIdentity U hptImpl).trans (hsum h ψ' hch (htc ψ' hψ'))).trans_lt
      (ENNReal.sum_lt_top.2 fun i _ => (hh i).2.2)
  obtain ⟨E, hBallIdentity_2⟩ : ∃ E : ℕ → Submodule ℂ (X → ℂ), ∀ m, E m = LinearMap.range
      (LinearMap.mulLeft ℂ (W j) ∘ₗ (Submodule.span ℂ (U.countableLeIntermediateField (φ + ((m : ℝ) - 1) • B))).subtype) :=
    ⟨_, fun _ => rfl⟩
  have hEmem : ∀ m x, x ∈ E m ↔ ∃ y ∈ U.countableLeIntermediateField (φ + ((m : ℝ) - 1) • B), W j * y = x := by
    intro m x
    rw [hBallIdentity_2, LinearMap.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y.1, ?_, rfl⟩
      have := y.2
      rwa [← SetLike.mem_coe, hspanImpl _ (primeFactorsInProof_6 _)] at this
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, Submodule.subset_span hy⟩, rfl⟩
  obtain ⟨P, e, hP, -, hMvPolynomialEqZero_2⟩ := sat (X → ℂ) (Fin r) W (Arithmetic.MilnorWood.CountImpl.arithmeticCount.H U)
    (Submodule.span ℂ (U.countableLeIntermediateField φ)) E
    (fun i g hg => eqvIff.2 ⟨hfMulApply U (hInrIdentity_10 i).1 (eqvIff.1 hg).1,
      fun x hx => by simp [(eqvIff.1 hg).2 x hx]⟩)
    (by
      intro m i g hg
      rw [hEmem] at hg ⊢
      obtain ⟨y, hy, rfl⟩ := hg
      refine ⟨W i * y, hAddIdentity_204 _ _ i y (fun x _ => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring) hy, by ring⟩)
    (by
      intro m g hg hTotalDegreeLeG
      rw [hEmem]
      exact hsatImpl _ (φ + (((m + 1 : ℕ) : ℝ) - 1) • B) (primeFactorsInProof_6 _)
        (fun x _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring) g hg
        (fun i => (hEmem _ _).1 (hTotalDegreeLeG i)))
    (Submodule.span_le.2 fun f hf => eqvIff.2 ⟨hf.1, hf.2.1⟩)
    (Module.Finite.iff_fg.1 (RelAevalAllRelData.2 φ hφ).1)
  obtain ⟨w, hw⟩ : ∃ w : Fin r → ℂ, MvPolynomial.eval w P ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hP (MvPolynomial.funext fun x => by simp [hc x])
  have hkerImpl := hMvPolynomialEqZero_2 w hw
  have hw1 : φ + (((1 : ℕ) : ℝ) - 1) • B = φ := by simp
  have hw0 : φ + (((0 : ℕ) : ℝ) - 1) • B = φ - B := by
    rw [Nat.cast_zero, zero_sub, neg_one_smul, ← sub_eq_add_neg]
  have hVfImpl : FiniteDimensional ℂ (Submodule.span ℂ (U.countableLeIntermediateField φ)) := (RelAevalAllRelData.2 φ hφ).1
  have matroidIsBaseIff : FiniteDimensional ℂ (Submodule.span ℂ (U.countableLeIntermediateField (φ + B))) :=
    (RelAevalAllRelData.2 _ (Submodule.add_mem _ hφ hBt)).1
  have hFiniteDimensionalIdentity_11 : FiniteDimensional ℂ (Submodule.span ℂ (U.countableLeIntermediateField (φ + (((0 : ℕ) : ℝ) - 1) • B))) :=
    (RelAevalAllRelData.2 _ (primeFactorsInProof_6 _)).1
  have hFiniteDimensionalEqBy_2 : FiniteDimensional ℂ (E 0) := by
    rw [hBallIdentity_2 0]; infer_instance
  let b' : X → ℂ := ∑ i, w i • W i
  have hSubmoduleEqBy_27 : ∀ v ∈ Submodule.span ℂ (U.countableLeIntermediateField φ), b' * v ∈ Submodule.span ℂ (U.countableLeIntermediateField (φ + B)) := by
    intro v hvImpl
    rw [← SetLike.mem_coe, hspanImpl _ hφ] at hvImpl
    simp only [b', Finset.sum_mul, smul_mul_assoc]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (hAddIdentity_204 φ (φ + B) i v (fun x _ => rfl) hvImpl))
  let V := Submodule.span ℂ (U.countableLeIntermediateField φ)
  let Y := Submodule.span ℂ (U.countableLeIntermediateField (φ + B))
  let T : V →ₗ[ℂ] (X → ℂ) ⧸ E 1 := (E 1).mkQ ∘ₗ LinearMap.mulLeft ℂ b' ∘ₗ V.subtype
  let PointsUniformCondition : Y →ₗ[ℂ] (X → ℂ) ⧸ E 1 := (E 1).mkQ ∘ₗ Y.subtype
  have k1Impl := LinearMap.finrank_range_add_finrank_ker T
  have k2Impl := LinearMap.finrank_range_add_finrank_ker PointsUniformCondition
  have hTY : LinearMap.range T ≤ LinearMap.range PointsUniformCondition := by
    intro z hz
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hz
    exact LinearMap.mem_range.2 ⟨⟨b' * v, hSubmoduleEqBy_27 v.1 v.2⟩, rfl⟩
  have k3 : Module.finrank ℂ (LinearMap.range T) ≤ Module.finrank ℂ (LinearMap.range PointsUniformCondition) :=
    LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion hTY)
      (Submodule.inclusion_injective hTY)
  have hByIdentity_661 : ∀ v : LinearMap.ker T, ((v : V) : X → ℂ) ∈ E 0 := by
    intro v
    have hvImpl : (Submodule.Quotient.mk (b' * ((v : V) : X → ℂ)) : (X → ℂ) ⧸ E 1) = 0 :=
      LinearMap.mem_ker.1 v.2
    exact hkerImpl _ (v : V).2 ((Submodule.Quotient.mk_eq_zero _).1 hvImpl)
  let j0Impl : LinearMap.ker T →ₗ[ℂ] E 0 :=
    LinearMap.codRestrict (E 0) (V.subtype ∘ₗ (LinearMap.ker T).subtype) hByIdentity_661
  have k4 : Module.finrank ℂ (LinearMap.ker T) ≤ Module.finrank ℂ (E 0) :=
    LinearMap.finrank_le_finrank_of_injective (f := j0Impl) (by
      intro a a' h
      have := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext this))
  have k5 : Module.finrank ℂ (E 0) ≤ Module.finrank ℂ (Submodule.span ℂ (U.countableLeIntermediateField (φ - B))) := by
    rw [hBallIdentity_2 0]
    refine (LinearMap.finrank_range_le _).trans (le_of_eq ?_)
    rw [hw0]
  have hByIdentity_787 : ∀ e ∈ E 1, e ∈ Y := by
    intro e he
    obtain ⟨y, hy, rfl⟩ := (hEmem 1 e).1 he
    rw [hw1] at hy
    exact Submodule.subset_span (hAddIdentity_204 φ (φ + B) j y (fun x _ => rfl) hy)
  let j1Impl : E 1 →ₗ[ℂ] LinearMap.ker PointsUniformCondition :=
    LinearMap.codRestrict (LinearMap.ker PointsUniformCondition)
      (LinearMap.codRestrict Y (E 1).subtype (fun e => hByIdentity_787 e.1 e.2))
      (fun e => by
        rw [LinearMap.mem_ker]
        exact (Submodule.Quotient.mk_eq_zero _).2 e.2)
  have k6 : Module.finrank ℂ (E 1) ≤ Module.finrank ℂ (LinearMap.ker PointsUniformCondition) :=
    LinearMap.finrank_le_finrank_of_injective (f := j1Impl) (by
      intro a a' h
      apply Subtype.ext
      have := congrArg (fun z : LinearMap.ker PointsUniformCondition => ((z : Y) : X → ℂ)) h
      exact this)
  have frameInProof_6 : Module.finrank ℂ (E 1) = Module.finrank ℂ V := by
    rw [hBallIdentity_2 1, LinearMap.finrank_range_of_inj]
    · rw [hw1]
    · intro a a' h
      have hm : ((a - a' : _) : X → ℂ) ∈ U.countableLeIntermediateField (φ + (((1 : ℕ) : ℝ) - 1) • B) := by
        have := (a - a').2
        rwa [← SetLike.mem_coe, hspanImpl _ (primeFactorsInProof_6 _)] at this
      have h' : W j * ((a - a' : _) : X → ℂ) = 0 := by
        rw [Submodule.coe_sub, mul_sub]
        exact sub_eq_zero.2 h
      exact sub_eq_zero.1 (Subtype.ext (hinj _ _ hm h'))
  show 2 * Module.finrank ℂ V ≤
    Module.finrank ℂ Y + Module.finrank ℂ (Submodule.span ℂ (U.countableLeIntermediateField (φ - B)))
  omega

end Arithmetic.MilnorWood.CountImpl

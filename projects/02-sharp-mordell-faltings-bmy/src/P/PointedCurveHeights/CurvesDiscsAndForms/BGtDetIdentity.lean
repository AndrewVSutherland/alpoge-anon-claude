import P.PointedCurveHeights.CurvesDiscsAndForms.ContainsSpecialLinearMatrixCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.TupleHeightInequality
open Hyperbolic (Space detIdentity)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private theorem isEvenlyCoveredToIsEvenlyCovered (U : SpaceMvPolynomialIsCoveringMapOnData X n) : U.ChartMvPolynomialChartAtSourceData id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton ((id : X → X) ⁻¹' {x}) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  let H : (id : X → X) ⁻¹' univ ≃ₜ ↥(univ : Set X) × ↥((id : X → X) ⁻¹' {x}) :=
    { toFun := fun e => (⟨e.1, mem_univ _⟩, ⟨x, rfl⟩)
      invFun := fun p => ⟨p.1.1, mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, H, fun _ => rfl⟩

omit [TopologicalSpace X] in
private theorem eNNRealBound_49 {V : SpaceMvPolynomialIsCoveringMapOnData X n} {r k : ℕ} (s : Fin r → X → ℂ) (σ F : X → ℂ) (φ φ₁ ψ : X → ℝ)
    {A P : ℝ} (hk : 0 < k) (hA : 0 < A) (hP : 0 ≤ P) (hφ₁ : ∀ x, φ₁ x = φ x + (n + 1 : ℝ) * ψ x)
    (hs : ∀ x ∈ V.Ω, sNeMass s x ≤ A * Real.exp (k * φ x))
    (detIdentity_104 : ∀ x ∈ V.Ω, ‖σ x‖ ^ 2 * (1 + detIdentity (V.p x)) ≤ P * Real.exp (ψ x)) :
    V.eNNRealLeMetric (fun x => ‖σ x ^ (n + 1) * F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x))) ≤
      ENNReal.ofReal (P ^ (n + 1) * A ^ (k : ℝ)⁻¹) *
        V.eNNRealLeMetric (fun x => ‖F x‖ₑ ^ 2 * V.charpolyIdentity s (k : ℝ)⁻¹ (n + 1) x) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hptImpl : ∀ x ∈ V.Ω, ‖σ x ^ (n + 1) * F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x)) ≤
      ENNReal.ofReal (P ^ (n + 1) * A ^ (k : ℝ)⁻¹) * (‖F x‖ₑ ^ 2 * V.charpolyIdentity s (k : ℝ)⁻¹ (n + 1) x) := by
    intro x hx
    have hN : 0 < 1 + detIdentity (V.p x) := by unfold detIdentity; positivity
    set S := (‖σ x‖ ^ 2) ^ (n + 1) with hSdef
    have hS : 0 ≤ S := by positivity
    have hL : ‖σ x ^ (n + 1) * F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x)) =
        ENNReal.ofReal (S * ‖F x‖ ^ 2 * Real.exp (-φ₁ x)) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [hSdef, norm_mul, norm_pow, mul_pow, ← pow_mul, ← pow_mul]
      ring_nf
    rw [hL]
    have fMembership : S * (1 + detIdentity (V.p x)) ^ (n + 1) ≤ P ^ (n + 1) * Real.exp ((n + 1 : ℝ) * ψ x) := by
      rw [hSdef, ← mul_pow]
      calc _ ≤ (P * Real.exp (ψ x)) ^ (n + 1) := pow_le_pow_left₀ (by positivity) (detIdentity_104 x hx) _
        _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
    by_cases hzeroImpl : S * ‖F x‖ ^ 2 * Real.exp (-φ₁ x) = 0
    · rw [hzeroImpl, ENNReal.ofReal_zero]; exact zero_le
    have hP' : 0 < P := by
      rcases hP.eq_or_lt with h | h
      · exfalso; apply hzeroImpl
        have : S * (1 + detIdentity (V.p x)) ^ (n + 1) ≤ 0 := by
          simpa [← h, zero_pow (Nat.succ_ne_zero n)] using fMembership
        have hS0 : S = 0 := le_antisymm (nonpos_of_mul_nonpos_left this (by positivity)) hS
        rw [hS0]; ring
      · exact h
    have hK : 0 < P ^ (n + 1) * A ^ (k : ℝ)⁻¹ := by
      have := Real.rpow_pos_of_pos hA (k : ℝ)⁻¹
      positivity
    have hF : F x ≠ 0 := by
      intro h; apply hzeroImpl; rw [h]; simp
    unfold SpaceMvPolynomialIsCoveringMapOnData.charpolyIdentity
    set q := sNeMass s x with rangePolynomial_2
    have hq0Impl : 0 ≤ q := by simp only [q, sNeMass, detIdentity]; positivity
    rcases hq0Impl.eq_or_lt with hq | hq
    · rw [← hq, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by simpa using hk'),
        ENNReal.top_mul (by simp [ENNReal.ofReal_eq_zero, not_le]; positivity),
        ENNReal.mul_top (by simpa using hF), ENNReal.mul_top (by simpa [ENNReal.ofReal_eq_zero, not_le] using hK)]
      exact le_top
    rw [ENNReal.ofReal_rpow_of_pos hq, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hK.le]
    apply ENNReal.ofReal_le_ofReal
    have hexpImpl : Real.exp (-φ x) ≤ A ^ (k : ℝ)⁻¹ * q ^ (-(k : ℝ)⁻¹) := by
      have h1 : q ^ (k : ℝ)⁻¹ ≤ A ^ (k : ℝ)⁻¹ * Real.exp (φ x) := by
        calc q ^ (k : ℝ)⁻¹ ≤ (A * Real.exp (k * φ x)) ^ (k : ℝ)⁻¹ :=
              Real.rpow_le_rpow hq0Impl (hs x hx) (by positivity)
          _ = A ^ (k : ℝ)⁻¹ * Real.exp (φ x) := by
            rw [Real.mul_rpow hA.le (Real.exp_pos _).le, ← Real.exp_mul]
            congr 2; field_simp
      have hu : 0 < q ^ (k : ℝ)⁻¹ := Real.rpow_pos_of_pos hq _
      rw [Real.rpow_neg hq0Impl, ← div_eq_mul_inv, le_div_iff₀ hu]
      calc Real.exp (-φ x) * q ^ (k : ℝ)⁻¹ ≤ Real.exp (-φ x) * (A ^ (k : ℝ)⁻¹ * Real.exp (φ x)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = A ^ (k : ℝ)⁻¹ := by
          rw [mul_comm, mul_assoc, ← Real.exp_add]; simp
    have hExpEqBy_27 : S * Real.exp (-((n + 1 : ℝ) * ψ x)) ≤ P ^ (n + 1) * ((1 + detIdentity (V.p x)) ^ (n + 1))⁻¹ := by
      have hNLeP : 0 < (1 + detIdentity (V.p x)) ^ (n + 1) := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ hNLeP, Real.exp_neg]
      calc S * (Real.exp ((n + 1 : ℝ) * ψ x))⁻¹ * (1 + detIdentity (V.p x)) ^ (n + 1)
            = S * (1 + detIdentity (V.p x)) ^ (n + 1) * (Real.exp ((n + 1 : ℝ) * ψ x))⁻¹ := by ring
        _ ≤ P ^ (n + 1) * Real.exp ((n + 1 : ℝ) * ψ x) * (Real.exp ((n + 1 : ℝ) * ψ x))⁻¹ :=
            mul_le_mul_of_nonneg_right fMembership (by positivity)
        _ = P ^ (n + 1) := by field_simp
    rw [hφ₁, neg_add, Real.exp_add]
    have hA' : 0 ≤ A ^ (k : ℝ)⁻¹ := by positivity
    calc S * ‖F x‖ ^ 2 * (Real.exp (-φ x) * Real.exp (-((n + 1 : ℝ) * ψ x)))
          = ‖F x‖ ^ 2 * (S * Real.exp (-((n + 1 : ℝ) * ψ x))) * Real.exp (-φ x) := by ring
      _ ≤ ‖F x‖ ^ 2 * (P ^ (n + 1) * ((1 + detIdentity (V.p x)) ^ (n + 1))⁻¹) *
            (A ^ (k : ℝ)⁻¹ * q ^ (-(k : ℝ)⁻¹)) := by
          gcongr
      _ = _ := by ring
  unfold SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun x => hptImpl x x.2.1

theorem bGtDetIdentity : ContainsSpecialLinearMatrixCondition_6 := by
  intro bGt hptImpl hClosureEqBy n d X _ U y b Λ hU hy hind hΛ hNInProof_4
  obtain ⟨k, hk, h, ⟨t2SpaceInProof_4, hoff, A₀, hA₀⟩, hNeInProof⟩ := hNInProof_4
  have hN : ∀ x, 0 < detIdentity (y x) := by
    intro x
    have h1 : ‖y x 1‖ ^ 2 ≤ detIdentity (y x) :=
      Finset.single_le_sum (f := fun i => ‖y x i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ 1)
    rw [(hy.2.1 x).2.2, norm_one, one_pow] at h1
    linarith
  have hW1Impl : (fun x => y x 1) = (1 : X → ℂ) := funext fun x => (hy.2.1 x).2.2
  have linearIndependentInProof_55 : U.Indep ((fun i x => y x i) ∘ b) ((fun i x => y x i) 1) := by
    show U.Indep (fun i x => y x (b i)) (fun x => y x 1)
    rw [hW1Impl]; exact hind
  obtain ⟨V, J, σ, P₀, hch, hInrIdentity_32, hσ⟩ := bGt.spanBound_3 n X U (Fin (d + 2)) (fun i x => y x i) 1 b hU hy.2.2 linearIndependentInProof_55
  obtain ⟨hV, -, -, hcov⟩ := bGt.change n X U V J hU hch
  obtain ⟨-, hENNReal_3, -, -, hadj⟩ := hcov X id 1 (isEvenlyCoveredToIsEvenlyCovered U)
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨g, -, hg, -⟩ := hch.2.2.1
    intro x hx; rw [hg] at hx; exact hx.1
  have hDistLeMul : V.OpensDifferentiableAtToMulData h := hENNReal_3 h t2SpaceInProof_4
  obtain ⟨x₁, hx₁⟩ : ∃ x, h x ≠ 0 := Function.ne_iff.1 hNeInProof
  have hHxUIdentity : x₁ ∈ U.Ω := by
    by_contra hx; exact hx₁ (hoff x₁ hx)
  obtain ⟨x₀, hRepNonzero, hMemFilterIdentity_2⟩ : ∃ x₀, h x₀ ≠ 0 ∧ x₀ ∈ V.Ω := by
    have hclImpl := (hClosureEqBy n 1 X U (fun _ => V) (fun _ => J) hU fun _ => hch).2.2 X id 1 (isEvenlyCoveredToIsEvenlyCovered U) hHxUIdentity
    have hcont : ContinuousOn h U.Ω := (bGt.fderivIdentity_2 n X U hU.1).2.2.2.2.2.1 h t2SpaceInProof_4
    set S : Set X := id ⁻¹' {x ∈ U.Ω | ∀ γ : Fin 1, x ∈ V.Ω} with hS
    have hT : {z | h z ≠ 0} ∈ 𝓝[S] x₁ :=
      nhdsWithin_mono _ (fun z hz => hz.1) ((hcont x₁ hHxUIdentity).preimage_mem_nhdsWithin (isOpen_ne.mem_nhds hx₁))
    have := mem_closure_iff_nhdsWithin_neBot.1 hclImpl
    obtain ⟨z, hz, hCoeffMemS⟩ := Filter.nonempty_of_mem (Filter.inter_mem hT self_mem_nhdsWithin)
    exact ⟨z, hz, hCoeffMemS.2 0⟩
  obtain ⟨C₂, hC₂⟩ := hptImpl n
  have hsq : ∀ x, sNeMass (fun _ : Fin 1 => h) x = ‖h x‖ ^ 2 := by
    intro x; simp [sNeMass, detIdentity]
  obtain ⟨F, hF, hF1Impl, -, -⟩ := hC₂ X V (Fin 1) (fun _ => h) (k : ℝ)⁻¹ hV.1 (fun _ => hDistLeMul) (by positivity) x₀ hMemFilterIdentity_2
    (by rw [hsq]; positivity)
  have hTIdentity : V.OpensDifferentiableAtToMulData σ := (hch.2.2.2.1 σ hInrIdentity_32).1
  set φ : X → ℝ := Λ + (n + 1 : ℝ) • maxLeRange y with hφ
  have hEquivFunIdentity : (fun x => σ x ^ (n + 1) * F x) ∈ V.countableLeIntermediateField φ := by
    refine ⟨fun O τ hτ => ((hTIdentity O τ hτ).pow (n + 1)).mul (hF.1 O τ hτ), fun x hx => by simp [hF.2.1 x hx], ?_⟩
    refine lt_of_le_of_lt (eNNRealBound_49 (fun _ => h) σ F Λ φ (maxLeRange y) (A := max A₀ 1) (P := max P₀ 0) hk
      (by positivity) (le_max_right _ _) (fun x => by simp [hφ]) (fun x hx => ?_) (fun x hx => ?_))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.2.2)
    · rw [hsq]
      calc ‖h x‖ ^ 2 ≤ A₀ * Real.exp (((k : ℝ) • Λ) x) := hA₀ x (hVU hx)
        _ ≤ max A₀ 1 * Real.exp (k * Λ x) := by
          simp only [Pi.smul_apply, smul_eq_mul]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · obtain ⟨-, -, h2⟩ := hσ x hx
      have hSqrtIdentity_4 : sNeMass (fun i x => y x i) x = detIdentity (y x) := rfl
      rw [hSqrtIdentity_4] at h2
      rw [maxLeRange, Real.exp_log (hN x)]
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hN x).le)
  have hφc : ContinuousOn φ (id ⁻¹' U.Ω) := by
    have hContinuousEqBy : Continuous (maxLeRange y) := by
      unfold maxLeRange detIdentity
      exact (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hy.1).norm.pow 2).log
        fun x => (hN x).ne'
    exact hΛ.add (hContinuousEqBy.continuousOn.const_smul _)
  obtain ⟨g, hg, hDerivativeIdentity_2⟩ := (hadj φ hφc).1 _ hEquivFunIdentity
  refine ⟨g, hg, fun h0 => ?_⟩
  have := hDerivativeIdentity_2 x₀ hMemFilterIdentity_2
  rw [h0] at this
  simp only [Pi.zero_apply, id, hF1Impl, mul_one] at this
  exact mul_ne_zero (pow_ne_zero _ (hσ x₀ hMemFilterIdentity_2).1) (hch.2.2.2.2.2.1 x₀ hMemFilterIdentity_2) this.symm

end Arithmetic.MilnorWood.TupleHeightInequality

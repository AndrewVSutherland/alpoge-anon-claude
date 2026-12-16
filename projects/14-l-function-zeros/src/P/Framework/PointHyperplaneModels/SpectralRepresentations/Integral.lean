module

public import P.Framework.PointHyperplaneModels.SpectralRepresentations.Shift
public import P.Framework.PointHyperplaneModels.SpectralRepresentations.Const

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators InnerProductSpace
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel AeTendstoAverageClosedBallEqIccTheory
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
section Rep
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (E : ι → PointHyperplaneModel a) (e : ι → H)
inductive InlCondition : PointHyperplaneModel a → H → Prop
  | gen (i) : InlCondition (E i) (e i)
  | sum {A B C f g} : IsBoxSum A B C → InlCondition A f → InlCondition B g → InlCondition C (f + g)
  | diff {A B C f g} : IsBoxSum A B C → InlCondition A f → InlCondition C g → InlCondition B (g - f)
  | smul {A f} (c : ℝ≥0) : InlCondition A f → InlCondition (c • A) ((c : ℝ) • f)
  | lim {A : ℕ → PointHyperplaneModel a} {f : ℕ → H} {B g} : (∀ k, InlCondition (A k) (f k)) → subfieldInProof_3 A B →
      (∀ W, (∀ k, Compatible (A k) W) → Compatible B W) → Tendsto f atTop (𝓝 g) → InlCondition B g
variable {E e} {A B W : PointHyperplaneModel a} {f g w : H}
theorem InlCondition.topBoxCondition (h : InlCondition E e A f) (hW : ∀ i, Compatible (E i) W) : Compatible A W := by
  induction h with
  | gen i => exact hW i
  | sum hs _ _ h₁ h₂ => exact hs.topBoxCondition h₁ h₂
  | diff hs _ _ h₁ h₂ => exact hs.topBoxCondition_2 h₁ h₂
  | smul c _ h₁ => exact xIdentitySmul h₁ c
  | lim _ _ hB _ h₁ => exact hB W h₁
theorem InlCondition.genSumEq (h : InlCondition E e A f) (hW : ∀ i, Compatible (E i) W)
    (hw : ∀ i, pairing (E i) W = ⟪e i, w⟫_ℝ) : pairing A W = ⟪f, w⟫_ℝ := by
  induction h with
  | gen i => exact hw i
  | sum hs hA hB h₁ h₂ => rw [hs.tendstoGtAtTop_4 (hA.topBoxCondition hW) (hB.topBoxCondition hW), h₁, h₂, inner_add_left]
  | diff hs hA hC h₁ h₂ =>
    rw [inner_sub_left, ← h₁, ← h₂,
      hs.tendstoGtAtTop_4 (hA.topBoxCondition hW) (hs.topBoxCondition_2 (hA.topBoxCondition hW) (hC.topBoxCondition hW))]
    ring
  | smul c _ h₁ => rw [mulIdentity_49, h₁, real_inner_smul_left]
  | lim _ hl _ hf h₁ =>
    exact tendsto_nhds_unique (hl.tendstoGtAtTop_4 W) ((hf.inner tendsto_const_nhds).congr fun k => (h₁ k).symm)
variable (hc : ∀ i j, Compatible (E i) (E j)) (he : ∀ i j, pairing (E i) (E j) = ⟪e i, e j⟫_ℝ)
include hc he
theorem InlCondition.evalEqZero (h : InlCondition E e A f) (h' : InlCondition E e B g) : Compatible A B ∧ pairing A B = ⟪f, g⟫_ℝ := by
  have hB : ∀ i, Compatible (E i) B := fun i => (h'.topBoxCondition fun j => hc j i).symm
  refine ⟨h.topBoxCondition hB, h.genSumEq hB fun i => ?_⟩
  rw [matrixIdentityEq_4, h'.genSumEq (fun j => hc j i) (fun j => he j i), real_inner_comm]
theorem InlCondition.distIdentity_11 (h : InlCondition E e A f) (h' : InlCondition E e B g) : dist (A.f 0) (B.f 0) = dist f g := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, distEqAdd, (h.evalEqZero hc he h).2, (h'.evalEqZero hc he h').2,
    (h.evalEqZero hc he h').2, dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  ring
theorem isClosedInlCondition : IsClosed {f | ∃ A, InlCondition E e A f} := by
  refine isClosed_of_closure_subset fun g hg => ?_
  obtain ⟨f, hf, hfg⟩ := mem_closure_iff_seq_limit.1 hg
  choose A hA using hf
  obtain ⟨Y, h₁, h₂, h₃⟩ := existsLimSig A (fun m k => ((hA m).evalEqZero hc he (hA k)).1) (by
    simpa only [Metric.cauchySeq_iff, fun m k => (hA m).distIdentity_11 hc he (hA k)] using hfg.cauchySeq)
  exact ⟨Y, .lim hA (And.intro h₁ h₂) h₃ hfg⟩
end Rep
variable {n : Measure ℝ}
structure Integral (a : Action (eventuallyFixingGL p) M) (n : Measure ℝ) where
  I : (ℝ → ℝ) → PointHyperplaneModel a
  compat : ∀ {φ ψ}, IntegralIdentityLogCondition n φ → IntegralIdentityLogCondition n ψ → Compatible (I φ) (I ψ)
  matrixInProof : ∀ {φ ψ}, IntegralIdentityLogCondition n φ → IntegralIdentityLogCondition n ψ → pairing (I φ) (I ψ) = ∫ x, φ x * ψ x ∂n
theorem toLpEqIntegral {φ ψ : ℝ → ℝ} (hφ : MemLp φ 2 n) (hψ : MemLp ψ 2 n) :
    ⟪hφ.toLp φ, hψ.toLp ψ⟫_ℝ = ∫ x, φ x * ψ x ∂n := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp, hψ.coeFn_toLp] with x h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply', conj_trivial]
theorem coeffEqMvPolynomial [IsFiniteMeasure n] (E : ℝ → PointHyperplaneModel a) (hc : ∀ s t, Compatible (E s) (E t))
    (hle : ∀ s t, s ≤ t → Le (E s) (E t)) (hip : ∀ s t, s ≤ t → pairing (E s) (E t) = n.real (Iic s)) :
    ∃ J : Integral a n, (∀ t, Eqv (J.I ((Iic t).indicator 1)) (E t)) ∧
      ∀ W, (∀ t, Compatible (E t) W) → ∀ φ, IntegralIdentityLogCondition n φ → Compatible (J.I φ) W := by
  have he : ∀ s t, pairing (E s) (E t) =
      ⟪adjoinEqTop n (measurableSet_Iic (a := s)), adjoinEqTop n (measurableSet_Iic (a := t))⟫_ℝ := fun s t => by
      rw [adjoinEqTop, adjoinEqTop, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, Iic_inter_Iic]
      rcases le_total s t with h | h
      · rw [hip s t h, inf_of_le_left h]
      · rw [matrixIdentityEq_4, hip t s h, inf_of_le_right h]
  have hrep : ∀ φ (hφ : IntegralIdentityLogCondition n φ),
      ∃ A, InlCondition E (fun t => adjoinEqTop n (measurableSet_Iic (a := t))) A (hφ.1.toLp φ) :=
    fun φ hφ => properConeCarrier (C := {v | ∃ A, InlCondition E _ A v}) (isClosedInlCondition hc he)
      (fun _ ⟨A, hA⟩ _ ⟨B, hB⟩ => ⟨_, .sum (boxConditionBox (hA.evalEqZero hc he hB).1) hA hB⟩)
      (fun c _ ⟨A, hA⟩ => ⟨_, .smul c hA⟩) (fun s t h => by
        obtain ⟨Y, hY⟩ := hle s t h
        refine ⟨Y, ?_⟩
        convert InlCondition.diff hY (.gen s) (.gen t) using 1
        rw [adjoinEqTop, adjoinEqTop, adjoinEqTop, indicatorConstLp, indicatorConstLp, indicatorConstLp, ← MemLp.toLp_sub]
        exact MemLp.toLp_congr _ _ (.of_forall fun x => by
          rw [← Iic_sdiff_Iic, indicator_sdiff (Iic_subset_Iic.2 h)]))
      (by filter_upwards [hφ.1.coeFn_toLp, hφ.2] with x h₁ h₂; rw [h₁]; exact h₂)
  have : Nonempty (PointHyperplaneModel a) := ⟨E 0⟩
  choose! I hI using hrep
  refine ⟨⟨I, fun hφ hψ => ((hI _ hφ).evalEqZero hc he (hI _ hψ)).1, fun hφ hψ => ?_⟩, fun t => ?_,
    fun W hW φ hφ => (hI φ hφ).topBoxCondition hW⟩
  · rw [((hI _ hφ).evalEqZero hc he (hI _ hψ)).2, toLpEqIntegral]
  have hA : InlCondition E _ (I ((Iic t).indicator 1)) (adjoinEqTop n (measurableSet_Iic (a := t))) :=
    hI _ ⟨memLp_indicator_const 2 measurableSet_Iic 1 (.inr (measure_ne_top n _)),
      .of_forall (indicator_nonneg fun _ _ => zero_le_one)⟩
  have hp := hA.evalEqZero hc he (.gen t)
  exact eqvInProof_16 hp.1 (by rw [hp.2, (hA.evalEqZero hc he hA).2, he]; linarith)
namespace Integral
variable (J : Integral a n) {φ ψ χ : ℝ → ℝ}
theorem boxCondition_4 (hφ : IntegralIdentityLogCondition n φ) (hψ : IntegralIdentityLogCondition n ψ) (hχ : IntegralIdentityLogCondition n χ) (h : ∀ᵐ x ∂n, χ x = φ x + ψ x) :
    IsBoxSum (J.I φ) (J.I ψ) (J.I χ) := by
  have k : ∀ {ρ}, IntegralIdentityLogCondition n ρ →
      ∫ x, χ x * ρ x ∂n = ∫ x, φ x * ρ x ∂n + ∫ x, ψ x * ρ x ∂n := fun hρ => by
    rw [← integral_add (hφ.integrableGtGaussianReal hρ) (hψ.integrableGtGaussianReal hρ)]
    exact integral_congr_ae (h.mono fun x hx => by simp only [hx, add_mul])
  exact boxCondition_9 (J.compat hφ hψ) (J.compat hφ hχ) (J.compat hψ hχ)
    (by simp only [J.matrixInProof, *, k hφ]) (by simp only [J.matrixInProof, *, k hψ]) (by simp only [J.matrixInProof, *, k hχ])
theorem eqvSmul (c : ℝ≥0) (hφ : IntegralIdentityLogCondition n φ) (hψ : IntegralIdentityLogCondition n ψ) (h : ∀ᵐ x ∂n, ψ x = c * φ x) :
    Eqv (J.I ψ) (c • J.I φ) := by
  have k : ∀ {ρ}, IntegralIdentityLogCondition n ρ → ∫ x, ψ x * ρ x ∂n = c * ∫ x, φ x * ρ x ∂n := fun _ => by
    rw [← integral_const_mul]
    exact integral_congr_ae (h.mono fun x hx => by simp only [hx, mul_assoc])
  refine eqvInProof_16 (boxCondition (J.compat hψ hφ) c) ?_
  rw [mulIdentity_49, mulIdentity_86, mulIdentity_86, J.matrixInProof hψ hψ, J.matrixInProof hφ hφ, J.matrixInProof hψ hφ, k hψ,
    k hφ, ← J.matrixInProof hφ hψ, matrixIdentityEq_4, J.matrixInProof hψ hφ, k hφ]
  linarith
theorem comapAlgebraMap_2 (hφ : IntegralIdentityLogCondition n φ) (hψ : IntegralIdentityLogCondition n ψ) (h : ψ =ᵐ[n] φ) : Eqv (J.I ψ) (J.I φ) := by
  simpa only [PointHyperplaneModel.xIdentity_5] using J.eqvSmul 1 hφ hψ (h.mono fun x hx => by simp [hx])
end Integral

end ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory

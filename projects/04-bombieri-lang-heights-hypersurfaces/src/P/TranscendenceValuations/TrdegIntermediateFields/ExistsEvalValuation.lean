import P.TranscendenceValuations.ResidueMaps.MaxLeRange
set_option autoImplicit false

namespace UniformPoints.ValueGroupPosIffTheory.C
open UniformBounds UniformBounds.MonLinTheory IntermediateField Set UniformBoundedness.ReductionModP.J ValuationHeightToolkit Submodule Filter UniformBounds.ValuationSurjectivePosIffTheory.MatrixTranslateIsSymmPhaseCases
open UniformBoundedness.RelativeReductionModP (subringPadicAlgCl Wf KillingFormToSubmoduleCondition)
open DynamicalSetting (AlgebraicClosureCarrier)
theorem existsEvalValuation (uniformBounds : UniformBounds.UpdateSubringCondition) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) (lim : UniformBounds.SubringCharZeroCondition_2) (hres : UniformBounds.MvPolynomialExpCondition) {L S σ σ' : Type} [Field L] [Field S] [Algebra AlgebraicClosureCarrier L]
    [Algebra AlgebraicClosureCarrier S] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {O : ValuationSubring L} {φ : O →+* S} {i : σ}
    (ε : {j // j ≠ i} ≃ σ') {u : σ → L} {E : σ → Derivation AlgebraicClosureCarrier L L} {w : σ' → S} {Δ : σ' → Derivation AlgebraicClosureCarrier S S} (injectiveIdentity : Function.Surjective φ)
    (lo : IsLocalHom φ) (cs : ∀ c : AlgebraicClosureCarrier, mvPowerSeries φ (algebraMap AlgebraicClosureCarrier L c) (algebraMap AlgebraicClosureCarrier S c)) (f : subringInProof_4 u E) (natDegreeBound : IsTranscendenceBasisValuation AlgebraicClosureCarrier O u i) (un : IooCarrierCondition O (u i))
    (hw : ∀ j, mvPowerSeries φ (u j.1) (w (ε j))) (f' : subringInProof_4 w Δ) {v : σ' → S} {P : MvPolynomial σ' AlgebraicClosureCarrier} {A : S} {n r : ℕ} {g η : L} (z : evalInProof Δ v ≠ 0)
    (n0 : 0 < n) (finrankIdentity_2 : r % n = 1 % n) {γ : σ' →₀ ℕ} (hγ : γ ∈ P.support) (hg : mvPowerSeries φ g ((A * ∏ i, v i) ^ n))
    (hη : mvPowerSeries φ (u i * η) ((A * ∏ i, v i) ^ r * MvPolynomial.aeval v P / (∏ i, v i ^ (γ i + 1)) * evalInProof Δ v)) :
    ∃ m, mvPowerSeries φ (u i * m) (A * evalInProof Δ v) ∧ ∀ U, KillKillData AlgebraicClosureCarrier U → ∀ β ≠ (0 : L), U.valuation g < U.valuation β ^ n ∨
      U.valuation g ≤ U.valuation β ^ n ∧ BoundedByJacobianPower E U 1 η (U.valuation β ^ r) → BoundedByJacobianPower E U 1 m (U.valuation β) := by
  obtain ⟨W, red⟩ := UniformBoundedness.RelativeReductionModP.isIntegralIdeal (k := AlgebraicClosureCarrier)
  have := coeffIffRange f.fg
  have := coeffIffRange f'.fg
  obtain ⟨M, ptsImage, valuationLtOne, -, l⟩ := lim W red L σ u n r _ _ n0 (fg_span_singleton g) (fg_span_singleton η) E f
  obtain ⟨d, valuationSubringInProof_7, -⟩ := uniformBounds AlgebraicClosureCarrier L f.fg σ O u i natDegreeBound
  have overSpec_2 : ∀ a b, a * b ∈ O → ∀ b' ∈ span AlgebraicClosureCarrier {b}, a * b' ∈ O := fun a b m b' q => by
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 q
    rw [mul_smul_comm, Algebra.smul_def]
    exact mul_mem (d.2 c) m
  have spanInProof_21 : ∀ m ∈ M, u i * m ∈ O := fun m q => valuationEqOne_2 uniformBounds_2 f d natDegreeBound un (l O d 0 _ (inv_ne_zero un.1) (.inl ⟨1, by
    rw [map_inv₀]
    exact one_lt_pow₀ ((one_lt_inv₀ ((Valuation.pos_iff _).2 un.1)).2 un.2.1) n0.ne', aevalEqSpan ⟨u, valuationSubringInProof_7, ((O.valuation_le_one_iff g).2 hg.1).trans_eq
      (by rw [mul_zero, pow_zero, one_mul])⟩ d.2⟩) m q)
  obtain ⟨N, fN, hN⟩ := evalDistinct cs ptsImage spanInProof_21
  have relativeInequalityAtValuation := hres W red L σ u n r _ _ n0 (fg_span_singleton g) (fg_span_singleton η) S O i φ (w ∘ ε) M natDegreeBound un injectiveIdentity lo cs hw ptsImage
      (fun b q => one_mul b ▸ overSpec_2 1 g (mul_mem (one_mem O) hg.1) b q) (fun b q => by
        obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 q
        rw [mul_add]
        exact add_mem (overSpec_2 _ _ hη.1 a p) (spanInProof_21 a' p')) valuationLtOne
  obtain ⟨m, q, e⟩ := (hN _).1 (evalMemN (A := A) (h := v) (U := integrableGtNorm φ ((u i * ·) '' M)) (G := span AlgebraicClosureCarrier (integrableGtNorm φ (span AlgebraicClosureCarrier {g} : Submodule AlgebraicClosureCarrier L)))
    (H := span AlgebraicClosureCarrier (integrableGtNorm φ ((u i * ·) '' (span AlgebraicClosureCarrier {η} : Submodule AlgebraicClosureCarrier L)))) red f' fN
    (fun b ⟨a, ⟨m, q, e⟩, e'⟩ => (hN b).2 ⟨m, q, spanInProof_21 m q, (congrArg φ (Subtype.ext e)).trans e'⟩)
    (valuationCondition_30 ε relativeInequalityAtValuation) z n0 finrankIdentity_2 hγ (subset_span ⟨⟨g, hg.1⟩, mem_span_singleton_self g, hg.2⟩)
    (subset_span ⟨⟨_, hη.1⟩, ⟨η, mem_span_singleton_self η, rfl⟩, hη.2⟩))
  have z0 : ∀ (U : ValuationSubring L) (γ : U.ValueGroup), U.valuation g ≤ γ → BoundedByJacobianPower E U (n * 0) g γ := fun U γ x =>
    ⟨0, fun _ => zero_mem U, by rwa [mul_zero, pow_zero, mul_one]⟩
  exact ⟨m, e, fun U logDetGt β hValuePos_27 x => l U logDetGt 0 β hValuePos_27 (x.imp (fun x => ⟨_, x, aevalEqSpan (z0 U _ le_rfl) logDetGt.2⟩)
    fun x => ⟨aevalEqSpan (z0 U _ x.1) logDetGt.2, aevalEqSpan x.2 logDetGt.2⟩) m q⟩

end UniformPoints.ValueGroupPosIffTheory.C

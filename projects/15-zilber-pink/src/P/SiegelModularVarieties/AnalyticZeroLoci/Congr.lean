import P.SiegelModularVarieties.AnalyticZeroLoci.ZeroLocusAnalyticAt
import P.SiegelModularVarieties.LieNormalizers.IdealMvPolynomial

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z
open MvPolynomial Filter Topology
open SiegelModularVarieties.F (AlgebraicNumbersImpl idealMvPolynomial_5)
variable {κ κ' : Type} {η y : κ → ℂ} {s : ℕ}

lemma aevalEqZero_12 : y ∈ Yv η ↔ ∀ Q : MvPolynomial κ AlgebraicNumbersImpl, aeval η Q = 0 → aeval y Q = 0 := by
  rw [Yv, idealMvPolynomial_5, zeroLocus_span]
  refine ⟨fun h Q e => ?_, fun h P ⟨a, e⟩ => ?_⟩
  · rw [← aeval_map_algebraMap ℂ] at e ⊢
    exact h _ ⟨OptimalSubvarieties.MatrixTopCondition.specIff.2 ⟨Q, rfl⟩, e⟩
  · obtain ⟨Q, rfl⟩ := OptimalSubvarieties.MatrixTopCondition.specIff.1 a
    rw [aeval_map_algebraMap]
    exact h Q ((aeval_map_algebraMap ℂ η Q).symm.trans e)
lemma artinLSeriesLocalResolutionDataEq : η ∈ Yv η := aevalEqZero_12.2 fun _ => id
lemma aevalRenameMvPolynomialMem (π : κ' → κ) (h : y ∈ Yv η) : y ∘ π ∈ Yv (η ∘ π) := aevalEqZero_12.2 fun Q e => by
  rw [← aeval_rename] at e ⊢
  exact aevalEqZero_12.1 h _ e
lemma aevalEqZero_21 (h : y ∈ Yv η) (Q : MvPolynomial κ ℚ) (e : aeval η Q = 0) : aeval y Q = 0 := by
  rw [← aeval_map_algebraMap AlgebraicNumbersImpl] at e ⊢
  exact aevalEqZero_12.1 h _ e
lemma pNotMemAlgebraicNumbers {P : MvPolynomial κ ℂ} (h : y ∈ Yv η) (e : eval y P ≠ 0) : P ∉ idealMvPolynomial_5 AlgebraicNumbersImpl η := fun m => e (h P m)
variable [Fintype κ] [Fintype κ'] {I : Fin s → κ} {β β' : CsImpl s → κ → ℂ} {w : CsImpl s}
lemma mvPowerSeries_2.ev (h : mvPowerSeries_2 η I β w) : ∀ᶠ w' in 𝓝 w, mvPowerSeries_2 η I β w' := h.1.eventually_analyticAt.and h.2.eventually_nhds
lemma mvPowerSeries_2.toPIdentity (h : mvPowerSeries_2 η I β w) (u : ∀ᶠ y' in 𝓝 (β w), y' ∈ Yv η → y' = β' (y' ∘ I)) : β =ᶠ[𝓝 w] β' := by
  filter_upwards [h.2, h.1.continuousAt.eventually u] with z a b
  rw [b a.1, a.2]
lemma mvPowerSeries_2.comp (π : κ' → κ) {I' : Fin s → κ'} (h : mvPowerSeries_2 η (π ∘ I') β w) : mvPowerSeries_2 (η ∘ π) I' (fun z => β z ∘ π) w :=
  ⟨analyticAt_pi_iff.2 fun j => analyticAt_pi_iff.1 h.1 (π j), h.2.mono fun _ a => ⟨aevalRenameMvPolynomialMem π a.1, a.2⟩⟩
lemma mvPowerSeries_2.congr (h : mvPowerSeries_2 η I β w) (e : β =ᶠ[𝓝 w] β') : mvPowerSeries_2 η I β' w :=
  ⟨h.1.congr e, (h.2.and e).mono fun _ a => a.2 ▸ a.1⟩
variable {A : CsImpl s → Fin s → CsImpl s} {f f' : CsImpl s → ℂ}
lemma mulIdentityIdentity_10 (e : f =ᶠ[𝓝 w] f') : ∀ l, mulIdentity_9 A l f =ᶠ[𝓝 w] mulIdentity_9 A l f'
  | [] => e
  | a :: l => (mulIdentityIdentity_10 e l).fderiv.mono fun p h => congrArg (fun T : CsImpl s →L[ℂ] ℂ => T (A p a)) h
lemma FrameValuationCondition.congr {i : ℕ} {x : ℝ} (h : FrameValuationCondition A i f w x) (e : f =ᶠ[𝓝 w] f') : FrameValuationCondition A i f' w x := fun l hl =>
  (mulIdentityIdentity_10 e l).self_of_nhds ▸ h l hl
lemma pderivDivisibilityIdentity {i : ℕ} {g g' : ColDetAbsoluteValueColData s i → CsImpl s → ℂ} (e : ∀ μ, g μ =ᶠ[𝓝 w] g' μ) : pderivDivisibility A g w = pderivDivisibility A g' w :=
  congrArg Matrix.det (Matrix.ext fun _ μ => (mulIdentityIdentity_10 (e μ) _).self_of_nhds)
lemma analyticAtMulIdentity (a : AnalyticAt ℂ A w) (h : AnalyticAt ℂ f w) : ∀ l, AnalyticAt ℂ (mulIdentity_9 A l f) w
  | [] => h
  | b :: l => ((ContinuousLinearMap.id ℂ (CsImpl s →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂ (analyticAtMulIdentity a h l).fderiv
      (analyticAt_pi_iff.1 a b)
lemma analyticAtPderivDivisibility {i : ℕ} {g : ColDetAbsoluteValueColData s i → CsImpl s → ℂ} (a : AnalyticAt ℂ A w) (h : ∀ μ, AnalyticAt ℂ (g μ) w) : AnalyticAt ℂ (pderivDivisibility A g) w := by
  unfold pderivDivisibility
  simp only [Matrix.det_apply', Matrix.of_apply]
  exact Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun _ _ => analyticAtMulIdentity a (h _) _)

end PureShimura.Z

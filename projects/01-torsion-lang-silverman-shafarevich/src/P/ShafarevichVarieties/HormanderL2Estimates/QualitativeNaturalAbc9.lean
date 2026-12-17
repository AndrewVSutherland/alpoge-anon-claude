import P.ShafarevichVarieties.HormanderL2Estimates.QualitativeNaturalAbc8
import P.ShafarevichVarieties.HypersurfaceFiniteness.DifferentiableOnAevalTowerC
import P.ShafarevichVarieties.HormanderL2Estimates.Transfer

open MvPolynomial Arithmetic Arithmetic.Hyperbolic

namespace ProjectiveVarieties
namespace InclusionSubalgebraTheory

theorem ofRealIdentity {p : ℕ} (S : Polynomial (MvPolynomial (Fin p) ℂ)) : polynomialMvPolynomial_8 S = S := Polynomial.ext fun i => (Polynomial.coeff_map _ i).trans (map_id _)

theorem ptsLeDetIdentity {p m : ℕ} (Z : UniformlyEncardCondition p) (S : Fin m → Polynomial (MvPolynomial (Fin p) ℂ)) :
    ∃ (B : ℝ) (c : ℕ), ∀ q ∈ Z.pts, ∀ i, ‖(S i).eval₂ (eval q.1) q.2‖ ≤ B * (1 + detIdentity q.1) ^ c := by
  have r : ∀ q : Z.pts, 1 ≤ (fun q : Z.pts => 1 + detIdentity q.1.1) q := fun q => le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have g : ∀ i, sourceInProof_5.submoduleCompletion (fun q : Z.pts => 1 + detIdentity q.1.1) fun q => ‖(S i).eval₂ (eval q.1.1) q.1.2‖ := fun i =>
    sourceInProof_5.submoduleCompletionGtEval (ξ := fun q : Z.pts => q.1.1) (t := fun q : Z.pts => q.1.2) r (fun q => normLeSum_5 q.1.1) Z.monic (fun q => q.2.1) (S i)
  obtain ⟨B, c, -, grImpl⟩ := sourceInProof_5.submoduleCompletion.mprInProof (f := fun i (q : Z.pts) => ‖(S i).eval₂ (eval q.1.1) q.1.2‖) r Finset.univ g
  refine ⟨B, c, fun q hq i => le_trans ?_ (grImpl ⟨q, hq⟩)⟩
  exact Finset.single_le_sum (f := fun i => ‖(S i).eval₂ (eval q.1) q.2‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

theorem valuationLePow_3 (z : ExplicitBoundsAndL2Inputs) : SubalgebraDerivationCondition_3 fun E _ _ p _ A τ _ _ y => ∀ g₀ : E, ∃ (t : E) (Z : UniformlyEncardCondition p) (R : Subalgebra ℂ E) (_ : A ≤ R) (ev : Space p × ℂ → R →ₐ[ℂ] ℂ),
    subalgebraMetric (fun i => (τ i : E)) t Z.eqn = 0 ∧ g₀ ∈ R ∧ (∀ i, ∃ S, subalgebraMetric (k := ℂ) (fun i => (τ i : E)) t S = aeval (fun i => (τ i : E)) Z.metricStrictBound * y i) ∧
      (∀ S, ∃ hS : subalgebraMetric (fun i => (τ i : E)) t S ∈ R, ∀ q ∈ Z.pts, ev q ⟨_, hS⟩ = derivationInProof_2 S q) ∧
      ∀ U σ, Z.IsOpenDifferentiableOnCondition U σ → ∀ a, AnalyticOnNhd ℂ (fun w => ev (w, σ w) a) U := by
  intro E _ _ p m A τ δ₀ δ y b1Impl b2Impl b3Impl g₀
  have := b2Impl.mvPolynomialEqEval
  obtain ⟨x, x0, x1, x2Impl⟩ := sourceInProof_5.cardIdentity (π := aeval fun i => (y i : E)) (finrankIdentity b2Impl.gen)
  have du : ∀ i j, δ i (τ j) = if i = j then 1 else 0 := fun i j => Subtype.ext (by
    rw [b3Impl, b1Impl.dual]
    split_ifs <;> simp)
  obtain ⟨t, Δ, Z, R, h, ev, ⟨hd, ⟨Q, hQ, -, natDegreeBound⟩, -⟩, hu, logHeightLeFinrank, sh⟩ := z.submonoidCondition_2 ℂ E (Option (Fin m)) p A τ δ (fun i => (τ i : E))
    (fun o => o.elim g₀ fun i => (y i : E)) ⟨⟨m, x, x0, x1, x2Impl⟩⟩ (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, b2Impl.gen.symm⟩) b1Impl.basis du (fun i => ⟨δ₀ i, b3Impl i⟩) b1Impl.basis
  have hd' : Δ = Z.metricStrictBound := (hd.trans (map_id Δ)).symm
  have hQ' : Q = Z.eqn := (hQ.trans (ofRealIdentity Q)).symm
  subst hd' hQ'
  simp only [ofRealIdentity] at logHeightLeFinrank
  exact ⟨t, Z, R, h, ev, (natDegreeBound Z.eqn).2 dvd_rfl, (hu none).1, fun i => (hu (some i)).2, logHeightLeFinrank, fun U σ s => (sh U σ s).1⟩
end InclusionSubalgebraTheory
open InclusionSubalgebraTheory

theorem qualitativeNaturalAbc : ExplicitBoundsAndL2Inputs → SpacePtsCondition_3 := by
  intro z E _ _ p m A τ δ₀ δ y b1Impl b2Impl b3Impl g₀ g0Impl
  have := b2Impl.mvPolynomialEqEval
  obtain ⟨t, Z, R, h, ev, d1, d2, d3, mulLePow, valuationIdentity_8⟩ := valuationLePow_3 z E p m A τ δ₀ δ y b1Impl b2Impl b3Impl (g₀ : E)⁻¹
  choose S hS using d3
  have hAevalGt : aeval (fun i => (τ i : E)) Z.metricStrictBound ≠ 0 := (map_ne_zero_iff _ b1Impl.basis.1).2 Z.powNeZero_2
  obtain ⟨e, he, k1Impl, ⟨g₁, g1, k2Impl⟩, k3⟩ := sMemEval (τ := τ) (y := y) (t := t) (Δ := Z.metricStrictBound) (P := Z.eqn) (W := Z.pts) b2Impl.gen (fun _ => Iff.rfl) hAevalGt d1 h ev mulLePow S hS g0Impl d2
  obtain ⟨B, c, grImpl⟩ := ptsLeDetIdentity Z S
  refine ⟨Z, e, g₁, B, c, g1, fun q hq => ⟨(k1Impl q hq).1, fun i => ?_⟩, fun U σ s => ⟨s.1, fun a => ?_, fun w hw => (k1Impl (w, σ w) (s.2.2 w hw)).2.1⟩, k2Impl, k3⟩
  · rw [← norm_mul, (k1Impl q hq).2.2 i]
    exact grImpl q hq i
  · simp only [he]
    exact valuationIdentity_8 U σ s (Subalgebra.inclusion h a)

end ProjectiveVarieties

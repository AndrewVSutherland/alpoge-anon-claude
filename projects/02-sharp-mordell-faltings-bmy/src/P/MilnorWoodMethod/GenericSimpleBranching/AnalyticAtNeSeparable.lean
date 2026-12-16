import P.MilnorWoodMethod.GenericSimpleBranching.Isomorphic

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {g k d : ℕ}

theorem existsAnalyticAtBall (pf : SubalgebraIsAdmissibleCondition) (hk : 0 < k) (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k)
    {C : ℂ → MvPolynomialPolynomialConstBallData ℂ g} {r : ℝ} (hr : 0 < r) (hc : ∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r))
    (hC : ∀ s ∈ ball (0 : ℂ) r, (C s).cardLeDistBound = (C 0).cardLeDistBound ∧ (C s).IsAdmissibleImpl) (a : Fin k → ℂ) :
    ∃ u : ℂ → ComputableIrreducibleCondition k d, AnalyticAt ℂ u 0 ∧ (∀ s ∈ ball (0 : ℂ) r, ShiftCondition_2 (C s) a 0 (u s)) ∧
      ∀ s₀ ∈ ball (0 : ℂ) r, (orderEqLeadingCoeff (u s₀).2).Separable → ∀ᶠ s in 𝓝[≠] (0 : ℂ), (orderEqLeadingCoeff (u s).2).Separable := by
  let S : Subalgebra ℂ (ℂ → ℂ) :=
    { carrier := {F | DifferentiableOn ℂ F (ball 0 r)}
      mul_mem' := fun h h' => DifferentiableOn.mul h h'
      add_mem' := fun h h' => DifferentiableOn.add h h'
      algebraMap_mem' := fun c => differentiableOn_const c }
  obtain ⟨u, h₁, h₂, h₃, h₄⟩ := pf.existsElimInrSubring (O := ball (0 : ℂ) r) ⟨0, mem_ball_self hr⟩ S
    (fun F hF F' h => DifferentiableOn.congr hF fun s hs => (h hs).symm) (G := (C 0).cardLeDistBound) (C := C)
    (a := fun _ => a) (a' := fun _ => 0) hk hg hd (fun s hs => (hC s hs).symm) hc
    (fun j => differentiableOn_const (a j)) fun _ => differentiableOn_const 0
  have han : ∀ F ∈ S, AnalyticOnNhd ℂ F (ball 0 r) := fun F hF => DifferentiableOn.analyticOnNhd hF isOpen_ball
  refine ⟨u, ?_, h₄, fun s₀ hs₀ hsep => ?_⟩
  · exact AnalyticAt.prod (f := fun s => (u s).1) (g := fun s => (u s).2)
      (analyticAt_pi_iff.2 fun i => han _ (h₁ i) 0 (mem_ball_self hr))
      (analyticAt_pi_iff.2 fun i => han _ (h₂ i) 0 (mem_ball_self hr))
  · by_contra hno
    have hfr : ∃ᶠ s in 𝓝[≠] (0 : ℂ), (orderEqLeadingCoeff (u s).2).discr = 0 :=
      (not_eventually.1 hno).mono fun s hs => by simpa [separableIffDiscr] using hs
    exact (separableIffDiscr _).1 hsep ((han _ h₃).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball 0 r).isPreconnected (mem_ball_self hr) hfr hs₀)

theorem analyticAtNeSeparable (cl : CardInjectiveSupportMonomialPrimes) (existsCastSubmatrix : IsAdmissibleSubalgebraCondition) (pf : SubalgebraIsAdmissibleCondition) (sp : EvenLatticeCondition) (isUnitComap : IsCompactIndLinearIndependentYData)
    (hg : 2 * g + 2 ≤ k) (hd : d + 1 = 2 * g + k) {C : ℂ → MvPolynomialPolynomialConstBallData ℂ g} {r : ℝ} (hr : 0 < r)
    (hc : ∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r))
    (hC : ∀ s ∈ ball (0 : ℂ) r, (C s).cardLeDistBound = (C 0).cardLeDistBound ∧ (C s).IsAdmissibleImpl) (hb : ¬ (C 0).notInPrime) {s₀ : ℂ}
    (hs₀ : s₀ ∈ ball (0 : ℂ) r) {α : Fin k → ℂ} {α' : Fin (k + 1) → ℂ} {v : ComputableIrreducibleCondition k d} (hvImpl : ShiftCondition_2 (C s₀) α α' v)
    (hsep : (orderEqLeadingCoeff v.2).Separable) : ∃ (a : Fin k → ℂ) (u : ℂ → ComputableIrreducibleCondition k d), AnalyticAt ℂ u 0 ∧ ¬ ComputableIrreducibleCondition.TopologicalSpaceCondition u ∧
      (∀ s ∈ ball (0 : ℂ) r, ShiftCondition_2 (C s) a 0 (u s)) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), (orderEqLeadingCoeff (u s).2).Separable := by
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have h₀ := (hC 0 (mem_ball_self hr)).2
  obtain ⟨B, -, hB, -⟩ := (existsCastSubmatrix.2 _ g (existsCastSubmatrix.1 g _ h₀)).2.2.2
  obtain ⟨Q₂, hQ₂, hinj⟩ := sp g k (C 0) B h₀ hB hg
  obtain ⟨Q₁, hQ₁⟩ := separableIffMvPolynomial cl pf (hC s₀ hs₀).2 hk hg' hd
  have hNeInProof : Q₁ ≠ 0 := by
    rintro rfl
    exact (hQ₁ α α' v hvImpl).1 hsep (map_zero _)
  obtain ⟨a, ha⟩ : ∃ a, MvPolynomial.eval a (Q₁ * Q₂) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero hNeInProof hQ₂ (MvPolynomial.funext fun a => by rw [h a, map_zero])
  rw [map_mul, mul_ne_zero_iff] at ha
  obtain ⟨u, hu, hplImpl, hs⟩ := existsAnalyticAtBall pf hk hg' hd hr hc hC a
  refine ⟨a, u, hu, fun hcusp => hb ?_, hplImpl, hs s₀ hs₀ ((hQ₁ a 0 _ (hplImpl s₀ hs₀)).2 ha.1)⟩
  refine isUnitComap g k d C a u B hk hg' hd ⟨r, hr, hc, fun s hs => ⟨(hC s hs).1, (hC s hs).2, fun φ f hφ hf => ?_⟩⟩ hB
    (fun φ hφ => hinj a φ ha.2 hφ) hcusp
  exact hplImpl s hs φ f hφ (hf.trans (shiftEqA _ _).symm)

end Arithmetic.MilnorWood.PointedCurveAlgebra

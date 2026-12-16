module
public import P.EffectiveVojtaInequality.RestrictionOfScalars.ArithmeticCondition

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
namespace SupportSumMonomialCoeffMemRestrictTheory

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem evalIdentity_5 {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z z' : Pt p ι S)
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [ev, aeval_X]
  exact h v.1.1 v.1.2 v.2

theorem wittVectorIdentity_46 {ι S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S'] (n : ℕ)
    (ψ : S →ₐ[K] S') (z : Pt p ι S) :
    ψ.comp (ev K (fun _ : ι => n) z) = ev K (fun _ : ι => n) (fun l => WittVector.map ψ.toRingHom (z l)) := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [ev, AlgHom.comp_apply, aeval_X, WittVector.map_coeff]
  rfl

theorem submoduleDepMembership_17 (lKCondition : PrimeWittVectorCondition_23) (κ : Type) (d n k : ℕ) (e : Fin d → Fin d → WittVector p K)
    {P : idealMvPowerSeries K (fun _ : κ × Fin d => n)}
    (hP : P ∈ submoduleDep_3 p (fun _ : κ × Fin d => n) K 1 1 ⊓ submoduleDep p (fun _ : κ × Fin d => n) K 1 k) :
    wittVectorAevalIdentity_2 p K κ d n e P ∈ submoduleDep_3 p (fun _ : κ × Fin d => n) K 1 1 ⊓ submoduleDep p (fun _ : κ × Fin d => n) K 1 k := by
  rw [Submodule.mem_inf] at hP
  obtain ⟨h1, h2⟩ := hP
  rw [submoduleDep_3, mem_restrictSupport_iff] at h1
  rw [submoduleDep, mem_restrictSupport_iff] at h2
  rw [← P.support_sum_monomial_coeff, map_sum]
  refine Submodule.sum_mem _ (fun a ha => ?_)
  have hm : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hd : wittVectorAevalIdentity_2 p K κ d n e (monomial a 1) ∈
      submoduleDep_2 p (fun _ : κ × Fin d => n) K 1 (asIdealEqP p (1 : κ × Fin d → ℝ) a) :=
    lKCondition p K κ d n e (fun _ => 1) a
  rw [submoduleDep_2, mem_restrictSupport_iff] at hd
  have ha1Impl : 1 ≤ asIdealEqP p (1 : κ × Fin d → ℝ) a := h1 ha
  have ha2Impl : asIdealEqP p (1 : κ × Fin d → ℝ) a ≤ k := h2 ha
  rw [Submodule.mem_inf, submoduleDep_3, submoduleDep, mem_restrictSupport_iff, mem_restrictSupport_iff]
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have hb' : asIdealEqP p (1 : κ × Fin d → ℝ) b = asIdealEqP p (1 : κ × Fin d → ℝ) a := hd hb
    show 1 ≤ asIdealEqP p (1 : κ × Fin d → ℝ) b
    rw [hb']
    exact ha1Impl
  · have hb' : asIdealEqP p (1 : κ × Fin d → ℝ) b = asIdealEqP p (1 : κ × Fin d → ℝ) a := hd hb
    show asIdealEqP p (1 : κ × Fin d → ℝ) b ≤ k
    rw [hb']
    exact ha2Impl

end SupportSumMonomialCoeffMemRestrictTheory

open SupportSumMonomialCoeffMemRestrictTheory in
theorem algHomToLinearMapApply (lKCondition : PrimeWittVectorCondition_23) (hVolumeBound : PrimeWittVectorCondition_25) : PrimeWittVectorCondition_33 := by
  intro p _ K _ ν κ d n k ψ e r r' h
  rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
  refine ⟨wittVectorAevalIdentity_2 p K κ d n e P, SupportSumMonomialCoeffMemRestrictTheory.submoduleDepMembership_17 lKCondition κ d n k e hP, ?_⟩
  have h1 := hVolumeBound p K κ d n e (idealMvPowerSeries K (fun _ : ν => n)) r'
  have h2 := SupportSumMonomialCoeffMemRestrictTheory.wittVectorIdentity_46 (K := K) n ψ r
  simp only [AlgHom.toLinearMap_apply]
  calc ev K (fun _ : κ × Fin d => n) r' (wittVectorAevalIdentity_2 p K κ d n e P)
      = ((ev K (fun _ : κ × Fin d => n) r').comp (wittVectorAevalIdentity_2 p K κ d n e)) P := rfl
    _ = ev K (fun _ : κ × Fin d => n) (fun l => WittVector.map ψ.toRingHom (r l)) P := by
        rw [h1]
        congr 1
        apply SupportSumMonomialCoeffMemRestrictTheory.evalIdentity_5
        intro l j hj
        rw [MvPolynomial.algebraMap_eq]
        exact (h l.1 l.2 j hj).symm
    _ = (ψ.comp (ev K (fun _ : κ × Fin d => n) r)) P := by rw [h2]
    _ = ψ (ev K (fun _ : κ × Fin d => n) r P) := rfl

end Arithmetic

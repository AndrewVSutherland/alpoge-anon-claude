import P.ShafarevichVarieties.HypersurfaceFiniteness.FramesData
import P.ShafarevichVarieties.HypersurfaceFiniteness.DifferentiableOnAevalTowerC

set_option autoImplicit false
namespace ProjectiveVarieties
open MvPolynomial Arithmetic Arithmetic.Hyperbolic

theorem subringFieldMap : SubmonoidCondition_3 → PtsDetIdentityCondition → IdealAddSubmonoidCondition := by
  intro evalEqFderiv subringInProof_22 N P u y B k pr hUNotMemP differentiableAtGtTop grImpl
  obtain ⟨K, _, _, π, mvPolynomialIff, fr⟩ := sourceInProof_5.field P pr
  obtain ⟨n, ξ, hIsTranscendenceBasisEqBy_2⟩ := sourceInProof_5.valuationEqOne_4 fr
  obtain ⟨x, x0, x1, x2Impl⟩ := sourceInProof_5.cardIdentity fr
  obtain ⟨t, Δ, Z, ⟨hd, ⟨Q, hQ, -, natDegreeBound⟩, -⟩, hS⟩ := evalEqFderiv ℂ K (Option (Fin N)) n ξ (fun o => o.elim (π u)⁻¹ fun i => π (X i))
    ⟨⟨N, x, x0, x1, x2Impl⟩⟩ hIsTranscendenceBasisEqBy_2
  choose S hS using hS
  have hd' : Δ = Z.metricStrictBound := (hd.trans (map_id Δ)).symm
  have hQ' : Q = Z.eqn := (hQ.trans (Polynomial.ext fun i => (Polynomial.coeff_map _ i).trans (map_id _))).symm
  subst hd' hQ'
  obtain ⟨h, h1, h2, h3⟩ := sourceInProof_5.sMemEval fr (W := Z.pts) (Ω := {x | (∀ f ∈ P, eval x f = 0) ∧ eval x u ≠ 0}) Z.monic ((map_ne_zero_iff _ hIsTranscendenceBasisEqBy_2.1).2 Z.powNeZero_2) natDegreeBound
    (fun z => hUNotMemP ((mvPolynomialIff u).1 z)) (fun i => hS (some i)) (hS none) (fun _ => Iff.rfl) (fun x a b => ⟨fun f m => a f ((mvPolynomialIff f).2 m), b⟩) differentiableAtGtTop
    fun x m => grImpl x m.1 m.2
  obtain ⟨e, he⟩ := subringInProof_22 n Z
  obtain ⟨F, -, hF⟩ := he h (fun U σ s => h1 U σ s.2.1 s.2.2) h2
  obtain ⟨f, g, g0Impl, H⟩ := h3 F e hF
  exact ⟨f, g, fun m => g0Impl ((mvPolynomialIff g).2 m), fun z hz => H z fun f a => hz f ((mvPolynomialIff f).1 a)⟩

end ProjectiveVarieties

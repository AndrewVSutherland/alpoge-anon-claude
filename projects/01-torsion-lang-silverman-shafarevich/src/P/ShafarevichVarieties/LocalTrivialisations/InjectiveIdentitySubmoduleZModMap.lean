import P.ShafarevichVarieties.LocalTrivialisations.SubmoduleSourceData
import P.ShafarevichVarieties.ProjectiveImmersions.V1InnerSelfEqNormSqToK

noncomputable section

open MvPolynomial Filter Topology Metric UniformSpace
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge

namespace ProjectiveVarieties.Hodge
open hMap_78

theorem injectiveIdentitySubmoduleZModMap : SubmonoidConditionSourceData → ProjectiveVarietiesMatrixCondition_2 → ProjectiveVarietiesCondition_57 := by
  intro w tg n N d a J _ θ ha hθ
  have of := w.OfFunCondition
  have hg := w.C1
  have injectiveIdentity := w.fEqFinrank
  have polynomialMvPolynomial_3 := w.submoduleZMod_5
  have tg := fun k => tg n N d a J θ ha hθ k
  obtain ⟨m, 𝒢, Z, Y, ε, Γ, π, Ω, K, h⟩ := hθ
  have h := fun {k : ℕ} {U : Set (E k)} {G} (F : ProjectiveVarieties.AddSubmonoidIsOpenIsOpenAnalyticOn n d a 0 U G) t (ht : t ∈ U) => h (G t) (by
    obtain ⟨Z', ε', p⟩ := w.aLeCard n N _ d a 0 J _ _ F t ht
    obtain ⟨e, γ, -, c⟩ := F.canonical
    obtain ⟨Γ', q, -⟩ := w.hMap_4 n N d a e J _ Z' ε' (γ t) ha p (c t ht)
    exact ⟨Z', ε', Γ', p, q⟩)
  have pj : ∀ {k : ℕ} {U : Set (E k)} {G}, ProjectiveVarieties.AddSubmonoidIsOpenIsOpenAnalyticOn n d a 0 U G → ∀ t ∈ U, AddSubmonoidFormIsHomogeneousData d (G t) (Z (G t)) (ε (G t)) :=
    fun F t ht => (h F t ht).1
  have up := fun {k : ℕ} {U : Set (E k)} {G} (F : ProjectiveVarieties.AddSubmonoidIsOpenIsOpenAnalyticOn n d a 0 U G) t (ht : t ∈ U) =>
    (w.IsOpenConvexCondition n a _ _ _ _ _ (h F t ht).2.1).2.2.2.2.1
  have key : ∀ {k : ℕ} {U : Set (E k)} {G}, ProjectiveVarieties.AddSubmonoidIsOpenIsOpenAnalyticOn n d a 0 U G → ∀ t ∈ U, ∀ v, ∃ μ, IsHomogeneousEtaleCoordinates d (G t) (elimGt d G t v) (ε (G t)) μ ∧
      ModelCondition_2 (μ ∘ π (G t)) ∧ ∃ β : Fin (K (G t)).finrankLeMinpoly → Completion (K (G t)).S, (K (G t)).P.OrthonormalCondition β ∧
        ‖polynomialMvPolynomial d θ G t v‖ = (√((K (G t)).finrankLeMinpoly : ℝ))⁻¹ * ‖inlIdentity (matrixInProof_100 β ((K (G t)).flipCondition (μ ∘ π (G t))))‖ := fun {k U G} F t ht v => by
    obtain ⟨μ, hμ⟩ := (polynomialMvPolynomial_3.2 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F (pj F) t ht v).1
    obtain ⟨β, ι, f, e⟩ := (h F t ht).2.2 _ rfl
    refine ⟨μ, hμ, (up F t ht μ).1 ((polynomialMvPolynomial_3.1 n N d J _ _ _ _ (pj F t ht)).2.2 μ hμ).1, β, f, ?_⟩
    rw [polynomialMvPolynomial, e _ μ hμ, norm_smul, ι.norm_map, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨4 / ((n : ℝ) + 1) ^ 2, by positivity, fun k U G F v w s hs => ?_, fun k U G F y hy p v => ?_,
    fun k U G G' g F F' g1 g2 y hy v => ?_, ?_⟩
  · obtain ⟨r, O, θ', 𝓗, o, H, e⟩ := tg k U G F s hs
    exact ((continuousAt_const.mul (((hg _ n r O θ' 𝓗 H).2 s o).1 v w)).congr
      (eventually_of_mem (H.isOpen.mem_nhds o) fun t ht => (e t ht v w).symm)).continuousWithinAt
  · obtain ⟨r, O, θ', 𝓗, o, H, e⟩ := tg k U G F y hy
    have e1 : ∀ t ∈ O, integralIdentity d θ G t = (r : ℝ)⁻¹ ^ k * matrixGram fun i => inlIdentity (θ' t (Pi.single i 1)) := fun t ht => valuationLtOne fun i j => e t ht _ _
    have analyticAtGtPolynomial : AnalyticAt ℂ (fun s : ℂ => y + s • v) 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have e2 : deriv (fun s : ℂ => y + s • v) 0 = v := (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y).deriv.trans (one_smul _ _)
    have e3Impl : y + (0 : ℂ) • v = y := by rw [zero_smul, add_zero]
    rw [e1 y o] at p
    have p1 := (mul_pos_iff.1 p).resolve_right fun u => u.1.not_ge (by positivity)
    have := injectiveIdentity _ n r O θ' 𝓗 H k (fun s : ℂ => y + s • v) (fun i _ => Pi.single i 1) 0 analyticAtGtPolynomial
    simp only [e2, e3Impl] at this
    rw [detIdentity (e y o v v)]
    refine submoduleEqTop ((this o (fun _ => analyticAt_const) p1.2).2 ?_) p1.1
      ((analyticAtGtPolynomial.continuousAt.eventually (H.isOpen.mem_nhds (show y + (0 : ℂ) • v ∈ O by rwa [e3Impl]))).mono fun t ht => e1 _ ht)
    rw [pi_eq_sum_univ' v, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · obtain ⟨μ, v1, -, β, f, e⟩ := key F y hy v
    obtain ⟨μ', v1', k', β', f', e'⟩ := key F' y hy v
    obtain ⟨Φ, μ₀, b1Impl, b2Impl, b3Impl, b4Impl⟩ := w.hMap_33 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F (pj F) G' g y v _ _ μ μ'
      F' g1 g2 hy (pj F' y hy) v1 v1'
    have comapIffValuation := (h F y hy).2.1
    have hMulEqMulAssoc_2 := (h F' y hy).2.1
    obtain ⟨Ψ, hΨ⟩ := w.InlIdentityReprCondition n a _ _ _ _ _ comapIffValuation _ _ _ _ _ Φ hMulEqMulAssoc_2 ((w.hMap_35 n a _ _ _ _ Φ hMulEqMulAssoc_2.inrGt_2 comapIffValuation.inrGt_2).1 b1Impl)
    obtain ⟨l1, l2Impl, expLeNorm⟩ := w.IdealMvPolynomialCondition_2 n a _ _ _ _ _ comapIffValuation _ _ _ _ _ Φ Ψ hMulEqMulAssoc_2 hΨ
    have expLeNorm := expLeNorm μ μ₀ b3Impl
    have b4Impl : ModelCondition_3 (μ₀ ∘ π (G' y) - μ' ∘ π (G' y)) := (up F' y hy (μ₀ - μ')).2.1 b4Impl
    obtain ⟨c1, c2⟩ := w.OfFunCondition_2 n _ 𝒢 _ (K (G y)) _ (K (G' y)) Ψ (l1 b1Impl) (l2Impl b2Impl)
    rw [e, e', c2 _ _ β β' f f' _ _ expLeNorm, (of n _ 𝒢 _ (K (G' y)) _ β' f' _ _
      (fun x => (expLeNorm x).elim fun _ u => u.elim fun W u => ⟨_, W, u.2⟩) k').2.1 b4Impl]
    exact congrArg (fun r : ℕ => (√(r : ℝ))⁻¹ * _) c1.symm
  · obtain ⟨B, e, constantZeroImpl, hB⟩ := w.hMap_43 n N d
    refine ⟨n * B, e, 2, fun k U G F y hy v R ρ R1Impl ackBound_4 h1 h2 => ?_⟩
    have intermediateFieldFrame : 0 ≤ R := zero_le_one.trans R1Impl
    rcases ackBound_4.eq_or_lt with rfl | realInProof_37
    · rw [zero_pow two_ne_zero, mul_zero]
      positivity
    obtain ⟨μ, v1, k1Impl, β, f, e⟩ := key F y hy v
    rw [← le_div_iff₀ (by positivity), e, mul_assoc, mul_div_assoc]
    refine rtImpl (Nat.cast_nonneg _) (by positivity) ((of n _ 𝒢 _ (K (G y)) _ β f _ _ k1Impl k1Impl).2.2 _ (by positivity) fun x u => ?_)
    rw [(h F y hy).2.1.g]
    exact hB J _ _ _ _ μ R ρ (pj F y hy) v1 R1Impl realInProof_37 h1 h2 _ u

end ProjectiveVarieties.Hodge

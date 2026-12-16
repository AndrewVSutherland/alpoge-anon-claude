import P.ShafarevichVarieties.ProjectiveImmersions.SourceFderiv

noncomputable section

open MvPolynomial Filter Topology Metric UniformSpace
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge

namespace ProjectiveVarieties.Hodge

namespace hMap_78
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem valuationLtOne {p r : ℕ} {x : Fin p → V} {y : Fin p → W} (h : ∀ i j, ⟪x i, x j⟫_ℂ = (r : ℂ)⁻¹ * ⟪y i, y j⟫_ℂ) :
    matrixGram x = (r : ℝ)⁻¹ ^ p * matrixGram y := by
  have e : Matrix.gram ℂ x = (r : ℂ)⁻¹ • Matrix.gram ℂ y := Matrix.ext h
  rw [matrixGram, e, det_smul, Fintype.card_fin, matrixGram, ← Complex.re_ofReal_mul]
  push_cast
  rfl

theorem detIdentity {r : ℕ} {x : V} {y : W} (h : ⟪x, x⟫_ℂ = (r : ℂ)⁻¹ * ⟪y, y⟫_ℂ) : ‖x‖ ^ 2 = ‖y‖ ^ 2 / r := by
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  refine Complex.ofReal_injective ?_
  push_cast
  exact h.trans (div_eq_inv_mul _ _).symm

theorem submoduleEqTop {Ψ toAffinePoint_50 : ℂ → ℝ} {t₀ : ℂ} {κ l : ℝ} (h : AnalyticAtExpCondition Ψ t₀ κ) (p : 0 < l) (e : ∀ᶠ t in 𝓝 t₀, toAffinePoint_50 t = l * Ψ t) :
    AnalyticAtExpCondition toAffinePoint_50 t₀ κ := by
  obtain ⟨g, C, a, b, c⟩ := h
  refine ⟨fun t => (Real.log l : ℂ) + g t, C, analyticAt_const.add a, ?_, (c.and e).mono fun t u => ?_⟩
  · rw [Complex.add_re, Complex.ofReal_re, Real.exp_add, Real.exp_log p, b, e.self_of_nhds]
  · rw [Complex.add_re, Complex.ofReal_re, add_assoc, add_sub_assoc, Real.exp_add, Real.exp_log p, u.2]
    exact mul_le_mul_of_nonneg_left u.1 p.le

theorem rtImpl {r x y : ℝ} (p : 0 ≤ r) (q : 0 ≤ y) (h : x ^ 2 ≤ r * y ^ 2) : (√r)⁻¹ * x ≤ y :=
  inv_mul_le_of_le_mul₀ (Real.sqrt_nonneg r) q ((abs_le_of_sq_le_sq' (by rwa [mul_pow, Real.sq_sqrt p]) (by positivity)).2)
end hMap_78
open hMap_78

theorem injectiveIdentityProjectiveMap : CompletionMatrixCondition → SubmonoidModelCondition_2 → GeneralPositionContinuousAtCondition → AnalyticAtMatrixGramCondition → AddSubmonoidProjectiveVarieties_2 → AddSubmonoidIsHomogeneousCondition → AddSubmonoidProjectiveVarieties_4 → AddSubmonoidCoeffCondition_2 → ProjectiveVarietiesMatrixCondition → ProjectiveVarietiesCondition_30 := by
  intro of sumMemMulCommMem hg injectiveIdentity valuationLtOne_3 polynomialMvPolynomial_3 lieLeNorm vb tg n N d J _ θ hθ a b
  have tg := fun k => tg n N d J θ hθ k a b
  obtain ⟨m, Γ, Z, ε, K, h⟩ := hθ
  have pj : ∀ {k : ℕ} {U : Set (E k)} {G}, ProjectiveVarieties.AddSubmonoidIsOpenIsOpenAnalyticOn n d a b U G → ∀ t ∈ U, AddSubmonoidFormIsHomogeneousData d (G t) (Z (G t)) (ε (G t)) := fun F t ht =>
    (h _ (valuationLtOne_3 n N _ d a b J _ _ F t ht)).1
  have key : ∀ {k : ℕ} {U : Set (E k)} {G}, ProjectiveVarieties.AddSubmonoidIsOpenIsOpenAnalyticOn n d a b U G → ∀ t ∈ U, ∀ v, ∃ μ, IsHomogeneousEtaleCoordinates d (G t) (elimGt d G t v) (ε (G t)) μ ∧ ModelCondition_2 μ ∧
      ∃ β : Fin (K (G t)).finrankLeMinpoly → Completion (K (G t)).S, (K (G t)).P.OrthonormalCondition β ∧
        ‖polynomialMvPolynomial d θ G t v‖ = (√((K (G t)).finrankLeMinpoly : ℝ))⁻¹ * ‖inlIdentity (matrixInProof_100 β ((K (G t)).flipCondition μ))‖ := fun {k U G} F t ht v => by
    obtain ⟨μ, hμ⟩ := (polynomialMvPolynomial_3.2 n N k d a b J U G (fun t => Z (G t)) (fun t => ε (G t)) F (pj F) t ht v).1
    obtain ⟨β, ι, f, e⟩ := (h _ (valuationLtOne_3 n N _ d a b J _ _ F t ht)).2 _ rfl
    refine ⟨μ, hμ, ((polynomialMvPolynomial_3.1 n N d J _ _ _ _ (pj F t ht)).2.2 μ hμ).1, β, f, ?_⟩
    rw [polynomialMvPolynomial, e _ μ hμ, norm_smul, ι.norm_map, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨4 / ((n : ℝ) + 1) ^ 2, by positivity, fun k U G F v w s hs => ?_, fun k U G F y hy p v => ?_, fun k U G G' g F F' g1 g2 y hy v => ?_, ?_⟩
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
    obtain ⟨Φ, μ₀, b1Impl, b2Impl, b3Impl, b4Impl⟩ := lieLeNorm n N k d a b J U G (fun t => Z (G t)) (fun t => ε (G t)) F (pj F) G' g y v _ _ μ μ' F' g1 g2 hy (pj F' y hy) v1 v1'
    obtain ⟨c1, c2⟩ := sumMemMulCommMem n _ Γ _ (K (G y)) _ (K (G' y)) Φ b1Impl b2Impl
    rw [e, e', c2 _ _ β β' f f' μ μ₀ b3Impl, (of n _ Γ _ (K (G' y)) _ β' f' μ₀ μ' (fun x => (b3Impl x).elim fun _ u => u.elim fun W u => ⟨_, W, u.2⟩) k').2.1 b4Impl]
    exact congrArg (fun r : ℕ => (√(r : ℝ))⁻¹ * _) c1.symm
  · obtain ⟨B, e, constantZeroImpl, hB⟩ := vb n N d
    refine ⟨n * B, e, 2, fun k U G F y hy v R ρ R1Impl ackBound_4 h1 h2 => ?_⟩
    have intermediateFieldFrame : 0 ≤ R := zero_le_one.trans R1Impl
    rcases ackBound_4.eq_or_lt with rfl | realInProof_37
    · rw [zero_pow two_ne_zero, mul_zero]
      positivity
    obtain ⟨μ, v1, k1Impl, β, f, e⟩ := key F y hy v
    rw [← le_div_iff₀ (by positivity), e, mul_assoc, mul_div_assoc]
    exact rtImpl (Nat.cast_nonneg _) (by positivity) ((of n _ Γ _ (K (G y)) _ β f μ μ k1Impl k1Impl).2.2 _ (by positivity) (hB J _ _ _ _ μ R ρ (pj F y hy) v1 R1Impl realInProof_37 h1 h2))

end ProjectiveVarieties.Hodge

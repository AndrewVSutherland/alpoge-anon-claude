module
public import P.SerreUniformityBounds.WeierstrassPFunction.DerivEqZero2

@[expose] public section

namespace Corollaries

open PowerSeries Complex Filter Topology

private lemma derivIdentity_12 {f g : ℂ → ℂ} {z : ℂ} (hg : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ g w)
    (hf : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ f (g w)) :
    deriv (f ∘ g) z = deriv f (g z) * deriv g z ∧
    deriv (deriv (f ∘ g)) z =
      deriv (deriv f) (g z) * deriv g z ^ 2 + deriv f (g z) * deriv (deriv g) z ∧
    deriv (deriv (deriv (f ∘ g))) z =
      deriv (deriv (deriv f)) (g z) * deriv g z ^ 3 +
        3 * deriv (deriv f) (g z) * deriv g z * deriv (deriv g) z +
        deriv f (g z) * deriv (deriv (deriv g)) z := by
  have hfg := hg.and hf
  have h1 : deriv (f ∘ g) =ᶠ[𝓝 z] fun w ↦ deriv f (g w) * deriv g w := by
    filter_upwards [hfg] with w hw
    exact deriv_comp w hw.2.differentiableAt hw.1.differentiableAt
  have h2 : deriv (fun w ↦ deriv f (g w) * deriv g w) =ᶠ[𝓝 z] fun w ↦
      deriv (deriv f) (g w) * deriv g w ^ 2 + deriv f (g w) * deriv (deriv g) w := by
    filter_upwards [hfg] with w hw
    have e1 : HasDerivAt (fun w ↦ deriv f (g w)) (deriv (deriv f) (g w) * deriv g w) w :=
      hw.2.deriv.differentiableAt.hasDerivAt.comp w hw.1.differentiableAt.hasDerivAt
    have e2 : HasDerivAt (deriv g) (deriv (deriv g) w) w := hw.1.deriv.differentiableAt.hasDerivAt
    have e3Impl : HasDerivAt (fun w ↦ deriv f (g w) * deriv g w)
        (deriv (deriv f) (g w) * deriv g w ^ 2 + deriv f (g w) * deriv (deriv g) w) w := by
      convert e1.mul e2 using 1
      ring
    exact e3Impl.deriv
  have h3 : deriv (fun w ↦ deriv (deriv f) (g w) * deriv g w ^ 2 +
      deriv f (g w) * deriv (deriv g) w) z =
      deriv (deriv (deriv f)) (g z) * deriv g z ^ 3 +
        3 * deriv (deriv f) (g z) * deriv g z * deriv (deriv g) z +
        deriv f (g z) * deriv (deriv (deriv g)) z := by
    obtain ⟨hgzImpl, hfz⟩ := hfg.self_of_nhds
    have a1 : HasDerivAt (fun w ↦ deriv (deriv f) (g w))
        (deriv (deriv (deriv f)) (g z) * deriv g z) z :=
      hfz.deriv.deriv.differentiableAt.hasDerivAt.comp z hgzImpl.differentiableAt.hasDerivAt
    have a2 : HasDerivAt (fun w ↦ deriv f (g w)) (deriv (deriv f) (g z) * deriv g z) z :=
      hfz.deriv.differentiableAt.hasDerivAt.comp z hgzImpl.differentiableAt.hasDerivAt
    have a3 : HasDerivAt (deriv g) (deriv (deriv g) z) z := hgzImpl.deriv.differentiableAt.hasDerivAt
    have a4Impl : HasDerivAt (deriv (deriv g)) (deriv (deriv (deriv g)) z) z :=
      hgzImpl.deriv.deriv.differentiableAt.hasDerivAt
    have ackBound_2 : HasDerivAt (fun w ↦ deriv (deriv f) (g w) * deriv g w ^ 2 +
        deriv f (g w) * deriv (deriv g) w)
        (deriv (deriv (deriv f)) (g z) * deriv g z ^ 3 +
          3 * deriv (deriv f) (g z) * deriv g z * deriv (deriv g) z +
          deriv f (g z) * deriv (deriv (deriv g)) z) z := by
      convert (a1.mul (a3.pow 2)).add (a2.mul a4Impl) using 1
      simp only [Pi.pow_apply]
      push_cast
      ring
    exact ackBound_2.deriv
  exact ⟨h1.eq_of_nhds, h1.deriv_eq.trans h2.eq_of_nhds, (h1.deriv.trans h2).deriv_eq.trans h3⟩

private lemma derivEqZero_8 {a b c d : ℤ} {z : ℂ} (hz : (c : ℂ) * z + d ≠ 0) :
    2 * deriv (corollariesInProof_18 a b c d) z * deriv (deriv (deriv (corollariesInProof_18 a b c d))) z -
      3 * deriv (deriv (corollariesInProof_18 a b c d)) z ^ 2 = 0 := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ = (a : ℂ) * d - b * c := ⟨_, rfl⟩
  have ev : ∀ᶠ w in 𝓝 z, (c : ℂ) * w + d ≠ 0 :=
    (by fun_prop : ContinuousAt (fun w : ℂ ↦ (c : ℂ) * w + d) z).eventually_ne hz
  have hl : ∀ w : ℂ, HasDerivAt (fun w : ℂ ↦ (c : ℂ) * w + d) c w := fun w ↦ by
    simpa using ((hasDerivAt_id' w).const_mul (c : ℂ)).add_const (d : ℂ)
  have h1 : ∀ w : ℂ, (c : ℂ) * w + d ≠ 0 →
      HasDerivAt (corollariesInProof_18 a b c d) (δ / ((c : ℂ) * w + d) ^ 2) w := fun w hw ↦ by
    have ha : HasDerivAt (fun w : ℂ ↦ (a : ℂ) * w + b) a w := by
      simpa using ((hasDerivAt_id' w).const_mul (a : ℂ)).add_const (b : ℂ)
    have := ha.div (hl w) hw
    convert this using 1
    · funext τ
      rfl
    · rw [hδ]
      ring
  have h2 : ∀ w : ℂ, (c : ℂ) * w + d ≠ 0 →
      HasDerivAt (fun w : ℂ ↦ δ / ((c : ℂ) * w + d) ^ 2)
        (-2 * c * δ / ((c : ℂ) * w + d) ^ 3) w := fun w hw ↦ by
    have := (hasDerivAt_const w δ).div ((hl w).pow 2) (pow_ne_zero 2 hw)
    convert this using 1
    simp only [Pi.pow_apply]
    field_simp
    push_cast
    ring
  have h3 : ∀ w : ℂ, (c : ℂ) * w + d ≠ 0 →
      HasDerivAt (fun w : ℂ ↦ -2 * c * δ / ((c : ℂ) * w + d) ^ 3)
        (6 * c ^ 2 * δ / ((c : ℂ) * w + d) ^ 4) w := fun w hw ↦ by
    have := (hasDerivAt_const w (-2 * c * δ)).div ((hl w).pow 3) (pow_ne_zero 3 hw)
    convert this using 1
    simp only [Pi.pow_apply]
    field_simp
    push_cast
    ring
  have E1Impl : deriv (corollariesInProof_18 a b c d) =ᶠ[𝓝 z] fun w ↦ δ / ((c : ℂ) * w + d) ^ 2 := by
    filter_upwards [ev] with w hw using (h1 w hw).deriv
  have E2 : deriv (fun w : ℂ ↦ δ / ((c : ℂ) * w + d) ^ 2) =ᶠ[𝓝 z]
      fun w ↦ -2 * c * δ / ((c : ℂ) * w + d) ^ 3 := by
    filter_upwards [ev] with w hw using (h2 w hw).deriv
  rw [E1Impl.eq_of_nhds, E1Impl.deriv_eq, (h2 z hz).deriv, (E1Impl.deriv.trans E2).deriv_eq, (h3 z hz).deriv]
  field_simp
  ring

private lemma normSqIdentity_3 (a b c d : ℤ) (z : ℂ) :
    (corollariesInProof_18 a b c d z).im = ((a : ℝ) * d - b * c) * z.im / Complex.normSq (c * z + d) := by
  simp only [corollariesInProof_18, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.intCast_re, Complex.intCast_im]
  ring

private lemma powEqZero_32 {x y d1 d2 d3 e1 e2 e3Impl m1 prodEqMul maxLeMaxRightMap p1 p2 p3Impl : ℂ}
    (r1 : p1 * d1 = e1 * m1) (r2 : p2 * d1 ^ 2 + p1 * d2 = e2 * m1 ^ 2 + e1 * prodEqMul)
    (addBound : p3Impl * d1 ^ 3 + 3 * p2 * d1 * d2 + p1 * d3 =
      e3Impl * m1 ^ 3 + 3 * e2 * m1 * prodEqMul + e1 * maxLeMaxRightMap)
    (s1 : (2 * d1 * d3 - 3 * d2 ^ 2) * (x ^ 2 * (x - 1728) ^ 2) +
      d1 ^ 4 * (x ^ 2 - 1968 * x + 2654208) = 0)
    (s2 : (2 * e1 * e3Impl - 3 * e2 ^ 2) * (y ^ 2 * (y - 1728) ^ 2) +
      e1 ^ 4 * (y ^ 2 - 1968 * y + 2654208) = 0)
    (submoduleInProof_8 : 2 * m1 * maxLeMaxRightMap - 3 * prodEqMul ^ 2 = 0) (hd : d1 ≠ 0) :
    (2 * p1 * p3Impl - 3 * p2 ^ 2) * (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
      p1 ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) -
      p1 ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2) = 0 := by
  have key : ((2 * p1 * p3Impl - 3 * p2 ^ 2) * (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
      p1 ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) -
      p1 ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2)) * d1 ^ 4 = 0 := by
    linear_combination (m1 ^ 4 * (x ^ 2 * (x - 1728) ^ 2)) * s2 +
      (e1 ^ 2 * (x ^ 2 * (x - 1728) ^ 2) * (y ^ 2 * (y - 1728) ^ 2)) * submoduleInProof_8 -
      (p1 ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * s1 +
      (2 * (x ^ 2 * (x - 1728) ^ 2) * (y ^ 2 * (y - 1728) ^ 2) *
          (p3Impl * d1 ^ 3 + 3 * p2 * d1 * d2 + p1 * d3) +
        (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) *
          ((p1 * d1) ^ 3 + (p1 * d1) ^ 2 * (e1 * m1) + (p1 * d1) * (e1 * m1) ^ 2 +
            (e1 * m1) ^ 3)) * r1 +
      (2 * (x ^ 2 * (x - 1728) ^ 2) * (y ^ 2 * (y - 1728) ^ 2) * (e1 * m1)) * addBound -
      (3 * (x ^ 2 * (x - 1728) ^ 2) * (y ^ 2 * (y - 1728) ^ 2) *
        ((p2 * d1 ^ 2 + p1 * d2) + (e2 * m1 ^ 2 + e1 * prodEqMul))) * r2
  exact (mul_eq_zero.mp key).resolve_right (pow_ne_zero 4 hd)

theorem derivEqZero {j₀ : ℂ} {ψ : ℂ → ℂ} {τ₀ : ℂ} {a b c d : ℤ}
    (isSymmInProof_32 : 0 < τ₀.im) (hdetImpl : 0 < a * d - b * c) (hj : modularFormUpperHalfPlane τ₀ = j₀)
    (hψ : AnalyticAt ℂ ψ 0)
    (hrel : ∀ᶠ τ in 𝓝 τ₀, modularFormUpperHalfPlane (corollariesInProof_18 a b c d τ) = j₀ + ψ (modularFormUpperHalfPlane τ - j₀))
    (hnc : ∀ᶠ τ in 𝓝[≠] τ₀, modularFormUpperHalfPlane τ ≠ j₀) :
    ∀ᶠ s in 𝓝 0, derivInProof j₀ ψ s = 0 := by
  have hLogBound_50 : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hcd : (c : ℂ) * τ₀ + d ≠ 0 := by
    intro h
    have himImpl := congrArg Complex.im h
    have hreImpl := congrArg Complex.re h
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      Complex.add_re, Complex.mul_re, Complex.zero_im, Complex.zero_re] at himImpl hreImpl
    have hc : (c : ℝ) = 0 := by
      have : (c : ℝ) * τ₀.im = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right isSymmInProof_32.ne'
    have hd : (d : ℝ) = 0 := by rw [hc] at hreImpl; linarith
    have hc' : c = 0 := by exact_mod_cast hc
    have hd' : d = 0 := by exact_mod_cast hd
    simp [hc', hd'] at hdetImpl
  have hCorollariesEqBy_3 : 0 < (corollariesInProof_18 a b c d τ₀).im := by
    rw [normSqIdentity_3]
    have hdet' : (0 : ℝ) < (a : ℝ) * d - b * c := by exact_mod_cast hdetImpl
    exact div_pos (mul_pos hdet' isSymmInProof_32) (Complex.normSq_pos.mpr hcd)
  have hCoeffInProof_18 : ∀ w : ℂ, (c : ℂ) * w + d ≠ 0 → AnalyticAt ℂ (corollariesInProof_18 a b c d) w := fun w hw ↦ by
    unfold corollariesInProof_18
    exact (by fun_prop : AnalyticAt ℂ (fun τ : ℂ ↦ (a : ℂ) * τ + b) w).div (by fun_prop) hw
  have hContinuousAtIdentity_9 : ContinuousAt (corollariesInProof_18 a b c d) τ₀ := (hCoeffInProof_18 τ₀ hcd).continuousAt
  have hE1 : ∀ᶠ w in 𝓝 τ₀, 0 < w.im := hLogBound_50.mem_nhds isSymmInProof_32
  have hE2Impl : ∀ᶠ w in 𝓝 τ₀, 0 < (corollariesInProof_18 a b c d w).im := hContinuousAtIdentity_9.eventually (hLogBound_50.mem_nhds hCorollariesEqBy_3)
  have hMap_3 : ∀ᶠ w in 𝓝 τ₀, (c : ℂ) * w + d ≠ 0 :=
    (by fun_prop : ContinuousAt (fun w : ℂ ↦ (c : ℂ) * w + d) τ₀).eventually_ne hcd
  have derivEventuallyEqZeroOrEventually := analyticAtInProof_26 isSymmInProof_32
  have hTendstoEqBy_9 : Tendsto (fun w ↦ modularFormUpperHalfPlane w - j₀) (𝓝 τ₀) (𝓝 0) := by
    have : ContinuousAt (fun w ↦ modularFormUpperHalfPlane w - j₀) τ₀ :=
      derivEventuallyEqZeroOrEventually.continuousAt.sub continuousAt_const
    simpa [hj] using this.tendsto
  have hMap_7 : ∀ᶠ w in 𝓝 τ₀, AnalyticAt ℂ ψ (modularFormUpperHalfPlane w - j₀) :=
    hTendstoEqBy_9.eventually hψ.eventually_analyticAt
  have hd1Impl : ∀ᶠ w in 𝓝[≠] τ₀, deriv modularFormUpperHalfPlane w ≠ 0 := by
    rcases derivEventuallyEqZeroOrEventually.deriv.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (h.and hE1)
      have hconst : ∀ x ∈ Metric.ball τ₀ ε, modularFormUpperHalfPlane x = j₀ := fun x hx ↦ by
        rw [← hj]
        exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball τ₀ ε).isPreconnected
          (fun w hw ↦ (analyticAtInProof_26 (hball w hw).2).differentiableAt
            |>.differentiableWithinAt) (fun w hw ↦ (hball w hw).1) hx (Metric.mem_ball_self hε)
      obtain ⟨x, hx1, hx2⟩ :=
        (hnc.and (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds τ₀ hε))).exists
      exact hx1 (hconst x hx2)
    · exact h
  have hmainImpl : ∀ᶠ τ in 𝓝[≠] τ₀, derivInProof j₀ ψ (modularFormUpperHalfPlane τ - j₀) = 0 := by
    have logHeightLeFinrank := (hE1.and (hE2Impl.and (hMap_3.and (hMap_7.and hrel)))).eventually_nhds
    filter_upwards [nhdsWithin_le_nhds logHeightLeFinrank, hd1Impl] with τ hτ hd
    obtain ⟨hValueNeZero_47, hOneLePowIdentity, hKaehlerDifferentialIdentity, -, hLogBound_67⟩ := hτ.self_of_nhds
    have hgs : ∀ᶠ w in 𝓝 τ, AnalyticAt ℂ (fun w ↦ modularFormUpperHalfPlane w - j₀) w :=
      hτ.mono fun w hw ↦ (analyticAtInProof_26 hw.1).sub analyticAt_const
    have hfsImpl : ∀ᶠ w in 𝓝 τ, AnalyticAt ℂ ψ ((fun w ↦ modularFormUpperHalfPlane w - j₀) w) :=
      hτ.mono fun w hw ↦ hw.2.2.2.1
    have hGLeM : ∀ᶠ w in 𝓝 τ, AnalyticAt ℂ (corollariesInProof_18 a b c d) w :=
      hτ.mono fun w hw ↦ hCoeffInProof_18 w hw.2.2.1
    have hfM : ∀ᶠ w in 𝓝 τ, AnalyticAt ℂ modularFormUpperHalfPlane (corollariesInProof_18 a b c d w) :=
      hτ.mono fun w hw ↦ analyticAtInProof_26 hw.2.1
    obtain ⟨c1, c2, c3Impl⟩ := derivIdentity_12 hgs hfsImpl
    obtain ⟨k1Impl, k2Impl, k3⟩ := derivIdentity_12 hGLeM hfM
    have hsdImpl : deriv (fun w ↦ modularFormUpperHalfPlane w - j₀) = deriv modularFormUpperHalfPlane :=
      funext fun x ↦ deriv_sub_const j₀
    have hD : deriv (fun w ↦ (modularFormUpperHalfPlane ∘ corollariesInProof_18 a b c d) w - j₀) =
        deriv (modularFormUpperHalfPlane ∘ corollariesInProof_18 a b c d) := funext fun x ↦ deriv_sub_const j₀
    have hE : (ψ ∘ fun w ↦ modularFormUpperHalfPlane w - j₀) =ᶠ[𝓝 τ]
        fun w ↦ (modularFormUpperHalfPlane ∘ corollariesInProof_18 a b c d) w - j₀ :=
      hτ.mono fun w hw ↦ by
        simp only [Function.comp_apply, hw.2.2.2.2]
        ring
    have q1Impl := hE.deriv_eq
    have q2Impl := hE.deriv.deriv_eq
    have q3Impl := hE.deriv.deriv.deriv_eq
    rw [hD] at q1Impl q2Impl q3Impl
    rw [hsdImpl] at c1 c2 c3Impl
    have hx : j₀ + (modularFormUpperHalfPlane τ - j₀) = modularFormUpperHalfPlane τ := by ring
    have S1 := derivEqZero_6 hValueNeZero_47
    have S2Impl := derivEqZero_6 hOneLePowIdentity
    have submoduleInProof_8 := derivEqZero_8 (a := a) (b := b) hKaehlerDifferentialIdentity
    unfold derivInProof
    rw [hx, ← hLogBound_67]
    exact powEqZero_32 (c1.symm.trans (q1Impl.trans k1Impl)) (c2.symm.trans (q2Impl.trans k2Impl))
      (c3Impl.symm.trans (q3Impl.trans k3)) S1 S2Impl submoduleInProof_8 hd
  have han : AnalyticAt ℂ (derivInProof j₀ ψ) 0 := by
    have h1 := hψ.deriv
    have h2 := h1.deriv
    have h3 := h2.deriv
    unfold derivInProof
    fun_prop
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact h
  · exfalso
    have ht : Tendsto (fun w ↦ modularFormUpperHalfPlane w - j₀) (𝓝[≠] τ₀) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hTendstoEqBy_9.mono_left nhdsWithin_le_nhds)
        (hnc.mono fun w hw ↦ sub_ne_zero.mpr hw)
    obtain ⟨τ, h1, h2⟩ := ((ht.eventually h).and hmainImpl).exists
    exact h1 h2

end Corollaries

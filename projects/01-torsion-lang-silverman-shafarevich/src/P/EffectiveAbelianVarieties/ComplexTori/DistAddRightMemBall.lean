import P.EffectiveAbelianVarieties.ComplexTori.ClmApplyFderiv
import P.EffectiveAbelianVarieties.ComplexTori.AIdentity

namespace ComplexTori.T

open CategoryTheory AlgebraicGeometry Matrix AlgebraicNumberSetting ThetaCharacteristics.K Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : snocLast} {e : AlgebraicNumbers →+* ℂ} {B : OverSpecGrpGaloisData M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ AllData.Pt B (e.comp (algebraMap M AlgebraicNumbers))} {σ : RingAut ℂ}
namespace ContDiffConstLocallyIntegrableTheory

open Metric

theorem polynomialMvPolynomial_6.congr {f f' : (Fin g → ℂ) → ℝ} {x} (h : polynomialMvPolynomial_6 f x) (k : ∀ᶠ y in 𝓝 x, f' y = f y) :
    polynomialMvPolynomial_6 f' x := h.imp fun _ h => (h.and k).mono fun _ a => ⟨a.1.1, a.2.trans a.1.2⟩

theorem polynomialMvPolynomial_6.add {f f' : (Fin g → ℂ) → ℝ} {x} (h : polynomialMvPolynomial_6 f x) (k : polynomialMvPolynomial_6 f' x) :
    polynomialMvPolynomial_6 (fun y => f y + f' y) x := by
  obtain ⟨F, h⟩ := h
  obtain ⟨G, k⟩ := k
  exact ⟨F + G, (h.and k).mono fun _ a => ⟨a.1.1.add a.2.1, by simp [a.1.2, a.2.2]⟩⟩

theorem addSubgroupInProof_10 (k : PeriodPairMatrixPrimData Λ) : ∃ D : ℝ, ∀ x, ∃ l ∈ Λ, ‖x - l‖ ≤ D := by
  let L := AddSubgroup.toIntSubmodule Λ
  have : DiscreteTopology L := k.1
  have : IsZLattice ℝ L := ⟨k.2⟩
  obtain ⟨D, hD⟩ := (IsZLattice.isCompact_range_of_periodic L (infDist · (Λ : Set (Fin g → ℂ)))
    (continuous_infDist_pt _) fun z w hw => by
      have := infDist_image (Isometry.of_dist_eq fun a b => dist_add_right a b w) (x := z)
        (t := (Λ : Set (Fin g → ℂ)))
      rwa [show (fun a => a + w) '' (Λ : Set (Fin g → ℂ)) = Λ from Set.ext fun y =>
        ⟨fun ⟨a, ha, e⟩ => e ▸ add_mem ha hw, fun hy => ⟨y - w, sub_mem hy hw, sub_add_cancel _ _⟩⟩]
        at this).bddAbove
  refine ⟨D + 1, fun x => ?_⟩
  obtain ⟨l, l1, l2Impl⟩ := (infDist_lt_iff ⟨0, Λ.zero_mem⟩).1 ((hD ⟨x, rfl⟩).trans_lt (lt_add_one D))
  exact ⟨l, l1, (dist_eq_norm x l ▸ l2Impl).le⟩

theorem trans {φ} (h : AddSubgroupIsOpenDifferentiableOn Λ R) (m : AddSubgroupContContinuousOnData Λ R φ) {W q W' q' l z} (a : R W q) (a' : R W' q')
    (hl : l ∈ Λ) (hz : z ∈ W) (hz' : z + l ∈ W') :
    polynomialMvPolynomial_6 (fun y => φ W' q' (y + l) - φ W q y) z := by
  have b := h.mapsToIdentity l hl _ _ a'
  obtain ⟨c, c1, c2⟩ := h.rel _ _ _ _ a b
  obtain ⟨d, d1, d2⟩ := h.rel _ _ _ _ b a
  rw [Set.inter_comm] at d1 d2
  have o := (h.differentiableAtGtTop _ _ a).1.inter (h.differentiableAtGtTop _ _ b).1
  have k : ∀ y ∈ W ∩ (· + l) ⁻¹' W', c y ≠ 0 ∧ φ W' q' (y + l) - φ W q y = Real.log ‖c y‖ :=
    fun y hy => by
      have n := o.mem_nhds hy
      have fr := ((h.differentiableAtGtTop _ _ a).2.2 y hy.1).and_eventually n
      have t1 := (c1.continuousOn.continuousAt n).tendsto
      have e1 : d y * c y = 1 := tendsto_nhds_unique_of_frequently_eq
        ((d1.continuousOn.continuousAt n).tendsto.mul t1) tendsto_const_nhds (fr.mono fun x hx => by
          have := d2 x hx.2
          rw [c2 x hx.2, smul_smul] at this
          exact smul_left_injective ℂ hx.1 (this.symm.trans (one_smul _ _).symm))
      have c0 := right_ne_zero_of_mul_eq_one e1
      have e2 : Real.exp (φ W q y) * ‖c y‖ = Real.exp (φ W' q' (y + l)) :=
        tendsto_nhds_unique_of_frequently_eq
          (((m.cont _ _ a).continuousAt ((h.differentiableAtGtTop _ _ a).1.mem_nhds hy.1)).tendsto.rexp.mul t1.norm)
          (ContinuousAt.comp (f := (· + l)) ((m.cont _ _ a').continuousAt
            ((h.differentiableAtGtTop _ _ a').1.mem_nhds hy.2)) (by fun_prop)).tendsto.rexp (fr.mono fun x hx => by
            have := m.rel _ _ _ _ a a' l hl x hx.2.1 hx.2.2
            rw [c2 x hx.2, norm_smul, ← mul_assoc] at this
            exact mul_right_cancel₀ (norm_ne_zero_iff.2 hx.1) this)
      have := congrArg Real.log e2
      rw [Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.2 c0), Real.log_exp, Real.log_exp] at this
      exact ⟨c0, by linarith⟩
  have n := o.mem_nhds ⟨hz, hz'⟩
  have c0 := (k z ⟨hz, hz'⟩).1
  refine ⟨fun y => Complex.log (c y / c z) + Real.log ‖c z‖, ?_⟩
  filter_upwards [n, ((c1.continuousOn.continuousAt n).div_const (c z)).eventually
    (Complex.isOpen_slitPlane.mem_nhds (by simp [c0]))]
    with y hy hs
  refine ⟨(((c1.differentiableAt (o.mem_nhds hy)).mul_const (c z)⁻¹).clog hs).add_const _, ?_⟩
  rw [(k y hy).2, Complex.add_re, Complex.log_re, Complex.ofReal_re, norm_div,
    Real.log_div (norm_ne_zero_iff.2 (k y hy).1) (norm_ne_zero_iff.2 c0), sub_add_cancel]

theorem sMemEval {r D : ℝ} (hr : 0 < r) (hD : ∀ x, ∃ l ∈ Λ, ‖x - l‖ ≤ D)
    (Ψ : (Fin g → ℂ) → (Fin g → ℂ) → ℝ) (hc : ∀ x, Continuous (Ψ x))
    (rel : ∀ x x', ∀ l ∈ Λ, ∀ y ∈ ball x (10 * r), y + l ∈ ball x' (10 * r) →
      polynomialMvPolynomial_6 (fun z => Ψ x' (z + l) - Ψ x z) y) :
    ∃ (u : (Fin g → ℂ) → ℝ) (H : Matrix (Fin g) (Fin g) ℂ), Continuous u ∧
      (∀ l ∈ Λ, ∀ x, u (x + l) = u x) ∧ H.IsHermitian ∧
      ∀ x, polynomialMvPolynomial_6 (fun y => Ψ x y + u y + -(Real.pi / 2 * (relIndexIdentity H y y).re)) x := by
  obtain ⟨ρ, h⟩ := normalMemCoreCondition (g := g) hr
  obtain ⟨s1, s2⟩ := h.solve hD
  have nb : ∀ (x : Fin g → ℂ) {a : ℝ}, 0 < a → ∀ᶠ y in 𝓝 x, y ∈ ball x (a * r) := fun x _ ha =>
    ball_mem_nhds x (mul_pos ha hr)
  let G := fun x => avImpl ρ (Ψ x) x - Ψ x x
  have g1 : ∀ x, ∀ l ∈ Λ, ∀ y ∈ ball x (8 * r), G (y + l) = avImpl ρ (Ψ x) y - Ψ x y :=
    fun x l hl y hy => by
      have e1 := h.wittVectorLeRflEq (x := y) hr fun z hz => rel x (y + l) l hl z
        (ball_subset_ball' (by linarith [mem_ball.1 hy]) hz)
        (by rw [mem_ball, dist_add_right]; linarith [mem_ball.1 hz])
      have e2 := h.add (f := fun z => Ψ (y + l) (z + l) - Ψ x z) (by have := hc; fun_prop) (hc x) y
      have e3Impl : avImpl ρ (Ψ (y + l)) (y + l) = _ := (h.congr fun t _ => by
        rw [sub_add_cancel, sub_add_eq_add_sub]).trans e2
      simp only [G]
      linarith
  obtain ⟨u, m, u1, primrecGtUnpair, wittVector⟩ := s1 G (continuous_iff_continuousAt.2 fun x =>
    ((h.algebraMapLocalization (hc x)).continuous.sub (hc x)).continuousAt.congr ((nb x (a := 8) (by norm_num)).mono
      fun y hy => by simpa using (g1 x 0 Λ.zero_mem y hy).symm))
    fun l hl x => g1 x l hl x (mem_ball_self (by positivity))
  let P := fun x y => Ψ x y + u y
  have pc : ∀ x, Continuous (P x) := fun x => (hc x).add u1
  have p1 : ∀ x, ∀ y ∈ ball x (8 * r), avImpl ρ (P x) y = P x y + m := fun x y hy => by
    have := g1 x 0 Λ.zero_mem y hy
    rw [add_zero] at this
    rw [h.add (hc x) u1, wittVector, this]
    ring
  have p2 : ∀ x, ∀ y ∈ ball x (8 * r), ContDiffAt ℝ (⊤ : ℕ∞) (P x) y := fun x y hy =>
    ((h.algebraMapLocalization (pc x)).sub (contDiff_const (c := m))).contDiffAt.congr_of_eventuallyEq
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hy) fun z hz => eq_sub_of_add_eq (p1 x z hz).symm)
  have l1 : ∀ v w x, ∀ l ∈ Λ, ∀ y ∈ ball x (8 * r),
      subMembership (P (y + l)) (y + l) v w = subMembership (P x) y v w := fun v w x l hl y hy => by
    have a := rel x (y + l) l hl y (ball_subset_ball (by linarith) hy) (mem_ball_self (by positivity))
    rw [subMembershipIdentity_33 (f' := fun z => P x z + (Ψ (y + l) (z + l) - Ψ x z)) (.of_forall fun z => by
      simp only [P, primrecGtUnpair l hl]; ring), subMembershipIdentity (p2 x y hy) a.smImpl, a.subMembership, add_zero]
  have l2Impl : ∀ v w x, subMembership (P x) x v w = subMembership (P 0) 0 v w := fun v w => by
    choose Q q1Impl q2Impl q3Impl using fun x => aevalEqRange le_rfl (by positivity : 0 < 4 * r) (by linarith) (p2 x)
    have q4Impl : ∀ x, ∀ y ∈ ball x (4 * r), subMembership (P y) y v w = subMembership (Q x) y v w := fun x y hy => by
      have a := l1 v w x 0 Λ.zero_mem y (ball_subset_ball (by linarith) hy)
      have b := subMembershipIdentity_33 (f := P x) (f' := Q x) (x := y) (l := 0)
        (Filter.mem_of_superset (isOpen_ball.mem_nhds hy) fun z hz => by simpa using (q3Impl x z hz).symm) v w
      rw [add_zero] at a b
      exact a.trans b
    refine s2 (fun x => subMembership (P x) x v w) (continuous_iff_continuousAt.2 fun x =>
      (continuousGtSubMembership (q1Impl x) v w).continuousAt.congr ((nb x (by norm_num)).mono
        fun y hy => (q4Impl x y hy).symm)) (fun l hl x => l1 v w x l hl x (mem_ball_self (by positivity)))
      fun x => ?_
    have a : polynomialMvPolynomial_6 (fun _ => m) x := ⟨fun _ => m, .of_forall fun _ => ⟨differentiableAt_const _, rfl⟩⟩
    have b := subMembershipIdentity_33 (f := avImpl ρ (Q x)) (f' := fun z => P x z + m) (x := x) (l := 0)
      ((nb x one_pos).mono fun z hz => by
        rw [add_zero, ← p1 x z (ball_subset_ball (by linarith) hz)]
        refine h.congr fun t ht => q3Impl x _ ?_
        have := dist_triangle (z - t) z x
        rw [dist_eq_norm (z - t) z, sub_sub_cancel_left, norm_neg] at this
        rw [mem_ball] at hz ⊢
        linarith) v w
    rw [add_zero, h.subMembershipIdentity_23 (q1Impl x) (q2Impl x), subMembershipIdentity (p2 x x (mem_ball_self (by positivity))) a.smImpl,
      a.subMembership, add_zero] at b
    rw [← b]
    refine h.congr fun t ht => q4Impl x _ ?_
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    linarith
  have p0 := p2 0 0 (mem_ball_self (by positivity))
  let J : (Fin g → ℂ) →L[ℝ] (Fin g → ℂ) := Complex.I • ContinuousLinearMap.id ℝ _
  let B := fderiv ℝ (fderiv ℝ (P 0)) 0
  obtain ⟨H, h1, h2, h3⟩ := distBound_4 (B + B.bilinearComp J J)
    (fun v w => by simp [B, J, symm p0 v, symm p0 (Complex.I • v)])
    fun v w => by simp [J, smul_smul, add_comm]
  refine ⟨u, H, u1, primrecGtUnpair, h1, fun x => continuousLinearMapBall (by positivity : 0 < 8 * r)
    (fun y hy => (p2 x y hy).add h2.contDiffAt) fun y hy v w => ?_⟩
  have a := l1 v w x 0 Λ.zero_mem y hy
  rw [add_zero, l2Impl] at a
  rw [subMembershipIdentity (p2 x y hy) h2.contDiffAt, ← a, h3, subMembership, fderivIdentity_54 p0, fderivIdentity_54 p0]
  simp [B, J]

end ContDiffConstLocallyIntegrableTheory

open ContDiffConstLocallyIntegrableTheory Metric in
theorem AddSubgroupIsOpenDifferentiableOn.flat (h : AddSubgroupIsOpenDifferentiableOn Λ R) (k : PeriodPairMatrixPrimData Λ) : ∃ (φ : _) (H : Matrix (Fin g) (Fin g) ℂ),
    AddSubgroupContContinuousOnData Λ R φ ∧ H.IsHermitian ∧ ∀ W q, R W q → ∀ x ∈ W, ∃ f : (Fin g → ℂ) → ℂ, ∀ᶠ z in 𝓝 x,
      DifferentiableAt ℂ f z ∧ φ W q z = Real.pi / 2 * (relIndexIdentity H z z).re + (f z).re := by
  obtain ⟨φ, m⟩ := h.chartAtIdentity k
  obtain ⟨D, hD⟩ := addSubgroupInProof_10 k
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > 0, ∀ x, ∃ W q, R W q ∧ ball x δ ⊆ W := by
    choose W q a b using h.ex
    obtain ⟨δ, δ0, hδ⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall 0 D)
      (fun x => (h.differentiableAtGtTop _ _ (b x)).1) fun x _ => Set.mem_iUnion.2 ⟨x, a x⟩
    refine ⟨δ, δ0, fun x => ?_⟩
    obtain ⟨l, l1, l2Impl⟩ := hD x
    obtain ⟨i, hi⟩ := hδ _ (mem_closedBall_zero_iff.2 l2Impl)
    exact ⟨_, _, h.mapsToIdentity _ (neg_mem l1) _ _ (b i), fun y hy => hi (by
      rwa [mem_ball, sub_eq_add_neg, dist_add_right])⟩
  choose W q a b using hδ
  have lt : 10 * (δ / 20) < δ := by linarith
  choose Ψ p1 _ p3Impl using fun x => continuousIdentity_7 (by positivity) lt ((m.cont _ _ (a x)).mono (b x))
  have b' := fun x => (ball_subset_ball lt.le).trans (b x)
  obtain ⟨u, H, u1, primrecGtUnpair, h1, h2⟩ := sMemEval (r := δ / 20) (by positivity) hD Ψ p1 fun x x' l hl y hy hy' => by
    refine (trans h m (a x) (a x') hl (b' x hy) (b' x' hy')).congr ?_
    filter_upwards [isOpen_ball.mem_nhds hy, (continuous_add_const l).continuousAt.eventually
      (isOpen_ball.mem_nhds hy')] with z c d
    rw [p3Impl _ _ c, p3Impl _ _ d]
  refine ⟨fun W q z => φ W q z + u z, H, ⟨fun W q c => (m.cont W q c).add u1.continuousOn,
    fun W q W' q' c c' l hl z hz hz' => ?_⟩, h1, fun W' q' c x hx => ?_⟩
  · rw [primrecGtUnpair l hl, Real.exp_add, Real.exp_add, mul_right_comm, m.rel _ _ _ _ c c' l hl z hz hz',
      mul_right_comm]
  · obtain ⟨f, hf⟩ := (h2 x).add (trans h m (a x) c Λ.zero_mem (b x (mem_ball_self δ0))
      (by rwa [add_zero]))
    refine ⟨f, ?_⟩
    filter_upwards [hf, ball_mem_nhds x (by positivity : 0 < 10 * (δ / 20))] with z c d
    refine ⟨c.1, ?_⟩
    rw [← c.2, p3Impl _ _ d, add_zero]
    ring

end ComplexTori.T

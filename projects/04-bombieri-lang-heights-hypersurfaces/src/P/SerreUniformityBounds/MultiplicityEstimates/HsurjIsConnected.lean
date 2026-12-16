module
public import P.SerreUniformityBounds.MultiplicityEstimates.CorollariesCondition

public section

namespace Corollaries.EllipticTranscendence.ToAffinePointTheory

open AbcStatement WeierstrassCurve.Affine

variable {W : WeierstrassCurve ℂ} {L : PeriodPair}

private noncomputable def weierstrassPInProof_10 (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  L.weierstrassP z - W.b₂ / 12

private noncomputable def derivWeierstrassPWeierstrassP_3 (W : WeierstrassCurve ℂ) (L : PeriodPair) (s z : ℂ) : ℂ :=
  (s * L.derivWeierstrassP z - W.a₁ * weierstrassPInProof_10 W L z - W.a₃) / 2

private lemma toAffineEquation_4 (hL : CorollariesCondition_2 W L) {z : ℂ} (hz : z ∉ L.lattice) {s : ℂ}
    (hs : s ^ 2 = 1) : W.toAffine.Equation (weierstrassPInProof_10 W L z) (derivWeierstrassPWeierstrassP_3 W L s z) := by
  have h := L.derivWeierstrassP_sq z hz
  rw [WeierstrassCurve.Affine.equation_iff]
  obtain ⟨h2, h3⟩ := hL
  simp only [derivWeierstrassPWeierstrassP_3, weierstrassPInProof_10, WeierstrassCurve.b₂, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆] at h2 h3 ⊢
  linear_combination (1 / 4) * L.derivWeierstrassP z ^ 2 * hs + (1 / 4) * h
    - (L.weierstrassP z / 4) * h2 - (1 / 4) * h3

private lemma toAffineIdentity_22 (s z : ℂ) :
    W.toAffine.negY (weierstrassPInProof_10 W L z) (derivWeierstrassPWeierstrassP_3 W L s z) = derivWeierstrassPWeierstrassP_3 W L (-s) z := by
  simp only [WeierstrassCurve.Affine.negY, derivWeierstrassPWeierstrassP_3]
  ring

private lemma powEqWeierstrassP (hL : CorollariesCondition_2 W L) {φ : ℂ →+ W.toAffine.Point}
    (hkerImpl : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
    (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12) {z : ℂ}
    (hz : z ∉ L.lattice) :
    ∃ s : ℂ, s ^ 2 = 1 ∧ ∃ h, φ z = .some (weierstrassPInProof_10 W L z) (derivWeierstrassPWeierstrassP_3 W L s z) h := by
  rcases hφ : φ z with _ | ⟨x, y, h⟩
  · exact absurd ((hkerImpl z).1 hφ) hz
  · have hxz : x = weierstrassPInProof_10 W L z := by simpa [hφ, Point.xRep, weierstrassPInProof_10] using hx z hz
    subst hxz
    rcases Y_eq_of_X_eq h.1 (toAffineEquation_4    hL hz (s := 1) (one_pow 2)) rfl with hy | hy
    · subst hy
      exact ⟨1, one_pow 2, h, rfl⟩
    · rw [toAffineIdentity_22] at hy
      subst hy
      exact ⟨-1, by norm_num, h, rfl⟩

section Group

variable (hL : CorollariesCondition_2 W L) {φ : ℂ →+ W.toAffine.Point}
  (hkerImpl : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
  (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12)
include hL hkerImpl hx

private lemma weierstrassPDistinct_2 {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hm : z - w ∉ L.lattice) (hp : z + w ∉ L.lattice) : weierstrassPInProof_10 W L z ≠ weierstrassPInProof_10 W L w := by
  intro he
  obtain ⟨s, -, h, hs⟩ := powEqWeierstrassP hL hkerImpl hx hz
  obtain ⟨t, -, h', ht⟩ := powEqWeierstrassP hL hkerImpl hx hw
  rcases (Point.X_eq_iff (h₁ := h) (h₂ := h')).1 he with e | e
  · exact hm ((hkerImpl _).1 (by rw [map_sub, hs, ht, e, sub_self]))
  · exact hp ((hkerImpl _).1 (by rw [map_add, hs, ht, e, neg_add_cancel]))

private lemma derivWeierstrassPEqZero {z : ℂ} (hz : z ∉ L.lattice) (h2 : z + z ∈ L.lattice) :
    L.derivWeierstrassP z = 0 := by
  obtain ⟨s, hs2Impl, h, hs⟩ := powEqWeierstrassP hL hkerImpl hx hz
  have e : φ z = -φ z := eq_neg_of_add_eq_zero_left (by rw [← map_add]; exact (hkerImpl _).2 h2)
  rw [hs, Point.neg_some, Point.some.injEq, toAffineIdentity_22] at e
  have hy := e.2
  simp only [derivWeierstrassPWeierstrassP_3] at hy
  have hQ : s * L.derivWeierstrassP z = 0 := by linear_combination hy
  linear_combination s * hQ - L.derivWeierstrassP z * hs2Impl

private lemma derivWeierstrassPNeZero {z : ℂ} (hz : z ∉ L.lattice) (h2 : z + z ∉ L.lattice) :
    L.derivWeierstrassP z ≠ 0 := by
  intro h0
  obtain ⟨s, -, h, hs⟩ := powEqWeierstrassP hL hkerImpl hx hz
  refine h2 ((hkerImpl _).1 ?_)
  rw [map_add, hs]
  refine Point.add_self_of_Y_eq ?_
  rw [toAffineIdentity_22]
  simp only [derivWeierstrassPWeierstrassP_3, h0, mul_zero]

private lemma weierstrassPEqDerivWeierstrassP {z w s t : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hm : z - w ∉ L.lattice) (hp : z + w ∉ L.lattice) {h h'}
    (hs : φ z = .some (weierstrassPInProof_10 W L z) (derivWeierstrassPWeierstrassP_3 W L s z) h)
    (ht : φ w = .some (weierstrassPInProof_10 W L w) (derivWeierstrassPWeierstrassP_3 W L t w) h') :
    (L.weierstrassP (z + w) - L.weierstrassP (z - w)) * (L.weierstrassP z - L.weierstrassP w) ^ 2 =
      -(s * t * L.derivWeierstrassP z * L.derivWeierstrassP w) := by
  have hNeInProof := weierstrassPDistinct_2 hL hkerImpl hx hz hw hm hp
  have e1 := hx _ hp
  have e2 := hx _ hm
  rw [map_add, hs, ht, Point.add_of_X_ne hNeInProof] at e1
  rw [map_sub, sub_eq_add_neg, hs, ht, Point.neg_some, Point.add_of_X_ne hNeInProof] at e2
  simp only [Point.xRep, Matrix.cons_val_zero, slope_of_X_ne hNeInProof, addX] at e1 e2
  have hd : weierstrassPInProof_10 W L z - weierstrassPInProof_10 W L w ≠ 0 := sub_ne_zero.2 hNeInProof
  generalize hl₁ : (derivWeierstrassPWeierstrassP_3 W L s z - derivWeierstrassPWeierstrassP_3 W L t w) / (weierstrassPInProof_10 W L z - weierstrassPInProof_10 W L w) = l₁
    at e1
  generalize hl₂ : (derivWeierstrassPWeierstrassP_3 W L s z - W.toAffine.negY (weierstrassPInProof_10 W L w) (derivWeierstrassPWeierstrassP_3 W L t w)) /
    (weierstrassPInProof_10 W L z - weierstrassPInProof_10 W L w) = l₂ at e2
  rw [div_eq_iff hd] at hl₁ hl₂
  rw [toAffineIdentity_22] at hl₂
  simp only [derivWeierstrassPWeierstrassP_3, weierstrassPInProof_10] at hl₁ hl₂ e1 e2 hd ⊢
  linear_combination (-(L.weierstrassP z - L.weierstrassP w) ^ 2) * e1
    + (L.weierstrassP z - L.weierstrassP w) ^ 2 * e2
    - ((s * L.derivWeierstrassP z - t * L.derivWeierstrassP w) / 2
      + (L.weierstrassP z - L.weierstrassP w) * (l₁ + W.a₁ / 2)) * hl₁
    + ((s * L.derivWeierstrassP z + t * L.derivWeierstrassP w) / 2
      + (L.weierstrassP z - L.weierstrassP w) * (l₂ + W.a₁ / 2)) * hl₂

end Group

private def heightOneSpectrum_7 (L : PeriodPair) (w : ℂ) : Set ℂ :=
  {z | z ∈ L.lattice ∨ z - w ∈ L.lattice ∨ z + w ∈ L.lattice ∨ z + z ∈ L.lattice}

private lemma countableInProof_31 (w : ℂ) : (heightOneSpectrum_7 L w).Countable := by
  have hL : (L.lattice : Set ℂ).Countable :=
    Set.countable_coe_iff.1 (countable_of_Lindelof_of_discrete (X := L.lattice))
  refine (hL.union ((hL.image (· + w)).union ((hL.image (· - w)).union (hL.image (· / 2))))).mono ?_
  rintro z (h | h | h | h)
  · exact .inl h
  · exact .inr (.inl ⟨z - w, h, by ring⟩)
  · exact .inr (.inr (.inl ⟨z + w, h, by ring⟩))
  · exact .inr (.inr (.inr ⟨z + z, h, by ring⟩))

private lemma isConnectedInProof_2 (w : ℂ) : IsConnected (heightOneSpectrum_7 L w)ᶜ :=
  (countableInProof_31 w).isConnected_compl_of_one_lt_rank (by simp)

section Group

variable (hL : CorollariesCondition_2 W L) {φ : ℂ →+ W.toAffine.Point}
  (hkerImpl : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
  (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12)
include hL hkerImpl hx

private lemma mulBoundIdentity {w : ℂ} (hw : w ∉ L.lattice) (hw2Impl : w + w ∉ L.lattice) {a b mulBoundInProof constantCoeffEqAdd : ℂ}
    (ha : a ∈ (heightOneSpectrum_7 L w)ᶜ) (hb : b ∈ (heightOneSpectrum_7 L w)ᶜ) {h h'}
    (hsa : φ a = .some (weierstrassPInProof_10 W L a) (derivWeierstrassPWeierstrassP_3 W L mulBoundInProof a) h)
    (hsbImpl : φ b = .some (weierstrassPInProof_10 W L b) (derivWeierstrassPWeierstrassP_3 W L constantCoeffEqAdd b) h') : mulBoundInProof = constantCoeffEqAdd := by
  obtain ⟨t, ht2Impl, h₀, ht⟩ := powEqWeierstrassP hL hkerImpl hx hw
  have hAevalEqZero_2 := derivWeierstrassPNeZero hL hkerImpl hx hw hw2Impl
  have hmemImpl : ∀ {z}, z ∈ (heightOneSpectrum_7 L w)ᶜ →
      z ∉ L.lattice ∧ z - w ∉ L.lattice ∧ z + w ∉ L.lattice ∧ z + z ∉ L.lattice := by
    intro z hz
    simpa [heightOneSpectrum_7, not_or] using hz
  let f : ℂ → ℂ := fun z => -((L.weierstrassP (z + w) - L.weierstrassP (z - w)) *
    (L.weierstrassP z - L.weierstrassP w) ^ 2) / L.derivWeierstrassP z
  have hf : ∀ {z s : ℂ} {h''}, z ∈ (heightOneSpectrum_7 L w)ᶜ →
      φ z = .some (weierstrassPInProof_10 W L z) (derivWeierstrassPWeierstrassP_3 W L s z) h'' → f z = s * t * L.derivWeierstrassP w := by
    intro z s h'' hz hs
    obtain ⟨hz1Impl, hz2, hz3, hz4Impl⟩ := hmemImpl hz
    have hQ := derivWeierstrassPNeZero hL hkerImpl hx hz1Impl hz4Impl
    simp only [f, weierstrassPEqDerivWeierstrassP hL hkerImpl hx hz1Impl hw hz2 hz3 hs ht, neg_neg]
    field_simp
  have hcont : ContinuousOn f (heightOneSpectrum_7 L w)ᶜ := by
    have hP := L.differentiableOn_weierstrassP.continuousOn
    have hQ := L.differentiableOn_derivWeierstrassP.continuousOn
    refine ContinuousOn.div (ContinuousOn.neg (ContinuousOn.mul ?_ ((?_ : ContinuousOn _ _).pow 2)))
      (hQ.mono fun z hz => (hmemImpl hz).1) fun z hz => derivWeierstrassPNeZero hL hkerImpl hx (hmemImpl hz).1 (hmemImpl hz).2.2.2
    · exact (hP.comp (continuousOn_id.add continuousOn_const) fun z hz => (hmemImpl hz).2.2.1).sub
        (hP.comp (continuousOn_id.sub continuousOn_const) fun z hz => (hmemImpl hz).2.1)
    · exact (hP.mono fun z hz => (hmemImpl hz).1).sub continuousOn_const
  have hsq : Set.EqOn (f ^ 2) ((fun _ => L.derivWeierstrassP w) ^ 2) (heightOneSpectrum_7 L w)ᶜ := by
    intro z hz
    obtain ⟨s, hs2Impl, h'', hs⟩ := powEqWeierstrassP hL hkerImpl hx (hmemImpl hz).1
    simp only [Pi.pow_apply, hf hz hs]
    linear_combination (t ^ 2 * L.derivWeierstrassP w ^ 2) * hs2Impl + L.derivWeierstrassP w ^ 2 * ht2Impl
  have key : f a = f b := by
    rcases (isConnectedInProof_2 w).isPreconnected.eq_or_eq_neg_of_sq_eq hcont continuousOn_const
      hsq fun _ => hAevalEqZero_2 with e | e
    · rw [e ha, e hb]
    · rw [e ha, e hb]
      rfl
  rw [hf ha hsa, hf hb hsbImpl] at key
  have ht0Impl : t ≠ 0 := by rintro rfl; norm_num at ht2Impl
  exact mul_right_cancel₀ ht0Impl (mul_right_cancel₀ hAevalEqZero_2 key)

private lemma mulBoundIdentity_4 {a b mulBoundInProof constantCoeffEqAdd : ℂ} (ha : a ∉ L.lattice) (ha2Impl : a + a ∉ L.lattice)
    (hb : b ∉ L.lattice) (hb2 : b + b ∉ L.lattice) {h h'}
    (hsa : φ a = .some (weierstrassPInProof_10 W L a) (derivWeierstrassPWeierstrassP_3 W L mulBoundInProof a) h)
    (hsbImpl : φ b = .some (weierstrassPInProof_10 W L b) (derivWeierstrassPWeierstrassP_3 W L constantCoeffEqAdd b) h') : mulBoundInProof = constantCoeffEqAdd := by
  obtain ⟨u, hu⟩ := (((countableInProof_31 (L := L) a).union (countableInProof_31 b)).isConnected_compl_of_one_lt_rank
    (by simp)).nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, heightOneSpectrum_7, Set.mem_ofPred_eq, not_or] at hu
  obtain ⟨⟨hu1, hua, hAnalyticAtEqAnalyticAtWeierstrass, hu2⟩, -, hubImpl, hContinuousAtDistinct, -⟩ := hu
  have hmem : ∀ {c}, c ∉ L.lattice → c + c ∉ L.lattice → u - c ∉ L.lattice → u + c ∉ L.lattice →
      c ∈ (heightOneSpectrum_7 L u)ᶜ := by
    intro c hc hc2Impl hm hp
    simp only [Set.mem_compl_iff, heightOneSpectrum_7, Set.mem_ofPred_eq, not_or]
    refine ⟨hc, fun h => hm ?_, fun h => hp ?_, hc2Impl⟩
    · simpa using L.lattice.neg_mem h
    · rwa [add_comm]
  exact mulBoundIdentity hL hkerImpl hx hu1 hu2 (hmem ha ha2Impl hua hAnalyticAtEqAnalyticAtWeierstrass) (hmem hb hb2 hubImpl hContinuousAtDistinct) hsa hsbImpl

end Group

private lemma surjectiveEqWeierstrassP (hL : CorollariesCondition_2 W L) {φ : ℂ →+ W.toAffine.Point}
    (hsurj : Function.Surjective φ) (hkerImpl : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
    (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12) {z₀ : ℂ}
    (hz₀ : z₀ ∉ L.lattice) (hAddNotMemLattice : z₀ + z₀ ∉ L.lattice)
    (h₀ : ∃ h, φ z₀ = .some (weierstrassPInProof_10 W L z₀) (derivWeierstrassPWeierstrassP_3 W L 1 z₀) h) :
    ∃ φ : ℂ →+ W.toAffine.Point, Function.Surjective φ ∧ (∀ z, φ z = 0 ↔ z ∈ L.lattice) ∧
      ∀ z ∉ L.lattice, ∃ h, φ z = .some (L.weierstrassP z - W.b₂ / 12)
        ((L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃) / 2) h := by
  refine ⟨φ, hsurj, hkerImpl, fun z hz => ?_⟩
  obtain ⟨h₀, e₀⟩ := h₀
  obtain ⟨s, -, h, hs⟩ := powEqWeierstrassP hL hkerImpl hx hz
  have hy : derivWeierstrassPWeierstrassP_3 W L s z =
      (L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃) / 2 := by
    by_cases hz2 : z + z ∈ L.lattice
    · simp [derivWeierstrassPWeierstrassP_3, weierstrassPInProof_10, derivWeierstrassPEqZero hL hkerImpl hx hz hz2]
    · rw [mulBoundIdentity_4 hL hkerImpl hx hz hz2 hz₀ hAddNotMemLattice hs e₀]
      simp [derivWeierstrassPWeierstrassP_3, weierstrassPInProof_10]
  exact ⟨hy ▸ h, by rw [hs]; simp only [Point.some.injEq]; exact ⟨rfl, hy⟩⟩

theorem hsurjIsConnected : CorollariesCondition_263 := by
  intro pointInProof_17 W L hL
  obtain ⟨φ, hsurj, hkerImpl, hx⟩ := pointInProof_17 W L hL
  obtain ⟨z₀, hz₀⟩ := (isConnectedInProof_2 (L := L) 0).nonempty
  simp only [Set.mem_compl_iff, heightOneSpectrum_7, Set.mem_ofPred_eq, not_or] at hz₀
  obtain ⟨hz1Impl, -, -, hz2⟩ := hz₀
  obtain ⟨s, hs2Impl, h, hs⟩ := powEqWeierstrassP hL hkerImpl hx hz1Impl
  rcases mul_eq_zero.1 (show (s - 1) * (s + 1) = 0 by linear_combination hs2Impl) with e | e
  · obtain rfl : s = 1 := sub_eq_zero.1 e
    exact surjectiveEqWeierstrassP hL hsurj hkerImpl hx hz1Impl hz2 ⟨h, hs⟩
  · obtain rfl : s = -1 := eq_neg_of_add_eq_zero_left e
    refine surjectiveEqWeierstrassP hL (φ := -φ) (fun P => (hsurj (-P)).imp fun z hz => ?_) (fun z => ?_)
      (fun z hz => ?_) hz1Impl hz2 ?_
    · simp [hz]
    · simp [hkerImpl]
    · rw [AddMonoidHom.neg_apply, ← hx z hz]
      rcases φ z with _ | ⟨x, y, h⟩ <;> rfl
    · have hy : W.toAffine.negY (weierstrassPInProof_10 W L z₀) (derivWeierstrassPWeierstrassP_3 W L (-1) z₀) = derivWeierstrassPWeierstrassP_3 W L 1 z₀ := by
        rw [toAffineIdentity_22, neg_neg]
      refine ⟨hy ▸ (nonsingular_neg ..).mpr h, ?_⟩
      rw [AddMonoidHom.neg_apply, hs, Point.neg_some]
      simp only [hy]

end Corollaries.EllipticTranscendence.ToAffinePointTheory

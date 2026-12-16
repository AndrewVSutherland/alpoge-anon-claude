import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimura.SupportMonomialCondition_2
open Metric Filter Topology Set

theorem equivPerm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F}
    {c z : E} {ρ M : ℝ} (hd : DifferentiableOn ℂ f (ball c ρ)) (hb : ∀ a ∈ ball c ρ, ‖f a‖ ≤ M) (hz : z ∈ ball c ρ) :
    ‖f z - f c‖ ≤ 2 * M / ρ * ‖z - c‖ := by
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * M) hd (fun a ha => by
    rw [mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le (f a) (f c), hb a ha, hb c (mem_ball_self (pos_of_mem_ball hz))]) hz
  simpa only [dist_eq_norm] using this

theorem differentialEqAevalAeval {G : Type} [TopologicalSpace G] {K : Set G} (hc : IsCompact K) (hp : IsPreconnected K) {o : G} (ho : o ∈ K)
    (U : G → Set G) (hU : ∀ x ∈ K, U x ∈ 𝓝 x) : ∃ N : ℝ, 0 ≤ N ∧ ∀ (v : G → ℂ) (ε : ℝ), 0 ≤ ε →
      (∀ x ∈ K, ∀ p ∈ K ∩ U x, ‖v p - v x‖ ≤ ε) → ∀ p ∈ K, ‖v p - v o‖ ≤ N * ε := by
  refine hc.induction_on (p := fun S => ∃ N : ℝ, 0 ≤ N ∧ ∀ (v : G → ℂ) (ε : ℝ), 0 ≤ ε →
      (∀ x ∈ K, ∀ p ∈ K ∩ U x, ‖v p - v x‖ ≤ ε) → ∀ p ∈ S, ‖v p - v o‖ ≤ N * ε) ⟨0, le_rfl, fun _ _ _ _ _ h => h.elim⟩
    (fun s t st ⟨N, h0, h⟩ => ⟨N, h0, fun v ε a b p hp => h v ε a b p (st hp)⟩) ?_ fun x hx => ?_
  · rintro s t ⟨N, h0, h⟩ ⟨N', h0Impl, h'⟩
    refine ⟨N + N', by positivity, fun v ε a b p hp => ?_⟩
    have := mul_nonneg h0 a
    have := mul_nonneg h0Impl a
    rcases hp with hp | hp
    · linarith [h v ε a b p hp]
    · linarith [h' v ε a b p hp]
  · obtain ⟨N, h0, h⟩ := hp.induction₂' (fun x p => ∃ N : ℝ, 0 ≤ N ∧ ∀ (v : G → ℂ) (ε : ℝ), 0 ≤ ε →
        (∀ x ∈ K, ∀ p ∈ K ∩ U x, ‖v p - v x‖ ≤ ε) → ‖v p - v x‖ ≤ N * ε) (fun z hz => by
          filter_upwards [inter_mem_nhdsWithin K (hU z hz)] with p hp
          exact ⟨⟨1, zero_le_one, fun v ε _ b => by simpa using b z hz p hp⟩,
            ⟨1, zero_le_one, fun v ε _ b => by simpa [norm_sub_rev] using b z hz p hp⟩⟩)
      (fun x y z _ _ _ ⟨N, h0, h⟩ ⟨N', h0Impl, h'⟩ => ⟨N + N', by positivity, fun v ε a b => by
        linarith [h v ε a b, h' v ε a b, norm_sub_le_norm_sub_add_norm_sub (v z) (v y) (v x)]⟩) ho hx
    exact ⟨K ∩ U x, inter_mem_nhdsWithin K (hU x hx), N + 1, by positivity, fun v ε a b p hp => by
      linarith [h v ε a b, b x hx p hp, norm_sub_le_norm_sub_add_norm_sub (v p) (v x) (v o)]⟩

def sSupInsert (S : Set ℝ) : ℝ := sSup (insert (-2⁻¹) (min 2⁻¹ '' S))
theorem iffLtCsSupIffBddAbove {S : Set ℝ} {a : ℝ} : a < sSupInsert S ↔ a < -2⁻¹ ∨ (a < 2⁻¹ ∧ ∃ b ∈ S, a < b) := by
  rw [sSupInsert, lt_csSup_iff (BddAbove.insert _ ⟨2⁻¹, by rintro _ ⟨b, -, rfl⟩; exact min_le_left _ _⟩) (insert_nonempty _ _)]
  simp only [exists_mem_insert, exists_mem_image, lt_min_iff]
  tauto
theorem absLeLeOfForallLtLe (S : Set ℝ) : |sSupInsert S| ≤ 2⁻¹ := abs_le.2 ⟨le_of_forall_lt fun _ h => iffLtCsSupIffBddAbove.2 (.inl h),
  le_of_forall_lt fun _ h => (iffLtCsSupIffBddAbove.1 h).elim (fun h => by linarith) And.left⟩
theorem subBound_56 {S : Set ℝ} {w δ : ℝ} (hn : S.Nonempty) (h : ∀ b ∈ S, |b| ≤ 2⁻¹ ∧ |b - w| ≤ δ) : |sSupInsert S - w| ≤ δ := by
  obtain ⟨b, hb⟩ := hn
  have h1 := abs_le.1 (h b hb).1
  have h2 := abs_le.1 (h b hb).2
  have h3 : b ≤ sSupInsert S := le_of_forall_lt fun a ha => iffLtCsSupIffBddAbove.2 (.inr ⟨by linarith, b, hb, ha⟩)
  have h4 : sSupInsert S ≤ w + δ := le_of_forall_lt fun a ha => (iffLtCsSupIffBddAbove.1 ha).elim (fun h => by linarith)
    fun ⟨_, b', hb', h'⟩ => by linarith [(abs_le.1 (h b' hb').2).2]
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem measurableGt_18 {Y ι : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {U : ι → Set Y} {V : ι → Y → ℝ}
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, Continuous (V i)) : Measurable fun g => sSupInsert {b | ∃ i, g ∈ U i ∧ V i g = b} := by
  refine measurable_of_Ioi fun a => IsOpen.measurableSet ?_
  have : (fun g => sSupInsert {b | ∃ i, g ∈ U i ∧ V i g = b}) ⁻¹' Ioi a =
      {_g | a < -2⁻¹} ∪ {_g | a < 2⁻¹} ∩ ⋃ i, U i ∩ {g | a < V i g} := by
    ext g
    simp only [mem_preimage, mem_Ioi, iffLtCsSupIffBddAbove, mem_union, mem_inter_iff, mem_iUnion, mem_setOf_eq]
    exact or_congr_right (and_congr_right' ⟨fun ⟨_, ⟨i, h, e⟩, h'⟩ => ⟨i, h, e ▸ h'⟩, fun ⟨i, h, h'⟩ => ⟨_, ⟨i, h, rfl⟩, h'⟩⟩)
  rw [this]
  exact isOpen_const.union (isOpen_const.inter (isOpen_iUnion fun i => (hU i).inter (isOpen_lt continuous_const (hV i))))
def selImpl (S : Set ℂ) : ℂ := sSupInsert (Complex.re '' S) + sSupInsert (Complex.im '' S) * Complex.I
theorem selLeOne (S : Set ℂ) : ‖selImpl S‖ ≤ 1 := by
  have := Complex.norm_le_abs_re_add_abs_im (selImpl S)
  have h : (selImpl S).re = sSupInsert (Complex.re '' S) ∧ (selImpl S).im = sSupInsert (Complex.im '' S) := by simp [selImpl]
  rw [h.1, h.2] at this
  linarith [absLeLeOfForallLtLe (Complex.re '' S), absLeLeOfForallLtLe (Complex.im '' S)]
theorem selLeMul {S : Set ℂ} {w : ℂ} {δ : ℝ} (hn : S.Nonempty) (h : ∀ b ∈ S, ‖b‖ ≤ 2⁻¹ ∧ ‖b - w‖ ≤ δ) :
    ‖selImpl S - w‖ ≤ 2 * δ := by
  have := Complex.norm_le_abs_re_add_abs_im (selImpl S - w)
  have e : (selImpl S - w).re = sSupInsert (Complex.re '' S) - w.re ∧ (selImpl S - w).im = sSupInsert (Complex.im '' S) - w.im := by simp [selImpl]
  rw [e.1, e.2] at this
  have h1 := subBound_56 (w := w.re) (δ := δ) (hn.image Complex.re) (by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨(Complex.abs_re_le_norm b).trans (h b hb).1, (Complex.abs_re_le_norm (b - w)).trans (h b hb).2⟩)
  have h2 := subBound_56 (w := w.im) (δ := δ) (hn.image Complex.im) (by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨(Complex.abs_im_le_norm b).trans (h b hb).1, (Complex.abs_im_le_norm (b - w)).trans (h b hb).2⟩)
  linarith
theorem measurableGtSel {Y ι : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {U : ι → Set Y} {V : ι → Y → ℂ}
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, Continuous (V i)) : Measurable fun g => selImpl {b | ∃ i, g ∈ U i ∧ V i g = b} := by
  have e : ∀ (p : ℂ → ℝ) g, p '' {b | ∃ i, g ∈ U i ∧ V i g = b} = {b | ∃ i, g ∈ U i ∧ p (V i g) = b} := fun p g => by
    ext b
    exact ⟨fun ⟨_, ⟨i, h, e⟩, h'⟩ => ⟨i, h, e ▸ h'⟩, fun ⟨i, h, h'⟩ => ⟨_, ⟨i, h, rfl⟩, h'⟩⟩
  simp only [selImpl, e]
  exact (Complex.measurable_ofReal.comp (measurableGt_18 hU fun i => Complex.continuous_re.comp (hV i))).add
    ((Complex.measurable_ofReal.comp (measurableGt_18 hU fun i => Complex.continuous_im.comp (hV i))).mul_const _)

structure submoduleAddSubmonoid (G X : Type) [Group G] [TopologicalSpace G] [MulAction G X] (e : ℕ) (d : Fin 2 → ℕ) where
  y : X
  q : X → X → ℝ
  N : ℝ → Set G
  Λ : Fin 2 → Set X
  A : X → Fin e → ℂ
  χ : (Fin e → ℂ) → X
  ψ : ∀ i, (Fin (d i) → ℂ) → X
  B : ∀ i, (Fin (d i) → ℂ) →L[ℂ] (Fin e → ℂ)
  c : ℝ
  c1 : 1 ≤ c
  q0 : ∀ x z, 0 ≤ q x z
  castIdentity : ∀ x z, q x z ≤ 0 ↔ z = x
  qs : ∀ x z, q x z = q z x
  submoduleMatrix_20 : ∀ (g : G) x z, q (g • x) (g • z) = q x z
  cardLeIntermediateField : ∀ x z w, q x z ≤ 1 → q x w ≤ c * (q x z + q z w)
  qc : Continuous fun g : G => q y (g • y)
  tr : ∀ x, ∃ g : G, g • y = x
  cp : IsCompact {g : G | q y (g • y) ≤ 1}
  cn : IsPreconnected {g : G | g • y = y}
  nb : (𝓝 (1 : G)).HasBasis (0 < ·) N
  nm : Monotone N
  instValuationSubringMax : ∀ r, 0 ≤ r → ∀ u ∈ N r, ∀ x, q y x ≤ 1 → q x (u • x) ≤ c * r
  hYIdentity : χ 0 = y
  hBallIdentity : ∀ a ∈ ball 0 1, A (χ a) = a ∧ ∀ b ∈ ball 0 1, ‖a - b‖ ≤ c * q (χ a) (χ b) ∧ q (χ a) (χ b) ≤ ‖a - b‖
  hXMemBall_2 : ∀ x, c * q y x < 1 → x ∈ χ '' ball 0 1
  castAddEqEval : ∀ i, ψ i 0 = y
  hBallEqNorm : ∀ i, ∀ a ∈ ball 0 1, ψ i a ∈ Λ i ∧ A (ψ i a) = B i a ∧ ‖a‖ ≤ c * q y (ψ i a) ∧ q y (ψ i a) ≤ ‖a‖
  hXMemBall : ∀ i, ∀ x ∈ Λ i, c * q y x < 1 → x ∈ ψ i '' ball 0 1
  hA : ∀ (g : G) i, DifferentiableOn ℂ (fun a => A (g • ψ i a)) (ball 0 1)
  surjectiveMulVec : ∀ a, ∃ b₀ b₁, B 0 b₀ + B 1 b₁ = a

namespace submoduleAddSubmonoid
variable {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X] {e : ℕ} {d : Fin 2 → ℕ} (S : submoduleAddSubmonoid G X e d)

theorem coeffEqF : 0 < S.c := one_pos.trans_le S.c1
theorem atTopElim (x : X) : S.q x x = 0 := le_antisymm ((S.castIdentity x x).2 rfl) (S.q0 x x)
theorem memBallSelfOnePosMem (i : Fin 2) : S.y ∈ S.Λ i := S.castAddEqEval i ▸ (S.hBallEqNorm i 0 (mem_ball_self one_pos)).1
theorem valueEqZero_403 : S.A S.y = 0 := S.hYIdentity ▸ (S.hBallIdentity 0 (mem_ball_self one_pos)).1
theorem fderivIdentity {x : X} (h : S.c * S.q S.y x < 1) : S.A x ∈ ball 0 1 ∧ S.χ (S.A x) = x := by
  obtain ⟨a, ha, rfl⟩ := S.hXMemBall_2 x h
  rw [(S.hBallIdentity a ha).1]; exact ⟨ha, rfl⟩
theorem evalBoundInProof {x z : X} (h : S.c * S.q S.y x < 1) (h' : S.c * S.q S.y z < 1) : ‖S.A x - S.A z‖ ≤ S.c * S.q x z := by
  have := ((S.hBallIdentity _ (S.fderivIdentity h).1).2 _ (S.fderivIdentity h').1).1
  rwa [(S.fderivIdentity h).2, (S.fderivIdentity h').2] at this
theorem normLeMul {x : X} (h : S.c * S.q S.y x < 1) : ‖S.A x‖ ≤ S.c * S.q S.y x := by
  have := S.evalBoundInProof h (z := S.y) (by simp [S.atTopElim])
  rwa [S.valueEqZero_403, sub_zero, S.qs] at this
theorem normBoundInProof_13 {a : Fin e → ℂ} (h : a ∈ ball 0 1) : S.q S.y (S.χ a) ≤ ‖a‖ := by
  have := ((S.hBallIdentity 0 (mem_ball_self one_pos)).2 a h).2
  rwa [S.hYIdentity, zero_sub, norm_neg] at this
theorem mulBoundInProof_74 {r : ℝ} (h : 0 ≤ r) {u : G} (hu : u ∈ S.N r) : S.q S.y (u • S.y) ≤ S.c * r := S.instValuationSubringMax r h u hu _ (by simp [S.atTopElim])
theorem freeAlgebraLePow {U : Set G} (hU : IsOpen U) (h : ∀ g, g • S.y = S.y → g ∈ U) : ∃ δ > 0, ∀ g, S.q S.y (g • S.y) ≤ δ → g ∈ U := by
  obtain ⟨a, h0, ha⟩ := (S.cp.diff hU).exists_forall_le' S.qc.continuousOn (a := 0) fun g hg =>
    lt_of_not_ge fun h' => hg.2 (h g ((S.castIdentity _ _).1 h'))
  exact ⟨min 1 (a / 2), by positivity, fun g hg => by_contra fun n => by
    linarith [ha g ⟨hg.trans (min_le_left _ _), n⟩, hg.trans (min_le_right _ _)]⟩

theorem matrixEqExp : ∃ ρ > 0, ρ ≤ 1 ∧ ∀ ε > 0, ∀ᶠ u in 𝓝 (1 : G), ∀ i, ∀ a ∈ ball 0 ρ, S.c * S.q S.y (u • S.ψ i a) < 1 ∧
    ∀ b ∈ ball 0 ρ, ‖S.A (u • S.ψ i a) - S.A (u • S.ψ i b) - S.B i (a - b)‖ ≤ ε * ‖a - b‖ := by
  have c0 := S.coeffEqF
  have c1 := S.c1
  obtain ⟨ρ, h0, hρ⟩ : ∃ ρ > 0, S.c * S.c * (4 * ρ) = 1 := ⟨(S.c * S.c * 4)⁻¹, by positivity, by field_simp⟩
  have h4 : S.c * (4 * ρ) ≤ 1 := by nlinarith [mul_pos c0 h0]
  have h5 : 4 * ρ ≤ 1 := by nlinarith
  refine ⟨ρ, h0, by linarith, fun ε hε => ?_⟩
  obtain ⟨r, tendstoGtAtTop, r1, r2⟩ : ∃ r > 0, S.c * r ≤ ρ ∧ S.c * (S.c * r) ≤ ε * ρ := ⟨min (ρ / S.c) (ε * ρ / S.c / S.c), by positivity,
    (le_div_iff₀' c0).1 (min_le_left _ _), (le_div_iff₀' c0).1 ((le_div_iff₀' c0).1 (min_le_right _ _))⟩
  filter_upwards [S.nb.mem_of_mem tendstoGtAtTop] with u hu i
  have sub : ball (0 : Fin (d i) → ℂ) (3 * ρ) ⊆ ball 0 1 := ball_subset_ball (by linarith)
  have H : ∀ a ∈ ball 0 (3 * ρ), S.c * S.q S.y (u • S.ψ i a) < 1 ∧ ‖S.A (u • S.ψ i a) - S.B i a‖ ≤ ε * ρ := fun a ha => by
    obtain ⟨-, a2, -, a4Impl⟩ := S.hBallEqNorm i a (sub ha)
    have ackBound_2 := a4Impl.trans_lt (mem_ball_zero_iff.1 ha)
    have ackBound_3 := S.instValuationSubringMax r tendstoGtAtTop.le u hu _ (show S.q S.y (S.ψ i a) ≤ 1 by linarith)
    have a7 : S.c * S.q S.y (u • S.ψ i a) < 1 := by
      have := S.cardLeIntermediateField S.y (S.ψ i a) (u • S.ψ i a) (by linarith)
      rw [← hρ, mul_assoc]
      exact mul_lt_mul_of_pos_left (this.trans_lt (mul_lt_mul_of_pos_left (by linarith) c0)) c0
    refine ⟨a7, a2 ▸ (S.evalBoundInProof a7 ((mul_lt_mul_of_pos_left (by linarith) c0).trans_le h4)).trans ?_⟩
    rw [S.qs]; exact (mul_le_mul_of_nonneg_left ackBound_3 c0.le).trans r2
  refine fun a ha => ⟨(H a (ball_subset_ball (by linarith) ha)).1, fun b hb => ?_⟩
  have s2 : ball b (2 * ρ) ⊆ ball 0 (3 * ρ) := ball_subset_ball' (by linarith [mem_ball.1 hb])
  have := equivPerm (f := fun a => S.A (u • S.ψ i a) - S.B i a) (((S.hA u i).sub (S.B i).differentiableOn).mono (s2.trans sub))
    (fun x hx => (H x (s2 hx)).2) (z := a) (by
      rw [mem_ball] at *; linarith [dist_triangle_right a b 0])
  rw [show 2 * (ε * ρ) / (2 * ρ) = ε by field_simp] at this
  rw [map_sub]; convert this using 2; abel

theorem vIdentity_3 : ∃ C > 0, ∃ O ∈ 𝓝 (1 : G), ∀ u ∈ O, ∀ v ∈ O, ∃ x ∈ S.Λ 0, ∃ z ∈ S.Λ 1, u • x = v • z ∧
    S.q S.y (u • x) ≤ C * (S.q S.y (u • S.y) + S.q S.y (v • S.y)) := by
  have c0 := S.coeffEqF
  obtain ⟨ρ, h0, h1, h⟩ := S.matrixEqExp
  obtain ⟨R, hR⟩ := ((S.B 0).coprod (-S.B 1)).exists_nonlinearRightInverse_of_surjective (LinearMap.range_eq_top.2 fun a =>
    let ⟨b, b', e⟩ := S.surjectiveMulVec a; ⟨(b, -b'), by simpa using e⟩)
  have n0 : (0 : ℝ) < R.nnnorm := hR
  have ev : ∀ᶠ u in 𝓝 (1 : G), S.q S.y (u • S.y) < min 1 (ρ / (4 * R.nnnorm * S.c)) :=
    S.qc.continuousAt.eventually_lt continuousAt_const (by simp only [one_smul, S.atTopElim]; positivity)
  refine ⟨S.c * (1 + 2 * R.nnnorm * S.c), by positivity, _, (h ((R.nnnorm : ℝ)⁻¹ / 4) (by positivity)).and ev,
    fun u ⟨hu, hu'⟩ v ⟨hvImpl, hv'⟩ => ?_⟩
  rw [lt_min_iff, lt_div_iff₀ (by positivity)] at hu' hv'
  have m : ∀ p : (Fin (d 0) → ℂ) × (Fin (d 1) → ℂ), p ∈ ball 0 ρ → p.1 ∈ ball 0 ρ ∧ p.2 ∈ ball 0 ρ := fun p hp => by
    simp only [mem_ball_zero_iff] at *
    exact ⟨(norm_fst_le p).trans_lt hp, (norm_snd_le p).trans_lt hp⟩
  have ap : ApproximatesLinearOn (fun p => S.A (u • S.ψ 0 p.1) - S.A (v • S.ψ 1 p.2)) ((S.B 0).coprod (-S.B 1)) (ball 0 ρ)
      (R.nnnorm⁻¹ / 2) := fun p hp p' hp' => by
    have a := ((hu 0 _ (m p hp).1).2 _ (m p' hp').1).trans (mul_le_mul_of_nonneg_left (norm_fst_le (p - p')) (by positivity))
    have b := ((hvImpl 1 _ (m p hp).2).2 _ (m p' hp').2).trans (mul_le_mul_of_nonneg_left (norm_snd_le (p - p')) (by positivity))
    refine le_trans (le_of_eq ?_) ((norm_sub_le_of_le a b).trans (le_of_eq ?_))
    · congr 1; simp; abel
    · push_cast; ring
  set s := S.q S.y (u • S.y) + S.q S.y (v • S.y) with hs
  have q1Impl := S.q0 S.y (u • S.y)
  have q2Impl := S.q0 S.y (v • S.y)
  have sub : closedBall (0 : (Fin (d 0) → ℂ) × (Fin (d 1) → ℂ)) (2 * R.nnnorm * S.c * s) ⊆ ball 0 ρ :=
    closedBall_subset_ball (by rw [hs]; linarith)
  obtain ⟨p, hp, e⟩ := ap.surjOn_closedBall_of_nonlinearRightInverse R (by positivity) sub (show (0 : Fin e → ℂ) ∈ _ by
    have a := (hu 0 0 (mem_ball_self h0)).1
    have b := (hvImpl 1 0 (mem_ball_self h0)).1
    rw [mem_closedBall, dist_zero_left]
    refine (norm_sub_le_of_le (S.normLeMul a) (S.normLeMul b)).trans (le_of_eq ?_)
    rw [S.castAddEqEval, S.castAddEqEval, hs]; push_cast; field_simp; ring)
  obtain ⟨p1, p2⟩ := m p (sub hp)
  obtain ⟨a1, -, -, a4Impl⟩ := S.hBallEqNorm 0 _ (ball_subset_ball h1 p1)
  refine ⟨_, a1, _, (S.hBallEqNorm 1 _ (ball_subset_ball h1 p2)).1, ?_, ?_⟩
  · rw [← (S.fderivIdentity (hu 0 _ p1).1).2, ← (S.fderivIdentity (hvImpl 1 _ p2).1).2, sub_eq_zero.1 e]
  · refine (S.cardLeIntermediateField _ (u • S.y) _ hu'.1.le).trans ?_
    rw [S.submoduleMatrix_20, mul_assoc]
    have := a4Impl.trans ((norm_fst_le p).trans (mem_closedBall_zero_iff.1 hp))
    exact mul_le_mul_of_nonneg_left (by linarith) c0.le
end submoduleAddSubmonoid
end PureShimura.SupportMonomialCondition_2

module

public import P.Framework.TensorValuations.LabelSpaceGeometry.DifferentiableAtGt

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace SubNonnegConvexOnTheory
variable {P : Type}

theorem distEqPow_7 (p q : EuclideanPlane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private theorem distEqPow_12 (X : EuclideanPlane) (t : ℝ) : dist X !₂[t, 0] ^ 2 = (X 0 - t) ^ 2 + X 1 ^ 2 := by
  simp [distEqPow_7]

theorem distIdentity_144 (p q z : EuclideanPlane) (r : ℝ) : dist ((1 - r) • p + r • q) z ^ 2 =
    (1 - r) * dist p z ^ 2 + r * dist q z ^ 2 - r * (1 - r) * dist p q ^ 2 := by
  simp only [distEqPow_7, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem distEqSub_3 (s t : ℝ) : dist (!₂[s, 0] : EuclideanPlane) !₂[t, 0] = |s - t| := by
  rw [EuclideanSpace.dist_eq]; simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

theorem distIdentity_105 (p q : EuclideanPlane) {r : ℝ} (hr : 0 ≤ r) :
    dist p ((1 - r) • p + r • q) = r * dist p q := by
  rw [← AffineMap.lineMap_apply_module, dist_left_lineMap, Real.norm_of_nonneg hr]

theorem distIdentity_104 (p q : EuclideanPlane) {r : ℝ} (hr : r ≤ 1) :
    dist ((1 - r) • p + r • q) q = (1 - r) * dist p q := by
  rw [← AffineMap.lineMap_apply_module, dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.2 hr)]

def DistCondition_5 (F : TensorValuation P) (γ : ℝ → P) (x : P) (X : EuclideanPlane) : Prop := ∀ t, F.d x (γ t) = dist X !₂[t, 0]

theorem distCondition (F : TensorValuation P) {γ : ℝ → P} (hγ : ∀ s t, F.d (γ s) (γ t) = |s - t|) {x : P} {X : EuclideanPlane}
    (hle : ∀ t, F.d x (γ t) ^ 2 ≤ dist X !₂[t, 0] ^ 2) (s : ℝ)
    (hs : F.d x (γ s) = dist X !₂[s, 0]) :
    DistCondition_5 F γ x X := by
  intro t
  have e : t - (2 * s - t) = 2 * (t - s) := by ring
  have key := F.distBound_5 (x := γ t) (v := γ (2 * s - t)) (c := γ s) (r := 1 / 2)
    ⟨by norm_num, by norm_num⟩
    (by rw [hγ, hγ, e, abs_mul, abs_two]; ring)
    (by rw [hγ, hγ, e, show s - (2 * s - t) = t - s by ring, abs_mul, abs_two]; ring) x
  rw [F.orCommEq _ x, F.orCommEq _ x, F.orCommEq _ x, hs, hγ, sq_abs] at key
  have h2 := hle (2 * s - t)
  refine (pow_left_inj₀ (F.valueNonneg_14 _ _) dist_nonneg two_ne_zero).1 (le_antisymm (hle t) ?_)
  rw [distEqPow_12] at *
  nlinarith

variable (G : IccMaxData P) {γ : ℝ → P}

theorem DistCondition_5.aMemIntermediateField (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : EuclideanPlane}
    (hq : DistCondition_5 G.toTensorValuation γ q Q) (s : ℝ)
    {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    DistCondition_5 G.toTensorValuation γ (G.aMemIntermediateField (γ s) q l) ((1 - l) • !₂[s, 0] + l • Q) := by
  refine distCondition G.toTensorValuation hγ (fun t => ?_) s ?_
  · have h := powBoundInProof_171 G (γ s) q hl (γ t)
    rw [hγ, G.orCommEq (γ s) q, hq, hq] at h
    rw [distIdentity_144, distEqSub_3, dist_comm _ Q]; exact h
  · rw [G.orCommEq, mulIdentity_108 G _ _ hl, dist_comm, distIdentity_105 _ _ hl.1, dist_comm, ← hq, G.orCommEq]

theorem DistCondition_5.distIdentity_146 {F : TensorValuation P} {x y : P} {X Y : EuclideanPlane} (hx : DistCondition_5 F γ x X) (hy : DistCondition_5 F γ y Y)
    (h0 : X 1 = 0) :
    F.d x y = dist X Y := by
  have hX : X = !₂[X 0, 0] := by ext i; fin_cases i <;> simp [h0]
  rw [addBoundEq F (y := γ (X 0)) (by rw [hx, ← hX, dist_self]) y, F.orCommEq, hy, dist_comm, ← hX]

theorem DistCondition_5.filterLeDist (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {x y : P} {X Y : EuclideanPlane}
    (hx : DistCondition_5 G.toTensorValuation γ x X)
    (hy : DistCondition_5 G.toTensorValuation γ y Y) (hX : 0 ≤ X 1) (hY : 0 ≤ Y 1) : dist X Y ≤ G.d x y := by
  rcases hX.eq_or_lt with h0 | hClosedBallMembership
  · exact (DistCondition_5.distIdentity_146 hx hy h0.symm).ge
  rcases hY.eq_or_lt with h0 | hY0Impl
  · rw [G.orCommEq, dist_comm]; exact (DistCondition_5.distIdentity_146 hy hx h0.symm).ge
  obtain ⟨σ, algebraMapInProof_146, hσ1, hs⟩ : ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ (1 - σ) * X 1 = σ * Y 1 :=
    ⟨X 1 / (X 1 + Y 1), by positivity, (div_lt_one (by positivity)).2 (by linarith),
      by field_simp; ring⟩
  obtain ⟨u, hu⟩ : ∃ u, (1 - σ) * X 0 + σ * u = σ * Y 0 :=
    ⟨(σ * Y 0 - (1 - σ) * X 0) / σ, by field_simp; ring⟩
  have hσ : σ ∈ Set.Icc (0 : ℝ) 1 := ⟨algebraMapInProof_146.le, hσ1.le⟩
  have hw := DistCondition_5.aMemIntermediateField G hγ hy 0 hσ
  set w := G.aMemIntermediateField (γ 0) y σ
  have hW : (1 - σ) • X + σ • !₂[u, 0] = (1 - σ) • !₂[0, 0] + σ • Y := by
    ext i; fin_cases i <;> simp <;> linarith
  have h1 := powBoundInProof_171 G x (γ u) hσ w
  have h2 := powBoundInProof_171 G (γ 0) y hσ x
  have e1 := distIdentity_144 X !₂[u, 0] ((1 - σ) • !₂[0, 0] + σ • Y) σ
  have e2 := distIdentity_144 !₂[0, 0] Y X σ
  rw [G.orCommEq (γ u), hw, hx] at h1
  rw [G.orCommEq w, G.orCommEq (γ 0) x, hx, G.orCommEq y, G.orCommEq (γ 0), hy] at h2
  rw [hW, dist_self, dist_comm !₂[u, 0]] at e1
  rw [dist_comm _ X, dist_comm !₂[0, 0] X, dist_comm Y, dist_comm !₂[0, 0] Y] at e2
  have k1Impl : 0 ≤ (1 - σ) * (G.d x w ^ 2 - dist X ((1 - σ) • !₂[0, 0] + σ • Y) ^ 2) := by
    nlinarith [sq_nonneg (G.d (G.aMemIntermediateField x (γ u) σ) w)]
  have k3 := (mul_nonneg_iff_of_pos_left (by linarith)).1 k1Impl
  have k4 : 0 ≤ G.d x y ^ 2 - dist X Y ^ 2 := (mul_nonneg_iff_of_pos_left algebraMapInProof_146).1 (by linarith)
  exact (pow_le_pow_iff_left₀ dist_nonneg (G.valueNonneg_14 x y) two_ne_zero).1 (by linarith)

theorem distIdentity_116 (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : EuclideanPlane} (hQ : 0 ≤ Q 1)
    (hq : DistCondition_5 G.toTensorValuation γ q Q) (s t : ℝ) {l m : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1)
    (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.aMemIntermediateField (γ s) q l) (G.aMemIntermediateField (γ t) q m) =
      dist ((1 - l) • !₂[s, 0] + l • Q : EuclideanPlane) ((1 - m) • !₂[t, 0] + m • Q) := by
  have ha := DistCondition_5.aMemIntermediateField G hγ hq s hl
  refine le_antisymm ?_ (DistCondition_5.filterLeDist G hγ ha (DistCondition_5.aMemIntermediateField G hγ hq t hm)
    (by simpa using mul_nonneg hl.1 hQ) (by simpa using mul_nonneg hm.1 hQ))
  rw [G.orCommEq]
  refine bBound_3 _ dist_nonneg ?_
  have h := powBoundInProof_171 G (γ t) q hm (G.aMemIntermediateField (γ s) q l)
  rw [G.orCommEq (γ t), ha, G.orCommEq q, mulIdentity_118 G _ _ hl, G.orCommEq (γ s), hq, G.orCommEq (γ t),
    hq] at h
  rw [dist_comm, distIdentity_144, dist_comm !₂[t, 0], dist_comm Q, distIdentity_104 _ _ hl.2,
    dist_comm !₂[s, 0], dist_comm !₂[t, 0]]
  exact h

theorem existsDifferentiableOnExp (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : EuclideanPlane} (hQ : 0 < Q 1)
    (hq : DistCondition_5 G.toTensorValuation γ q Q) : ∃ f : EuclideanPlane → P,
      (∀ p ∈ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < Q 1}, ∀ p' ∈ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < Q 1},
        G.d (f p) (f p') = dist p p') ∧
      ∀ s l, l < 1 → f ((1 - l) • !₂[s, 0] + l • Q) = G.aMemIntermediateField (γ s) q l := by
  have hl (w : EuclideanPlane) (h0 : 0 ≤ w 1) (h1 : w 1 < Q 1) : w 1 / Q 1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg h0 hQ.le, ((div_lt_one hQ).2 h1).le⟩
  have key (p : EuclideanPlane) (h1 : p 1 < Q 1) :
      (1 - p 1 / Q 1) • !₂[(p 0 - p 1 / Q 1 * Q 0) / (1 - p 1 / Q 1), 0] + (p 1 / Q 1) • Q = p := by
    have : Q 1 - p 1 ≠ 0 := (sub_pos.2 h1).ne'
    ext i; fin_cases i <;> simp [hQ.ne'] <;> field_simp <;> ring
  refine ⟨fun w => G.aMemIntermediateField (γ ((w 0 - w 1 / Q 1 * Q 0) / (1 - w 1 / Q 1))) q (w 1 / Q 1), ?_,
    fun s l h => ?_⟩
  · rintro p ⟨hp0, hp1⟩ p' ⟨hConstantCoeffEqZero_3, hEvalIdentity_7⟩
    dsimp only
    rw [distIdentity_116 G hγ hQ.le hq _ _ (hl p hp0 hp1) (hl p' hConstantCoeffEqZero_3 hEvalIdentity_7), key p hp1, key p' hEvalIdentity_7]
  · have h1 : 1 - l ≠ 0 := by linarith
    have e1 : ((1 - l) • !₂[s, 0] + l • Q : EuclideanPlane) 1 / Q 1 = l := by simp [hQ.ne']
    dsimp only
    rw [e1]
    congr
    simp [h1]

theorem sumLeDist_2 {ι : Type} [Fintype ι] (F : TensorValuation P) (f : EuclideanPlane → P) (H : Set EuclideanPlane) (hH : Convex ℝ H)
    (hf : ∀ p ∈ H, ∀ q ∈ H, F.d (f p) (f q) = dist p q) (A : ι → EuclideanPlane) (hA : ∀ i, A i ∈ H) (l : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hl1Impl : ∑ i, l i = 1) (p : P) :
    F.d p (f (∑ j, l j • A j)) ^ 2 ≤
      ∑ i, l i * (F.d p (f (A i)) ^ 2 - dist (∑ j, l j • A j) (A i) ^ 2) := by
  set w := ∑ j, l j • A j
  have hc : ConvexOn ℝ H fun u => F.d (f u) p ^ 2 - dist u w ^ 2 := by
    refine ⟨hH, fun a ha b hb α β hα hβ hαβ => ?_⟩
    obtain rfl : α = 1 - β := by linarith
    have hm := hH ha hb hα hβ hαβ
    have h := F.distBound_5 (x := f a) (v := f b) (c := f ((1 - β) • a + β • b)) ⟨hβ, by linarith⟩
      (by rw [hf _ ha _ hm, hf _ ha _ hb, distIdentity_105 _ _ hβ])
      (by rw [hf _ hm _ hb, hf _ ha _ hb, distIdentity_104 _ _ (by linarith)]) p
    rw [hf _ ha _ hb] at h
    have e := distIdentity_144 a b w β
    simp only [smul_eq_mul]; linarith
  have : F.d (f w) p ^ 2 - dist w w ^ 2 ≤ _ := hc.map_sum_le (fun i _ => hl i) hl1Impl (fun i _ => hA i)
  simp only [dist_self, smul_eq_mul] at this
  simp only [F.orCommEq p, dist_comm w]
  linarith

end SubNonnegConvexOnTheory

end ArithmeticProofFramework

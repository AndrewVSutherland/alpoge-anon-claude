import Mathlib
import P.EllipticTranscendence.PfaffianZeroCounting.PiecewiseUpdateElimInl

set_option autoImplicit false

namespace SiegelOptimalBounds.BallEvalCondition_2

open ModularRelationBounds.K ModularRelationBounds.K.FderivProdMkDivImTheory ModularRelationBounds.K.ContDiffFstContinuousInvFunTheory ModularRelationBounds.K.OfIsUnitDetFinrankEqOneIffTheory ModularRelationBounds.K.CompContDiffOnImCLMTheory Set Module MeasureTheory Filter Topology Function

theorem addGt_169 {X μ : Type} [Fintype μ] {C : HasDerivAtCondition X} {d e : ℕ} (m : (μ → ℝ) →L[ℝ] (μ → ℝ) →L[ℝ] μ → ℝ) {a b : X → μ → ℝ}
    (ha : AddSubmonoidNormedAddCommGroup C d a) (hb : AddSubmonoidNormedAddCommGroup C e b) : AddSubmonoidNormedAddCommGroup C (d + e) fun x => m (a x) (b x) := fun φ => by
  classical
  exact .congr (fun x _ => ((φ.comp (m (a x))).toLinearMap.pi_apply_eq_sum_univ (b x)).trans
    (Finset.sum_congr rfl fun i _ => mul_comm _ _)) (coeffIdentity_14 Finset.univ fun i =>
      .mul (ha (φ.comp (m.flip fun j => if i = j then 1 else 0))) (hb (.proj i)))

theorem mulIdentity_41 {X κ μ ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Fintype κ] [Fintype μ]
    [Fintype ι] [Nonempty ι] {C : HasDerivAtCondition X} {y : ℕ} {ξ : X → X →L[ℝ] X} {b : ℕ → ℕ} (submoduleInProof_8 : Monotone b) (hC : SmoothSmoothBijContDiffOnData C y ξ)
    (hb : NormedAddCommGroupNormedSpace_4 C b) (hy : 16 ≤ y) (h1 : finrank ℝ X = Fintype.card κ) (h2 : Fintype.card κ ≤ y) (h3 : Fintype.card μ ≤ y)
    (h4 : Fintype.card ι ≤ y) (m : (μ → ℝ) →L[ℝ] (μ → ℝ) →L[ℝ] μ → ℝ) (o : μ → ℝ)
    (as : ∀ u v w, m (m u v) w = m u (m v w)) (oneMemPow : ∀ u, m u o = u) (powBoundInProof : ∀ u, m o u = u) (oneBound : ‖o‖ ≤ 1)
    (nm : ∀ u v, ‖m u v‖ ≤ y * ‖u‖ * ‖v‖) (c c' : X → μ → ℝ) (Ω : X → X → μ → ℝ) (ψ : ι → X → ℝ)
    (cd : ContDiffOn ℝ 1 c C.U) (hGt_22 : ∀ e, AddSubmonoidNormedAddCommGroup C y fun x => Ω x e) (addSubmonoidInProof_15 : ∀ j, addSubmonoidInProof C y (ψ j))
    (h : ∀ x ∈ C.U, m (c x) (c' x) = o ∧ m (c' x) (c x) = o ∧ ‖c x‖ ≤ y ∧ ‖c' x‖ ≤ y ∧ (∀ j, |ψ j x| ≤ y) ∧
      (∀ e, fderiv ℝ c x (ξ x e) = m (c x) (Ω x e)) ∧ ∀ ζ, ∃ j, ‖fderiv ℝ c x ζ‖ ≤ y * |fderiv ℝ (ψ j) x ζ|)
    (F : X × (μ → ℝ) → κ → ℝ) (morGt_2 : AddSubmonoidNormedAddCommGroup (C.ext (μ → ℝ)) y F) {N : ℕ} (hN : 0 ∈ IsClosedIsOpenCondition C.U (fun x => F (x, c x)) N) :
    N ≤ (y ^ 12) ^ y * b ((y ^ 2) ^ (2 * y + 1)) := by
  classical
  have y1Impl : (16 : ℝ) ≤ y := by exact_mod_cast hy
  have sqrtInProof := hC.smooth.1
  have hContDiffOnEqBy : ContDiffOn ℝ 1 c' C.U := by
    have u : ∀ x ∈ C.U, ∃ u : ((μ → ℝ) →L[ℝ] μ → ℝ)ˣ, m (c x) = u ∧ c' x = Ring.inverse (m (c x)) o := fun x hx =>
      have ⟨u, u1, primrecGtUnpair⟩ : ∃ u : ((μ → ℝ) →L[ℝ] μ → ℝ)ˣ, m (c x) = u ∧ m (c' x) = ↑u⁻¹ :=
        ⟨⟨m (c x), m (c' x), ContinuousLinearMap.ext fun v => (as _ _ v).symm.trans (by rw [(h x hx).1, powBoundInProof]; rfl),
          ContinuousLinearMap.ext fun v => (as _ _ v).symm.trans (by rw [(h x hx).2.1, powBoundInProof]; rfl)⟩, rfl, rfl⟩
      ⟨u, u1, by rw [u1, Ring.inverse_unit, ← primrecGtUnpair, oneMemPow]⟩
    refine ContDiffOn.congr (ContDiffOn.clm_apply (fun x hx => ?_) contDiffOn_const) fun x hx => (u x hx).choose_spec.2
    obtain ⟨v, e, -⟩ := u x hx
    exact ContDiffAt.comp_contDiffWithinAt (g := Ring.inverse) x (e ▸ contDiffAt_ringInverse ℝ v)
      (m.contDiff.comp_contDiffOn cd x hx)
  have submoduleMatrix := (detLogExtendIff X (μ → ℝ) C y ξ (by omega) hC).2.1
  have N2 := (detLogExtendIff _ (μ → ℝ) _ y _ (by omega) submoduleMatrix).2.1
  have hSmoothIdentity_2 := N2.smooth.1
  let P : (X × (μ → ℝ)) × (μ → ℝ) → μ → ℝ := fun p => m p.2 p.1.2
  let l : (X × (μ → ℝ)) × (μ → ℝ) → μ → ℝ := fun p => m (P p) (c' p.1.1)
  have pPImpl : AddSubmonoidNormedAddCommGroup ((C.ext (μ → ℝ)).ext (μ → ℝ)) 2 P := addGt_169 (d := 1) (e := 1) m (fun φ => .gen (Or.inr ⟨φ, rfl⟩))
    fun φ => addSubmonoidGt_2 (f := fun p : X × (μ → ℝ) => φ p.2) (.gen (Or.inr ⟨φ, rfl⟩))
  have cl : ContDiffOn ℝ 1 l ((C.ext (μ → ℝ)).ext (μ → ℝ)).U :=
    (m.contDiff.comp_contDiffOn (contDiffOnInProof N2.smooth pPImpl)).clm_apply (hContDiffOnEqBy.comp (by fun_prop) fun p hp => hp.1.1)
  have supportEqUpdate := fun x hx => (cd.differentiableOn one_ne_zero).differentiableAt (sqrtInProof.mem_nhds (x := x) hx)
  have dl := fun p hp => (cl.differentiableOn one_ne_zero).differentiableAt (hSmoothIdentity_2.mem_nhds (x := p) hp)
  have cc : ∀ x ∈ C.U, ∀ v, m (m v (c x)) (c' x) = v ∧ m (m v (c' x)) (c x) = v := fun x hx v =>
    ⟨by rw [as, (h x hx).1, oneMemPow], by rw [as, (h x hx).2.1, oneMemPow]⟩
  have derivationSubmodule : ∀ p ζ, fderiv ℝ P p ζ = m p.2 ζ.1.2 + m ζ.2 p.1.2 := fun p ζ => by
    rw [HasFDerivAt.fderiv (f := P) (m.hasFDerivAt_of_bilinear hasFDerivAt_snd (hasFDerivAt_fst.snd))]; rfl
  have key : ∀ p ∈ ((C.ext (μ → ℝ)).ext (μ → ℝ)).U, ∀ ζ,
      m (fderiv ℝ l p ζ) (c p.1.1) = fderiv ℝ P p ζ - m (l p) (fderiv ℝ c p.1.1 ζ.1.1) := fun p hp ζ => by
    rw [((m.hasFDerivAt_of_bilinear (dl p hp).hasFDerivAt ((supportEqUpdate _ hp.1.1).hasFDerivAt.comp p
      (hasFDerivAt_fst.fst))).congr_of_eventuallyEq (f₁ := P)
        (mem_of_superset (hSmoothIdentity_2.mem_nhds hp) fun q hq => (cc _ hq.1.1 _).2.symm)).fderiv]
    exact eq_sub_of_add_eq' rfl
  have powBoundInProof_14 : ∀ n ∈ Metric.ball o (1 / (2 * y) : ℝ), ‖n‖ ≤ 2 ∧ ∀ v, m n v = 0 → v = 0 := fun n hn => by
    have a : y * ‖o - n‖ < 1 / 2 := by
      rw [Metric.mem_ball', dist_eq_norm, lt_div_iff₀ (by positivity)] at hn; linarith
    refine ⟨by nlinarith [norm_sub_norm_le n o, norm_sub_rev n o, norm_nonneg (o - n)], fun v e => ?_⟩
    have := nm (o - n) v
    rw [map_sub, ContinuousLinearMap.sub_apply, e, powBoundInProof, sub_zero] at this
    exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg v])
  have hd : finrank ℝ ((X × (μ → ℝ)) × (μ → ℝ)) = Fintype.card κ + Fintype.card μ + Fintype.card μ := by simp [h1]
  have powerSeriesCoeff_14 : ∀ i, addSubmonoidInProof ((C.ext (μ → ℝ)).ext (μ → ℝ)) (3 * y) fun p => Sum.elim (F p.1) p.2 i := by
    rintro (i | i)
    exacts [(addSubmonoidGt_2 (morGt_2 (.proj i))).mono (by omega), (addSubmonoidInProof.gen (Or.inr ⟨.proj i, rfl⟩)).mono (by omega)]
  have maxInProof : (y : ℝ) ^ 2 ≤ y ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have main := avImpl (N := N) (K := 3 * y ^ 4) (l := l) (ψ := Sum.elim (fun j p => ψ j p.1.1) fun a p => P p a)
    (g := fun n => Sum.elim (0 : κ → ℝ) n) (Metric.isOpen_ball (x := o) (ε := 1 / (2 * y))) (by simp [hd])
    (continuous_pi (by rintro (i | i); exacts [continuous_const, continuous_apply i])) Finset.univ submoduleInProof_8
    ((smoothBijSmooth.1 _ _ y _).1 (3 * y) (by omega) N2) (continuousLinearEquivProdAssoc submoduleMatrix.smooth (continuousLinearEquivProdAssoc hC.smooth hb))
    ⟨cl, ⟨fun p => m.flip (c p.1.1), fun p hp u v e => by
        rw [← (cc _ hp.1.1 u).1, show m u _ = m v _ from e, (cc _ hp.1.1 v).1], fun e φ => .congr (fun p hp => by
        have e1 : m (P p) (Ω p.1.1 e.1.1) = m (l p) (fderiv ℝ c p.1.1 (ξ p.1.1 e.1.1)) := by
          rw [(h _ hp.1.1).2.2.2.2.2.1, ← as, show m (l p) _ = P p from (cc _ hp.1.1 (P p)).2]
        beta_reduce
        rw [m.flip_apply, key p hp, map_sub, neg_one_mul, ← sub_eq_add_neg, e1]
        rfl) ((addSubmonoidGtAdd (addGtFderiv submoduleMatrix_46 N2 pPImpl e φ) (addGt_169 m pPImpl (fun φ => addSubmonoidGt_2 (addSubmonoidGt_2 (hGt_22 e.1.1 φ))) φ)
          (-1)).mono (by omega))⟩,
      by rintro (j | a); exacts [(addSubmonoidGt_2 (addSubmonoidGt_2 (addSubmonoidInProof_15 j))).mono (by omega), (pPImpl (.proj a)).mono (by omega)],
      fun p hp hB => by
        obtain ⟨-, -, b1Impl, b2Impl, b3Impl, -, b4Impl⟩ := h _ hp.1.1
        have pointSubmoduleLePow := (powBoundInProof_14 _ hB).1
        push_cast
        refine ⟨?_, fun a ζ => ?_⟩
        · rintro (j | a)
          · exact (b3Impl j).trans (by nlinarith)
          · refine (norm_le_pi_norm (P p) a).trans ((congrArg norm (cc _ hp.1.1 (P p)).2).ge.trans ((nm (l p) _).trans ?_))
            exact le_trans (b := (y : ℝ) * 2 * y) (by gcongr) (by nlinarith [sq_nonneg (y : ℝ)])
        obtain ⟨j, hj⟩ := Finite.exists_max fun j => |fderiv ℝ (Sum.elim (fun j p => ψ j p.1.1) (fun a p => P p a) j) p ζ|
        refine ⟨j, ?_⟩
        have t0 := abs_nonneg (fderiv ℝ (Sum.elim (fun j p => ψ j p.1.1) (fun a p => P p a) j) p ζ)
        generalize |fderiv ℝ (Sum.elim (fun j p => ψ j p.1.1) (fun a p => P p a) j) p ζ| = t at hj t0
        have t1 : ‖fderiv ℝ P p ζ‖ ≤ t := (pi_norm_le_iff_of_nonneg t0).2 fun a =>
          (congrArg abs (fderivIdentity_13 (differentiableAtInProof submoduleMatrix_46 N2.smooth pPImpl hp) ζ a)).le.trans (hj (.inr a))
        obtain ⟨j, t2⟩ := b4Impl ζ.1.1
        have t3Impl := hj (.inl j)
        rw [Sum.elim_inl, HasFDerivAt.fderiv (f := fun p : (X × (μ → ℝ)) × (μ → ℝ) => ψ j p.1.1)
          ((differentiableAtInProof_2 hC.smooth (addSubmonoidInProof_15 j) hp.1.1).hasFDerivAt.comp p (hasFDerivAt_fst.fst))] at t3Impl
        have univPiFinset : ‖m (l p) (fderiv ℝ c p.1.1 ζ.1.1)‖ ≤ y * 2 * (y * t) :=
          (nm _ _).trans (by gcongr; exact t2.trans (mul_le_mul_of_nonneg_left t3Impl y.cast_nonneg))
        rw [← fderivIdentity_13 (dl p hp), ← (cc _ hp.1.1 (fderiv ℝ l p ζ)).1, key p hp]
        refine (norm_le_pi_norm _ a).trans ((nm _ _).trans (le_trans (b := y * (t + y * 2 * (y * t)) * y) ?_ ?_))
        · gcongr
          exact norm_sub_le_of_le t1 univPiFinset
        · nlinarith [mul_le_mul_of_nonneg_right maxInProof t0]⟩ (by omega) (by omega) powerSeriesCoeff_14 0
  obtain ⟨Z, z1Impl, z2Impl⟩ := hN
  replace main := le_trans (mul_le_mul_right (measure_mono (s := Metric.ball o (1 / (2 * y))) fun n hn => by
    refine ⟨hn, Z.image fun x => ((x, c x), n), z1Impl.trans (Finset.card_image_of_injective _ fun _ _ e =>
      congrArg (fun p : (X × (μ → ℝ)) × (μ → ℝ) => p.1.1) e).ge, fun p hp => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨⟨hU, inj⟩, hz⟩ := z2Impl x hx
    have hp : ((x, c x), n) ∈ ((C.ext (μ → ℝ)).ext (μ → ℝ)).U := ⟨⟨hU, trivial⟩, trivial⟩
    have ln : l ((x, c x), n) = n := (cc x hU n).1
    refine ⟨⟨hp, (injective_iff_map_eq_zero _).2 fun ζ e => ?_⟩, by simp only [ln, hz, Finset.piecewise_univ]⟩
    have natStarIdentityGt := differentiableAtInProof submoduleMatrix_46 submoduleMatrix.smooth morGt_2 hp.1
    rw [fderivEqElim_2 (differentiableAtInProof submoduleMatrix_46 N2.smooth (toLinearMapPiApplyEqSumUniv powerSeriesCoeff_14) hp) (dl _ hp), fderivEqElim_2 (x := ((x, c x), n))
      (H := fun p : (X × (μ → ℝ)) × (μ → ℝ) => F p.1) (l := Prod.snd) (natStarIdentityGt.comp ((x, c x), n) differentiableAt_fst)
      differentiableAt_snd, fderivIdentity_52 (p := ((x, c x), n)) natStarIdentityGt, fderiv_snd] at e
    have e1 : ζ.2 = 0 := funext fun i => congrFun e (.inl (.inr i))
    have e2 := key _ hp ζ
    rw [show fderiv ℝ l _ ζ = 0 from funext fun i => congrFun e (.inr i), derivationSubmodule, e1, ln] at e2
    simp only [map_zero, ContinuousLinearMap.zero_apply, add_zero] at e2
    have e3Impl : ζ.1.2 = fderiv ℝ c x ζ.1.1 := sub_eq_zero.1 ((powBoundInProof_14 n hn).2 _ ((map_sub _ _ _).trans e2.symm))
    have e4 : ζ.1.1 = 0 := (injective_iff_map_eq_zero _).1 inj _ (by
      rw [HasFDerivAt.fderiv (f := fun x => F (x, c x))
        (natStarIdentityGt.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (supportEqUpdate x hU).hasFDerivAt))]
      exact (congrArg (fderiv ℝ F (x, c x)) (show (ζ.1.1, fderiv ℝ c x ζ.1.1) = ζ.1 from Prod.ext rfl e3Impl.symm)).trans
        (funext fun i => congrFun e (.inl (.inl i))))
    exact Prod.ext (Prod.ext e4 (e3Impl.trans (by rw [e4, map_zero]; rfl))) e1) _) main
  rw [Real.volume_pi_ball _ (by positivity), ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul N.cast_nonneg,
    ENNReal.ofReal_le_natCast, show (2 * (1 / (2 * y)) : ℝ) = (y : ℝ)⁻¹ by field_simp, inv_pow,
    mul_inv_le_iff₀' (by positivity), ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le, ← mul_assoc, ← mul_pow, hd,
    Finset.card_univ, Fintype.card_sum, Fintype.card_sum] at main
  refine main.trans (Nat.mul_le_mul ((Nat.pow_le_pow_left ?_ _).trans (Nat.pow_le_pow_right (by positivity) h3)) (submoduleInProof_8 ?_))
  · calc _ ≤ y * ((y + y) * (3 * y ^ 4) * (2 * (3 * y ^ 4))) := by gcongr
      _ = 36 * y ^ 10 := by ring
      _ ≤ y ^ 2 * y ^ 10 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  · rw [pow_succ]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left (by nlinarith) _).trans
      (Nat.pow_le_pow_right (by positivity) (by omega))) (by nlinarith)

end SiegelOptimalBounds.BallEvalCondition_2

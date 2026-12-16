import Mathlib
import P.EllipticTranscendence.PfaffianZeroCounting.Smooth

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularRelationBounds.K

open Set ContinuousLinearMap

namespace LamAlgebraicNumbersCondition

section
variable {X Y : Type} {C : HasDerivAtCondition X} {D : HasDerivAtCondition Y} {d e : ℕ} {f g : X → ℂ}

theorem pull (φ : Y → X) (h1 : MapsTo φ D.U C.U) (h2 : ∀ g ∈ C.G, (fun y => g (φ y)) ∈ D.G) {f : X → ℝ}
    (h : addSubmonoidInProof C d f) : addSubmonoidInProof D d fun y => f (φ y) := by
  induction h with
  | const c => exact .const c
  | gen h => exact .gen (h2 _ h)
  | add _ _ h h' => exact h.add h'
  | mul _ _ h h' => exact h.mul h'
  | mono h _ h' => exact h'.mono h
  | congr h _ h' => exact h'.congr fun y hy => h _ (h1 hy)

theorem countableLeIntermediateField (r : X → ℂ) {f : X → ℝ} (h : addSubmonoidInProof C d f) : addSubmonoidInProof (C.countableLeIntermediateField r) d f :=
  pull (C := C) (D := C.countableLeIntermediateField r) id (fun _ h => h) (fun _ h => .inr (.inr h)) h

theorem ext {f : X → ℝ} (h : addSubmonoidInProof C d f) : addSubmonoidInProof (C.ext ℂ) d fun p => f p.1 :=
  pull (C := C) (D := C.ext ℂ) Prod.fst (fun _ h => h.1) (fun g h => .inl ⟨g, h, rfl⟩) h

theorem genInr (r : X → ℂ) (h : AddSubmonoidNormedAddCommGroup C d f) : AddSubmonoidNormedAddCommGroup (C.countableLeIntermediateField r) d f := fun l => countableLeIntermediateField r (h l)
theorem lamEqResidue (h : AddSubmonoidNormedAddCommGroup C d f) : AddSubmonoidNormedAddCommGroup (C.ext ℂ) d fun p => f p.1 := fun l => ext (h l)
theorem genInrGt : AddSubmonoidNormedAddCommGroup (C.ext ℂ) 1 fun p => p.2 := fun l => .gen (.inr ⟨l, rfl⟩)
theorem mono (h : AddSubmonoidNormedAddCommGroup C d f) (h' : d ≤ e := by norm_num) : AddSubmonoidNormedAddCommGroup C e f := fun l => (h l).mono h'
theorem coeffEqSupport (c : ℂ) : AddSubmonoidNormedAddCommGroup C d fun _ => c := fun _ => (addSubmonoidInProof.const _).mono d.zero_le
theorem mulStrictBound_2 (h : AddSubmonoidNormedAddCommGroup C d f) (h' : ∀ x ∈ C.U, g x = f x) : AddSubmonoidNormedAddCommGroup C d g :=
  fun l => (h l).congr fun x hx => congrArg l (h' x hx)
theorem add (h : AddSubmonoidNormedAddCommGroup C d f) (h' : AddSubmonoidNormedAddCommGroup C d g) : AddSubmonoidNormedAddCommGroup C d fun x => f x + g x :=
  fun l => ((h l).add (h' l)).congr fun _ _ => map_add l _ _
theorem coeffMemW (h : AddSubmonoidNormedAddCommGroup C d f) (c : ℂ) : AddSubmonoidNormedAddCommGroup C d fun x => c * f x := fun l => h (l.comp (mul ℝ ℂ c))

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem valuationLtOne_18 (k1Impl : submoduleMatrix_9) (h : AddSubmonoidNormedAddCommGroup C d f) (h' : AddSubmonoidNormedAddCommGroup C e g) : AddSubmonoidNormedAddCommGroup C (d + e) fun x => f x * g x :=
  (k1Impl X C).2.2.2.2.2.2 d e f g h h'
theorem self (k1Impl : submoduleMatrix_9) (r : X → ℂ) : AddSubmonoidNormedAddCommGroup (C.countableLeIntermediateField r) 1 r :=
  ((k1Impl X _).2.2.2.1 1 r).2 ⟨.gen (.inl rfl), .gen (.inr (.inl rfl))⟩

end

variable {D : HasDerivAtCondition ℂ} {r r' : ℂ → ℂ}

theorem bijectiveGtSmoothCurve {L : ℂ →L[ℝ] ℂ} {w : ℂ} (hw : w ≠ 0) (h : ∀ e, L e = w * e) : Function.Bijective L :=
  (funext h : ⇑L = _) ▸ mulLeft_bijective₀ w hw

theorem contDiffAtEqFderiv {U : Set ℂ} (hU : IsOpen U) (h : ∀ z ∈ U, HasDerivAt r (r' z) z) : ContDiffOn ℝ 1 r U :=
  (DifferentiableOn.contDiffOn (fun z hz => (h z hz).differentiableAt.differentiableWithinAt)
    hU).restrict_scalars ℝ

theorem aevalEqPolynomial (k1Impl : submoduleMatrix_9) (hs : ∀ z ∈ D.U, continuousLinearMapUnivIdentity * modularFormEta z ≠ 0) (hN : SmoothSmoothBijContDiffOnData D 10 continuousLinearMapUnivIdentity_2) (h : AddSubmonoidNormedAddCommGroup D 2 r)
    (h' : DifferentiableOn ℂ r D.U) : ∃ r', AddSubmonoidNormedAddCommGroup D 12 r' ∧ ∀ z ∈ D.U, HasDerivAt r (continuousLinearMapUnivIdentity * modularFormEta z * r' z) z :=
  have h1 := fun z hz => h'.hasDerivAt (hN.smooth.1.mem_nhds (x := z) hz)
  ⟨fun z => (continuousLinearMapUnivIdentity * modularFormEta z)⁻¹ * deriv r z, fun l => ((k1Impl ℂ D).2.1 10 continuousLinearMapUnivIdentity_2 2 _ hN (h l) 1).congr fun z hz => by
    rw [show fderiv ℝ (fun x => l (r x)) z = _ from (l.hasFDerivAt.comp z (h1 z hz).complexToReal_fderiv).fderiv]
    simp [continuousLinearMapUnivIdentity_2, mul_comm], fun z hz => (h1 z hz).congr_deriv (mul_inv_cancel_left₀ (hs z hz) _).symm⟩

theorem existsSubmoduleSubalgebra (k2Impl : NormedAddCommGroupNormedSpace_14) (hs : ∀ z ∈ D.U, continuousLinearMapUnivIdentity * modularFormEta z ≠ 0) (hN : SmoothSmoothBijContDiffOnData D 20 continuousLinearMapUnivIdentity_2)
    (h : ∀ z ∈ D.U, HasDerivAt r (continuousLinearMapUnivIdentity * modularFormEta z * r' z) z) (h' : AddSubmonoidNormedAddCommGroup (D.countableLeIntermediateField r) 20 r') : SmoothSmoothBijContDiffOnData (D.countableLeIntermediateField r) 20 continuousLinearMapUnivIdentity_2 :=
  (k2Impl.1 ℂ D 20 continuousLinearMapUnivIdentity_2).2.1 r hN (contDiffAtEqFderiv hN.smooth.1 h) fun e => mulStrictBound_2 (coeffMemW h' e) fun z hz => by
    have := hs z hz
    rw [(h z hz).complexToReal_fderiv.fderiv]
    change _ * (_ * e) = _
    generalize continuousLinearMapUnivIdentity * modularFormEta z = w at *
    field_simp

theorem polynomialIdentity_2 (toSubringInProof : NormedAddCommGroupNormedSpace_17) (detBound : NormedAddCommGroupNormedSpace_14) (frameInProof_7 : NormedAddCommGroupNormedSpace_8) (hs : ∀ z ∈ D.U, continuousLinearMapUnivIdentity * modularFormEta z ≠ 0) (hN : SmoothSmoothBijContDiffOnData D 20 continuousLinearMapUnivIdentity_2)
    (hr : ContDiffOn ℝ 1 r D.U) {g : ℂ × ℂ → ℝ} (hg : addSubmonoidInProof (D.ext ℂ) 2 g) {c μ A B : ℂ × ℂ → ℂ}
    (hc : ContDiffOn ℝ 1 c {p | p.1 ∈ D.U ∧ 0 < g p}) (hA : AddSubmonoidNormedAddCommGroup (D.ext ℂ) 30 A) (hB : AddSubmonoidNormedAddCommGroup (D.ext ℂ) 30 B)
    {k : ℕ} (hk : k ≤ 30) {G : Fin k → ℂ × ℂ → ℝ} (hG : ∀ i, addSubmonoidInProof (D.ext ℂ) 2 (G i))
    (H : ∀ p : ℂ × ℂ, p.1 ∈ D.U → 0 < g p → μ p ≠ 0 ∧ B p ≠ 0 ∧ (∀ i, |G i p| ≤ 1) ∧ ∃ c' μ' : ℂ × ℂ →L[ℝ] ℂ,
      HasFDerivAt c c' p ∧ HasFDerivAt μ μ' p ∧ ∀ ζ, c' ζ = μ p * (A p * (continuousLinearMapUnivIdentity * modularFormEta p.1) * ζ.1 + B p * ζ.2) ∧
        |(μ' ζ / μ p).im| ≤ ∑ i, |fderiv ℝ (G i) p ζ|) (h0 : ∀ z ∈ D.U, 0 < g (z, r z) ∧ c (z, r z) = 0)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {C : HasDerivAtCondition X}
    {ξ : X → X →L[ℝ] X} {b : ℕ → ℕ} (hC : SmoothSmoothBijContDiffOnData C 30 ξ) (h : Monotone b ∧ NormedAddCommGroupNormedSpace_4 (C.inlMemInr D) b) :
    (Monotone fun M => 1 * (M + 30) ^ 4 * b ((M + 30) ^ 11)) ∧
      NormedAddCommGroupNormedSpace_4 (C.inlMemInr (D.countableLeIntermediateField r)) fun M => 1 * (M + 30) ^ 4 * b ((M + 30) ^ 11) := by
  have h1 := (toSubringInProof ℂ ℂ D 20 continuousLinearMapUnivIdentity_2 (by norm_num) hN).2.1
  have h2 := (detBound.1 _ _ _ _).2.2 2 g h1.smooth hg ((detBound.1 _ _ _ _).1 30 (by norm_num)
    ((toSubringInProof _ ℂ _ 20 _ (by norm_num) h1).1 2 g hg).1)
  rw [show {x | x ∈ (D.ext ℂ).U ∧ 0 < g x} = {p | p.1 ∈ D.U ∧ 0 < g p} by simp [HasDerivAtCondition.ext]] at h2
  have h3 : ∀ {d f}, addSubmonoidInProof (D.ext ℂ) d f → addSubmonoidInProof ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).detLog g).G⟩ d f :=
    pull (C := D.ext ℂ) (D := ⟨_, ((D.ext ℂ).detLog g).G⟩) id (fun _ h => ⟨And.left h, trivial⟩) fun _ h => .inr h
  choose h4 h5 h6Impl c' μ' h7 h8Impl h9Impl using H
  refine ⟨fun M N e => Nat.mul_le_mul (by gcongr) (h.1 (by gcongr)), frameInProof_7 X C D 1 b ξ _ r g c le_rfl h.1 hC
    hN.smooth hr hg h2 ⟨hc, μ, fun p => (A p * (continuousLinearMapUnivIdentity * modularFormEta p.1)) • fst ℝ ℂ ℂ + B p • snd ℝ ℂ ℂ, k, G, hk,
      fun p hp => (h8Impl p hp.1 hp.2).differentiableAt.differentiableWithinAt,
      fun p hp => ⟨h4 p hp.1 hp.2, fun ζ => (h7 p hp.1 hp.2).fderiv ▸ (h9Impl p hp.1 hp.2 ζ).1⟩,
      fun e => mulStrictBound_2 (fun l => h3 (add (coeffMemW hA e.1) (coeffMemW hB e.2) l)) fun p hp => ?_,
      fun i => ⟨h3 ((hG i).mono (by norm_num)), fun p hp => (h6Impl p hp.1 hp.2 i).trans_eq Nat.cast_one.symm⟩,
      fun p hp ζ => (h8Impl p hp.1 hp.2).fderiv ▸ (h9Impl p hp.1 hp.2 ζ).2⟩ (fun z hz => ⟨(h0 z hz).1, (h0 z hz).2,
      bijectiveGtSmoothCurve (mul_ne_zero (h4 (z, _) hz (h0 z hz).1) (h5 (z, _) hz (h0 z hz).1)) fun e => ?_⟩) h.2⟩
  · change _ * (_ * e.1) + _ * e.2 = _
    rw [mul_assoc, mul_inv_cancel_left₀ (hs _ hp.1), mul_comm, mul_comm (B p)]
  · rw [show fderiv ℝ (fun y => c (z, y)) _ = _ from ((h7 (z, _) hz (h0 z hz).1).comp _
      (hasFDerivAt_prodMk_right z (r z))).fderiv]
    simp [(h9Impl _ _ _ _).1, mul_assoc]

theorem up {N x k : ℕ} (hN : 100 ≤ N) (h : x ≤ N ^ (k + 1)) : x ^ 11 + 100 ≤ N ^ ((k + 1) * 11 + 1) := by
  have h1 := Nat.pow_le_pow_left h 11
  have h2 := Nat.le_self_pow (n := (k + 1) * 11) (by omega) N
  rw [← pow_mul] at h1
  rw [pow_succ N]
  nlinarith

theorem evalMemMul {κ s L L' T' y q e e' w : ℂ} (hκ : ‖κ‖ ≤ 1) (h0 : κ * s ≠ 0) (hL : ‖L‖ ≤ 1 / 4) (hy : ‖y‖ ≤ 1)
    (hq : 1 / 2 ≤ ‖q‖) : |((κ * s * (-(2 * q) / (q ^ 2) ^ 2 * -(κ * (L * e' + y * (L' * e) - T' * e))) +
      (q ^ 2)⁻¹ * (κ * (s * w * e))) / (κ * s * (q ^ 2)⁻¹)).im| ≤
      |e'.re| + (|e'.im| + (|(w * e).im| + 4 * (‖L'‖ + ‖T'‖) * ‖e‖)) := by
  have h1 : q ≠ 0 := norm_pos_iff.1 (by linarith)
  have h2 := left_ne_zero_of_mul h0
  have h3 := right_ne_zero_of_mul h0
  have h4 := norm_mul_le_of_le hκ (norm_sub_le_of_le (norm_add_le_of_le (norm_mul_le_of_le hL (le_refl ‖e'‖))
    (norm_mul_le_of_le hy (norm_mul_le L' e))) (norm_mul_le T' e))
  generalize κ * (L * e' + y * (L' * e) - T' * e) = x at h4
  have h5 : ‖2 * x / q‖ ≤ 4 * ‖x‖ := by
    rw [norm_div, norm_mul, div_le_iff₀ (by linarith), Complex.norm_ofNat]
    nlinarith [norm_nonneg x]
  rw [show _ / (κ * s * (q ^ 2)⁻¹) = w * e + 2 * x / q by field_simp; ring, Complex.add_im]
  linarith [abs_add_le (w * e).im (2 * x / q).im, Complex.abs_im_le_norm (2 * x / q),
    Complex.norm_le_abs_re_add_abs_im e']

end LamAlgebraicNumbersCondition

open LamAlgebraicNumbersCondition

theorem submoduleMatrix_137 : J0Impl → submoduleMatrix_9 → NormedAddCommGroupNormedSpace_5 → NormedAddCommGroupNormedSpace_19 → NormedAddCommGroupNormedSpace_17 → NormedAddCommGroupNormedSpace_14 → NormedAddCommGroupNormedSpace_8 → LamAlgebraicNumbersCondition := by
  rintro ⟨j0Impl, -⟩ k1Impl - cardFactorial toSubringInProof detBound frameInProof_7 D ⟨hU, hB, hN, p2, p3Impl, y0Impl, lam, mvPolynomialInProof_1020, a, g, q1Impl, q2Impl, q3Impl, d1, d2, hg, H⟩
  replace j0Impl := fun z hz => j0Impl z (hU hz)
  have t0 : continuousLinearMapUnivIdentity ≠ 0 := Complex.two_pi_I_ne_zero
  have hs := fun z hz => mul_ne_zero t0 (j0Impl z hz).1
  have hO := hN.smooth.1
  have analyticAtInProof := fun z hz => left_ne_zero_of_mul_eq_one (H z hz).1
  obtain ⟨Y, hMap_4, hMap_6⟩ := aevalEqPolynomial k1Impl hs hN q1Impl d1
  obtain ⟨Λ, hOneBoundIdentity, hContDiffOnSnd⟩ := aevalEqPolynomial k1Impl hs hN q2Impl d2
  obtain ⟨Λ', hAnalyticAtEqInvOfMulEqOneRight_2, hAnalyticAtEqInvOfMulEqOneRight⟩ := aevalEqPolynomial k1Impl hs hN q3Impl ((d2.inv analyticAtInProof).congr fun z hz => eq_inv_of_mul_eq_one_right (H z hz).1)
  have S2Impl := fun z hz => (j0Impl z hz).2.2.2.2.1
  have R2Impl := fun z hz => (j0Impl z hz).2.2.2.2.2.2.2.1
  obtain ⟨r, hr⟩ : ∃ r, r = fun z => (rangeInclusion z - y0Impl z) * mvPolynomialInProof_1020 z := ⟨_, rfl⟩
  have tendstoGtAtTop : ∀ z ∈ D.U, rangeInclusion z = y0Impl z + lam z * r z := fun z hz => by
    rw [hr, mul_left_comm, (H z hz).1]; ring
  have r1 := valuationLtOne_18 k1Impl (genInr r q2Impl) (self k1Impl r)
  have r2 : AddSubmonoidNormedAddCommGroup (D.countableLeIntermediateField r) 3 rangeInclusion := mulStrictBound_2 (add (mono (genInr r q1Impl)) r1) tendstoGtAtTop
  have addBound : ∀ z ∈ D.U, HasDerivAt r (continuousLinearMapUnivIdentity * modularFormEta z * ((-1 / 12 * (rangeInclusion z * rangeInclusion z + univIdentity_2 z) + -1 * Y z) * mvPolynomialInProof_1020 z +
      lam z * r z * Λ' z)) z := fun z hz => (hr ▸ ((R2Impl z hz).fun_sub (hMap_6 z hz)).fun_mul (hAnalyticAtEqInvOfMulEqOneRight z hz) :
    HasDerivAt r _ z).congr_deriv (by rw [sub_eq_of_eq_add' (tendstoGtAtTop z hz)]; ring)
  have s3Impl : ∀ z ∈ D.U, HasDerivAt (fun z => (modularFormEta z)⁻¹) (continuousLinearMapUnivIdentity * modularFormEta z * (-1 / 6 * ((modularFormEta z)⁻¹ * rangeInclusion z))) z :=
    fun z hz => ((S2Impl z hz).fun_inv (j0Impl z hz).1).congr_deriv (by have := (j0Impl z hz).1; field_simp)
  have inlInr_2 := (detBound.1 _ _ _ _).1 20 (by norm_num) hN
  have submoduleMatrix := existsSubmoduleSubalgebra detBound hs inlInr_2 addBound (mono (add (mono (valuationLtOne_18 k1Impl (add (mono (coeffMemW (add (valuationLtOne_18 k1Impl r2 r2)
    (mono (genInr r p2))) _)) (coeffMemW (genInr r hMap_4) _)) (genInr r q3Impl))) (valuationLtOne_18 k1Impl r1 (genInr r hAnalyticAtEqInvOfMulEqOneRight_2))))
  have N2 := existsSubmoduleSubalgebra detBound (D := D.countableLeIntermediateField r) hs submoduleMatrix s3Impl (mono (coeffMemW (valuationLtOne_18 k1Impl (self k1Impl _) (genInr _ r2)) _))
  have onePoint_2 := existsSubmoduleSubalgebra detBound (D := (D.countableLeIntermediateField r).countableLeIntermediateField fun z => (modularFormEta z)⁻¹) (r := id) (r' := fun z => continuousLinearMapUnivIdentity⁻¹ * (modularFormEta z)⁻¹) hs N2
    (fun z hz => (hasDerivAt_id z).congr_deriv (by rw [← mul_inv, mul_inv_cancel₀ (hs z hz)]))
    (mono (coeffMemW (genInr _ (self k1Impl _)) _))
  have s4Impl := self k1Impl (C := ((D.countableLeIntermediateField r).countableLeIntermediateField fun z => (modularFormEta z)⁻¹).countableLeIntermediateField id) modularFormEta
  have cardGt := valuationLtOne_18 k1Impl s4Impl (genInr _ (genInr _ (genInr _ r2)))
  have synthInstanceCheckSynthOrder := genInr id (self k1Impl (C := D.countableLeIntermediateField r) fun z => (modularFormEta z)⁻¹)
  have valuationSubringMembership := valuationLtOne_18 k1Impl synthInstanceCheckSynthOrder (valuationLtOne_18 k1Impl synthInstanceCheckSynthOrder synthInstanceCheckSynthOrder)
  have submonoidInProof : ∀ i (p : ℂ × ℂ), p.1 ∈ D.U → ∀ ζ, fderiv ℝ (fun p : ℂ × ℂ => g i p.1) p ζ = fderiv ℝ (g i) p.1 ζ.1 :=
    fun i p hp ζ => DFunLike.congr_fun (((((k1Impl ℂ D).1 hN.smooth ℝ 2 _ (((k1Impl ℂ D).2.2.2.2.1 2 _).2
      (hg i))).differentiableOn one_ne_zero).hasFDerivAt (hO.mem_nhds hp)).comp p hasFDerivAt_fst).fderiv ζ
  have F : ∀ {f : ℂ → ℂ} {w} {p : ℂ × ℂ}, HasDerivAt f w p.1 → HasFDerivAt (fun p : ℂ × ℂ => f p.1)
    (w • fst ℝ ℂ ℂ) p := fun h => h.comp_hasFDerivAt _ hasFDerivAt_fst
  have cf : ∀ {f f' : ℂ → ℂ} {G : ℂ × ℂ → Prop}, (∀ z ∈ D.U, HasDerivAt f (f' z) z) →
      ContDiffOn ℝ 1 (fun p : ℂ × ℂ => f p.1) {p | p.1 ∈ D.U ∧ G p} :=
    fun h => (contDiffAtEqFderiv hO h).comp contDiffOn_fst fun _ h => h.1
  have eSImpl : ∀ z ∈ D.U, continuousLinearMapUnivIdentity * modularFormEta z * (modularFormEta z * rangeInclusion z / 6) = modularFormEta z * (continuousLinearMapUnivIdentity * ePImpl z / 6) := fun z hz => by
    rw [rangeInclusion, mul_div_cancel₀ _ (j0Impl z hz).1]; ring
  refine ⟨(((D.countableLeIntermediateField r).countableLeIntermediateField fun z => (modularFormEta z)⁻¹).countableLeIntermediateField id).countableLeIntermediateField modularFormEta, rfl, (detBound.1 _ _ _ _).1 30 (by norm_num) (existsSubmoduleSubalgebra detBound
      hs onePoint_2 S2Impl (mono (mulStrictBound_2 (coeffMemW cardGt 6⁻¹) fun _ _ => div_eq_inv_mul _ _))), mono (genInr _ (self k1Impl _)),
    mono (mulStrictBound_2 cardGt fun z hz => (mul_div_cancel₀ _ (j0Impl z hz).1).symm),
    mono (mulStrictBound_2 (valuationLtOne_18 k1Impl (valuationLtOne_18 k1Impl s4Impl s4Impl) (genInr _ (genInr _ (genInr _ (genInr _ p2))))) fun z hz => by
      have := (j0Impl z hz).1; rw [univIdentity_2]; field_simp),
    mono (mulStrictBound_2 (valuationLtOne_18 k1Impl (valuationLtOne_18 k1Impl s4Impl (valuationLtOne_18 k1Impl s4Impl s4Impl)) (genInr _ (genInr _ (genInr _ (genInr _ p3Impl))))) fun z hz => by
      have := (j0Impl z hz).1; rw [continuousLinearMapInProof]; field_simp),
    mulStrictBound_2 (genInr _ (valuationLtOne_18 k1Impl valuationSubringMembership valuationSubringMembership)) fun z hz => by rw [← (j0Impl z hz).2.1]; ring, fun X _ _ _ C ξ b hb hC hK => ?_⟩
  have hκ : ‖continuousLinearMapUnivIdentity / 12‖ ≤ 1 := by
    simp [continuousLinearMapUnivIdentity, abs_of_pos Real.pi_pos]
    linarith [Real.pi_le_four]
  have n1 : ∀ {y : ℂ}, 0 < 1 + -1 * (y.re * y.re + y.im * y.im) ↔ ‖y‖ < 1 := fun {y} => by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, ← sq_lt_one_iff₀ (norm_nonneg y)]
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  have hq : ∀ p : ℂ × ℂ, p.1 ∈ D.U → ‖p.2‖ < 1 → 1 / 2 ≤ ‖1 - continuousLinearMapUnivIdentity / 12 * ((p.1 - a) * modularFormEta p.1 * lam p.1 * p.2 -
      (p.1 - a) * modularFormEta p.1 * (rangeInclusion p.1 - y0Impl p.1))‖ := fun p h1 h2 => by
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [sub_eq_of_eq_add' (tendstoGtAtTop _ h1), ← mul_assoc, ← mul_sub, norm_one, hr]
    linarith [norm_mul_le_of_le hκ (norm_mul_le_of_le (H _ h1).2.2.2.1 (norm_sub_le_of_le h2.le (H _ h1).2.1.le))]
  have hq' := fun p h1 h2 => norm_pos_iff.1 (one_half_pos.trans_le (hq p h1 h2))
  have L2 := fun z hz => (((hasDerivAt_id' z).sub_const a).fun_mul (S2Impl z hz)).fun_mul (hContDiffOnSnd z hz)
  have T2Impl := fun z hz => (((hasDerivAt_id' z).sub_const a).fun_mul (S2Impl z hz)).fun_mul
    ((R2Impl z hz).fun_sub (hMap_6 z hz))
  have y2 := add (mono (lamEqResidue q1Impl)) (valuationLtOne_18 k1Impl (lamEqResidue q2Impl) genInrGt)
  have K1 := polynomialIdentity_2 toSubringInProof detBound frameInProof_7 hs inlInr_2 (contDiffAtEqFderiv hO addBound) (g := fun p => 1 + -1 * (p.2.re * p.2.re + p.2.im * p.2.im))
    (((addSubmonoidInProof.const 1).mono zero_le_two).add ((addSubmonoidInProof.const _).mul (((genInrGt Complex.reCLM).mul
      (genInrGt Complex.reCLM)).add ((genInrGt Complex.imCLM).mul (genInrGt Complex.imCLM)))))
    (μ := fun p => continuousLinearMapUnivIdentity / 12 * modularFormEta p.1 * ((1 - continuousLinearMapUnivIdentity / 12 * ((p.1 - a) * modularFormEta p.1 * lam p.1 * p.2 -
      (p.1 - a) * modularFormEta p.1 * (rangeInclusion p.1 - y0Impl p.1))) ^ 2)⁻¹)
    ((((contDiffOn_const (c := continuousLinearMapUnivIdentity / 12)).mul (cf S2Impl)).mul (((cf hMap_6).add ((cf hContDiffOnSnd).mul contDiffOn_snd)).sub
      (cf R2Impl))).mul ((contDiffOn_const.sub (contDiffOn_const.mul (((cf L2).mul contDiffOn_snd).sub
        (cf T2Impl)))).inv fun p hp => hq' p hp.1 (n1.1 hp.2)))
    (add (add (mono (lamEqResidue hMap_4)) (mono (valuationLtOne_18 k1Impl (lamEqResidue hOneBoundIdentity) genInrGt)))
      (mono (coeffMemW (add (valuationLtOne_18 k1Impl y2 y2) (mono (lamEqResidue p2))) 12⁻¹))) (mono (lamEqResidue q2Impl)) (k := 5) (by norm_num)
    (G := Fin.cons (Complex.reCLM.comp (snd ℝ ℂ ℂ)) (Fin.cons (Complex.imCLM.comp (snd ℝ ℂ ℂ)) fun i p => g i p.1))
    (Fin.cases (mono genInrGt one_le_two Complex.reCLM) (Fin.cases (mono genInrGt one_le_two Complex.imCLM)
      fun i => ext (hg i)))
    (fun p h1 h2 => by
      have h3 := n1.1 h2
      have h4 := hq' p h1 h3
      have h5 := mul_ne_zero (div_ne_zero t0 (by norm_num : (12 : ℂ) ≠ 0)) (j0Impl _ h1).1
      have h6Impl := ((((F (L2 _ h1)).fun_mul hasFDerivAt_snd).fun_sub (F (T2Impl _ h1))).const_mul (continuousLinearMapUnivIdentity / 12)).const_sub 1
      have h7 := (F (S2Impl _ h1)).const_mul (continuousLinearMapUnivIdentity / 12)
      have h8Impl := (hasDerivAt_inv h4).comp_hasFDerivAt p h6Impl
      have h9Impl := (HasDerivAt.fun_inv (c := fun x => x ^ 2) (hasDerivAt_pow 2 _)
        (pow_ne_zero 2 h4)).comp_hasFDerivAt p h6Impl
      have h10Impl := (h7.fun_mul (((F (hMap_6 _ h1)).fun_add ((F (hContDiffOnSnd _ h1)).fun_mul hasFDerivAt_snd)).fun_sub
        (F (R2Impl _ h1)))).fun_mul h8Impl
      refine ⟨mul_ne_zero h5 (inv_ne_zero (pow_ne_zero 2 h4)), analyticAtInProof _ h1, Fin.cases
        ((Complex.abs_re_le_norm _).trans h3.le) (Fin.cases ((Complex.abs_im_le_norm _).trans h3.le)
          (H _ h1).2.2.1), _, _, h10Impl, (h7.fun_mul h9Impl :), fun ζ => ⟨?_, ?_⟩⟩
      · simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul, coe_fst', coe_snd',
          Function.comp_apply]
        generalize hQ : (1 : ℂ) - continuousLinearMapUnivIdentity / 12 * _ = Q at h4
        rw [show Q⁻¹ = Q * (Q ^ 2)⁻¹ by field_simp]
        generalize (Q ^ 2)⁻¹ = W
        rw [← hQ]
        ring
      · rw [← (L2 _ h1).deriv, ← (T2Impl _ h1).deriv, eSImpl _ h1, Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, submonoidInProof _ p h1, ContinuousLinearMap.fderiv, Nat.add_one_sub_one,
          pow_one, Nat.cast_ofNat]
        exact (evalMemMul hκ h5 (H _ h1).2.2.2.1 h3.le (hq p h1 h3)).trans
          (add_le_add_right (add_le_add_right ((H _ h1).2.2.2.2 ζ.1) _) _))
    (fun z hz => ⟨n1.2 (hr ▸ (H z hz).2.1), by simp only [← tendstoGtAtTop z hz, sub_self, mul_zero, zero_mul]⟩) hC
    ⟨fun _ _ h => hb (Nat.add_le_add_right h 100), hB X C b hC.smooth hb hK⟩
  have K2 := polynomialIdentity_2 toSubringInProof detBound frameInProof_7 (D := D.countableLeIntermediateField r) hs submoduleMatrix (contDiffAtEqFderiv hO s3Impl) ((addSubmonoidInProof.const 1).mono zero_le_two)
    (μ := fun p => modularFormEta p.1) ((contDiffOn_snd.mul (cf S2Impl)).sub (contDiffOn_const (c := 1)))
    (mono (coeffMemW (valuationLtOne_18 k1Impl genInrGt (lamEqResidue r2)) 6⁻¹)) (coeffEqSupport 1) (by norm_num) (fun i => ext (countableLeIntermediateField r (hg i)))
    (fun p h1 _ => ⟨(j0Impl _ h1).1, one_ne_zero, (H _ h1).2.2.1, _, _,
      (hasFDerivAt_snd.fun_mul (F (S2Impl _ h1))).sub_const 1, F (S2Impl _ h1), fun ζ => ⟨by simp; ring, by
        simp only [submonoidInProof _ p h1, eSImpl _ h1, smul_apply, smul_eq_mul, mul_assoc (modularFormEta _), mul_div_cancel_left₀ _ (j0Impl _ h1).1]
        exact (le_add_of_nonneg_right (by positivity)).trans ((H _ h1).2.2.2.2 ζ.1)⟩⟩)
    (fun z hz => ⟨one_pos, sub_eq_zero.2 (inv_mul_cancel₀ (j0Impl z hz).1)⟩) hC K1
  have subgroupInProof_7 := polynomialIdentity_2 toSubringInProof detBound frameInProof_7 (D := (D.countableLeIntermediateField r).countableLeIntermediateField fun z => (modularFormEta z)⁻¹) hs N2 contDiffOn_id
    ((addSubmonoidInProof.const 1).mono zero_le_two) (μ := fun _ => 1) (contDiffOn_snd.sub contDiffOn_fst)
    (mono (coeffMemW (lamEqResidue (self k1Impl _)) (-continuousLinearMapUnivIdentity⁻¹))) (coeffEqSupport 1) (G := Fin.elim0) (Nat.zero_le _) (fun i => i.elim0)
    (fun p h1 _ => ⟨one_ne_zero, one_ne_zero, fun i => i.elim0, _, _, hasFDerivAt_snd.fun_sub hasFDerivAt_fst,
      hasFDerivAt_const _ _, fun ζ => ⟨by
        rw [neg_mul, neg_mul, ← mul_inv, inv_mul_cancel₀ (hs _ h1)]; simp [neg_add_eq_sub], by simp⟩⟩)
    (fun z _ => ⟨one_pos, sub_self z⟩) hC K2
  have IntermediateFieldSubgroupEquiv := (cardFactorial _ _ _ 2 ((toSubringInProof X ℂ C 30 ξ (by norm_num) hC).2.2 _ _ ((detBound.1 _ _ _ _).1 30 (by norm_num)
    onePoint_2)).1.smooth).1 (fun p => modularFormEta p.2) _ ((contDiffAtEqFderiv hO S2Impl).comp contDiffOn_snd fun _ h => h.2)
    (add (valuationLtOne_18 k1Impl (lamEqResidue (f := fun p : X × ℂ => (modularFormEta p.2)⁻¹) fun l => pull (D := C.inlMemInr _) Prod.snd (fun _ h => h.2) (fun g h => .inr ⟨g, h, rfl⟩)
      (synthInstanceCheckSynthOrder l)) genInrGt)
      (coeffEqSupport (-1))) (fun p hp => ⟨add_neg_eq_zero.2 (inv_mul_cancel₀ (j0Impl _ hp.2).1),
        bijectiveGtSmoothCurve (inv_ne_zero (j0Impl _ hp.2).1) fun e => DFunLike.congr_fun (((hasDerivAt_id' _).const_mul
          (modularFormEta p.2)⁻¹).add_const (-1)).complexToReal_fderiv.fderiv e |>.trans (by simp)⟩) subgroupInProof_7.2
  rw [show ∀ D : HasDerivAtCondition ℂ, C.inlMemInr (D.countableLeIntermediateField modularFormEta) = (C.inlMemInr D).countableLeIntermediateField fun p => modularFormEta p.2 from fun D => congrArg (HasDerivAtCondition.mk _)
    (Set.ext fun h => by simp [HasDerivAtCondition.countableLeIntermediateField, HasDerivAtCondition.inlMemInr, or_left_comm])]
  refine fun M W _ _ _ h V _ _ _ F hF Z hZImpl => (IntermediateFieldSubgroupEquiv M W h V F hF Z hZImpl).trans ?_
  have e0 : 100 ≤ M + 100 := by omega
  have e1 : M + 2 + 2 + 30 ≤ (M + 100) ^ (0 + 1) := by simp
  have e2 := (Nat.add_le_add_left (by norm_num : 30 ≤ 100) _).trans (LamAlgebraicNumbersCondition.up e0 e1)
  have e3Impl := (Nat.add_le_add_left (by norm_num : 30 ≤ 100) _).trans (LamAlgebraicNumbersCondition.up e0 e2)
  simp only [one_mul, ← mul_assoc, ← mul_pow]
  refine Nat.mul_le_mul ((Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul e1 e2) e3Impl) 4).trans ?_)
    (hb ((LamAlgebraicNumbersCondition.up e0 e3Impl).trans (Nat.pow_le_pow_right (by omega) (by norm_num))))
  rw [← pow_add, ← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by norm_num)

end ModularRelationBounds.K

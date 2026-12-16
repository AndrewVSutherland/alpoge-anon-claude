import P.SiegelThetaBounds.ThetaCharacteristics.CastAddNatAdd
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.InrInlCondition
open Matrix Complex Filter Topology SiegelModularVarieties SiegelModularVarieties.ThetaGaloisAction SiegelModularVarieties.GaloisOrbitLemmas
open MvPolynomial (aeval X C)
open Real (posLog)
variable {g M : ℕ}

section
variable {R S H κ : Type} [CommRing R] [CommRing S] [Fintype H] [DecidableEq κ]
def natDegreeNeEval (w : H → R) (i j : H → κ) (y : κ → R) (b : κ) : R :=
  ∑ η, w η * ((if i η = b then y (j η) else 0) + if j η = b then y (i η) else 0)
theorem mvPolynomialIdentity_28 {F : Type} [FunLike F R S] [RingHomClass F R S] (f : F) (w : H → R) (i j : H → κ) (y : κ → R) (b : κ) :
    f (natDegreeNeEval w i j y b) = natDegreeNeEval (fun η => f (w η)) i j (fun e => f (y e)) b := by simp [natDegreeNeEval, apply_ite f]
theorem hasDerivAtGtSum_3 [Fintype κ] (w : H → ℂ) (i j : H → κ) {Y : ℂ → κ → ℂ} {ω : κ → ℂ} {s : ℂ} (h : ∀ e, HasDerivAt (Y · e) (ω e) s) :
    HasDerivAt (fun t => ∑ η, w η * (Y t (i η) * Y t (j η))) (∑ b, natDegreeNeEval w i j (Y s) b * ω b) s := by
  refine (HasDerivAt.fun_sum fun η _ => ((h (i η)).fun_mul (h (j η))).const_mul (w η)).congr_deriv (Eq.symm ?_)
  simp only [natDegreeNeEval, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp [mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib, mul_comm (ω (i η))]
end
theorem mvPolynomialGtBit {R P Q : ℂ → ℂ} {κ κ' R' P' Q' : ℂ} (hR : HasDerivAt R R' 0) (hP : HasDerivAt P P' 0) (hQ : HasDerivAt Q Q' 0)
    (e : ∀ᶠ s in 𝓝 0, κ' * P s = κ * (R s * Q s)) : κ * (R' * Q 0 + R 0 * Q') = κ' * P' :=
  (((hR.fun_mul hQ).const_mul κ).congr_of_eventuallyEq e).unique (hP.const_mul κ')
theorem hasDerivAtGtAeval_2 {σ : Type} (D : σ → MvPolynomial σ ℚ) {x : ℂ → σ → ℂ} {s : ℂ} (h : ∀ j, HasDerivAt (x · j) (aeval (x s) (D j)) s)
    (F : MvPolynomial σ ℚ) : HasDerivAt (fun t => aeval (x t) F) (aeval (x s) (MvPolynomial.mkDerivation ℚ D F)) s := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const s _
  | add p q a b => simpa using a.fun_add b
  | mul_X p j a => simpa [MvPolynomial.mkDerivation_X, add_comm, mul_comm] using a.fun_mul (h j)
theorem existsAdjoinRange_2 {f b Q IsNoetherianRingIsAlgebraicCondition : ℂ → ℂ} {κ valuationSubringInProof_4 : ℂ} (hf : Differentiable ℂ f) (hb : Differentiable ℂ b) (pairIdentity : f 0 ≠ 0) (b0Impl : b 0 ≠ 0)
    (padicAlgCl_21 : κ ≠ 0) (e : Q = fun s => κ * (f s * f (-s)) / b s ^ 2) (h1 : ∀ᶠ s in 𝓝 0, HasDerivAt Q (IsNoetherianRingIsAlgebraicCondition s) s) (h2 : HasDerivAt IsNoetherianRingIsAlgebraicCondition valuationSubringInProof_4 0) :
    2 * (deriv (logDeriv f) 0 - deriv (logDeriv b) 0) = (valuationSubringInProof_4 * Q 0 - IsNoetherianRingIsAlgebraicCondition 0 * IsNoetherianRingIsAlgebraicCondition 0) / Q 0 ^ 2 := by
  have L : ∀ {f : ℂ → ℂ}, Differentiable ℂ f → f 0 ≠ 0 → HasDerivAt (logDeriv f) (deriv (logDeriv f) 0) 0 := fun h h0 =>
    ((h.analyticAt 0).deriv.differentiableAt.div (h 0) h0).hasDerivAt
  have a := ((L hf pairIdentity).fun_sub ((L hf pairIdentity).comp_of_eq 0 (hasDerivAt_neg 0) neg_zero.symm)).fun_sub ((L hb b0Impl).const_mul 2)
  refine Eq.trans (by ring) ((a.congr_of_eventuallyEq ?_).unique (h2.fun_div h1.self_of_nhds (by simp [e, pairIdentity, b0Impl, padicAlgCl_21])))
  filter_upwards [h1, hf.continuous.continuousAt.eventually_ne pairIdentity, hb.continuous.continuousAt.eventually_ne b0Impl,
    (hf.continuous.comp continuous_neg).continuousAt.eventually_ne (show (f ∘ Neg.neg) 0 ≠ 0 by simpa using pairIdentity)] with s hs u v w
  subst e
  rw [hs.unique ((((hf s).hasDerivAt.fun_mul ((hf (-s)).hasDerivAt.comp s (hasDerivAt_neg s))).const_mul κ).fun_div
    ((hb s).hasDerivAt.fun_pow 2) (pow_ne_zero 2 v))]
  simp only [logDeriv_apply, Function.comp] at w ⊢
  field_simp
  ring

abbrev logBound_4 (M : ℕ) (τ : Pt g) (c : toLexInProof g M) : (Fin g → ℂ) → ℂ := addBoundGt M τ (subringInProof_20 c)
def matrixLog_2 (M : ℕ) (τ : Pt g) (c₁ : toLexInProof g M) (z v : Fin g → ℂ) (c : toLexInProof g M) : ℂ :=
  deriv (fun s : ℂ => logBound_4 M τ c (z + s • v) / logBound_4 M τ c₁ (z + s • v)) 0
def jV (M : ℕ) (τ : Pt g) (c₀ : toLexInProof g M) (p q : toLexInProof g M → ℂ) : Option (Fin 4 × toLexInProof g M) → ℂ :=
  fun o => o.elim (ex (1 / (8 * M ^ 2))) fun i => ![matrixIdentity_3 M c₀ τ, fun c => (matrixIdentity_3 M c₀ τ c)⁻¹, p, q] i.1 i.2
section
variable {τ : Pt g} (h : τ ∈ pNeEval g) {c₁ : toLexInProof g M} {z : Fin g → ℂ} (v : Fin g → ℂ)
include h
theorem hasDerivAtGtAdd {s : ℂ} (h0 : logBound_4 M τ c₁ (z + s • v) ≠ 0) (e : toLexInProof g M) :
    HasDerivAt (fun s : ℂ => logBound_4 M τ e (z + s • v) / logBound_4 M τ c₁ (z + s • v)) (matrixLog_2 M τ c₁ (z + s • v) v e) s := by
  refine ((differentiableGtIntermediateField h _ z v s).fun_div (differentiableGtIntermediateField h _ z v s) h0).hasDerivAt.congr_deriv (Eq.symm ?_)
  simp only [matrixLog_2, add_assoc, ← add_smul]
  exact (deriv_comp_const_add (fun s : ℂ => logBound_4 M τ e (z + s • v) / logBound_4 M τ c₁ (z + s • v)) s 0).trans (by rw [add_zero]; rfl)
theorem hasDerivAtGtLogBound (h0 : logBound_4 M τ c₁ z ≠ 0) (e : toLexInProof g M) :
    HasDerivAt (fun s : ℂ => logBound_4 M τ e (z + s • v) / logBound_4 M τ c₁ (z + s • v)) (matrixLog_2 M τ c₁ z v e) 0 := by
  simpa only [zero_smul, add_zero] using hasDerivAtGtAdd h v (s := 0) (z := z) (by rwa [zero_smul, add_zero]) e
theorem valueNeZero_13 (h0 : logBound_4 M τ c₁ z ≠ 0) : ∀ᶠ s in 𝓝 (0 : ℂ), logBound_4 M τ c₁ (z + s • v) ≠ 0 :=
  (differentiableGtIntermediateField h _ z v).continuous.continuousAt.eventually_ne (by rwa [zero_smul, add_zero])
end

theorem uniformBounds_35 (h2 : 2 ∣ M) (h : 0 < M) (a b c d : toLexInProof g M) (e : ∀ i, 2 ∣ (subringInProof_20 a + subringInProof_20 b + subringInProof_20 d) i + subringInProof_20 c i) :
    ∃ (n : (idealMvPowerSeries_2 g → Fin 2) → ℕ) (p : (idealMvPowerSeries_2 g → Fin 2) → Fin 4 → toLexInProof g M), ∀ τ ∈ pNeEval g, ∀ z w,
      2 ^ g * (logBound_4 M τ a (z + w) * logBound_4 M τ b (z - w) * spanBound M τ c * spanBound M τ d) = ∑ η, ex (1 / (8 * M ^ 2)) ^ n η *
        (logBound_4 M τ (p η 0) z * logBound_4 M τ (p η 1) z * logBound_4 M τ (p η 2) w * logBound_4 M τ (p η 3) w) := by
  choose s hs using e
  obtain ⟨n, p, H⟩ := cardInProof_30 h2 h (a := subringInProof_20 a) (b := subringInProof_20 b) (c := subringInProof_20 c) (d := subringInProof_20 d) (s := s) (funext fun i => by
    have := hs i; simp only [Pi.add_apply] at this ⊢; omega)
  refine ⟨n, p, fun τ hτ z w => ?_⟩
  have := H τ hτ (z + w) (z - w) 0 0 (-z) (by ring)
  rwa [subringEqSpanBound, subringEqSpanBound, zero_add, neg_neg, add_neg_cancel_comm, show -(z - w + -z) = w by ring] at this
theorem addBound_37 (h4 : 4 ∣ M) (h : 0 < M) (a b c d : toLexInProof g M) (e : ∀ i, 2 ∣ (subringInProof_20 a + subringInProof_20 b + subringInProof_20 d) i + subringInProof_20 c i) :
    ∃ (n : (idealMvPowerSeries_2 g → Fin 2) → ℕ) (p : (idealMvPowerSeries_2 g → Fin 2) → Fin 4 → toLexInProof g M), ∀ τ ∈ pNeEval g, ∀ z w A B,
      ∑ η, ex (1 / (8 * M ^ 2)) ^ n η * (logBound_4 M τ (p η 0) z / A * (logBound_4 M τ (p η 1) z / A)) *
        (logBound_4 M τ (p η 2) w / B * (logBound_4 M τ (p η 3) w / B)) =
      2 ^ g * (logBound_4 M τ a (z + w) * logBound_4 M τ b (z - w) * spanBound M τ c * spanBound M τ d) / (A ^ 2 * B ^ 2) :=
  (uniformBounds_35 (.trans ⟨2, rfl⟩ h4) h a b c d e).imp fun n => .imp fun p H τ hτ z w A B => by
    rw [H τ hτ, Finset.sum_div]; exact Finset.sum_congr rfl fun η _ => by ring
theorem evalIffAeval (a b : toLexInProof g M) (i : idealMvPowerSeries_2 g) : 2 ∣ (subringInProof_20 a + subringInProof_20 a + subringInProof_20 b) i + subringInProof_20 b i := by simp only [Pi.add_apply]; omega

theorem evalEqDerivation (h4 : 4 ∣ M) (h : 0 < M) (Z : Set (toLexInProof g M)) (c₀ c₁ : toLexInProof g M) :
    ∃ 𝒟 : toLexInProof g M → toLexInProof g M → MvPolynomial (Option (Fin 4 × toLexInProof g M)) ℚ, ∀ τ ∈ pNeEval g, {c | spanBound M τ c = 0} = Z → c₀ ∉ Z →
      ∀ z v y, logBound_4 M τ c₁ z ≠ 0 → ∀ c, matrixLog_2 M τ c₁ z v c =
        ∑ b, aeval (jV M τ c₀ y fun e => logBound_4 M τ e z / logBound_4 M τ c₁ z) (𝒟 c b) * matrixLog_2 M τ c₀ 0 v b := by
  by_cases! hZImpl : ∀ τ ∈ pNeEval g, {c | spanBound M τ c = 0} ≠ Z
  · exact ⟨0, fun τ a b => (hZImpl τ a b).elim⟩
  obtain ⟨τ₀, h₀, rfl⟩ := hZImpl
  choose q q1Impl q2Impl using fun c => idealInclusion h4 h h₀ (subringInProof_20 c + subringInProof_20 c₁ + subringInProof_20 c₀)
  choose n p H using fun c => addBound_37 h4 h c c₁ (q c) c₀ (q2Impl c)
  obtain ⟨n', p', H'⟩ := addBound_37 h4 h c₁ c₁ c₀ c₀ (evalIffAeval _ _)
  let L : _ → _ → toLexInProof g M → MvPolynomial (Option (Fin 4 × toLexInProof g M)) ℚ := fun (n : (idealMvPowerSeries_2 g → Fin 2) → ℕ) (p : _ → Fin 4 → toLexInProof g M) =>
    natDegreeNeEval (fun η => X none ^ n η * (X (some (3, p η 0)) * X (some (3, p η 1)))) (p · 2) (p · 3) fun e => X (some (0, e))
  refine ⟨fun c b => C (2 ^ g)⁻¹ * (X (some (1, q c)) * L (n c) (p c) b - X (some (3, c)) * L n' p' b),
    fun τ hτ e z0 z v y z1Impl c => ?_⟩
  rw [← e] at z0
  replace z0 : spanBound M τ c₀ ≠ 0 := z0
  have z2Impl : spanBound M τ (q c) ≠ 0 := fun x => q1Impl c (e.le x)
  have powMemAddSubmonoid := (subringEqSpanBound τ c₀).trans_ne z0
  have := mvPolynomialGtBit (κ := matrixIdentity_3 M c₀ τ (q c)) (κ' := 1) (hasDerivAtGtLogBound hτ v z1Impl c) (hasDerivAtGtSum_3 _ (p c · 2) (p c · 3) (hasDerivAtGtLogBound hτ v powMemAddSubmonoid))
    (hasDerivAtGtSum_3 _ (p' · 2) (p' · 3) (hasDerivAtGtLogBound hτ v powMemAddSubmonoid)) (by
      filter_upwards [valueNeZero_13 hτ v z1Impl, valueNeZero_13 hτ v powMemAddSubmonoid] with s a b
      rw [H c τ hτ z _ (logBound_4 M τ c₁ z), H' τ hτ z _ (logBound_4 M τ c₁ z), zero_add, matrixIdentity_3]
      rw [zero_add] at b
      field_simp)
  rw [H' τ hτ] at this
  simp only [zero_smul, add_zero, sub_zero, subringEqSpanBound] at this
  simp only [L, map_mul, map_sub, mvPolynomialIdentity_28, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, mul_assoc, sub_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib, map_inv₀, map_ofNat]
  refine Eq.trans ?_ (congrArg (fun t => ((2 : ℂ) ^ g)⁻¹ * ((matrixIdentity_3 M c₀ τ (q c))⁻¹ * t - _)) (this.trans (one_mul _)))
  rw [inv_mul_cancel_left₀ (show matrixIdentity_3 M c₀ τ (q c) ≠ 0 from div_ne_zero z2Impl z0)]
  erw [add_sub_cancel_right]
  field_simp

theorem zBound_2 (h4 : 4 ∣ M) (h : 0 < M) (Z : Set (toLexInProof g M)) (c₀ c₁ : toLexInProof g M) :
    ∃ W : MvPolynomial (Option (Fin 4 × toLexInProof g M)) ℚ, ∀ τ ∈ pNeEval g, {c | spanBound M τ c = 0} = Z → c₀ ∉ Z → ∀ z v, logBound_4 M τ c₁ z ≠ 0 →
      deriv (logDeriv fun s : ℂ => logBound_4 M τ c₁ (z + s • v)) 0 - deriv (logDeriv fun s : ℂ => logBound_4 M τ c₀ (0 + s • v)) 0 =
        aeval (jV M τ c₀ (matrixLog_2 M τ c₀ 0 v) fun e => logBound_4 M τ e z / logBound_4 M τ c₁ z) W := by
  obtain ⟨𝒟, hD⟩ := evalEqDerivation h4 h Z c₀ c₀
  obtain ⟨n, p, H⟩ := addBound_37 h4 h c₁ c₁ c₀ c₀ (evalIffAeval _ _)
  let D : Option (Fin 4 × toLexInProof g M) → MvPolynomial (Option (Fin 4 × toLexInProof g M)) ℚ := fun o =>
    o.elim 0 fun i => ![0, 0, 0, ∑ b, 𝒟 i.2 b * X (some (2, b))] i.1
  let δ := MvPolynomial.mkDerivation ℚ D
  let F : _ → MvPolynomial (Option (Fin 4 × toLexInProof g M)) ℚ := fun η => X (some (3, p η 2)) * X (some (3, p η 3))
  let ρ : Option (Fin 4 × toLexInProof g M) → Option (Fin 4 × toLexInProof g M) := Option.map (Prod.map ![0, 1, 2, 0] id)
  let S : (_ → _) → MvPolynomial (Option (Fin 4 × toLexInProof g M)) ℚ := fun G =>
    ∑ η, X none ^ n η * (X (some (3, p η 0)) * X (some (3, p η 1))) * MvPolynomial.rename ρ (G η)
  refine ⟨C (2 * (2 ^ g) ^ 2)⁻¹ * (S (fun η => δ (δ (F η))) * 2 ^ g - S (fun η => δ (F η)) * S fun η => δ (F η)),
    fun τ hτ e z0 z v z1Impl => ?_⟩
  have z2Impl : spanBound M τ c₀ ≠ 0 := fun x => z0 (e.le x)
  have powMemAddSubmonoid := (subringEqSpanBound τ c₀).trans_ne z2Impl
  let ξ : ℂ → _ := fun s => jV M τ c₀ (matrixLog_2 M τ c₀ 0 v) fun e => logBound_4 M τ e (0 + s • v) / logBound_4 M τ c₀ (0 + s • v)
  let Q : (_ → MvPolynomial _ ℚ) → ℂ → ℂ := fun G s => ∑ η, ex (1 / (8 * M ^ 2)) ^ n η *
    (logBound_4 M τ (p η 0) z / logBound_4 M τ c₁ z * (logBound_4 M τ (p η 1) z / logBound_4 M τ c₁ z)) * aeval (ξ s) (G η)
  have d : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ G, HasDerivAt (Q G) (Q (fun η => δ (G η)) s) s := (valueNeZero_13 hτ v powMemAddSubmonoid).mono fun s a G =>
    HasDerivAt.fun_sum fun η _ => (hasDerivAtGtAeval_2 D (by
      rintro (_ | ⟨i, c⟩)
      · exact (hasDerivAt_const s _).congr_deriv (map_zero _).symm
      fin_cases i
      iterate 3 exact (hasDerivAt_const s _).congr_deriv (map_zero _).symm
      refine (hasDerivAtGtAdd hτ v a c).congr_deriv ((hD τ hτ e z0 _ v (matrixLog_2 M τ c₀ 0 v) a c).trans (Eq.trans ?_ (map_sum _ _ _).symm))
      exact Finset.sum_congr rfl fun b _ => by rw [map_mul, MvPolynomial.aeval_X]; rfl) _).const_mul _
  have q : Q F = fun s => 2 ^ g * spanBound M τ c₀ ^ 2 / logBound_4 M τ c₁ z ^ 2 * (logBound_4 M τ c₁ (z + s • v) * logBound_4 M τ c₁ (z + -s • v)) /
      logBound_4 M τ c₀ (0 + s • v) ^ 2 := funext fun s => by
    simp only [Q, F, map_mul, MvPolynomial.aeval_X]
    refine (H τ hτ z (0 + s • v) _ (logBound_4 M τ c₀ (0 + s • v))).trans ?_
    rw [zero_add, neg_smul, sub_eq_add_neg]; ring
  have := existsAdjoinRange_2 (differentiableGtIntermediateField hτ _ z v) (differentiableGtIntermediateField hτ _ 0 v) (valueNeZero_13 hτ v z1Impl).self_of_nhds (valueNeZero_13 hτ v powMemAddSubmonoid).self_of_nhds
    (by simp [z1Impl, z2Impl]) q (d.mono fun s a => a F) (d.self_of_nhds _)
  have q0 : Q F 0 = 2 ^ g := by simp only [q, neg_zero, zero_smul, add_zero, subringEqSpanBound]; field_simp
  have r : ∀ G, aeval (jV M τ c₀ (matrixLog_2 M τ c₀ 0 v) fun e => logBound_4 M τ e z / logBound_4 M τ c₁ z) (S G) = Q G 0 := fun G => by
    simp only [S, Q, map_sum, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_rename]
    refine Finset.sum_congr rfl fun η _ => congrArg (fun x => _ * aeval x (G η)) (funext ?_)
    simp only [ξ, zero_smul, add_zero, subringEqSpanBound]
    rintro (_ | ⟨i, c⟩)
    · rfl
    fin_cases i <;> rfl
  rw [q0] at this
  simp only [map_mul, map_sub, map_pow, r, MvPolynomial.aeval_C, map_inv₀, map_ofNat]
  refine mul_left_cancel₀ two_ne_zero (this.trans ?_)
  field_simp

end OptimalSubvarieties.InrInlCondition

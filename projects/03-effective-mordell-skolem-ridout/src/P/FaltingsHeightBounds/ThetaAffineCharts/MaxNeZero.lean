module
public import P.FaltingsHeightBounds.ThetaAffineCharts.ChartDomain
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.FMemSubmodule
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeights5
public import P.FaltingsHeightBounds.ThetaAffineCharts.LamLamBound

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial

variable {g : ℕ}



private def arithmeticAbelianHeights_233 {M : ℕ} (q : Fin g → Fin M) : Fin g → ℤ := fun j => ((q j : ℕ) : ℤ)

private lemma arithmeticAbelianHeightsEq (m : ℤ) (u : Fin g → ℤ) :
    eqnInProof (m • u) = (m : ℂ) • eqnInProof u := by
  ext j; simp [eqnInProof]

private lemma dotProductEq_7 (u v : Fin g → ℤ) :
    eqnInProof u ⬝ᵥ eqnInProof v = ((u ⬝ᵥ v : ℤ) : ℂ) := by
  simp [eqnInProof, dotProduct]

private lemma arithmeticAbelianHeightsGt_2 {M : ℕ} (a : Fin g → Fin M) :
    arithmeticAbelianHeights_12 M a = (M : ℂ)⁻¹ • eqnInProof (arithmeticAbelianHeights_233 a) := by
  ext j; simp [arithmeticAbelianHeights_12, eqnInProof, arithmeticAbelianHeights_233, div_eq_inv_mul]

private lemma expIdentity_122 (x : ℂ) (k : ℤ) : exp (x + k * (2 * Real.pi * I)) = exp x := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private def fderivSingle_2 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g)
    (c : CharZeroDerivationRankGermData g M) (w : Fin g → ℂ) : ℂ :=
  fderiv ℂ (fun x => expInProof_2 M τ x c) w (Pi.single k 1)

private def fderivSingle_4 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g)
    (b c : CharZeroDerivationRankGermData g M) (w : Fin g → ℂ) : ℂ :=
  expInProof_2 M τ w b * fderivSingle_2 M τ k c w - expInProof_2 M τ w c * fderivSingle_2 M τ k b w

private lemma addIdentity_748 {M : ℕ} [NeZero M] (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : CharZeroDerivationRankGermData g M) (q : Fin g → ℤ) (w : Fin g → ℂ) :
    expInProof_2 M τ (w + eqnInProof ((M : ℤ) • q)) c = expInProof_2 M τ w c := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  rw [expIdentity_22, expIdentity_22, expIdentity_66]
  refine (congrArg (· * _) ?_).trans (one_mul _)
  rw [← Complex.exp_int_mul_two_pi_mul_I (arithmeticAbelianHeights_233 c.1 ⬝ᵥ q)]
  congr 1
  rw [arithmeticAbelianHeightsGt_2, arithmeticAbelianHeightsEq, smul_dotProduct, dotProduct_smul, dotProductEq_7]
  simp only [smul_eq_mul, Int.cast_natCast]
  field_simp

private lemma addEqExp_4 {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (c : CharZeroDerivationRankGermData g M) (p : Fin g → ℤ) (w : Fin g → ℂ) :
    expInProof_2 M τ (w + τ *ᵥ eqnInProof ((M : ℤ) • p)) c =
      exp (-(Real.pi * I * (M : ℂ) ^ 2 * (eqnInProof p ⬝ᵥ τ *ᵥ eqnInProof p)) +
        ((-(2 * Real.pi * I * M)) • eqnInProof p) ⬝ᵥ w) * expInProof_2 M τ w c := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  rw [expIdentity_22, expIdentity_22,
    expIdentity_69 hτ]
  congr 1
  rw [← expIdentity_122 _ (p ⬝ᵥ arithmeticAbelianHeights_233 c.2)]
  congr 1
  rw [arithmeticAbelianHeightsGt_2, arithmeticAbelianHeightsEq]
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, dotProduct_add, smul_eq_mul,
    Int.cast_natCast, dotProductEq_7]
  field_simp
  ring

private lemma fderivEqExp_4 {F : (Fin g → ℂ) → ℂ} (hF : Differentiable ℂ F)
    (v μ : Fin g → ℂ) (κ : ℂ) (h : ∀ w, F (w + v) = exp (κ + μ ⬝ᵥ w) * F w) (w e : Fin g → ℂ) :
    fderiv ℂ F (w + v) e = exp (κ + μ ⬝ᵥ w) * (fderiv ℂ F w e + (μ ⬝ᵥ e) * F w) := by
  have hfunImpl : (fun x => F (x + v)) = fun x => exp (κ + μ ⬝ᵥ x) * F x := funext h
  have h1 := fderiv_comp_add_right (𝕜 := ℂ) (f := F) (x := w) v
  rw [hfunImpl] at h1
  rw [← h1]
  set L : (Fin g → ℂ) →L[ℂ] ℂ := ∑ j, μ j • ContinuousLinearMap.proj j with hLdef
  have hL : ∀ x, L x = μ ⬝ᵥ x := fun x => by
    simp [hLdef, dotProduct]
  have hlinImpl : HasFDerivAt (fun x => κ + μ ⬝ᵥ x) L w := by
    have hElimIdentity_6 : (fun x => κ + μ ⬝ᵥ x) = fun x => κ + L x := funext fun x => by rw [hL]
    rw [hElimIdentity_6]
    exact (L.hasFDerivAt).const_add κ
  have hd := hlinImpl.cexp.mul (hF w).hasFDerivAt
  rw [show (fun x => exp (κ + μ ⬝ᵥ x) * F x) = (fun x => exp (κ + μ ⬝ᵥ x)) * F from rfl, hd.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hL]
  ring

private lemma differentiableGt_9 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ) (c : CharZeroDerivationRankGermData g M) : Differentiable ℂ fun w => expInProof_2 M τ w c :=
  differentiableOn_univ.mp (lamLamBound g M τ hτ c).differentiableOn

private lemma differentiableFderivSingle {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ) (k : Fin g) (c : CharZeroDerivationRankGermData g M) :
    Differentiable ℂ (fderivSingle_2 M τ k c) := by
  have h := differentiableOn_univ.mp ((lamLamBound g M τ hτ c).fderiv).differentiableOn
  exact h.clm_apply (differentiable_const _)

private lemma fderivSingleIdentity {M : ℕ} [NeZero M] (τ : Matrix (Fin g) (Fin g) ℂ)
    (k : Fin g) (b c : CharZeroDerivationRankGermData g M) (q : Fin g → ℤ) (w : Fin g → ℂ) :
    fderivSingle_4 M τ k b c (w + eqnInProof ((M : ℤ) • q)) = fderivSingle_4 M τ k b c w := by
  have nonnegativeLeMax : ∀ d : CharZeroDerivationRankGermData g M,
      fderivSingle_2 M τ k d (w + eqnInProof ((M : ℤ) • q)) = fderivSingle_2 M τ k d w := by
    intro d
    unfold fderivSingle_2
    rw [← fderiv_comp_add_right]
    simp only [addIdentity_748]
  unfold fderivSingle_4
  rw [nonnegativeLeMax, nonnegativeLeMax, addIdentity_748, addIdentity_748]

private lemma fderivSingleEqExp {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ) (k : Fin g) (b c : CharZeroDerivationRankGermData g M) (p : Fin g → ℤ) (w : Fin g → ℂ) :
    fderivSingle_4 M τ k b c (w + τ *ᵥ eqnInProof ((M : ℤ) • p)) =
      exp (-(Real.pi * I * (M : ℂ) ^ 2 * (eqnInProof p ⬝ᵥ τ *ᵥ eqnInProof p)) +
        ((-(2 * Real.pi * I * M)) • eqnInProof p) ⬝ᵥ w) ^ 2 * fderivSingle_4 M τ k b c w := by
  have nonnegativeLeMax : ∀ d : CharZeroDerivationRankGermData g M, fderivSingle_2 M τ k d (w + τ *ᵥ eqnInProof ((M : ℤ) • p)) =
      exp (-(Real.pi * I * (M : ℂ) ^ 2 * (eqnInProof p ⬝ᵥ τ *ᵥ eqnInProof p)) +
        ((-(2 * Real.pi * I * M)) • eqnInProof p) ⬝ᵥ w) * (fderivSingle_2 M τ k d w +
          (((-(2 * Real.pi * I * M)) • eqnInProof p) ⬝ᵥ Pi.single k 1) * expInProof_2 M τ w d) :=
    fun d => fderivEqExp_4 (differentiableGt_9 hτ d) _ _ _
      (fun x => addEqExp_4 hτ.1 d p x) w _
  unfold fderivSingle_4
  rw [nonnegativeLeMax, nonnegativeLeMax, addEqExp_4 hτ.1, addEqExp_4 hτ.1]
  ring

private lemma powGtFderivSingle {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ) (k : Fin g) (b c : CharZeroDerivationRankGermData g M) :
    DifferentiableExpCondition_4 (M ^ 2 + M ^ 2) τ fun z => fderivSingle_4 M τ k b c ((M : ℂ) • z) := by
  have hW : Differentiable ℂ fun w => fderivSingle_4 M τ k b c w := by
    simp only [fderivSingle_4]
    exact ((differentiableGt_9 hτ b).mul (differentiableFderivSingle hτ k c)).sub
      ((differentiableGt_9 hτ c).mul (differentiableFderivSingle hτ k b))
  have hs : Differentiable ℂ fun z : Fin g → ℂ => (M : ℂ) • z := by fun_prop
  refine ⟨hW.comp hs, fun m z => ⟨?_, ?_⟩⟩
  · beta_reduce
    rw [smul_add, show (M : ℂ) • eqnInProof m = eqnInProof ((M : ℤ) • m) by
      rw [arithmeticAbelianHeightsEq, Int.cast_natCast], fderivSingleIdentity]
  · beta_reduce
    rw [smul_add, show (M : ℂ) • (τ *ᵥ eqnInProof m) = τ *ᵥ eqnInProof ((M : ℤ) • m) by
      rw [arithmeticAbelianHeightsEq, Int.cast_natCast, mulVec_smul], fderivSingleEqExp hτ, sq,
      ← Complex.exp_add]
    congr 2
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
    push_cast
    ring

private lemma evalDistinct_33 {M : ℕ} [NeZero M]
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) (b : CharZeroDerivationRankGermData g M)
    {F : (Fin g → ℂ) → ℂ} (hF : F ∈ submoduleInProof_142 (M ^ 2) (M ^ 2) τ) :
    ∃ P : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ, ∀ z, expInProof_2 M τ ((M : ℂ) • z) b ≠ 0 →
      F z = expInProof_2 M τ ((M : ℂ) • z) b ^ 2 * eval (fun a =>
        expInProof_2 M τ ((M : ℂ) • z) a / expInProof_2 M τ ((M : ℂ) • z) b) P := by
  have hlinImpl : ∀ f ∈ Submodule.span ℂ
      (Set.range fun c : CharZeroDerivationRankGermData g M => fun z => expInProof_2 M τ ((M : ℂ) • z) c),
      ∃ P : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ, ∀ z, expInProof_2 M τ ((M : ℂ) • z) b ≠ 0 →
        f z = expInProof_2 M τ ((M : ℂ) • z) b * eval (fun a =>
          expInProof_2 M τ ((M : ℂ) • z) a / expInProof_2 M τ ((M : ℂ) • z) b) P := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨X a, fun z hz => by simp [mul_div_cancel₀ _ hz]⟩
    | zero => exact ⟨0, fun z _ => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨P, hP⟩ := hx
      obtain ⟨Q, hQ⟩ := hy
      exact ⟨P + Q, fun z hz => by simp [hP z hz, hQ z hz, mul_add]⟩
    | smul s x _ hx =>
      obtain ⟨P, hP⟩ := hx
      exact ⟨C s * P, fun z hz => by simp [hP z hz]; ring⟩
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, h, hf, hh, rfl⟩ := hx
    obtain ⟨P, hP⟩ := hlinImpl f (fMemSubmodule_10 hτ hf)
    obtain ⟨Q, hQ⟩ := hlinImpl h (fMemSubmodule_10 hτ hh)
    exact ⟨P * Q, fun z hz => by simp [hP z hz, hQ z hz]; ring⟩
  | zero => exact ⟨0, fun z _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP⟩ := hx
    obtain ⟨Q, hQ⟩ := hy
    exact ⟨P + Q, fun z hz => by simp [hP z hz, hQ z hz, mul_add]⟩
  | smul s x _ hx =>
    obtain ⟨P, hP⟩ := hx
    exact ⟨C s * P, fun z hz => by simp [hP z hz]; ring⟩

private lemma fderivIdentity_104 {c d : (Fin g → ℂ) → ℂ} {w : Fin g → ℂ}
    (hc : DifferentiableAt ℂ c w) (hd : DifferentiableAt ℂ d w) (hw : d w ≠ 0) (e : Fin g → ℂ) :
    fderiv ℂ (fun x => c x / d x) w e =
      (d w * fderiv ℂ c w e - c w * fderiv ℂ d w e) / d w ^ 2 := by
  have hinv := (hasDerivAt_inv hw).comp_hasFDerivAt w hd.hasFDerivAt
  have key : HasFDerivAt (fun x => c x / d x)
      (c w • ((-(d w ^ 2)⁻¹) • fderiv ℂ d w) + (d w)⁻¹ • fderiv ℂ c w) w := by
    refine (hc.hasFDerivAt.mul hinv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp [div_eq_mul_inv]
  rw [key.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem maxNeZero : MatrixSiegelCondition_90 := by
  intro g
  obtain ⟨N₀, hN₀⟩ := arithmeticAbelianHeights_111 g
  refine ⟨max N₀ 1, by omega, fun M hM hdvd τ hτ b c k => ?_⟩
  have : NeZero M := ⟨hM.ne'⟩
  have hMc : (M : ℂ) ≠ 0 := NeZero.ne _
  have hle : N₀ ≤ M ^ 2 := by
    have h1 := Nat.le_of_dvd hM hdvd
    have h2 : M ≤ M ^ 2 := Nat.le_self_pow two_ne_zero M
    omega
  obtain ⟨P, hP⟩ := evalDistinct_33 hτ b
    (hN₀ (M ^ 2) (M ^ 2) hle hle τ hτ _ (powGtFderivSingle hτ k b c))
  refine ⟨P, fun w hw => ?_⟩
  have hw' : (M : ℂ) • ((M : ℂ)⁻¹ • w) = w := by
    rw [smul_smul, mul_inv_cancel₀ hMc, one_smul]
  have h := hP ((M : ℂ)⁻¹ • w) (by rwa [hw'])
  simp only [hw'] at h
  rw [fderivIdentity_104 ((differentiableGt_9 hτ c) w)
    ((differentiableGt_9 hτ b) w) hw]
  have hW : expInProof_2 M τ w b * fderiv ℂ (fun x => expInProof_2 M τ x c) w (Pi.single k 1) -
      expInProof_2 M τ w c * fderiv ℂ (fun x => expInProof_2 M τ x b) w (Pi.single k 1) =
        fderivSingle_4 M τ k b c w := rfl
  rw [hW, h]
  field_simp

end Arithmetic.AbelianHeights

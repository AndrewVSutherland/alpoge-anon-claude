module
public import P.SerreUniformityBounds.WeierstrassPFunction.DerivEqZero2
public import P.SerreUniformityBounds.WeierstrassPFunction.TendstoCexp

@[expose] public section

namespace Corollaries

open PowerSeries Complex Filter Topology

private theorem tendstoCexp_2 {g : ℝ → ℂ} (hg : Tendsto (fun y ↦ (g y).im) atTop atTop) :
    Tendsto (fun y ↦ modularFormUpperHalfPlane (g y) * cexp (2 * Real.pi * I * g y)) atTop (𝓝 1) :=
  tendstoCexp.comp (tendsto_comap_iff.mpr hg)

private theorem tendstoAtTop_24 {p : ℕ} (hp0 : 0 < p) (m : ℕ) :
    Tendsto (fun y : ℝ ↦ (((y : ℂ) * I + m) / p).im) atTop atTop := by
  have e : (fun y : ℝ ↦ (((y : ℂ) * I + m) / p).im) = fun y : ℝ ↦ y / (p : ℝ) := by
    funext y
    simp [Complex.div_natCast_im]
  rw [e]
  exact tendsto_id.atTop_div_const (Nat.cast_pos.mpr hp0)

private theorem addDistinct_19 {p : ℕ} (hp0 : 0 < p) {k l : ℕ} (hk : k < p) (hl : l < p)
    (existsDenCast : k ≠ l) :
    ∀ᶠ y : ℝ in atTop,
      modularFormUpperHalfPlane ((y * I + k) / p) ≠ modularFormUpperHalfPlane ((y * I + l) / p) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  set ω := cexp (2 * Real.pi * I * (((k : ℂ) - l) / p)) with hω
  have hOneDistinct_2 : ω ≠ 1 := by
    intro h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    rw [mul_comm (n : ℂ)] at hn
    have h2 := mul_left_cancel₀ hpi hn
    rw [div_eq_iff hp'] at h2
    have h3 : (k : ℤ) - l = n * p := by exact_mod_cast h2
    have hk' : (k : ℤ) < p := by exact_mod_cast hk
    have hl' : (l : ℤ) < p := by exact_mod_cast hl
    have hk0Impl : (0 : ℤ) ≤ k := by positivity
    have hAlgebraMapNeZero : (0 : ℤ) ≤ l := by positivity
    rcases lt_trichotomy n 0 with hn0Impl | hn0Impl | hn0Impl
    · nlinarith
    · subst hn0Impl
      simp only [zero_mul, sub_eq_zero] at h3
      exact existsDenCast (by exact_mod_cast h3)
    · nlinarith
  have hE : ∀ y : ℝ, cexp (2 * Real.pi * I * ((y * I + k) / p)) =
      cexp (2 * Real.pi * I * ((y * I + l) / p)) * ω := by
    intro y
    rw [hω, ← Complex.exp_add]
    congr 1
    ring
  have hF := (tendstoCexp_2 (tendstoAtTop_24 hp0 k)).sub
    ((tendstoCexp_2 (tendstoAtTop_24 hp0 l)).mul_const ω)
  rw [one_mul] at hF
  have hSubNeSubNeZero_2 : (1 : ℂ) - ω ≠ 0 := sub_ne_zero.mpr (Ne.symm hOneDistinct_2)
  filter_upwards [hF.eventually (eventually_ne_nhds hSubNeSubNeZero_2)] with y hy heq
  apply hy
  rw [heq, hE]
  ring

private theorem mulNeAdd {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    ∀ᶠ y : ℝ in atTop, modularFormUpperHalfPlane (p * (y * I)) ≠ modularFormUpperHalfPlane ((y * I + k) / p) := by
  have hp0 : 0 < p := by omega
  have hValueEqZero_17 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hinf : Tendsto (fun y : ℝ ↦ ((p : ℂ) * ((y : ℂ) * I)).im) atTop atTop := by
    have e : (fun y : ℝ ↦ ((p : ℂ) * ((y : ℂ) * I)).im) = fun y ↦ (p : ℝ) * y := by
      funext y
      simp
    rw [e]
    exact tendsto_id.const_mul_atTop (Nat.cast_pos.mpr hp0)
  set c : ℝ := 2 * Real.pi / p - 2 * Real.pi * p with hc
  have hUnivEqBy_5 : c < 0 := by
    have h1 : 2 * Real.pi / p ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have h2 : 4 * Real.pi ≤ 2 * Real.pi * p := by nlinarith [Real.pi_pos]
    rw [hc]
    nlinarith [Real.pi_pos]
  set R : ℝ → ℂ := fun y ↦
    cexp (2 * Real.pi * I * (p * (y * I)) - 2 * Real.pi * I * ((y * I + k) / p)) with hSubmoduleConditionEqMaxSubmodule
  have hR : Tendsto R atTop (𝓝 0) := by
    have e : ∀ y : ℝ, 2 * Real.pi * I * (p * (y * I)) - 2 * Real.pi * I * ((y * I + k) / p) =
        ((y * c : ℝ) : ℂ) + (-(2 * Real.pi * I * k / p)) := by
      intro y
      rw [hc]
      push_cast
      linear_combination (2 * Real.pi * p * y - 2 * Real.pi * y / p) * I_sq
    have e2 : R = fun y : ℝ ↦ ((Real.exp (y * c) : ℝ) : ℂ) * cexp (-(2 * Real.pi * I * k / p)) := by
      funext y
      simp only [hSubmoduleConditionEqMaxSubmodule, e, Complex.exp_add, Complex.ofReal_exp]
    rw [e2]
    have h1 : Tendsto (fun y : ℝ ↦ Real.exp (y * c)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hUnivEqBy_5)
    have h2 := ((Complex.continuous_ofReal.tendsto 0).comp h1).mul_const
      (cexp (-(2 * Real.pi * I * k / p)))
    simpa using h2
  have hE : ∀ y : ℝ, cexp (2 * Real.pi * I * (p * (y * I))) =
      cexp (2 * Real.pi * I * ((y * I + k) / p)) * R y := by
    intro y
    simp only [hSubmoduleConditionEqMaxSubmodule]
    rw [← Complex.exp_add]
    congr 1
    ring
  have hF := (tendstoCexp_2 hinf).sub
    ((tendstoCexp_2 (tendstoAtTop_24 hp0 k)).mul hR)
  have h10Impl : (1 : ℂ) - 1 * 0 ≠ 0 := by norm_num
  filter_upwards [hF.eventually (eventually_ne_nhds h10Impl)] with y hy heq
  apply hy
  rw [heq, hE]
  ring

private theorem tendstoAtTop_20 :
    Tendsto (fun y : ℝ ↦ ‖modularFormUpperHalfPlane (y * I)‖) atTop atTop := by
  have himImpl : Tendsto (fun y : ℝ ↦ ((y : ℂ) * I).im) atTop atTop := by
    have e : (fun y : ℝ ↦ ((y : ℂ) * I).im) = id := by
      funext y
      simp
    rw [e]
    exact tendsto_id
  have hT := (tendstoCexp_2 himImpl).norm
  rw [norm_one] at hT
  have e : ∀ y : ℝ, ‖modularFormUpperHalfPlane (y * I)‖ =
      ‖modularFormUpperHalfPlane (y * I) * cexp (2 * Real.pi * I * (y * I))‖ *
        Real.exp (2 * Real.pi * y) := by
    intro y
    rw [norm_mul, Complex.norm_exp, mul_assoc, ← Real.exp_add]
    have : (2 * Real.pi * I * (y * I)).re + 2 * Real.pi * y = 0 := by
      simp
    rw [this, Real.exp_zero, mul_one]
  simp_rw [e]
  exact hT.pos_mul_atTop one_pos
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity)))

open MvPolynomial in
private theorem aEqZero_29 {p : ℕ} {A : MvPolynomial (Fin 2) ℂ}
    (hA : A.degreeOf 1 ≤ p) {S : Set ℂ} (hS : S.Infinite)
    (h : ∀ x ∈ S, ∃ f : Fin (p + 1) → ℂ, Function.Injective f ∧ ∀ i, eval ![x, f i] A = 0) :
    A = 0 := by
  set A' := rename (Equiv.swap (0 : Fin 2) 1) A with hA'
  set B := finSuccEquiv ℂ 1 A' with hB
  have hdegImpl : B.natDegree ≤ p := by
    have h01Impl := degreeOf_rename_of_injective (p := A) (Equiv.injective (Equiv.swap (0 : Fin 2) 1)) 1
    rw [Equiv.swap_apply_right] at h01Impl
    rw [hB, natDegree_finSuccEquiv, hA', h01Impl]
    exact hA
  have logHeightLeFinrank : ∀ x y : ℂ, Polynomial.eval y (Polynomial.map (eval ![x]) B) = eval ![x, y] A := by
    intro x y
    rw [hB, ← eval_eq_eval_mv_eval', hA', eval_rename]
    have hvImpl : (Fin.cons y ![x] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) : Fin 2 → ℂ) = ![x, y] := by
      funext i
      fin_cases i <;> rfl
    rw [hvImpl]
  have hcoeff : ∀ m, B.coeff m = 0 := by
    intro m
    apply funext_set (fun _ ↦ S) (fun _ ↦ hS)
    intro v hvImpl
    have hv0Impl : v 0 ∈ S := hvImpl 0 (Set.mem_univ _)
    obtain ⟨f, hf, oneLeExpExp⟩ := h (v 0) hv0Impl
    have hQ : Polynomial.map (eval ![v 0]) B = 0 := by
      refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hf (fun i ↦ ?_) ?_
      · rw [logHeightLeFinrank]
        exact oneLeExpExp i
      · rw [Fintype.card_fin]
        exact lt_of_le_of_lt (Polynomial.natDegree_map_le.trans hdegImpl) (Nat.lt_succ_self p)
    have hm := congrArg (fun q ↦ Polynomial.coeff q m) hQ
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hm
    have hv1 : v = ![v 0] := by
      funext i
      fin_cases i
      rfl
    rw [map_zero, hv1]
    exact hm
  have hB0 : B = 0 := Polynomial.ext fun m ↦ by rw [hcoeff m, Polynomial.coeff_zero]
  have hA0Impl : A' = 0 := (finSuccEquiv ℂ 1).injective (by rw [← hB, hB0, map_zero])
  exact rename_injective _ (Equiv.injective _) (by rw [map_zero]; exact hA0Impl)

private theorem addNeZero_48 {a b c d : ℤ} (hdetImpl : a * d - b * c ≠ 0) {τ : ℂ}
    (hτ : 0 < τ.im) : (c : ℂ) * τ + d ≠ 0 := by
  intro h
  have himImpl : (c : ℝ) * τ.im = 0 := by simpa using congrArg Complex.im h
  have hc : c = 0 := by exact_mod_cast (mul_eq_zero.mp himImpl).resolve_right hτ.ne'
  subst hc
  have hd : d = 0 := by exact_mod_cast (by simpa using h : (d : ℂ) = 0)
  simp [hd] at hdetImpl

private theorem valuePos_244 {a b c d : ℤ} (hdetImpl : 0 < a * d - b * c) {τ : ℂ}
    (hτ : 0 < τ.im) : 0 < (corollariesInProof_18 a b c d τ).im := by
  have hw := addNeZero_48 hdetImpl.ne' hτ
  have hn : 0 < Complex.normSq ((c : ℂ) * τ + d) := Complex.normSq_pos.mpr hw
  have key : (corollariesInProof_18 a b c d τ).im =
      ((a * d - b * c : ℤ) : ℝ) * τ.im / Complex.normSq ((c : ℂ) * τ + d) := by
    rw [corollariesInProof_18, Complex.div_im]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im]
    push_cast
    field_simp
    ring
  rw [key]
  exact div_pos (mul_pos (by exact_mod_cast hdetImpl) hτ) hn

private theorem analyticAtInProof_71 {a b c d : ℤ} {τ : ℂ} (hτ : (c : ℂ) * τ + d ≠ 0) :
    AnalyticAt ℂ (corollariesInProof_18 a b c d) τ := by
  have h1 : AnalyticAt ℂ (fun z : ℂ ↦ (a : ℂ) * z + b) τ :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have h2 : AnalyticAt ℂ (fun z : ℂ ↦ (c : ℂ) * z + d) τ :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  exact h1.div h2 hτ

private theorem analyticAtGtMvPolynomial {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hg : AnalyticAt ℂ g z) (A : MvPolynomial (Fin 2) ℂ) :
    AnalyticAt ℂ (fun τ ↦ MvPolynomial.eval ![f τ, g τ] A) z := by
  induction A using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add P Q hP hQ =>
    simp only [map_add]
    exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine hP.mul ?_
    fin_cases i
    · simpa using hf
    · simpa using hg

private theorem addIdentity_873 {a b c d x y z w : ℤ} {τ : ℂ} (h₁ : (z : ℂ) * τ + w ≠ 0) :
    corollariesInProof_18 a b c d (corollariesInProof_18 x y z w τ) =
      corollariesInProof_18 (a * x + b * z) (a * y + b * w) (c * x + d * z) (c * y + d * w) τ := by
  have e₁ : (a : ℂ) * ((x * τ + y) / (z * τ + w)) + b =
      ((a * x + b * z) * τ + (a * y + b * w)) / (z * τ + w) := by
    rw [eq_div_iff h₁, add_mul, mul_assoc, div_mul_cancel₀ _ h₁]
    ring
  have e₂ : (c : ℂ) * ((x * τ + y) / (z * τ + w)) + d =
      ((c * x + d * z) * τ + (c * y + d * w)) / (z * τ + w) := by
    rw [eq_div_iff h₁, add_mul, mul_assoc, div_mul_cancel₀ _ h₁]
    ring
  simp only [corollariesInProof_18]
  rw [e₁, e₂, div_div_div_cancel_right₀ h₁]
  push_cast
  ring

private theorem addIdentity_1034 (k : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    modularFormUpperHalfPlane (τ + k) = modularFormUpperHalfPlane τ := by
  have := matrixDetFinTwoOfEq (a := 1) (b := k) (c := 0) (d := 1) (by ring) hτ
  simpa [corollariesInProof_18] using this

private theorem valuePos_216 {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  simpa [corollariesInProof_18] using valuePos_244 (a := 0) (b := -1) (c := 1) (d := 0) (by norm_num) hτ

private theorem corollariesEq_4 {τ : ℂ} (hτ : 0 < τ.im) :
    modularFormUpperHalfPlane (-1 / τ) = modularFormUpperHalfPlane τ := by
  have := matrixDetFinTwoOfEq (a := 0) (b := -1) (c := 1) (d := 0) (by ring) hτ
  simpa [corollariesInProof_18] using this

private theorem mulPos_9 {p : ℕ} (hp : 0 < p) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < ((p : ℂ) * τ).im := by
  simpa using mul_pos (Nat.cast_pos.mpr hp) hτ

private theorem valuePos_272 {p : ℕ} (hp : 0 < p) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < (τ / (p : ℂ)).im := by
  simpa using div_pos hτ (Nat.cast_pos.mpr hp)

private theorem mvPolynomialEqZero_67 {p : ℕ} (hp0 : 0 < p) {a b c d : ℤ}
    (hdetImpl : a * d - b * c = p) {A : MvPolynomial (Fin 2) ℂ} {τ₀ : ℂ} (isSymmInProof_32 : 0 < τ₀.im)
    (h : ∀ᶠ τ in 𝓝 τ₀,
      MvPolynomial.eval ![modularFormUpperHalfPlane τ, modularFormUpperHalfPlane (corollariesInProof_18 a b c d τ)] A = 0) :
    ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![modularFormUpperHalfPlane τ, modularFormUpperHalfPlane (corollariesInProof_18 a b c d τ)] A = 0 := by
  have hdet' : 0 < a * d - b * c := by rw [hdetImpl]; exact_mod_cast hp0
  have hU : IsPreconnected {z : ℂ | 0 < z.im} :=
    (convex_halfSpace_gt Complex.imLm.isLinear (0 : ℝ)).isPreconnected
  have han : AnalyticOnNhd ℂ (fun τ ↦ MvPolynomial.eval
      ![modularFormUpperHalfPlane τ, modularFormUpperHalfPlane (corollariesInProof_18 a b c d τ)] A) {z : ℂ | 0 < z.im} :=
    fun τ hτ ↦ analyticAtGtMvPolynomial (analyticAtInProof_26 hτ)
      ((analyticAtInProof_26 (valuePos_244 hdet' hτ)).comp
        (analyticAtInProof_71 (addNeZero_48 hdet'.ne' hτ))) A
  intro τ hτ
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU isSymmInProof_32 h hτ

private theorem mvPolynomialIdentity_374 {p : ℕ} (hp : p.Prime) {a b c d : ℤ}
    (hdetImpl : a * d - b * c = p) {A : MvPolynomial (Fin 2) ℂ}
    (h : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![modularFormUpperHalfPlane τ, modularFormUpperHalfPlane (corollariesInProof_18 a b c d τ)] A = 0) :
    (∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![modularFormUpperHalfPlane τ, modularFormUpperHalfPlane (p * τ)] A = 0) ∨
    (∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![modularFormUpperHalfPlane τ, modularFormUpperHalfPlane (τ / p)] A = 0) := by
  have hcd : c ≠ 0 ∨ d ≠ 0 := by
    by_contra hc
    simp only [not_or, not_not] at hc
    rw [hc.1, hc.2] at hdetImpl
    simp at hdetImpl
    exact hp.ne_zero (by exact_mod_cast hdetImpl.symm)
  set genIdentity := Int.gcd c d with hgn
  have hGPos : 0 < genIdentity := Int.gcd_pos_iff.mpr hcd
  have hrootsInProof_8 : (genIdentity : ℤ) = c * Int.gcdA c d + d * Int.gcdB c d := Int.gcd_eq_gcd_ab c d
  obtain ⟨c', hc'⟩ : (genIdentity : ℤ) ∣ c := Int.gcd_dvd_left c d
  obtain ⟨d', hd'⟩ : (genIdentity : ℤ) ∣ d := Int.gcd_dvd_right c d
  have hg0 : (genIdentity : ℤ) ≠ 0 := by exact_mod_cast hGPos.ne'
  have hγ : d' * Int.gcdB c d - Int.gcdA c d * (-c') = 1 := by
    apply mul_left_cancel₀ hg0
    rw [mul_one]
    calc (genIdentity : ℤ) * (d' * Int.gcdB c d - Int.gcdA c d * -c')
        = (genIdentity * c') * Int.gcdA c d + (genIdentity * d') * Int.gcdB c d := by ring
      _ = c * Int.gcdA c d + d * Int.gcdB c d := by rw [← hc', ← hd']
      _ = genIdentity := hrootsInProof_8.symm
  set α := a * d' - b * c' with hα
  set β := a * Int.gcdA c d + b * Int.gcdB c d with hβ
  have hGenIdentityEqHc : α * genIdentity = p := by rw [← hdetImpl, hα, hc', hd']; ring
  have hcomp : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![modularFormUpperHalfPlane τ, modularFormUpperHalfPlane ((α * τ + β) / genIdentity)] A = 0 := by
    intro τ hτ
    have hLtOfLtOfLeIdentity_11 : 0 < d' * Int.gcdB c d - Int.gcdA c d * (-c') := by rw [hγ]; norm_num
    have hσ := valuePos_244 hLtOfLtOfLeIdentity_11 hτ
    have h1 := h _ hσ
    rw [matrixDetFinTwoOfEq hγ hτ,
      addIdentity_873 (addNeZero_48 hLtOfLtOfLeIdentity_11.ne' hτ)] at h1
    have e1 : c * d' + d * -c' = 0 := by rw [hc', hd']; ring
    have e2 : c * Int.gcdA c d + d * Int.gcdB c d = genIdentity := hrootsInProof_8.symm
    rw [e1, e2] at h1
    have e3Impl : corollariesInProof_18 (a * d' + b * -c') (a * Int.gcdA c d + b * Int.gcdB c d) 0 genIdentity τ =
        (α * τ + β) / genIdentity := by
      simp only [corollariesInProof_18, hα, hβ]
      push_cast
      ring
    rwa [e3Impl] at h1
  have hdvd : genIdentity ∣ p := by
    have : (genIdentity : ℤ) ∣ (p : ℤ) := ⟨α, by rw [← hGenIdentityEqHc]; ring⟩
    exact_mod_cast this
  rcases hp.eq_one_or_self_of_dvd genIdentity hdvd with h1 | h1
  · left
    intro τ hτ
    have updateComm : (α : ℂ) = p := by
      have : α = p := by simpa [h1] using hGenIdentityEqHc
      rw [this]; push_cast; ring
    have := hcomp τ hτ
    rw [h1, updateComm] at this
    simp only [Nat.cast_one, div_one] at this
    rwa [addIdentity_1034 β (mulPos_9 hp.pos hτ)] at this
  · right
    intro τ hτ
    have hα1 : (α : ℂ) = 1 := by
      have : α * p = 1 * p := by rw [one_mul]; simpa [h1] using hGenIdentityEqHc
      have := mul_right_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) this
      rw [this]; push_cast; ring
    have hτ' : 0 < (τ + ((-β : ℤ) : ℂ)).im := by simpa using hτ
    have := hcomp _ hτ'
    rw [hα1, h1, addIdentity_1034 (-β) hτ] at this
    have e : (1 * (τ + ((-β : ℤ) : ℂ)) + β) / ((p : ℤ) : ℂ) = τ / p := by push_cast; ring
    simpa [e] using this

private theorem mvPolynomialEqZero_95 {p : ℕ} (hp0 : 0 < p) {A : MvPolynomial (Fin 2) ℂ}
    (h : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![modularFormUpperHalfPlane τ, modularFormUpperHalfPlane (τ / p)] A = 0) :
    ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![modularFormUpperHalfPlane τ, modularFormUpperHalfPlane (p * τ)] A = 0 := by
  intro τ hτ
  have h1 := h _ (valuePos_216 hτ)
  have hpτ := mulPos_9 hp0 hτ
  have hNeInProof : τ ≠ 0 := fun h0 ↦ by simp [h0] at hτ
  have e : -1 / τ / (p : ℂ) = -1 / (p * τ) := by
    field_simp
  rw [corollariesEq_4 hτ, e, corollariesEq_4 hpτ] at h1
  exact h1

private theorem mvPolynomialEqZero_99 {p : ℕ} (hp0 : 0 < p) {A : MvPolynomial (Fin 2) ℂ}
    (h : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![modularFormUpperHalfPlane τ, modularFormUpperHalfPlane (p * τ)] A = 0) :
    ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![modularFormUpperHalfPlane τ, modularFormUpperHalfPlane (τ / p)] A = 0 := by
  intro τ hτ
  have h1 := h _ (valuePos_216 hτ)
  have hCoreEqBy := valuePos_272 hp0 hτ
  have hNeInProof : τ ≠ 0 := fun h0 ↦ by simp [h0] at hτ
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have e : (p : ℂ) * (-1 / τ) = -1 / (τ / p) := by
    field_simp
  rw [corollariesEq_4 hτ, e, corollariesEq_4 hCoreEqBy] at h1
  exact h1

theorem aEqZero_13 {p : ℕ} (hp : p.Prime) {a b c d : ℤ} (hdetImpl : a * d - b * c = p)
    {A : MvPolynomial (Fin 2) ℂ} (hA : A.degreeOf 1 ≤ p) {τ₀ : ℂ} (isSymmInProof_32 : 0 < τ₀.im)
    (h : ∀ᶠ τ in 𝓝 τ₀,
      MvPolynomial.eval ![modularFormUpperHalfPlane τ, modularFormUpperHalfPlane (corollariesInProof_18 a b c d τ)] A = 0) :
    A = 0 := by
  have hp0 : 0 < p := hp.pos
  have hallImpl := mvPolynomialEqZero_67 hp0 hdetImpl isSymmInProof_32 h
  have hmul : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![modularFormUpperHalfPlane τ, modularFormUpperHalfPlane (p * τ)] A = 0 := by
    rcases mvPolynomialIdentity_374 hp hdetImpl hallImpl with h1 | h1
    · exact h1
    · exact mvPolynomialEqZero_95 hp0 h1
  have hdivImpl := mvPolynomialEqZero_99 hp0 hmul
  have hk : ∀ (k : ℕ) (τ : ℂ), 0 < τ.im →
      MvPolynomial.eval ![modularFormUpperHalfPlane τ, modularFormUpperHalfPlane ((τ + k) / p)] A = 0 := by
    intro k τ hτ
    have hFixingSubgroupEqMemFixingSubgroup : 0 < (τ + ((k : ℤ) : ℂ)).im := by simpa using hτ
    have := hdivImpl _ hFixingSubgroupEqMemFixingSubgroup
    rw [addIdentity_1034 k hτ] at this
    simpa using this
  have logHeightLeFinrank : ∀ᶠ y : ℝ in atTop, 0 < y ∧
      (∀ k l : Fin p, k ≠ l → modularFormUpperHalfPlane ((y * I + (k : ℕ)) / p) ≠
        modularFormUpperHalfPlane ((y * I + (l : ℕ)) / p)) ∧
      ∀ k : Fin p, modularFormUpperHalfPlane (p * (y * I)) ≠ modularFormUpperHalfPlane ((y * I + (k : ℕ)) / p) := by
    refine (eventually_gt_atTop 0).and ((Filter.eventually_all.mpr fun k ↦
      Filter.eventually_all.mpr fun l ↦ ?_).and
        (Filter.eventually_all.mpr fun k ↦ mulNeAdd hp.two_le k))
    by_cases existsDenCast : k = l
    · exact Filter.Eventually.of_forall fun y h ↦ absurd existsDenCast h
    · exact (addDistinct_19 hp0 k.2 l.2 (fun h ↦ existsDenCast (Fin.ext h))).mono
        fun y hy _ ↦ hy
  obtain ⟨Y, hY⟩ := eventually_atTop.mp logHeightLeFinrank
  have hS : ((fun y : ℝ ↦ modularFormUpperHalfPlane (y * I)) '' Set.Ici Y).Infinite := by
    intro hfin
    obtain ⟨R, hR⟩ := hfin.isBounded.exists_norm_le
    obtain ⟨y, hy1, hy2⟩ :=
      ((tendstoAtTop_20.eventually_gt_atTop R).and (eventually_ge_atTop Y)).exists
    exact absurd (hR _ ⟨y, hy2, rfl⟩) (not_le.mpr hy1)
  apply aEqZero_29 hA hS
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨hy0, existsDenCast, hinf⟩ := hY y hy
  have hyI : 0 < ((y : ℂ) * I).im := by simpa using hy0
  refine ⟨Fin.cons (modularFormUpperHalfPlane (p * (y * I)))
    (fun k : Fin p ↦ modularFormUpperHalfPlane ((y * I + (k : ℕ)) / p)), ?_, ?_⟩
  · rw [Fin.cons_injective_iff]
    refine ⟨?_, fun k l hKlEqLog ↦ ?_⟩
    · rintro ⟨k, hk⟩
      exact hinf k hk.symm
    · by_contra hNeInProof
      exact existsDenCast k l hNeInProof hKlEqLog
  · intro i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simpa using hmul _ hyI
    · simpa using hk k _ hyI

end Corollaries

module
public import P.ThetaIntegralModels.SiegelModularForms.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

theorem subalgebraOpens_10 (d : ℕ) : MatrixOpensCondition d (0 : subalgebraOpens g) :=
  ⟨0, fun x => by
    show (0 : ℂ) = _
    simp⟩

theorem MatrixOpensCondition.add {d : ℕ} {F G : subalgebraOpens g} (hF : MatrixOpensCondition d F) (hG : MatrixOpensCondition d G) :
    MatrixOpensCondition d (F + G) := by
  obtain ⟨f, hf⟩ := hF
  obtain ⟨f', hf'⟩ := hG
  refine ⟨fun τ => f τ + f' τ, fun x => ?_⟩
  show F.1 x + G.1 x = _
  rw [hf, hf']
  ring

theorem MatrixOpensCondition.mul {d e : ℕ} {F G : subalgebraOpens g} (hF : MatrixOpensCondition d F) (hG : MatrixOpensCondition e G) :
    MatrixOpensCondition (d + e) (F * G) := by
  obtain ⟨f, hf⟩ := hF
  obtain ⟨f', hf'⟩ := hG
  refine ⟨fun τ => f τ * f' τ, fun x => ?_⟩
  show F.1 x * G.1 x = _
  rw [hf, hf', pow_add]
  ring

theorem MatrixOpensCondition.smul {d : ℕ} {F : subalgebraOpens g} (hF : MatrixOpensCondition d F) (c : ℂ) :
    MatrixOpensCondition d (c • F) := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨fun τ => c * f τ, fun x => ?_⟩
  show c * F.1 x = _
  rw [hf]
  ring

theorem algebraMapSubalgebraOpens_2 (c : ℂ) : MatrixOpensCondition 0 (algebraMap ℂ (subalgebraOpens g) c) := by
  refine ⟨fun _ => c, fun x => ?_⟩
  show c = _
  rw [pow_zero, one_mul]

theorem subalgebraOpens_37 : MatrixOpensCondition 1 (subalgebraOpens_8 g) := by
  refine ⟨fun _ => 1, fun x => ?_⟩
  show x.1 none = _
  rw [pow_one, mul_one]

theorem expInProof_23 (M : ℕ) (c : CharZeroDerivationRankGermData g M) : MatrixOpensCondition 1 (expInProof_5 M c) := by
  refine ⟨fun τ => expInProof M τ c, fun x => ?_⟩
  rw [expEqMatrix, pow_one]

theorem subalgebraOpens_16 (M : ℕ) (E : Fin g → CharZeroDerivationRankGermData g M) :
    MatrixOpensCondition (g + 2) (subalgebraOpens_4 M E) := by
  exact ⟨fun τ => matrixDet_5 M τ E, subalgebraOpensEqMatrixDet M E⟩

private def elimInProof_15 (κ : ℂ) : arithmeticAbelianHeights_4 g → ℂ := fun o => o.elim κ fun _ => 1

private theorem subalgebraIdentity_35 {d : ℕ} {F : subalgebraOpens g} (hF : MatrixOpensCondition d F) (κ : ℂ) {z : arithmeticAbelianHeights_4 g → ℂ}
    (hz : z ∈ opensInProof g) :
    subalgebraInProof_12.castSuccEqLast F (elimInProof_15 κ * z) = κ ^ d * subalgebraInProof_12.castSuccEqLast F z := by
  obtain ⟨f, hf⟩ := hF
  have hm : matrixInProof_68 (elimInProof_15 κ * z) = matrixInProof_68 z := by
    simp [matrixInProof_68, elimInProof_15]
  have hz' : elimInProof_15 κ * z ∈ opensInProof g := by
    show SiegelImpl (matrixInProof_68 (elimInProof_15 κ * z))
    rw [hm]
    exact hz
  rw [subalgebraInProof_12.subalgebraIdentity F ⟨_, hz'⟩ |>.trans (hf _), subalgebraInProof_12.subalgebraIdentity F ⟨_, hz⟩ |>.trans (hf _)]
  simp only [hm, Pi.mul_apply, elimInProof_15, Option.elim_none, mul_pow]
  ring

private theorem subalgebraEqElim_2 {d : ℕ} {F : subalgebraOpens g} (hF : MatrixOpensCondition d F) {κ : ℂ} (hκ : κ ≠ 0)
    (x y : opensInProof g) (hxy : ∀ o, x.1 o = elimInProof_15 κ o * y.1 o) (t : arithmeticAbelianHeights_4 g) :
    (subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) F).1 x =
      κ ^ d * ((elimInProof_15 κ t)⁻¹ * (subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) F).1 y) := by
  classical
  have hw : elimInProof_15 κ t ≠ 0 := by
    cases t with
    | none => exact hκ
    | some p => exact one_ne_zero
  set v : arithmeticAbelianHeights_4 g → ℂ := (elimInProof_15 κ t)⁻¹ • Pi.single t 1 with hvdef
  have hLogBound_36 : ∀ u : ℂ, x.1 + u • Pi.single t 1 = elimInProof_15 κ * (y.1 + u • v) := by
    intro u
    funext o
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, hvdef, smul_eq_mul, hxy o]
    by_cases ho : o = t
    · subst ho
      simp only [Pi.single_eq_same]
      field_simp
    · simp [Pi.single_eq_of_ne ho]
  have hl : HasDerivAt (fun u : ℂ => y.1 + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y.1
  have hE : HasFDerivAt (subalgebraInProof_12.castSuccEqLast F) (fderiv ℂ (subalgebraInProof_12.castSuccEqLast F) y.1) (y.1 + (0 : ℂ) • v) := by
    rw [zero_smul, add_zero]
    exact (subalgebraInProof_12.differentiableAtSubalgebra F y.2).hasFDerivAt
  have h1 := (hE.comp_hasDerivAt (0 : ℂ) hl).const_mul (κ ^ d)
  have hU : (fun u : ℂ => y.1 + u • v) ⁻¹' (opensInProof g : Set (arithmeticAbelianHeights_4 g → ℂ)) ∈ nhds (0 : ℂ) := by
    refine hl.continuousAt.preimage_mem_nhds ?_
    rw [zero_smul, add_zero]
    exact (opensInProof g).isOpen.mem_nhds y.2
  refine subalgebraInProof_12.subalgebraEqD _ F (F := subalgebraInProof_12.castSuccEqLast F)
    (fun z => (subalgebraInProof_12.subalgebraIdentity F z).symm) x ?_
  rw [subalgebraInProof_12.fderivIdentity_9]
  have hvalImpl : fderiv ℂ (subalgebraInProof_12.castSuccEqLast F) y.1 v =
      (elimInProof_15 κ t)⁻¹ * fderiv ℂ (subalgebraInProof_12.castSuccEqLast F) y.1 (Pi.single t 1) := by
    rw [hvdef, map_smul, smul_eq_mul]
  rw [← hvalImpl]
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hU] with u hu
  simp only [Function.comp_apply]
  rw [hLogBound_36 u, subalgebraIdentity_35 hF κ hu]

private theorem subalgebraIdentity_30 {F : arithmeticAbelianHeights_4 g → subalgebraOpens g} {d : arithmeticAbelianHeights_4 g → ℕ}
    (h : ∀ s, MatrixOpensCondition (d s) (F s)) {κ : ℂ} (hκ : κ ≠ 0) (x y : opensInProof g)
    (hxy : ∀ o, x.1 o = elimInProof_15 κ o * y.1 o) :
    (subalgebraInProof_12.matrixDependent F).1 x = κ ^ (∑ s, d s) * κ⁻¹ * (subalgebraInProof_12.matrixDependent F).1 y := by
  have hvalImpl : ∀ z : opensInProof g, (subalgebraInProof_12.matrixDependent F).1 z =
      (Matrix.of fun s t => (subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) (F s)).1 z).det := fun z =>
    (RingHom.map_det (subalgebraInProof_12.valueImpl z).toRingHom _).trans rfl
  have hA : (Matrix.of fun s t => (subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) (F s)).1 x) =
      Matrix.of fun s t => κ ^ d s * (Matrix.of fun s t => (elimInProof_15 κ t)⁻¹ *
        (subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) (F s)).1 y) s t := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, subalgebraEqElim_2 (h s) hκ x y hxy t]
  have hB := Matrix.det_mul_row (fun t => (elimInProof_15 κ t)⁻¹)
    (Matrix.of fun s t => (subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) (F s)).1 y)
  simp only [Matrix.of_apply] at hB
  rw [hvalImpl, hvalImpl, hA, Matrix.det_mul_column, hB, Finset.prod_pow_eq_pow_sum, Fintype.prod_option]
  simp [elimInProof_15]
  ring

theorem subalgebraOpens_36 {F : arithmeticAbelianHeights_4 g → subalgebraOpens g} {d : arithmeticAbelianHeights_4 g → ℕ}
    (h : ∀ s, MatrixOpensCondition (d s) (F s)) : MatrixOpensCondition (∑ s, d s + 2 * g + 2) (subalgebraOpens_5 F) := by
  classical
  have h2 : (2 * (Real.pi : ℂ) * I) ^ Fintype.card (arithmeticAbelianHeights g) ≠ 0 :=
    pow_ne_zero _ Complex.two_pi_I_ne_zero
  refine ⟨fun τ => if hτ : ∃ y : opensInProof g, matrixInProof_68 y.1 = τ ∧ y.1 none = 1 then
    ((2 * Real.pi * I) ^ Fintype.card (arithmeticAbelianHeights g))⁻¹ * (subalgebraInProof_12.matrixDependent F).1 hτ.choose else 0,
    fun x => ?_⟩
  have hx : SiegelImpl (matrixInProof_68 x.1) := x.2
  have hvImpl : ∀ G : subalgebraOpens g, G.1 x = subalgebraInProof_12.valueImpl x G := fun _ => rfl
  have hκ : subalgebraInProof_12.valueImpl x (subalgebraOpens_8 g) = x.1 none := rfl
  rw [hvImpl, subalgebraOpens_5, map_smul, map_mul, map_pow, hκ, ← hvImpl, smul_eq_mul]
  by_cases h0 : x.1 none = 0
  · rw [h0, zero_pow (by omega), zero_pow (by omega)]
    simp
  have hτ : ∃ y : opensInProof g, matrixInProof_68 y.1 = matrixInProof_68 x.1 ∧ y.1 none = 1 := matrixIdentity_48 hx 1
  dsimp only
  simp only [hτ, ↓reduceDIte]
  obtain ⟨hy, hy1⟩ := hτ.choose_spec
  rw [subalgebraIdentity_30 h h0 x hτ.choose fun o => ?_]
  · rw [show 2 * g + 3 = 2 * g + 2 + 1 by ring, pow_succ, add_assoc, pow_add]
    field_simp
    ring
  cases o with
  | none => simp [hy1, elimInProof_15]
  | some p =>
    have := congrFun (injectiveMatrix_12 hy) p
    show x.1 (some p) = 1 * _
    rw [one_mul]
    exact this.symm

theorem valueEqZero_168 {D : ℕ} {G : ℕ → subalgebraOpens g} (h : ∀ d, MatrixOpensCondition d (G d))
    (hs : ∑ d ∈ Finset.range D, G d = 0) : ∀ d < D, G d = 0 := by
  classical
  choose f hf using h
  intro d hd
  refine Subtype.ext (funext fun x => ?_)
  have hx : SiegelImpl (matrixInProof_68 x.1) := x.2
  have hP : ∀ κ : ℂ, (∑ e ∈ Finset.range D, Polynomial.C (f e (matrixInProof_68 x.1)) * Polynomial.X ^ e).eval κ =
      (0 : Polynomial ℂ).eval κ := by
    intro κ
    obtain ⟨z, hz, hMatrixIdentity_239⟩ := matrixIdentity_48 hx κ
    have heightLeFinrank := congrArg (fun F : subalgebraOpens g => subalgebraInProof_12.valueImpl z F) hs
    simp only [map_sum, map_zero] at heightLeFinrank
    rw [Polynomial.eval_zero, Polynomial.eval_finsetSum, ← heightLeFinrank]
    refine Finset.sum_congr rfl fun e _ => ?_
    show _ = (G e).1 z
    rw [hf e z, hz, hMatrixIdentity_239]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have hP0 := Polynomial.funext hP
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff d) hP0
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
    Finset.sum_ite_eq, Finset.mem_range, hd, ite_true] at hc
  rw [hf d x, hc, mul_zero]
  rfl

end Arithmetic.AbelianHeights

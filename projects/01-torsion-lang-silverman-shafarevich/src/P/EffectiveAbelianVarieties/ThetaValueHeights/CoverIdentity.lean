import P.EffectiveAbelianVarieties.ThetaValueHeights.ValuationLtOne
import P.EffectiveAbelianVarieties.ComplexUniformization.Chart

namespace ExplicitAbelianVarieties.ThetaHeights.RealCondition_3

open ThetaCharacteristics.K ChartsAndUniformization GaloisIsCommMonObjOfIsProperOfTheory CategoryTheory

variable {K : snocLast} {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {m g k : ℕ} {c : MatrixLinearIndependentCondition A.X (Fin m)}
  {u : (Fin g → ℂ) →+ Pt A (e.comp (algebraMap K AlgebraicNumbers))}

private abbrev coordImpl (c : MatrixLinearIndependentCondition A.X (Fin m)) : OverSpecOpensData A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

private theorem addEqMul_22 (s t : ℂ) : ex (s + t) = ex s * ex t := by rw [ex, ex, ex, mul_add, Complex.exp_add]

private theorem mulEqOne_130 (t : ℂ) : ex t * ex (-t) = 1 := by
  rw [← addEqMul_22, add_neg_cancel, ex, mul_zero, Complex.exp_zero]

private theorem oneIdentity_233 : ex 0 = 1 := by rw [ex, mul_zero, Complex.exp_zero]

private theorem powIdentity_263 (t : ℂ) : ex (4 * t) = ex t ^ 4 := by
  rw [show (4 : ℂ) * t = t + t + t + t by ring]
  simp only [addEqMul_22]
  ring

private theorem symIdentity_4 (a b : V (Fin g)) : sym a b = -sym b a := by simp [sym, dotProduct_comm]

private theorem symIdentity_70 (a b : V (Fin g)) : sym (-a) (-b) = sym a b := by simp [sym]

theorem formNeZero (Z : MatrixLinearCoverActionData c u k) (a : V (Fin g)) : (fun i => Z.form i a) ≠ 0 := by
  obtain ⟨j, -, hj, -⟩ := Z.valueIdentity a
  intro h
  exact hj.ne_zero (congrFun h j)

theorem coverIdentity_7 (Z : MatrixLinearCoverActionData c u k) {a b : V (Fin g)} {κ : ℂ} (h : ∀ i, Z.form i a = κ * Z.form i b) :
    Z.cover a = Z.cover b := by
  have infinitePlaceInProof : κ ≠ 0 := by
    rintro rfl
    exact formNeZero Z a (funext fun i => by simpa using h i)
  have hb : (coordImpl c).IsHomogeneousCoordsOf (Z.cover b).xIdentity_2 fun i => Z.form i a :=
    (OverSpecOpensData.IsHomogeneousCoordsOf.smul (coordImpl c) (Z.valueIdentity b)).2 ⟨Units.mk0 κ infinitePlaceInProof, funext fun i => by
      simp [h i, Units.smul_def]⟩
  exact Pt.ext (congrArg (·.left) (OverSpecOpensData.IsHomogeneousCoordsOf.ext (coordImpl c) (P := (Z.cover a).hom) (Q := (Z.cover b).hom)
    (Z.valueIdentity a) hb))

theorem wNeForm (Z : MatrixLinearCoverActionData c u k) {σ : RingAut ℂ} {a a' : V (Fin g)}
    (h : Z.MatrixAlgCondition σ a a') : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ i, σ (Z.form i a) = κ * Z.form i a' := by
  have k₁ := OverSpecOpensData.IsHomogeneousCoordsOf.map (coordImpl c) (σ : ℂ →+* ℂ) (Z.valueIdentity a)
  have k₂ : (coordImpl c).IsHomogeneousCoordsOf (Z.cover a').xIdentity_2 fun i => (σ : ℂ →+* ℂ) (Z.form i a) := by
    unfold MatrixLinearCoverActionData.MatrixAlgCondition at h
    rw [h]
    exact k₁
  obtain ⟨κ, hκ⟩ := (OverSpecOpensData.IsHomogeneousCoordsOf.smul (coordImpl c) (Z.valueIdentity a')).1 k₂
  exact ⟨κ, κ.ne_zero, fun i => by simpa [Units.smul_def] using congrFun hκ i⟩

private theorem formEqSym (Z : MatrixLinearCoverActionData c u k) {l : V (Fin g)} {χ : ℂ} (hχ : ∀ i, algebraicIndependentEqZero 1 l (Z.form i) = χ • Z.form i)
    (i : Fin m) (x : V (Fin g)) : Z.form i (x + l) = χ * ex (sym x l) * Z.form i x := by
  have e₁ := congrFun (hχ i) x
  simp only [algebraicIndependentEqZero, Complex.ofReal_one, one_mul, Pi.smul_apply, smul_eq_mul] at e₁
  rw [symIdentity_4 l x, Complex.ofReal_neg] at e₁
  have e₂ := mulEqOne_130 (sym x l : ℂ)
  linear_combination ex (sym x l : ℂ) * e₁ - Z.form i (x + l) * e₂

theorem addEqSym_7 (Z : MatrixLinearCoverActionData c u k) {l : V (Fin g)} (hl : Z.cover l = 0) (i : Fin 4 → Fin m) (a : V (Fin g)) :
    Z.infinitePlaceEqZero i (a + l) = ex (4 * sym a l) * Z.infinitePlaceEqZero i a := by
  obtain ⟨χ, hχ⟩ := Z.periodic l hl
  obtain ⟨χ', hχ'⟩ := Z.periodic (-l) (by rw [map_neg, hl, neg_zero])
  have one : χ * χ' = 1 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (formNeZero Z 0)
    have e₁ := formEqSym Z hχ' j l
    have e₂ := formEqSym Z hχ j 0
    rw [add_neg_cancel] at e₁
    rw [zero_add] at e₂
    have s₁ : sym l (-l) = 0 := by
      unfold sym
      rw [Prod.snd_neg, Prod.fst_neg, dotProduct_neg, dotProduct_neg, dotProduct_comm l.2 l.1]
      ring
    have s₂ : sym (0 : V (Fin g)) l = 0 := by simp [sym]
    rw [s₁, Complex.ofReal_zero, oneIdentity_233] at e₁
    rw [s₂, Complex.ofReal_zero, oneIdentity_233] at e₂
    have : (χ * χ' - 1) * Z.form j 0 = 0 := by linear_combination -e₁ - χ' * e₂
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hj)
  have fa (x : Fin m) : Z.form x (a + l) = χ * ex (sym a l) * Z.form x a := formEqSym Z hχ x a
  have fb (x : Fin m) : Z.form x (-(a + l)) = χ' * ex (sym a l) * Z.form x (-a) := by
    rw [neg_add, formEqSym Z hχ' x (-a), symIdentity_70]
  simp only [MatrixLinearCoverActionData.infinitePlaceEqZero, fa, fb, powIdentity_263]
  linear_combination (χ * χ' + 1) * ex (sym a l) ^ 4 * (Z.form (i 0) a * Z.form (i 1) (-a) *
    (Z.form (i 2) a * Z.form (i 3) (-a))) * one

theorem valueNeZero_249 (Z : MatrixLinearCoverActionData c u k) (a : V (Fin g)) : ∃ i, Z.infinitePlaceEqZero i a ≠ 0 := by
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.1 (formNeZero Z a)
  obtain ⟨i₁, h₁⟩ := Function.ne_iff.1 (formNeZero Z (-a))
  refine ⟨![i₀, i₁, i₀, i₁], ?_⟩
  simp only [MatrixLinearCoverActionData.infinitePlaceEqZero, Matrix.cons_val] at *
  simp_all

theorem coverIdentity_3 (Z : MatrixLinearCoverActionData c u k) {a b : V (Fin g)} {μ : ℂ}
    (h : ∀ i, Z.infinitePlaceEqZero i a = μ * Z.infinitePlaceEqZero i b) : Z.cover a = Z.cover b := by
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.1 (formNeZero Z b)
  obtain ⟨i₁, h₁⟩ := Function.ne_iff.1 (formNeZero Z (-b))
  have hx (x : Fin m) : Z.form x a * (Z.form i₁ (-a) * Z.form i₀ a * Z.form i₁ (-a)) =
      μ * (Z.form i₁ (-b) * Z.form i₀ b * Z.form i₁ (-b)) * Z.form x b := by
    have := h ![x, i₁, i₀, i₁]
    simp only [MatrixLinearCoverActionData.infinitePlaceEqZero, Matrix.cons_val] at this
    linear_combination this
  have β₀ : Z.form i₁ (-b) * Z.form i₀ b * Z.form i₁ (-b) ≠ 0 := by simp_all
  have μ₀ : μ ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := valueNeZero_249 Z a
    exact hi (by simpa using h i)
  have α₀ : Z.form i₁ (-a) * Z.form i₀ a * Z.form i₁ (-a) ≠ 0 := by
    refine right_ne_zero_of_mul (a := Z.form i₀ a) fun q => ?_
    rw [hx i₀] at q
    simp_all
  refine coverIdentity_7 Z (κ := μ * (Z.form i₁ (-b) * Z.form i₀ b * Z.form i₁ (-b)) /
    (Z.form i₁ (-a) * Z.form i₀ a * Z.form i₁ (-a))) fun x => ?_
  rw [div_mul_eq_mul_div, eq_div_iff α₀]
  exact hx x

end ExplicitAbelianVarieties.ThetaHeights.RealCondition_3

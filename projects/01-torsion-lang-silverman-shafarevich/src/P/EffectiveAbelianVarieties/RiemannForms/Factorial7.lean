import P.EffectiveAbelianVarieties.RiemannForms.TorsionCondition
import P.EffectiveAbelianVarieties.RiemannForms.Factorial5
import P.EffectiveAbelianVarieties.RiemannForms.ComputableGtReverse
import P.EffectiveAbelianVarieties.RiemannForms.AlgebraicNumbersComputableCondition

namespace ExplicitAbelianVarieties

open Matrix GaloisIsCommMonObjOfIsProperOfTheory

section NumberFieldHeightOneSpectrum_3
variable {κ : Type} [Fintype κ] [DecidableEq κ] {j j' : Matrix κ κ ℝ} {E a : Matrix κ κ ℤ} {k k' : ℕ}

omit [DecidableEq κ] in
private theorem castIdentity_2 (R : Type) [Ring R] (a b : Matrix κ κ ℤ) :
    (a * b).map ((↑) : ℤ → R) = a.map (↑) * b.map (↑) :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem MatrixAlternatingPosDefComplexData.preimageImpl (h : MatrixAlternatingPosDefComplexData j' E k) (unit : IsUnit a) (linear : ComplexCondition_2 j j' a) :
    MatrixAlternatingPosDefComplexData j (aᵀ * E * a) k := by
  obtain ⟨b, right, left⟩ := isUnit_iff_exists.1 unit
  obtain ⟨E', hEImpl⟩ := h.exponent
  refine ⟨by simp [h.alternating, mul_assoc], ?_, b * E' * bᵀ, ?_⟩
  · have real : IsUnit (a.map ((↑) : ℤ → ℝ)) := unit.map (Int.castRingHom ℝ).mapMatrix
    have pos := h.positive.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit real)
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← show _ = _ from linear, transpose_mul,
      mul_assoc jᵀ, mul_assoc jᵀ, ← transpose_map, ← castIdentity_2, ← castIdentity_2] at pos
  · calc _ = b * (E' * (a * b)ᵀ * E) * a := by simp only [transpose_mul, mul_assoc]
      _ = _ := by rw [right, transpose_one, mul_one, hEImpl, mul_smul_comm, smul_mul_assoc, mul_one, left]

omit [DecidableEq κ] in
private theorem ComplexCondition.preimageImpl {r r' : Matrix κ κ ZModCarrier} {c : ZModCarrier} (h : ComplexCondition r' c E E)
    (ha : ComplexCondition_3 r r' a a) : ComplexCondition r c (aᵀ * E * a) (aᵀ * E * a) := by
  unfold ComplexCondition ComplexCondition_3 at *
  rw [castIdentity_2, castIdentity_2, transpose_map]
  calc _ = (a.map (↑) * r)ᵀ * E.map (↑) * (a.map (↑) * r) := by simp only [transpose_mul, mul_assoc]
    _ = (a.map (↑))ᵀ * (r'ᵀ * E.map (↑) * r') * a.map (↑) := by simp only [← ha, transpose_mul, mul_assoc]
    _ = _ := by rw [h, mul_smul_comm, smul_mul_assoc]

end NumberFieldHeightOneSpectrum_3

open CategoryTheory

private theorem limitsPullback {K : snocLast} {A B : OverSpecGrpGaloisData K} {f : A.X ⟶ B.X} {φ : MatrixMvPolynomialMatrixZeroLocus A →+ MatrixMvPolynomialMatrixZeroLocus B}
    (h : ∀ P, (φ P).hom = P.hom ≫ f) : AllDataCondition φ :=
  ⟨Limits.pullback.fst _ _ ≫ f.left, by rw [Category.assoc, Over.w, Limits.pullback.condition], fun P s h₁ _ => by
    rw [← Category.assoc, h₁]
    exact congrArg CommaMorphism.left (h P)⟩

theorem IsomorphicImpl.isUnitEqFinsupp {K : snocLast} [NumberField K] {A B : OverSpecGrpGaloisData K} (h : IsomorphicImpl A B) {e : AlgebraicNumbers →+* ℂ} {g : ℕ}
    (F : AlgebraicNumbersChartOpensComplex A e g) (F' : AlgebraicNumbersChartOpensComplex B e g) : ∃ a : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ, IsUnit a ∧
      ComplexCondition_2 F.complex F'.complex a ∧ ∀ s, ComplexCondition_3 (F.law s) (F'.law s) a a := by
  obtain ⟨f, φ, hφ⟩ := h
  have left : Function.LeftInverse (fun P : MatrixMvPolynomialMatrixZeroLocus B => (Additive.ofMul (P.hom ≫ f.inv) : MatrixMvPolynomialMatrixZeroLocus A)) φ := fun P =>
    congrArg Additive.ofMul ((congrArg (· ≫ f.inv) (hφ P)).trans (by
      rw [Category.assoc, f.hom_inv_id]
      exact Category.comp_id _))
  have right : Function.RightInverse (fun P : MatrixMvPolynomialMatrixZeroLocus B => (Additive.ofMul (P.hom ≫ f.inv) : MatrixMvPolynomialMatrixZeroLocus A)) φ := fun P => by
    refine Additive.toMul.injective ((hφ _).trans ?_)
    change (P.hom ≫ f.inv) ≫ f.hom = P.hom
    rw [Category.assoc, f.inv_hom_id, Category.comp_id]
  obtain ⟨a, la, ha⟩ := F.existsComplexTorsionCondition F' (limitsPullback hφ)
  obtain ⟨b, -, hb⟩ := F'.existsComplexTorsionCondition F (limitsPullback (φ := φ.inverse _ left right) fun _ => rfl)
  have h₁ : F.TorsionCondition F (AddMonoidHom.id _) (b * a) := fun q => by
    rw [castIdentity_2, ← mulVec_mulVec, ← hb, ← ha]
    exact (left _).symm
  have h₂ : F.TorsionCondition F (AddMonoidHom.id _) 1 := fun q => by
    rw [Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
    rfl
  have one := (AlgebraicNumbersChartOpensComplex.torsionIdentity h₁ h₂ 1).2 fun _ _ => rfl
  rw [ComplexCondition_3, map_one, one_mul, mul_one] at one
  refine ⟨a, IsUnit.of_mul_eq_one_right b (ZModCarrier.injectiveRingHom one), la, fun s =>
    (AlgebraicNumbersChartOpensComplex.torsionIdentity ha ha s).2 fun N m => Additive.toMul.injective (Eq.trans ?_ (hφ _).symm)⟩
  change specInProof_8 _ (algebraicNumbersEqAlgebraMap s) ≫ (φ _).hom = (specInProof_8 _ (algebraicNumbersEqAlgebraMap s) ≫ Pt.hom _) ≫ f.hom
  rw [hφ, Category.assoc]

def factorialInProof_112 (t : ℕ) : ℕ := factorialInProof_98 t + t.factorial * (t.factorial * factorialInProof_98 t + 1) ^ t

theorem computableFactorial_13 : Computable factorialInProof_112 := by
  have h := computableFactorial_11
  have f : Computable fun t : ℕ => t.factorial := ComputableAlgebraicNumbers.affineHeightIdeal.instFactorialMax .id
  exact ComputableAlgebraicNumbers.affineHeightIdeal.add h (ComputableAlgebraicNumbers.affineHeightIdeal.mul f (ComputableAlgebraicNumbers.affineHeightIdeal.pow (ComputableAlgebraicNumbers.affineHeightIdeal.add (ComputableAlgebraicNumbers.affineHeightIdeal.mul f h) (.const 1)) .id))

private theorem posSemidefInProof {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {X Y : Matrix κ κ ℤ} {m n : ℕ}
    (hX : (jᵀ * X.map ((↑) : ℤ → ℝ)).PosDef) (h : (jᵀ * (m • X - Y).map ((↑) : ℤ → ℝ)).PosSemidef) (le : m ≤ n) :
    (jᵀ * (n • X - Y).map ((↑) : ℤ → ℝ)).PosSemidef := by
  induction le with
  | refl => exact h
  | step _ ih =>
    rw [succ_nsmul, add_sub_right_comm, Matrix.map_add _ Int.cast_add, mul_add]
    exact ih.add hX.posSemidef

theorem IsomorphicImpl.existsMatrixIsUnit_2 {K : snocLast} [NumberField K] {A B : OverSpecGrpGaloisData K} (iso : IsomorphicImpl A B) {e : AlgebraicNumbers →+* ℂ}
    {g t : ℕ} (F : AlgebraicNumbersChartOpensComplex A e g) (F' : AlgebraicNumbersChartOpensComplex B e g) {χ : DualCondition K →* ZModCarrier}
    {E E' : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ} (ht : 2 * g ≤ t) (dual : MatrixTraceCondition_2 F.complex t.factorial)
    (hE : MatrixAlternatingPosDefComplexData F.complex E t.factorial) (hEImpl : MatrixAlternatingPosDefComplexData F'.complex E' t.factorial)
    (inv : ∀ s, ComplexCondition (F.law s) (χ s) E E) (inv' : ∀ s, ComplexCondition (F'.law s) (χ s) E' E') :
    ∃ a : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ, IsUnit a ∧ ComplexCondition_2 F.complex F'.complex a ∧
      (∀ s, ComplexCondition_3 (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (factorialInProof_112 t • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef ∧
        (F.complexᵀ * (factorialInProof_112 t • (aᵀ * E' * a) - E).map ((↑) : ℤ → ℝ)).PosSemidef := by
  obtain ⟨a, unit, la, caImpl⟩ := iso.isUnitEqFinsupp F F'
  have card : Fintype.card (ComplexCarrier g) ≤ t := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨u, unit', lieSubalgebraLieSpan, isUnitComap, small⟩ := matrixZModCarrier_3 _ _ F.complex F.law χ E (aᵀ * E' * a) t card dual hE
    (hEImpl.preimageImpl unit la) inv (fun s => (inv' s).preimageImpl (caImpl s)) fun s a ha => (linearUnit K A A e g F F a ha).1 s
  have linear : ComplexCondition_2 F.complex F'.complex (a * u) := by
    unfold ComplexCondition_2 at *
    rw [castIdentity_2, mul_assoc, lieSubalgebraLieSpan, ← mul_assoc, la, mul_assoc]
  have pos := (hEImpl.preimageImpl (unit.mul unit') linear).positive
  rw [show uᵀ * (aᵀ * E' * a) * u = (a * u)ᵀ * E' * (a * u) by simp only [transpose_mul, mul_assoc]] at small
  refine ⟨a * u, unit.mul unit', linear, fun s => ?_, posSemidefInProof hE.positive small le_self_add,
    posSemidefInProof pos (hE.computableGtReverse t.factorial_ne_zero pos small card) le_add_self⟩
  rw [ComplexCondition_3, castIdentity_2, ← mul_assoc, caImpl s, mul_assoc, isUnitComap s, mul_assoc]

theorem factorialComputableFactorial_3 {β : ℕ → ℕ} (hβ : Computable β) (b : ComputableComplexCondition β) : ComputableComplexCondition_3 β := by
  obtain ⟨H, hH, b⟩ := b
  refine ⟨fun n k => factorialInProof_112 (H n + k + 2 * β n), computableFactorial_13.comp (by fun_prop),
    fun n k K _ A e g F hb hg hK good B F' χ E E' _ hE hEImpl inv inv' iso => ?_⟩
  have d : k.factorial ∣ (H n + k + 2 * β n).factorial := Nat.factorial_dvd_factorial (by omega)
  exact (iso.existsMatrixIsUnit_2 F F' (by omega) ((b n K A e g F hb hg hK good).1.actionInProof
    (Nat.factorial_dvd_factorial (by omega))) (hE.actionInProof d) (hEImpl.actionInProof d) inv inv').imp
      fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end ExplicitAbelianVarieties

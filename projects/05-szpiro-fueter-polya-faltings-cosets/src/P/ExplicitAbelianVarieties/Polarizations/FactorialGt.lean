import P.ExplicitAbelianVarieties.Polarizations.MatrixZModCarrier2
import P.ExplicitAbelianVarieties.Polarizations.IsForm2
import P.ExplicitAbelianVarieties.Polarizations.MatrixCondition

namespace ExplicitAbelianVarieties

open Matrix Finset

variable {κ : Type} [Fintype κ] [DecidableEq κ]

private theorem posSemidefInProof_2 {A : Matrix κ κ ℝ} (hA : A.PosDef) (d : 1 ≤ A.det)
    {c : ℝ} (c₁ : 1 ≤ c)
    (h : (c • (1 : Matrix κ κ ℝ) - A).PosSemidef) {t : ℕ} (ht : Fintype.card κ ≤ t) :
      (c ^ t • A - 1).PosSemidef := by
  have up (i) : hA.1.eigenvalues i ≤ c := by
    have := h.dotProduct_mulVec_nonneg (hA.1.eigenvectorBasis i)
    have n : (hA.1.eigenvectorBasis i : κ → ℝ) ⬝ᵥ hA.1.eigenvectorBasis i = 1 := by
      have := real_inner_self_eq_norm_sq (hA.1.eigenvectorBasis i)
      rwa [hA.1.eigenvectorBasis.norm_eq_one i, one_pow, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial] at this
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, hA.1.mulVec_eigenvectorBasis, ← sub_smul,
      dotProduct_smul, n,
      smul_eq_mul, mul_one] at this
    linarith
  have low (i) : 1 ≤ c ^ t * hA.1.eigenvalues i := by
    rw [hA.1.det_eq_prod_eigenvalues, ← prod_erase_mul _ _ (mem_univ i)] at d
    refine d.trans (mul_le_mul_of_nonneg_right ((prod_le_prod₀ (fun j _ =>
      (hA.eigenvalues_pos j).le)
      fun j _ => up j).trans ?_) (hA.eigenvalues_pos i).le)
    rw [prod_const]
    exact pow_le_pow_right₀ c₁ ((card_le_univ _).trans ht)
  have e : c ^ t • A - 1 = (hA.1.eigenvectorUnitary : Matrix κ κ ℝ) * diagonal (fun i =>
    c ^ t * hA.1.eigenvalues i - 1) *
      (hA.1.eigenvectorUnitary : Matrix κ κ ℝ)ᴴ := by
    conv_lhs => rw [hA.1.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [show (diagonal fun i =>
      c ^ t * hA.1.eigenvalues i - 1) = c ^ t • diagonal hA.1.eigenvalues - 1 by
      ext i j
      by_cases o : i = j <;> simp [o], Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        ← star_eq_conjTranspose,
      Unitary.mul_star_self_of_mem hA.1.eigenvectorUnitary.2, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  rw [e]
  exact (PosSemidef.diagonal fun i => sub_nonneg.2 (low i)).mul_mul_conjTranspose_same _

open scoped MatrixOrder in
theorem MatrixAlternatingPosDefComplexData.computableGtReverse {j : Matrix κ κ ℝ} {E E₁ : Matrix κ κ ℤ} {k H t : ℕ}
    (hE : MatrixAlternatingPosDefComplexData j E k)
    (k₀ : k ≠ 0) (h₁ : (jᵀ * E₁.map ((↑) : ℤ → ℝ)).PosDef) (h : (jᵀ * (H • E - E₁).map ((↑) : ℤ →
      ℝ)).PosSemidef)
    (ht : Fintype.card κ ≤ t) :
      (jᵀ * ((k * (k * H + 1) ^ t) • E₁ - E).map ((↑) : ℤ → ℝ)).PosSemidef := by
  obtain ⟨E', hEImpl⟩ := hE.exponent
  obtain ⟨U, hU, e⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hE.positive.isStrictlyPositive
  have cast (a : ℕ) (X Y : Matrix κ κ ℤ) : jᵀ * (a • X - Y).map ((↑) : ℤ → ℝ) =
      (a : ℝ) • (jᵀ * X.map (↑)) - jᵀ * Y.map (↑) := by
    rw [← Matrix.mul_smul, ← Matrix.mul_sub]
    congr 1
    ext
    simp only [map_apply, Matrix.sub_apply, Matrix.smul_apply]
    simp
  rw [cast] at h ⊢
  have k₁ : (0 : ℝ) < k := Nat.cast_pos.2 k₀.bot_lt
  have d : (k : ℝ) ^ Fintype.card κ * (jᵀ * E₁.map ((↑) : ℤ → ℝ)).det = (E' * E₁).det *
    (jᵀ * E.map ((↑) : ℤ → ℝ)).det := by
    have := congrArg (fun X => ((X.det : ℤ) : ℝ)) hEImpl
    simp only [det_mul, det_smul, det_one, Int.cast_mul, mul_one, Int.cast_pow, Int.cast_natCast,
      ← Nat.cast_smul_eq_nsmul ℤ, ← Int.cast_det] at this ⊢
    rw [← this]
    ring
  have d₁ : (1 : ℝ) ≤ (E' * E₁).det := by
    exact_mod_cast Int.cast_pos (R := ℝ).1 ((mul_pos_iff_of_pos_right hE.positive.det_pos).1
      (d ▸ mul_pos (pow_pos k₁ _) h₁.det_pos))
  have hP := hE.positive
  generalize jᵀ * E.map ((↑) : ℤ → ℝ) = P at h d e hP ⊢
  generalize jᵀ * E₁.map ((↑) : ℤ → ℝ) = Q at h d h₁ ⊢
  obtain ⟨U, rfl⟩ := hU
  have one : (U⁻¹).1ᴴ * P * (U⁻¹).1 = 1 := by
    rw [e, star_eq_conjTranspose, ← Matrix.mul_assoc, ← conjTranspose_mul, Units.mul_inv,
      conjTranspose_one,
      Matrix.one_mul, Units.mul_inv]
  have back (X : Matrix κ κ ℝ) : U.1ᴴ * ((U⁻¹).1ᴴ * X * (U⁻¹).1) * U.1 = X := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul, Units.inv_mul,
      conjTranspose_one, Matrix.one_mul,
      Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have A := (h₁.smul k₁).conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (U⁻¹).isUnit)
  have key := posSemidefInProof_2 A (c := (k * H + 1 : ℕ)) (t := t) (by
    have := congrArg det one
    rw [det_mul, det_mul, det_one] at this
    rw [det_mul, det_mul, det_smul, d]
    nlinarith) (Nat.one_le_cast.2 (Nat.le_add_left _ _)) (by
    convert (((h.smul k₁.le).add hP.posSemidef).conjTranspose_mul_mul_same (U⁻¹).1) using 1
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_sub,
      smul_smul, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_smul, one_smul, one]
    abel) ht
  convert key.conjTranspose_mul_mul_same U.1 using 1
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, back, e,
    star_eq_conjTranspose,
    smul_smul, Nat.cast_mul, Nat.cast_pow, mul_comm]

end ExplicitAbelianVarieties

section

open ExplicitBounds.DimCondition ExplicitBounds.NatRecIntEquivNatTheory
namespace ExplicitAbelianVarieties

open CategoryTheory in
theorem XIdentityGetCondition.originPoints {K : intermediateFieldInProof_5} {x : AlgebraicNumbersCarrier} {A B : OverSpecGrpData K}
    (h : XIdentityGetCondition x B) (i : IsomorphicImpl A B) :
    XIdentityGetCondition x A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨p, q, c, origin, points⟩ := h
  have mor : ∀ P : AlgebraMapCarrier_2 A, (φ P).specInProof_2 = P.specInProof_2 ≫ f.hom.left :=
    fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨p, q, MatrixLinearIndependentCondition.comapSubmodule c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [MatrixLinearIndependentCondition.comapSubmoduleIff_5 c, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (MatrixLinearIndependentCondition.comapSubmoduleIff_5 c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.overSpec_3 ≫ f.inv), (MatrixLinearIndependentCondition.comapSubmoduleIff_5 c f _ y).2 ?_⟩
    have : P.specInProof_2 = ((P.overSpec_3 ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rwa [this] at hP

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.DimCondition ExplicitBounds.NatRecIntEquivNatTheory
namespace ExplicitAbelianVarieties

open Matrix

section NumberFieldHeightOneSpectrum_3
variable {κ : Type} [Fintype κ] [DecidableEq κ] {j j' : Matrix κ κ ℝ} {E a : Matrix κ κ ℤ}
    {k k' : ℕ}

omit [DecidableEq κ] in
private theorem zMod_96 (R : Type) [Ring R] (a b : Matrix κ κ ℤ) :
    (a * b).map ((↑) : ℤ → R) = a.map (↑) * b.map (↑) :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem MatrixAlternatingPosDefComplexData.preimageImpl (h : MatrixAlternatingPosDefComplexData j' E k) (unit : IsUnit a)
    (linear : ComplexCondition_2 j j' a) :
    MatrixAlternatingPosDefComplexData j (aᵀ * E * a) k := by
  obtain ⟨b, right, left⟩ := isUnit_iff_exists.1 unit
  obtain ⟨E', hEImpl⟩ := h.exponent
  refine ⟨by simp [h.alternating, mul_assoc], ?_, b * E' * bᵀ, ?_⟩
  · have real : IsUnit (a.map ((↑) : ℤ → ℝ)) := unit.map (Int.castRingHom ℝ).mapMatrix
    have pos := h.positive.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit real)
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul,
      ← show _ = _ from linear, transpose_mul,
      mul_assoc jᵀ, mul_assoc jᵀ, ← transpose_map, ← zMod_96, ← zMod_96] at pos
  · calc _ = b * (E' * (a * b)ᵀ * E) * a := by simp only [transpose_mul, mul_assoc]
      _ = _ := by rw [right, transpose_one, mul_one, hEImpl, mul_smul_comm, smul_mul_assoc, mul_one,
        left]

omit [DecidableEq κ] in
private theorem ComplexCondition.preimageImpl {r r' : Matrix κ κ ZModCarrier} {c : ZModCarrier}
    (h : ComplexCondition r' c E E)
    (ha : ComplexCondition_3 r r' a a) : ComplexCondition r c (aᵀ * E * a) (aᵀ * E * a) := by
  unfold ComplexCondition ComplexCondition_3 at *
  rw [zMod_96, zMod_96, transpose_map]
  calc _ = (a.map (↑) * r)ᵀ * E.map (↑) * (a.map (↑) * r) := by simp only [transpose_mul, mul_assoc]
    _ = (a.map (↑))ᵀ * (r'ᵀ * E.map (↑) * r') * a.map (↑) := by
      simp only [← ha, transpose_mul, mul_assoc]
    _ = _ := by rw [h, mul_smul_comm, smul_mul_assoc]

end NumberFieldHeightOneSpectrum_3

open CategoryTheory

private theorem limitsPullback {K : intermediateFieldInProof_5} {A B : OverSpecGrpData K} {f : A.X ⟶ B.X}
    {φ : AlgebraMapCarrier_2 A →+ AlgebraMapCarrier_2 B}
    (h : ∀ P, (φ P).overSpec_3 = P.overSpec_3 ≫ f) : AllDataCondition φ :=
  ⟨Limits.pullback.fst _ _ ≫ f.left, by
    rw [Category.assoc, Over.w, Limits.pullback.condition], fun P s h₁ _ => by
    rw [← Category.assoc, h₁]
    exact congrArg CommaMorphism.left (h P)⟩

theorem IsomorphicImpl.isUnitEqFinsupp {K : intermediateFieldInProof_5} [NumberField K] {A B : OverSpecGrpData K}
    (h : IsomorphicImpl A B) {e : AlgebraicClosureCarrier →+* ℂ} {g : ℕ}
    (F : AlgebraicNumbersChartOpensComplex A e g) (F' : AlgebraicNumbersChartOpensComplex B e g) : ∃ a : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ, IsUnit a ∧
      ComplexCondition_2 F.complex F'.complex a ∧ ∀ s, ComplexCondition_3 (F.law s) (F'.law s) a a := by
  obtain ⟨f, φ, hφ⟩ := h
  have left : Function.LeftInverse (fun P : AlgebraMapCarrier_2 B =>
    (Additive.ofMul (P.overSpec_3 ≫ f.inv) : AlgebraMapCarrier_2 A)) φ := fun P =>
    congrArg Additive.ofMul ((congrArg (· ≫ f.inv) (hφ P)).trans (by
      rw [Category.assoc, f.hom_inv_id]
      exact Category.comp_id _))
  have right : Function.RightInverse (fun P : AlgebraMapCarrier_2 B =>
    (Additive.ofMul (P.overSpec_3 ≫ f.inv) : AlgebraMapCarrier_2 A)) φ := fun P => by
    refine Additive.toMul.injective ((hφ _).trans ?_)
    change (P.overSpec_3 ≫ f.inv) ≫ f.hom = P.overSpec_3
    rw [Category.assoc, f.inv_hom_id, Category.comp_id]
  obtain ⟨a, la, ha⟩ := F.existsComplexTorsionCondition F' (limitsPullback hφ)
  obtain ⟨b, -, hb⟩ :=
    F'.existsComplexTorsionCondition F (limitsPullback (φ := φ.inverse _ left right) fun _ => rfl)
  have h₁ : F.TorsionCondition F (AddMonoidHom.id _) (b * a) := fun q => by
    rw [zMod_96, ← mulVec_mulVec, ← hb, ← ha]
    exact (left _).symm
  have h₂ : F.TorsionCondition F (AddMonoidHom.id _) 1 := fun q => by
    rw [Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
    rfl
  have one := (AlgebraicNumbersChartOpensComplex.torsionIdentity h₁ h₂ 1).2 fun _ _ => rfl
  rw [ComplexCondition_3, map_one, one_mul, mul_one] at one
  refine ⟨a, IsUnit.of_mul_eq_one_right b (ZModCarrier.injectiveRingHom one), la, fun s =>
    (AlgebraicNumbersChartOpensComplex.torsionIdentity ha ha s).2 fun N m =>
      Additive.toMul.injective (Eq.trans ?_ (hφ _).symm)⟩
  change overSpec_7 _ (algebraMapIdentity_65 s) ≫ (φ _).overSpec_3 =
    (overSpec_7 _ (algebraMapIdentity_65 s) ≫ AdditiveOverSpecCarrier.overSpec_3 _) ≫ f.hom
  rw [hφ, Category.assoc]

theorem computableFactorial_13 : Computable factorialInProof_112 := by
  have h := computableFactorial_11
  have f : Computable fun t : ℕ => t.factorial := IntEquivNatListReverseTheory.computableGtFactorial_3 .id
  exact IntEquivNatListReverseTheory.computableGtAdd h (IntEquivNatListReverseTheory.computableGtMul f
    (IntEquivNatListReverseTheory.computableGtPow_4 (IntEquivNatListReverseTheory.computableGtAdd
    (IntEquivNatListReverseTheory.computableGtMul f h) (.const 1)) .id))

private theorem posSemidefInProof {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ}
    {X Y : Matrix κ κ ℤ} {m n : ℕ}
    (hX : (jᵀ * X.map ((↑) : ℤ → ℝ)).PosDef) (h : (jᵀ * (m • X - Y).map ((↑) : ℤ → ℝ)).PosSemidef)
      (le : m ≤ n) :
    (jᵀ * (n • X - Y).map ((↑) : ℤ → ℝ)).PosSemidef := by
  induction le with
  | refl => exact h
  | step _ ih =>
    rw [succ_nsmul, add_sub_right_comm, Matrix.map_add _ Int.cast_add, mul_add]
    exact ih.add hX.posSemidef

theorem IsomorphicImpl.existsMatrixIsUnit_2 {K : intermediateFieldInProof_5} [NumberField K] {A B : OverSpecGrpData K}
    (iso : IsomorphicImpl A B) {e : AlgebraicClosureCarrier →+* ℂ}
    {g t : ℕ} (F : AlgebraicNumbersChartOpensComplex A e g) (F' : AlgebraicNumbersChartOpensComplex B e g) {χ : explicitBoundsDimCondition K →* ZModCarrier}
    {E E' : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ} (ht : 2 * g ≤ t) (dual : MatrixTraceCondition_2 F.complex t.factorial)
    (hE : MatrixAlternatingPosDefComplexData F.complex E t.factorial) (hEImpl : MatrixAlternatingPosDefComplexData F'.complex E' t.factorial)
    (inv : ∀ s, ComplexCondition (F.law s) (χ s) E E) (inv' : ∀ s,
      ComplexCondition (F'.law s) (χ s) E' E') :
    ∃ a : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ, IsUnit a ∧ ComplexCondition_2 F.complex F'.complex a ∧
      (∀ s, ComplexCondition_3 (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (factorialInProof_112 t • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef ∧
        (F.complexᵀ * (factorialInProof_112 t • (aᵀ * E' * a) - E).map ((↑) : ℤ → ℝ)).PosSemidef := by
  obtain ⟨a, unit, la, caImpl⟩ := iso.isUnitEqFinsupp F F'
  have card : Fintype.card (ComplexCarrier g) ≤ t := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨u, unit', lieSubalgebraLieSpan, isUnitComap, small⟩ :=
    matrixZModCarrier_3 _ _ F.complex F.law χ E (aᵀ * E' * a) t card dual hE
    (hEImpl.preimageImpl unit la) inv (fun s => (inv' s).preimageImpl (caImpl s)) fun s a ha =>
      (linearUnit K A A e g F F a ha).1 s
  have linear : ComplexCondition_2 F.complex F'.complex (a * u) := by
    unfold ComplexCondition_2 at *
    rw [zMod_96, mul_assoc, lieSubalgebraLieSpan, ← mul_assoc, la, mul_assoc]
  have pos := (hEImpl.preimageImpl (unit.mul unit') linear).positive
  rw [show uᵀ * (aᵀ * E' * a) * u = (a * u)ᵀ * E' * (a * u) by
    simp only [transpose_mul, mul_assoc]] at small
  refine ⟨a * u, unit.mul unit', linear, fun s => ?_, posSemidefInProof hE.positive small le_self_add,
    posSemidefInProof pos (hE.computableGtReverse t.factorial_ne_zero pos small card) le_add_self⟩
  rw [ComplexCondition_3, zMod_96, ← mul_assoc, caImpl s, mul_assoc, isUnitComap s, mul_assoc]

end ExplicitAbelianVarieties

end

section

namespace ExplicitAbelianVarieties

variable {β D S : ℕ → ℕ}

theorem addGt_79 (h : ∀ n, NumberFieldAlgebraicNumbersCondition_2 (β n) n fun F => MatrixTraceCondition_2 F.complex (D n).factorial) :
    ComplexFactorialCondition β fun n k => factorialInProof_112 (D n + k + 2 * β n) := by
  intro n k K _ A e g F hb hg hK good B F' χ E E' _ hE hEImpl inv inv' iso
  have d : k.factorial ∣ (D n + k + 2 * β n).factorial :=
    Nat.factorial_dvd_factorial (le_add_right le_add_self)
  exact iso.existsMatrixIsUnit_2 F F' (le_add_left (Nat.mul_le_mul_left 2 hg))
    ((h n K A e g F hb hg hK good).actionInProof
    (Nat.factorial_dvd_factorial (le_add_right le_self_add))) (hE.actionInProof d) (hEImpl.actionInProof d) inv inv'

namespace AckCondition

theorem factorialGt (s : ∀ n, MatrixCondition_6 (β n) n (S n)) :
    ComplexFactorialCondition β fun n k => factorialInProof_86 (β n) (S n) k :=
  addGt_79 (D := fun n => factorialInProof_30 (S n + 16 * β n)) fun n K _ A e g F hb hg hK good =>
    ((s n).complexGt le_rfl K A e g F hb hg hK good).1

end AckCondition

end ExplicitAbelianVarieties

end

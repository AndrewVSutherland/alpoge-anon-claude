import P.EffectiveAbelianVarieties.RiemannForms.IffMatrix

namespace ExplicitAbelianVarieties

open Matrix GaloisIsCommMonObjOfIsProperOfTheory ThetaConstants.repEqZero CategoryTheory

variable {K : snocLast} {A B : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {g g' : ℕ}

abbrev AllDataCondition (φ : MatrixMvPolynomialMatrixZeroLocus A →+ MatrixMvPolynomialMatrixZeroLocus B) : Prop := AllData.CommuteSubmoduleCompletionData (A := comapIffValuation A) (B := comapIffValuation B) φ

private theorem injectiveRingHom : Function.Injective (Pt.map A e rfl : MatrixMvPolynomialMatrixZeroLocus A →+ _) := AllData.injectiveInProof_3 (comapIffValuation A) e rfl

namespace AlgebraicNumbersChartOpensComplex

private theorem isUnitEqFinsupp (F : AlgebraicNumbersChartOpensComplex A e g) (F' : AlgebraicNumbersChartOpensComplex B e g') {φ : MatrixMvPolynomialMatrixZeroLocus A →+ MatrixMvPolynomialMatrixZeroLocus B}
    (h : AllDataCondition φ) : ∃ T : Matrix _ _ ℂ, ∀ P z, Pt.map A e rfl P = F.exp z →
      Pt.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  obtain ⟨T, k⟩ := matrixInProof_277 (A := comapIffValuation A) (B := comapIffValuation B) (e := e) (t := F.parameter) (t' := F'.parameter)
    (u := F.exp) (u' := F'.exp) h ⟨F.parameterExp.1, F.parameterExp.2, F.parameterExp.3, F.parameterExp.4⟩
    ⟨F'.parameterExp.1, F'.parameterExp.2, F'.parameterExp.3, F'.parameterExp.4⟩
  exact ⟨T, fun P z p => (AllData.R1Impl.evalIdentityIdentity_2 h rfl rfl P).symm.trans ((congrArg _ p).trans (k z))⟩

private theorem injectiveEqIsPushout [NumberField K] (F : AlgebraicNumbersChartOpensComplex A e g) (F' : AlgebraicNumbersChartOpensComplex B e g') {T : Matrix _ _ ℂ}
    (k : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) : ∃ φ : MatrixMvPolynomialMatrixZeroLocus A →+ MatrixMvPolynomialMatrixZeroLocus B, AllDataCondition φ ∧
      ∀ P z, Pt.map A e rfl P = F.exp z → Pt.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  exact matrixDim_4 (A := comapIffValuation A) (B := comapIffValuation B) (u := F.exp) (u' := F'.exp)
    ⟨F.parameterExp.1, F.parameterExp.2, F.parameterExp.3, F.parameterExp.4⟩ ⟨F'.parameterExp.1, F'.parameterExp.2, F'.parameterExp.3, F'.parameterExp.4⟩ k

variable (F : AlgebraicNumbersChartOpensComplex A e g) (F' : AlgebraicNumbersChartOpensComplex B e g) {a a' : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ} {φ φ' : MatrixMvPolynomialMatrixZeroLocus A →+ MatrixMvPolynomialMatrixZeroLocus B}

def TorsionCondition (φ : MatrixMvPolynomialMatrixZeroLocus A →+ MatrixMvPolynomialMatrixZeroLocus B) (a : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ) : Prop :=
  ∀ q, φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q)

private theorem torsionCondition {T : Matrix _ _ ℂ} (h : T * F.period = F'.period * a.map ((↑) : ℤ → ℂ))
    (k : ∀ P z, Pt.map A e rfl P = F.exp z → Pt.map B e rfl (φ P) = F'.exp (T *ᵥ z)) : TorsionCondition F F' φ a :=
  fun q => injectiveRingHom (e := e) (by
    rw [k _ _ (F.map_torsion q), F'.map_torsion, mulVec_mulVec, h, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct])

theorem existsTorsionCondition [NumberField K] (h : ComplexCondition_2 F.complex F'.complex a) :
    ∃ φ, AllDataCondition φ ∧ TorsionCondition F F' φ a := by
  obtain ⟨T, hT⟩ := (iffMatrix F.periodComplex F'.periodComplex).1 h
  obtain ⟨φ, p, k⟩ := injectiveEqIsPushout F F' (T := T) fun z hz => by
    obtain ⟨m, rfl⟩ := (F.kernel z).1 hz
    refine (F'.kernel _).2 ⟨a *ᵥ m, ?_⟩
    rw [mulVec_mulVec, hT, ← mulVec_mulVec]
    congr 1
    funext i
    simp [mulVec, dotProduct]
  exact ⟨φ, p, torsionCondition F F' hT k⟩

theorem existsComplexTorsionCondition (h : AllDataCondition φ) : ∃ a, ComplexCondition_2 F.complex F'.complex a ∧ TorsionCondition F F' φ a := by
  obtain ⟨T, k⟩ := isUnitEqFinsupp F F' h
  choose c hc using fun l : ComplexCarrier g => (F'.kernel _).1 ((k 0 _ ((map_zero _).trans
    ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩).symm)).symm.trans (by rw [map_zero, map_zero]))
  have hT : T * F.period = F'.period * (of fun i l => c l i).map ((↑) : ℤ → ℂ) := by
    ext i l
    simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i
  exact ⟨_, (iffMatrix F.periodComplex F'.periodComplex).2 ⟨T, hT⟩, torsionCondition F F' hT k⟩

theorem torsionEqP {P : MatrixMvPolynomialMatrixZeroLocus A} (h : IsOfFinAddOrder P) :
    ∃ (N : ℕ+) (m : ComplexCarrier g → ℤ), F.torsion (fun i => m i / N) = P := by
  obtain ⟨n, n₀, hn⟩ := h.exists_nsmul_eq_zero
  obtain ⟨z, hz⟩ := F.parameterExp.surj (Pt.map A e rfl P)
  obtain ⟨m, hm⟩ := (F.kernel (n • z)).1 (by rw [map_nsmul, hz, ← map_nsmul, hn, map_zero])
  refine ⟨⟨n, n₀⟩, m, injectiveRingHom (e := e) ((F.map_torsion _).trans ((congrArg F.exp ?_).trans hz))⟩
  refine nsmul_right_injective n₀.ne' (Eq.trans ?_ hm.symm)
  beta_reduce
  rw [← mulVec_smul]
  congr 1
  funext i
  simp [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 n₀.ne' : (n : ℂ) ≠ 0)]

variable {F F'}

theorem torsionIdentity (h : TorsionCondition F F' φ a) (h' : TorsionCondition F F' φ' a') (s : DualCondition K) :
    ComplexCondition_3 (F.law s) (F'.law s) a a' ↔ ∀ (N : ℕ+) (m : ComplexCarrier g → ℤ),
      s • φ (F.torsion fun i => m i / N) = φ' (s • F.torsion fun i => m i / N) := by
  have div : ∀ (c : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ) (N : ℚ) (m : ComplexCarrier g → ℤ),
      (c.map ((↑) : ℤ → ℚ) *ᵥ fun i => (m i : ℚ) / N) = fun i => ((c *ᵥ m) i : ℚ) / N := fun c N m => by
    funext i
    simp [mulVec, dotProduct, add_div, Finset.sum_div, mul_div_assoc]
  have cast : ∀ (c : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ) (N : ℕ+) (m : ComplexCarrier g → ℤ), (fun i => ((c *ᵥ m) i : ZMod N)) =
      (c.map ((↑) : ℤ → ZModCarrier)).map (· N) *ᵥ fun i => (m i : ZMod N) := fun c N m => by
    funext i
    simp [mulVec, dotProduct]
  have mul : ∀ (N : ℕ+) (x y : Matrix (ComplexCarrier g) (ComplexCarrier g) ZModCarrier), (x * y).map (· N) = x.map (· N) * y.map (· N) :=
    fun N x y => Matrix.map_mul (f := Pi.evalRingHom (fun N : ℕ+ => ZMod N) N)
  have key : ∀ (N : ℕ+) (m : ComplexCarrier g → ℤ), s • φ (F.torsion fun i => m i / N) = φ' (s • F.torsion fun i => m i / N) ↔
      (F'.law s * a.map ((↑) : ℤ → ZModCarrier)).map (· N) *ᵥ (fun i => (m i : ZMod N)) =
        (a'.map ((↑) : ℤ → ZModCarrier) * F.law s).map (· N) *ᵥ fun i => (m i : ZMod N) := fun N m => by
    choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i => (m i : ZMod N)) i)
    rw [(F.complexCarrier s N m n).2 (funext hn).symm, h, h', div, div, F'.complexCarrier, cast, cast, funext hn, mul,
      mul, mulVec_mulVec, ← mulVec_mulVec _ _ ((F.law s).map _)]
  simp only [key]
  refine ⟨fun k N m => by rw [show _ = _ from k], fun k => Matrix.ext fun i l => funext fun N => ?_⟩
  simpa [mulVec, dotProduct, Pi.single_apply] using congrFun (k N (Pi.single l 1)) i

private theorem pIdentity_15 {b : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ} {ψ : MatrixMvPolynomialMatrixZeroLocus B →+ MatrixMvPolynomialMatrixZeroLocus A} (p : AllDataCondition φ)
    (q : AllDataCondition ψ) (h : TorsionCondition F F' φ a) (k : TorsionCondition F' F ψ b) (one : b * a = 1) (P : MatrixMvPolynomialMatrixZeroLocus A) :
    ψ (φ P) = P :=
  DFunLike.congr_fun (addNegEqZeroIsAlgebraicEq (q.comp p) (AllData.addMonoidHomInProof _) fun P t => by
    obtain ⟨N, m, rfl⟩ := F.torsionEqP t
    change ψ (φ _) = _
    rw [h, k, mulVec_mulVec, show b.map ((↑) : ℤ → ℚ) * a.map (↑) = (b * a).map (↑) from
      (Matrix.map_mul (f := Int.castRingHom ℚ)).symm, one, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
    rfl) P

end AlgebraicNumbersChartOpensComplex

open AlgebraicNumbersChartOpensComplex in
theorem linearUnit : NumberFieldAlgebraicNumbersCondition := by
  intro K _ A B e g F F' a linear
  obtain ⟨φ, p, h⟩ := F.existsTorsionCondition F' linear
  refine ⟨fun s => ?_, fun unit fixed => ?_⟩
  · obtain ⟨a', l', h'⟩ := F.existsComplexTorsionCondition F' (AllData.MvPolynomialCondition_2.distribSMulToAddMonoidHom p s)
    exact ⟨a', l', (torsionIdentity h h' s).2 fun N m => congrArg (s • φ ·) (inv_smul_smul s _).symm⟩
  obtain ⟨b, right, left⟩ := isUnit_iff_exists.1 unit
  have mul : ∀ x y : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ, x * y = 1 → x.map ((↑) : ℤ → ℝ) * y.map (↑) = 1 := fun x y k =>
    (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans (k ▸ Matrix.map_one _ Int.cast_zero Int.cast_one)
  obtain ⟨ψ, q, k⟩ := F'.existsTorsionCondition F (a := b) (by
    rw [ComplexCondition_2, ← Matrix.mul_one (_ * F'.complex), ← mul a b right, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ F'.complex, ← show _ = _ from linear, ← Matrix.mul_assoc, mul b a left, Matrix.one_mul])
  have smul : ∀ (s : DualCondition K) P, φ (s • P) = s • φ P := fun s P => by
    have := addNegEqZeroIsAlgebraicEq (AllData.MvPolynomialCondition_2.distribSMulToAddMonoidHom p s⁻¹) p fun P t => by
      obtain ⟨N, m, rfl⟩ := F.torsionEqP t
      change s⁻¹ • φ (s⁻¹⁻¹ • _) = φ _
      rw [inv_inv, ← (torsionIdentity h h s).1 (fixed s), inv_smul_smul]
    have : s⁻¹ • φ (s⁻¹⁻¹ • P) = φ P := DFunLike.congr_fun this P
    rw [← this, inv_inv, smul_inv_smul]
  have one := pIdentity_15 p q h k left
  have two := pIdentity_15 q p k h right
  have isRatInProof : ∀ (s : DualCondition K) P, ψ (s • P) = s • ψ P := fun s P => by rw [← two P, ← smul, one, one]
  obtain ⟨f, hf⟩ := AllData.ZXCondition.existsPullbackSpecMap (A := comapIffValuation A) (B := comapIffValuation B) (φ := φ) ⟨p, smul⟩
  obtain ⟨f', hf'⟩ := AllData.ZXCondition.existsPullbackSpecMap (A := comapIffValuation B) (B := comapIffValuation A) (φ := ψ) ⟨q, isRatInProof⟩
  refine ⟨⟨f, f', AllData.ZXCondition.hom_ext_of_comp_eq (A := comapIffValuation A) (B := comapIffValuation A) fun P => ?_,
    AllData.ZXCondition.hom_ext_of_comp_eq (A := comapIffValuation B) (B := comapIffValuation B) fun P => ?_⟩, φ, hf, h⟩
  · rw [← Category.assoc, ← hf, ← hf', Category.comp_id]
    exact congrArg _ (one P)
  · rw [← Category.assoc, ← hf', ← hf, Category.comp_id]
    exact congrArg _ (two P)

end ExplicitAbelianVarieties

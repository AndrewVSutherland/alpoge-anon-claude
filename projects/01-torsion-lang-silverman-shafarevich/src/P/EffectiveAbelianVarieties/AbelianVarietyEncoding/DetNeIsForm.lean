import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.IsForm
import P.EffectiveAbelianVarieties.RiemannForms.MulIdentity2

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix GaloisIsCommMonObjOfIsProperOfTheory

variable {K : snocLast} {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {g q : ℕ} (F : AlgebraicNumbersChartOpensComplex A e g)

private theorem BijectiveCondition.bEqC_5 {P : Matrix (Fin g) (ComplexCarrier g) ℂ} {j B C : Matrix (ComplexCarrier g) (ComplexCarrier g) ℝ} (h : BijectiveCondition P j)
    (e : P * B.map ((↑) : ℝ → ℂ) = P * C.map ((↑) : ℝ → ℂ)) : B = C := by
  ext u v
  exact congrFun (h.2.1 (a₁ := fun u => B u v) (a₂ := fun u => C u v) (funext fun i => congrFun₂ e i v)) u

private theorem matrixMapMulEq_3 (B C : Matrix (ComplexCarrier g) (ComplexCarrier g) ℝ) :
    (B * C).map ((↑) : ℝ → ℂ) = B.map ((↑) : ℝ → ℂ) * C.map ((↑) : ℝ → ℂ) := Matrix.map_mul (f := Complex.ofRealHom)

private theorem matrixMapMulEq_4 (B C : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ) :
    (B * C).map ((↑) : ℤ → ℝ) = B.map ((↑) : ℤ → ℝ) * C.map ((↑) : ℤ → ℝ) := Matrix.map_mul (f := Int.castRingHom ℝ)

private theorem periodEq (C : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ) :
    (C.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = C.map ((↑) : ℤ → ℂ) := by
  ext
  simp

private theorem lamEqAlgebraMap (C : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ) : (Cᵀ * -J (Fin g) ℤ * C).map ((↑) : ℤ → ℝ) =
    (C.map ((↑) : ℤ → ℝ))ᵀ * (-J (Fin g) ℤ).map ((↑) : ℤ → ℝ) * C.map ((↑) : ℤ → ℝ) := by
  rw [matrixMapMulEq_4, matrixMapMulEq_4, transpose_map]

private theorem injectiveMulVec_9 {Ω N : Matrix (Fin g) (Fin g) ℂ} {C : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ}
    (hP : N * (matrixInProof_84 Ω * C.map ((↑) : ℤ → ℂ)) = F.period) :
    Function.Injective (C.map ((↑) : ℤ → ℝ)).mulVec := fun x y h => F.periodComplex.2.1 (by
  have cast (x : ComplexCarrier g → ℝ) : (C.map ((↑) : ℤ → ℂ) *ᵥ fun i => (x i : ℂ)) =
      fun i => ((C.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := funext fun i => by simp [mulVec, dotProduct]
  simp only [← hP, ← mulVec_mulVec, cast, h])

private theorem existsIsForm {Ω N : Matrix (Fin g) (Fin g) ℂ} {C : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ}
    (hP : N * (matrixInProof_84 Ω * C.map ((↑) : ℤ → ℂ)) = F.period) :
    ∃ T, F.IsFormImpl Ω N T (Cᵀ * -J (Fin g) ℤ * C) := by
  let T : (ComplexCarrier g → ℝ) ≃ₗ[ℝ] V (Fin g) := (LinearEquiv.ofInjectiveEndo (C.map ((↑) : ℤ → ℝ)).mulVecLin
    (injectiveMulVec_9 F hP)).trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ)
  have hT (x) : T x = ((C.map ((↑) : ℤ → ℝ) *ᵥ x) ∘ Sum.inl, (C.map ((↑) : ℤ → ℝ) *ᵥ x) ∘ Sum.inr) := rfl
  refine ⟨T, fun x => ?_, fun m => ⟨((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr), ?_⟩, fun x y => ?_⟩
  · rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, mapsToIdentity]
    congr 3 <;> exact funext fun i => by simp [hT, ofRealIdentity, mulVec, dotProduct]
  · ext <;> simp [hT, weierstrassPIdentity, mulVec, dotProduct]
  · rw [lamEqAlgebraMap, Matrix.map_neg _ Int.cast_neg, show (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) = J (Fin g) ℝ from
      map_J _ (Int.castRingHom ℝ), ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J,
      fromBlocks_mulVec]
    simp [hT, sym, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]

private theorem elimIdentity_122 (Ω : Matrix (Fin g) (Fin g) ℂ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    mapsToIdentity Ω (weierstrassPIdentity l) = matrixInProof_84 Ω *ᵥ fun i => ((Sum.elim l.1 l.2 i : ℤ) : ℂ) := by
  rw [fromCols_mulVec, one_mulVec, mapsToIdentity]
  congr 2

theorem AlgebraicNumbersChartOpensComplex.mulIdentity_200 {Γ} (X : UniformlyEncardCondition g q (Pt A (e.comp (algebraMap K AlgebraicNumbers))) Γ) {N : Matrix (Fin g) (Fin g) ℂ}
    (hN : N.det ≠ 0) (map : ∀ a, X.map a = F.exp (N *ᵥ mapsToIdentity X.Ω a)) :
    ∃ T E, F.IsFormImpl X.Ω N T E ∧ MatrixAlternatingPosDefComplexData F.complex E (q * q).factorial := by
  obtain ⟨P, hper⟩ := X.pNeEval.algebraMapEqAeval
  obtain ⟨j, hj, qDvdA⟩ := existsMatrixOfReal X.pNeEval
  have first (u : ComplexCarrier g) : ∃ c : ComplexCarrier g → ℤ, N *ᵥ (matrixInProof_84 X.Ω *ᵥ fun i => (c i : ℂ)) = F.period.col u := by
    obtain ⟨a, ha⟩ := P.surjective (N⁻¹ *ᵥ F.period.col u)
    have e : N *ᵥ mapsToIdentity X.Ω a = F.period.col u := by
      rw [← hper, ha, mulVec_mulVec, mul_nonsing_inv _ hN.isUnit, one_mulVec]
    obtain ⟨l, rfl⟩ := X.integral a (by
      rw [map, e]
      exact (F.kernel _).2 ⟨Pi.single u 1, by ext i; simp [mulVec, dotProduct, Pi.single_apply]⟩)
    exact ⟨_, elimIdentity_122 X.Ω l ▸ e⟩
  have second (u : ComplexCarrier g) : ∃ d : ComplexCarrier g → ℤ,
      (F.period *ᵥ fun i => (d i : ℂ)) = (q • (N * matrixInProof_84 X.Ω)).col u := by
    have := X.exponent ((Pi.single u 1 : ComplexCarrier g → ℤ) ∘ Sum.inl, (Pi.single u 1 : ComplexCarrier g → ℤ) ∘ Sum.inr)
    rw [map_nsmul, map, ← map_nsmul, elimIdentity_122, Sum.elim_comp_inl_inr] at this
    refine ((F.kernel _).1 this).imp fun d hd => hd.symm.trans ?_
    rw [mulVec_mulVec]
    generalize N * matrixInProof_84 X.Ω = B
    ext i
    simp [mulVec, dotProduct, Pi.single_apply]
  choose c hc using first
  choose d hd using second
  obtain ⟨C, hC⟩ : ∃ C : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ, N * (matrixInProof_84 X.Ω * C.map ((↑) : ℤ → ℂ)) = F.period :=
    ⟨(of c)ᵀ, Matrix.ext fun i u => congrFun (hc u) i⟩
  obtain ⟨D, hD⟩ : ∃ D : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ, F.period * D.map ((↑) : ℤ → ℂ) = q • (N * matrixInProof_84 X.Ω) :=
    ⟨(of d)ᵀ, Matrix.ext fun i u => congrFun (hd u) i⟩
  have cancel {B B' : Matrix (ComplexCarrier g) (ComplexCarrier g) ℝ} (h : N * (matrixInProof_84 X.Ω * B.map ((↑) : ℝ → ℂ)) =
      N * (matrixInProof_84 X.Ω * B'.map ((↑) : ℝ → ℂ))) : B = B' := hj.bEqC_5 (by
    simpa only [nonsing_inv_mul_cancel_left _ _ hN.isUnit] using congrArg (N⁻¹ * ·) h)
  have scalar : ((q • 1 : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ).map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = q • 1 := by
    ext u v
    simp only [map_apply, Matrix.smul_apply, one_apply]
    split_ifs <;> simp
  have InlPolynomialCondition : C * D = q • 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) (cancel (by
    dsimp only
    rw [scalar, matrixMapMulEq_4, matrixMapMulEq_3, periodEq, periodEq, ← Matrix.mul_assoc (matrixInProof_84 _),
      ← Matrix.mul_assoc, hC, hD, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]))
  have ElimCardValuationSubringCondition : D * C = q • 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) (F.periodComplex.bEqC_5 (by
    dsimp only
    rw [scalar, matrixMapMulEq_4, matrixMapMulEq_3, periodEq, periodEq, ← Matrix.mul_assoc, hD, Matrix.smul_mul,
      Matrix.mul_assoc, hC, Matrix.mul_smul, Matrix.mul_one]))
  have comm : C.map ((↑) : ℤ → ℝ) * F.complex = j * C.map ((↑) : ℤ → ℝ) := cancel (by
    rw [matrixMapMulEq_3, matrixMapMulEq_3, periodEq, ← Matrix.mul_assoc (matrixInProof_84 _), ← Matrix.mul_assoc, hC,
      F.periodComplex.1, ← Matrix.mul_assoc (matrixInProof_84 _), hj.1, Matrix.smul_mul, Matrix.mul_smul, hC])
  obtain ⟨T, hT⟩ := existsIsForm F hC
  obtain ⟨m, hm⟩ := Nat.dvd_factorial (Nat.mul_pos (Nat.pos_of_ne_zero X.ne_zero) (Nat.pos_of_ne_zero X.ne_zero)) le_rfl
  refine ⟨T, _, hT, ?_, ?_, m • (D * J (Fin g) ℤ * Dᵀ), ?_⟩
  · rw [transpose_mul, transpose_mul, qDvdA.alternating, transpose_transpose, Matrix.neg_mul, Matrix.mul_neg, mul_assoc]
  · have := qDvdA.positive.conjTranspose_mul_mul_same (injectiveMulVec_9 F hC)
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← comm, transpose_mul, mul_assoc,
      mul_assoc, ← mul_assoc (C.map _)ᵀ, ← lamEqAlgebraMap] at this
  · rw [smul_mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ Dᵀ, ← transpose_mul, InlPolynomialCondition, transpose_smul, transpose_one,
      mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc, mul_assoc D, mul_neg, J_squared, neg_neg, mul_one, ElimCardValuationSubringCondition,
      smul_smul, smul_smul, hm, mul_assoc, mul_comm]

theorem AlgebraicNumbersChartOpensComplex.detNeIsForm {E : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ} (alt : Eᵀ = -E)
    (pos : (F.complexᵀ * E.map ((↑) : ℤ → ℝ)).PosDef) : ∃ Ω N T, subringMvPolynomial Ω ∧ N.det ≠ 0 ∧ F.IsFormImpl Ω N T E := by
  obtain ⟨Ω, N, C, mvPowerSeriesPderiv, hN, hP, rfl⟩ := mulIdentity_43 F.periodComplex alt pos
  obtain ⟨T, hT⟩ := existsIsForm F hP
  exact ⟨Ω, N, T, mvPowerSeriesPderiv, hN, hT⟩

end ExplicitAbelianVarieties

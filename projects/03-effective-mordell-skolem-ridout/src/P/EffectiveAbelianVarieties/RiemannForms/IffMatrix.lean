import P.EffectiveAbelianVarieties.RiemannForms.ComputableNumberFieldCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas

namespace ExplicitAbelianVarieties

open Matrix ThetaConstants.repEqZero CategoryTheory

section
open AlgebraicNumberSetting AllData ThetaCharacteristics.K AlgebraicGeometry

variable {K : snocLast} {A B : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {U : A.X.left.Opens} {U' : B.X.left.Opens}
  {t : Fin (dim A) → Γ(A.X.left, U)} {t' : Fin (dim B) → Γ(B.X.left, U')}
  {u : (Fin (dim A) → ℂ) →+ EncArrTopEncData A e} {u' : (Fin (dim B) → ℂ) →+ EncArrTopEncData B e}

theorem matrixInProof_277 {φ : MatrixMvPolynomialMatrixZeroLocus A →+ MatrixMvPolynomialMatrixZeroLocus B} (h : CommuteSubmoduleCompletionData φ) (x : OpensSurjSurjectiveData (U := U) t u)
    (x' : OpensSurjSurjectiveData (U := U') t' u') : ∃ T : Matrix _ _ ℂ, ∀ z, R1Impl.ext h e rfl rfl (u z) = u' (T *ᵥ z) :=
  let ⟨_, k⟩ := ThetaConstants.subgroupRingAut.existsMatrixDim h ⟨U, t, fun σ => allData_3 _ _ _ _ _ σ _ x⟩
    ⟨U', t', fun σ => allData_3 _ _ _ _ _ σ _ x'⟩
  ⟨_, k e _ _ rfl rfl u u' x x'⟩

theorem matrixMatrix_6 {V} {s : Fin (dim A) → _} {v : _ →+ EncArrTopEncData A e} (x : OpensSurjSurjectiveData (U := U) t u)
    (y : OpensSurjSurjectiveData (U := V) s v) : ∃ T : Matrix _ _ ℂ, ∀ z, u z = v (T *ᵥ z) := by
  refine (matrixInProof_277 (addMonoidHomInProof A) x y).imp fun T h z => Eq.trans (Pt.ext ?_) (h z)
  have : R1Impl.xIdentity_2 (addMonoidHomInProof A) = Limits.pullback.fst _ _ := R1Impl.mvPolynomialIdentity_66
    ((R1Impl.xIdentityEqPullback _).trans Limits.pullback.condition.symm) fun P => (R1Impl.ringHomEqXIdentity _ P).trans (R1Impl.pullbackEqXIdentity _ _ _).symm
  change _ = R1Impl.freeAlgebraLePow e rfl (u z) ≫ R1Impl.xIdentity_2 (addMonoidHomInProof A)
  rw [this, R1Impl.pullbackEqXIdentity]

theorem matrixDim_4 [NumberField K] (x : OpensSurjSurjectiveData (U := U) t u) (x' : OpensSurjSurjectiveData (U := U') t' u')
    {T : Matrix (Fin (dim B)) (Fin (dim A)) ℂ} (k : ∀ z, u z = 0 → u' (T *ᵥ z) = 0) : ∃ φ : MatrixMvPolynomialMatrixZeroLocus A →+ MatrixMvPolynomialMatrixZeroLocus B,
      CommuteSubmoduleCompletionData φ ∧ ∀ P z, Pt.map A e rfl P = u z → Pt.map B e rfl (φ P) = u' (T *ᵥ z) := by
  obtain ⟨ε, hε⟩ := ThetaConstants.K.algebraicNumbersIdentity_2 e
  obtain ⟨_, _, X, _, b⟩ := existsNumberField A hε rfl
  obtain ⟨_, _, Y, _, b'⟩ := existsNumberField B hε rfl
  obtain ⟨j, r, -⟩ := b.analyticAtGtPolynomial
  obtain ⟨j', r', -⟩ := b'.analyticAtGtPolynomial
  obtain ⟨_, _, v, N, y, -, hj⟩ := r.exp
  obtain ⟨_, _, v', N', y', N₀, hj'⟩ := r'.exp
  obtain ⟨J, hJImpl⟩ := matrixMatrix_6 y x
  obtain ⟨J', hJ'⟩ := matrixMatrix_6 x' y'
  obtain ⟨f, hf⟩ : ∃ f : EncArrTopEncData A e →+ EncArrTopEncData B e, ∀ z, f (u z) = u' (T *ᵥ z) :=
    ⟨_, u.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv x.surj)
      ⟨u'.comp T.mulVecLin.toAddMonoidHom, k⟩⟩
  obtain ⟨φ, a, c⟩ := isAlgebraicAdjoin_2 f fun σ s => r.comapAlgebraMap_2 r' Y.minpolyIdentity (N := N'⁻¹ * (J' * (T * (J * N)))) (fun a a' q => by
    rw [hj, hJImpl, hf, hJ', hj', q, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      mul_nonsing_inv_cancel_left _ _ (Ne.isUnit N₀), Matrix.mul_assoc, Matrix.mul_assoc]) s
  exact ⟨φ, a, fun P z h => by rw [c, h, hf]⟩

theorem addNegEqZeroIsAlgebraicEq {φ ψ : MatrixMvPolynomialMatrixZeroLocus A →+ MatrixMvPolynomialMatrixZeroLocus B} (h : CommuteSubmoduleCompletionData φ) (k : CommuteSubmoduleCompletionData ψ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = ψ P) : φ = ψ :=
  add_neg_eq_zero.1 (isAlgebraicInProof_17 (h.add k.existsCharZeroIsAlgClosed) fun P p => add_neg_eq_zero.2 (z P p))

end

open GaloisIsCommMonObjOfIsProperOfTheory

variable {g : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {P P' : Matrix (Fin g) κ ℂ} {j j' : Matrix κ κ ℝ}

omit [DecidableEq κ] in
private theorem mulVecDotProductGt_7 (M : Matrix κ κ ℝ) (x : κ → ℝ) :
    (M.map ((↑) : ℝ → ℂ) *ᵥ fun i => (x i : ℂ)) = fun i => ((M *ᵥ x) i : ℂ) := by
  funext i
  simp [mulVec, dotProduct]

theorem iffMatrix (p : BijectiveCondition P j) (p' : BijectiveCondition P' j') {a : Matrix κ κ ℤ} :
    ComplexCondition_2 j j' a ↔ ∃ T : Matrix (Fin g) (Fin g) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  have cast : a.map ((↑) : ℤ → ℂ) = (a.map ((↑) : ℤ → ℝ)).map Complex.ofReal := by
    ext
    simp
  have mul : ∀ M N : Matrix κ κ ℝ, (M * N).map ((↑) : ℝ → ℂ) = M.map Complex.ofReal * N.map Complex.ofReal := fun M N =>
    Matrix.map_mul (f := Complex.ofRealHom)
  rw [ComplexCondition_2, cast]
  generalize a.map ((↑) : ℤ → ℝ) = c
  refine ⟨fun h => ?_, fun ⟨T, h⟩ => Matrix.ext_iff_mulVec.2 fun x => p'.2.1 ?_⟩
  · have key : ∀ x : κ → ℂ, P *ᵥ x = 0 → (P' * c.map Complex.ofReal) *ᵥ x = 0 := fun x hx => by
      have split : ∀ Q : Matrix (Fin g) κ ℂ, Q * j.map Complex.ofReal = Complex.I • Q →
          Q *ᵥ x = Q *ᵥ fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) := fun Q q => by
        have : (fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) : κ → ℂ) =
            (fun i => ((x i).re : ℂ)) + j.map Complex.ofReal *ᵥ fun i => ((x i).im : ℂ) := by
          rw [mulVecDotProductGt_7]
          funext i
          simp
        rw [this, mulVec_add, mulVec_mulVec, q, smul_mulVec, ← mulVec_smul, ← mulVec_add]
        congr 1
        funext i
        simp [mul_comm Complex.I]
      rw [split _ (by rw [Matrix.mul_assoc, ← mul, h, mul, ← Matrix.mul_assoc, p'.1, Matrix.smul_mul]),
        p.2.1 (a₂ := 0) (((split P p.1).symm.trans hx).trans (mulVec_zero P).symm)]
      exact mulVec_zero _
    choose R hR using fun k : Fin g => p.2.2 (Pi.single k 1)
    have right : P * (of fun i k => (R k i : ℂ)) = 1 := by
      ext i k
      exact (congrFun (hR k) i).trans (by simp [Pi.single_apply, one_apply])
    refine ⟨P' * c.map Complex.ofReal * of fun i k => (R k i : ℂ), Matrix.ext_iff_mulVec.2 fun x => sub_eq_zero.1 ?_⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec _ (P' * _), ← mulVec_sub]
    exact key _ (by rw [mulVec_sub, mulVec_mulVec, right, one_mulVec, sub_self])
  · simp only [← mulVecDotProductGt_7, mulVec_mulVec]
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mul, mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← h, p'.1, Matrix.smul_mul, ← h, Matrix.mul_assoc, p.1, Matrix.mul_smul]

end ExplicitAbelianVarieties

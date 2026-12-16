import P.EffectiveAbelianVarieties.UniformTorsionBounds.ComplexToGrp

set_option autoImplicit false
noncomputable section

namespace TorsionPoints.P.ProjectiveVarietiesCondition_3
open Matrix GaloisIsCommMonObjOfIsProperOfTheory ThetaConstants.repEqZero CategoryTheory ExplicitAbelianVarieties

theorem existsReflOfReal {κ ι : Type} [Fintype κ] (M : Matrix ι κ ℝ) (x : κ → ℝ) :
    (M.map Complex.ofReal *ᵥ fun i => (x i : ℂ)) = fun i => ((M *ᵥ x) i : ℂ) := by
  funext i
  simp [mulVec, dotProduct]

theorem toAffinePoint_15 {α β γ : Type} [Fintype β] (M : Matrix α β ℝ) (N : Matrix β γ ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
  ext i k
  simp [Matrix.mul_apply, Complex.ofReal_sum]

theorem evalIff_10 {κ ι : Type} [Fintype κ] [Fintype ι] {n n' : ℕ} {P : Matrix (Fin n) κ ℂ}
    {P' : Matrix (Fin n') ι ℂ} {j : Matrix κ κ ℝ} {j' : Matrix ι ι ℝ} (p : BijectiveCondition P j) (p' : BijectiveCondition P' j')
    {a : Matrix ι κ ℤ} :
    a.map ((↑) : ℤ → ℝ) * j = j' * a.map ((↑) : ℤ → ℝ) ↔
      ∃ T : Matrix (Fin n') (Fin n) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  have cast : a.map ((↑) : ℤ → ℂ) = (a.map ((↑) : ℤ → ℝ)).map Complex.ofReal := by
    ext
    simp
  rw [cast]
  generalize a.map ((↑) : ℤ → ℝ) = c
  refine ⟨fun h => ?_, fun ⟨T, h⟩ => Matrix.ext_iff_mulVec.2 fun x => p'.2.1 ?_⟩
  · have split : ∀ {m : ℕ} (Q : Matrix (Fin m) κ ℂ), Q * j.map Complex.ofReal = Complex.I • Q → ∀ x : κ → ℂ,
        Q *ᵥ x = Q *ᵥ fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) := fun Q q x => by
      have : (fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) : κ → ℂ) =
          (fun i => ((x i).re : ℂ)) + j.map Complex.ofReal *ᵥ fun i => ((x i).im : ℂ) := by
        rw [existsReflOfReal]
        funext i
        simp
      rw [this, mulVec_add, mulVec_mulVec, q, smul_mulVec, ← mulVec_smul, ← mulVec_add]
      congr 1
      funext i
      simp [mul_comm Complex.I]
    have e1 : c.map Complex.ofReal * j.map Complex.ofReal = j'.map Complex.ofReal * c.map Complex.ofReal :=
      (toAffinePoint_15 c j).symm.trans ((congrArg (Matrix.map · Complex.ofReal) h).trans (toAffinePoint_15 j' c))
    have key : ∀ x : κ → ℂ, P *ᵥ x = 0 → (P' * c.map Complex.ofReal) *ᵥ x = 0 := fun x hx => by
      rw [split (P' * c.map Complex.ofReal)
          (by rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, p'.1, Matrix.smul_mul]) x,
        p.2.1 (a₂ := 0) (((split P p.1 x).symm.trans hx).trans (mulVec_zero P).symm)]
      exact mulVec_zero _
    choose R hR using fun k : Fin n => p.2.2 (Pi.single k 1)
    have right : P * (of fun i k => (R k i : ℂ)) = 1 := by
      ext i k
      exact (congrFun (hR k) i).trans (by simp [Pi.single_apply, one_apply])
    refine ⟨P' * c.map Complex.ofReal * of fun i k => (R k i : ℂ),
      Matrix.ext_iff_mulVec.2 fun x => sub_eq_zero.1 ?_⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec _ (P' * _), ← mulVec_sub]
    exact key _ (by rw [mulVec_sub, mulVec_mulVec, right, one_mulVec, sub_self])
  · have L2 : P' *ᵥ ((c * j).map Complex.ofReal *ᵥ fun i => (x i : ℂ)) =
        Complex.I • ((T * P) *ᵥ fun i => (x i : ℂ)) := by
      rw [toAffinePoint_15, mulVec_mulVec, ← Matrix.mul_assoc, ← h, Matrix.mul_assoc, p.1, Matrix.mul_smul, smul_mulVec]
    have R2Impl : P' *ᵥ ((j' * c).map Complex.ofReal *ᵥ fun i => (x i : ℂ)) =
        Complex.I • ((T * P) *ᵥ fun i => (x i : ℂ)) := by
      rw [toAffinePoint_15, mulVec_mulVec, ← Matrix.mul_assoc, p'.1, Matrix.smul_mul, ← h, smul_mulVec]
    exact ((congrArg (P' *ᵥ ·) (existsReflOfReal (c * j) x)).symm.trans L2).trans
      ((congrArg (P' *ᵥ ·) (existsReflOfReal (j' * c) x)).symm.trans R2Impl).symm

variable {K : snocLast} {A B : GaloisIsCommMonObjOfIsProperOfTheory.OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {g g' : ℕ}

theorem existsSubmoduleAlgebraMap (F : ExplicitAbelianVarieties.AlgebraicNumbersChartOpensComplex A e g) (F' : ExplicitAbelianVarieties.AlgebraicNumbersChartOpensComplex B e g') {φ : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus A →+ GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus B}
    (h : ExplicitAbelianVarieties.AllDataCondition φ) : ∃ T : Matrix (Fin g') (Fin g) ℂ, ∀ P z, GaloisIsCommMonObjOfIsProperOfTheory.Pt.map A e rfl P = F.exp z →
      GaloisIsCommMonObjOfIsProperOfTheory.Pt.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  obtain ⟨T, k⟩ := ExplicitAbelianVarieties.matrixInProof_277 (A := comapIffValuation A) (B := comapIffValuation B) (e := e) (t := F.parameter) (t' := F'.parameter)
    (u := F.exp) (u' := F'.exp) h ⟨F.parameterExp.1, F.parameterExp.2, F.parameterExp.3, F.parameterExp.4⟩
    ⟨F'.parameterExp.1, F'.parameterExp.2, F'.parameterExp.3, F'.parameterExp.4⟩
  exact ⟨T, fun P z p => (AllData.R1Impl.evalIdentityIdentity_2 h rfl rfl P).symm.trans ((congrArg _ p).trans (k z))⟩

theorem injectiveEqIsPushout [NumberField K] (F : ExplicitAbelianVarieties.AlgebraicNumbersChartOpensComplex A e g) (F' : ExplicitAbelianVarieties.AlgebraicNumbersChartOpensComplex B e g')
    {T : Matrix (Fin g') (Fin g) ℂ} (k : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) :
    ∃ φ : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus A →+ GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus B, ExplicitAbelianVarieties.AllDataCondition φ ∧
      ∀ P z, GaloisIsCommMonObjOfIsProperOfTheory.Pt.map A e rfl P = F.exp z → GaloisIsCommMonObjOfIsProperOfTheory.Pt.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  exact ExplicitAbelianVarieties.matrixDim_4 (A := comapIffValuation A) (B := comapIffValuation B) (u := F.exp) (u' := F'.exp)
    ⟨F.parameterExp.1, F.parameterExp.2, F.parameterExp.3, F.parameterExp.4⟩ ⟨F'.parameterExp.1, F'.parameterExp.2, F'.parameterExp.3, F'.parameterExp.4⟩ k

theorem expPeriod {F : ExplicitAbelianVarieties.AlgebraicNumbersChartOpensComplex A e g} {F' : ExplicitAbelianVarieties.AlgebraicNumbersChartOpensComplex B e g'} {φ : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus A →+ GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus B}
    {T : Matrix (Fin g') (Fin g) ℂ} {a : Matrix (ExplicitAbelianVarieties.ComplexCarrier g') (ExplicitAbelianVarieties.ComplexCarrier g) ℤ}
    (hT : T * F.period = F'.period * a.map ((↑) : ℤ → ℂ))
    (k : ∀ P z, GaloisIsCommMonObjOfIsProperOfTheory.Pt.map A e rfl P = F.exp z → GaloisIsCommMonObjOfIsProperOfTheory.Pt.map B e rfl (φ P) = F'.exp (T *ᵥ z)) (P : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus A)
    (x : ExplicitAbelianVarieties.ComplexCarrier g → ℝ) (hx : GaloisIsCommMonObjOfIsProperOfTheory.Pt.map A e rfl P = F.exp (F.period *ᵥ fun i => (x i : ℂ))) :
    GaloisIsCommMonObjOfIsProperOfTheory.Pt.map B e rfl (φ P) = F'.exp (F'.period *ᵥ fun i => ((a.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ)) := by
  rw [k P _ hx, mulVec_mulVec, hT, ← mulVec_mulVec]
  refine congrArg (fun v => F'.exp (F'.period *ᵥ v)) ?_
  funext i
  simp [mulVec, dotProduct, Complex.ofReal_sum]

theorem existsExpPeriod [NumberField K] (F : ExplicitAbelianVarieties.AlgebraicNumbersChartOpensComplex A e g) (F' : ExplicitAbelianVarieties.AlgebraicNumbersChartOpensComplex B e g')
    {a : Matrix (ExplicitAbelianVarieties.ComplexCarrier g') (ExplicitAbelianVarieties.ComplexCarrier g) ℤ} (h : a.map ((↑) : ℤ → ℝ) * F.complex = F'.complex * a.map ((↑) : ℤ → ℝ)) :
    ∃ φ : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus A →+ GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus B, ExplicitAbelianVarieties.AllDataCondition φ ∧
      ∀ P (x : ExplicitAbelianVarieties.ComplexCarrier g → ℝ), GaloisIsCommMonObjOfIsProperOfTheory.Pt.map A e rfl P = F.exp (F.period *ᵥ fun i => (x i : ℂ)) →
        GaloisIsCommMonObjOfIsProperOfTheory.Pt.map B e rfl (φ P) = F'.exp (F'.period *ᵥ fun i => ((a.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ)) := by
  obtain ⟨T, hT⟩ := (evalIff_10 F.periodComplex F'.periodComplex).1 h
  obtain ⟨φ, p, k⟩ := injectiveEqIsPushout F F' (T := T) fun z hz => by
    obtain ⟨m, rfl⟩ := (F.kernel z).1 hz
    refine (F'.kernel _).2 ⟨a *ᵥ m, ?_⟩
    rw [mulVec_mulVec, hT, ← mulVec_mulVec]
    congr 1
    funext i
    simp [mulVec, dotProduct]
  exact ⟨φ, p, expPeriod hT k⟩

theorem existsMatrixComplex (F : ExplicitAbelianVarieties.AlgebraicNumbersChartOpensComplex A e g) (F' : ExplicitAbelianVarieties.AlgebraicNumbersChartOpensComplex B e g') {φ : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus A →+ GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus B}
    (h : ExplicitAbelianVarieties.AllDataCondition φ) :
    ∃ a : Matrix (ExplicitAbelianVarieties.ComplexCarrier g') (ExplicitAbelianVarieties.ComplexCarrier g) ℤ, a.map ((↑) : ℤ → ℝ) * F.complex = F'.complex * a.map ((↑) : ℤ → ℝ) ∧
      ∀ P (x : ExplicitAbelianVarieties.ComplexCarrier g → ℝ), GaloisIsCommMonObjOfIsProperOfTheory.Pt.map A e rfl P = F.exp (F.period *ᵥ fun i => (x i : ℂ)) →
        GaloisIsCommMonObjOfIsProperOfTheory.Pt.map B e rfl (φ P) = F'.exp (F'.period *ᵥ fun i => ((a.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ)) := by
  obtain ⟨T, k⟩ := existsSubmoduleAlgebraMap F F' h
  choose c hc using fun l : ExplicitAbelianVarieties.ComplexCarrier g => (F'.kernel _).1 ((k 0 _ ((map_zero _).trans
    ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩).symm)).symm.trans (by rw [map_zero, map_zero]))
  have hT : T * F.period = F'.period * (of fun i l => c l i).map ((↑) : ℤ → ℂ) := by
    ext i l
    simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i
  exact ⟨_, (evalIff_10 F.periodComplex F'.periodComplex).2 ⟨T, hT⟩, expPeriod hT k⟩

end TorsionPoints.P.ProjectiveVarietiesCondition_3

theorem TorsionPoints.P.natDegreeNeEval : TorsionPoints.CardCondition_2 := by
  unfold TorsionPoints.CardCondition_2 TorsionPoints.elimInr
  intro K _ A B e g g' F F'
  exact ⟨fun a h => ProjectiveVarietiesCondition_3.existsExpPeriod F F' h, fun φ h => ProjectiveVarietiesCondition_3.existsMatrixComplex F F' h⟩

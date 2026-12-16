import P.ExplicitAbelianVarieties.GoodReduction.IsAdmissible
import P.ExplicitAbelianVarieties.TorsionGaloisAction.RangeSumCondition
import P.ExplicitAbelianVarieties.SearchProcedure.ExplicitConstantsForm2

section

open ExplicitBounds.DimCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix NumberField MvPolynomial

def AlgebraicNumbersValuationIdentity_2 (ζ : AlgebraicClosureCarrier) {g N M s : ℕ} (w : FactorialCarrier (Fin g) s → FactorialCarrier (Fin g) N → AlgebraicClosureCarrier) :
    Prop := ∃ (e : AlgebraicClosureCarrier →+* ℂ) (Ω : _) (κ : ℂ),
  e ζ = expInProof_3 (1 / M ^ 2) ∧ IsSymmPosDefCondition Ω ∧ κ ≠ 0 ∧ ∀ l b,
    valuationIdentity_4 N Ω (nNeValuation M (valuationInteger l)) b = κ * e (w l b)

namespace SpacePtsConditionCondition

variable {g k m m' : ℕ} (c : SpacePtsConditionCondition g k m) (c' : SpacePtsConditionCondition g k m')

structure AtTopMeasureCondition (ζ : AlgebraicClosureCarrier) (q R : ℕ) : Prop where
  dvd : q * q * R.factorial ∣ k
  exponent : ∀ a, (∃ t, valuationInteger a = q • t) → a ∈ c.classes
  table : AlgebraicNumbersValuationIdentity_2 ζ (M := denseInProof_2 g k) c.table

def RealZMODConditionElimCondition (q d : ℕ) (S : Set (ToLexDenseCarrier g k × ToLexDenseCarrier g k)) : Prop :=
  (∀ l, (∃ t, valuationInteger l = q • t) → ∃ l', (l, l') ∈ S) ∧ ∃ G : Fin m' → (Fin d → Fin m) → AlgebraicClosureCarrier,
    (∃ i, ∑ μ, G i μ * ∏ t, c.origin (μ t) ≠ 0) ∧ ∀ p ∈ S, ∀ i j,
      (∑ μ, G i μ * ∏ t, c.value (μ t) p.1) * c'.value j p.2 = (∑ μ, G j μ * ∏ t,
        c.value (μ t) p.1) * c'.value i p.2

def NullCondition (s : RingAut AlgebraicClosureCarrier) (l l' : ToLexDenseCarrier g k) : Prop :=
  ∀ i j, s (c.value i l) * c.value j l' = s (c.value j l) * c.value i l'

structure DoubleCoverData (K : intermediateFieldInProof_5) (q d : ℕ) (S : Set (ToLexDenseCarrier g k × ToLexDenseCarrier g k)) :
    Prop where
  zero : ∃ p ∈ S, valuationInteger p.1 = 0 ∧ valuationInteger p.2 = 0
  double : ∀ p ∈ S, ∃ p' ∈ S,
    (∃ t, valuationInteger p'.1 = 2 • (valuationInteger p.1 + (8 * k * denseInProof_2 g k) • t)) ∧
    ∃ t, valuationInteger p'.2 = 2 • (valuationInteger p.2 + (8 * k * denseInProof_2 g k) • t)
  intermediateFieldAlgebraicNumbers : ∀ s : explicitBoundsDimCondition K, ∀ p ∈ S, ∃ p' ∈ S, c.NullCondition s.1 p.1 p'.1 ∧
    c'.NullCondition s.1 p.2 p'.2
  forward : c.RealZMODConditionElimCondition c' q d S
  backward : c'.RealZMODConditionElimCondition c q d (Prod.swap ⁻¹' S)

def SmoothHypersurfacesSubmoduleChart (K : intermediateFieldInProof_5) (q d : ℕ) : Prop := ∃ S, c.DoubleCoverData c' K q d S

end SpacePtsConditionCondition

def NumberFieldIsAdmissibleCondition : Prop :=
  ∀ (K : intermediateFieldInProof_5) [NumberField K] n n' g k m m' q d ζ (c : SpacePtsConditionCondition g k m)
  (c' : SpacePtsConditionCondition g k m') (A B : OverSpecGrpData K), c.IsAdmissibleImpl K n → c'.IsAdmissibleImpl K n' →
    c.AtTopMeasureCondition ζ q (denseInProof_5 g q d) →
    c'.AtTopMeasureCondition ζ q (denseInProof_5 g q d) → c.DenMinpolyCondition A → c'.DenMinpolyCondition B → c.SmoothHypersurfacesSubmoduleChart c' K q d →
      IsomorphicImpl A B

variable (β : ℕ → ℕ)

def ComplexFactorialCondition (H : ℕ → ℕ → ℕ) : Prop := ∀ n k, NumberFieldAlgebraicNumbersCondition_2 (β n) n fun {K A e g} F =>
  ∀ (B : OverSpecGrpData K) (F' : AlgebraicNumbersChartOpensComplex B e g) χ E E', AlgebraicNumbersCondition_2 χ →
    MatrixAlternatingPosDefComplexData F.complex E k.factorial →
    MatrixAlternatingPosDefComplexData F'.complex E' k.factorial → (∀ s, ComplexCondition (F.law s) (χ s) E E) →
    (∀ s, ComplexCondition (F'.law s) (χ s) E' E') → IsomorphicImpl A B →
      ∃ a : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ, IsUnit a ∧
      ComplexCondition_2 F.complex F'.complex a ∧ (∀ s, ComplexCondition_3 (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (H n k • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef ∧
          (F.complexᵀ * (H n k • (aᵀ * E' * a) - E).map ((↑) : ℤ → ℝ)).PosSemidef

def NumberFieldFinrankCondition_54 (D : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : intermediateFieldInProof_5) [NumberField K] n r r' g k m m' q R ζ (c : SpacePtsConditionCondition g k m)
  (c' : SpacePtsConditionCondition g k m') (A B : OverSpecGrpData K), Module.finrank ℚ K ≤ min (β n) n →
    (discr K).natAbs ≤ n → g ≤ β n →
    DimCondition_2 (β n) n A → c.IsAdmissibleImpl K r → c'.IsAdmissibleImpl K r' → c.AtTopMeasureCondition ζ q R → c'.AtTopMeasureCondition ζ q R →
      c.DenMinpolyCondition A → c'.DenMinpolyCondition B →
      IsomorphicImpl A B → c.SmoothHypersurfacesSubmoduleChart c' K q (D n q)

def NumberFieldFinrankCondition_51 (q : ℕ → ℕ) (H : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : intermediateFieldInProof_5) [NumberField K] n (A : OverSpecGrpData K) k R ζ, 2 ≤ n →
  Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → DimCondition_2 (β n) n A → k ≠ 0 →
    q n * q n * R.factorial ∣ k → IsPrimitiveRoot ζ (2 * denseInProof_2 (topologicalKrullDimUnbotD A) k ^ 2) →
      ∃ m, ∃ c : SpacePtsConditionCondition (topologicalKrullDimUnbotD A) k m, c.IsAdmissibleImpl K n ∧ c.MatrixDerivationCondition (H n k) ∧ c.DenMinpolyCondition A ∧
        c.AtTopMeasureCondition ζ (q n) R

structure SubgroupRingAutCoverCoverData (g q m : ℕ) (C : Type) [AddCommGroup C] (Γ : Subgroup (RingAut ℂ)) where
  cover : UniformlyEncardCondition g q C ⊥
  ψ : Fin m → FinInProof (Fin g) → ℂ
  action : Γ →* Module.End ℤ C
  evalIffGtMul : cover.IsThetaGenEvalIdentityActionData ψ
  conjugate : ∀ σ a a', action σ (cover.map a) = cover.map a' →
    ∃ c : ℂ, ∀ i, σ.1 (ψ i (16 • a)) = c * ψ i (16 • a')

namespace SubgroupRingAutCoverCoverData

variable {g q k m m' : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
    {Γ : Subgroup (RingAut ℂ)}
  (Y : SubgroupRingAutCoverCoverData g q m C Γ) (Y' : SubgroupRingAutCoverCoverData g q m' C' Γ)

def valueIdentity (a : FinInProof (Fin g)) (i : Fin m) : ℂ := Y.ψ i (16 • a)

def ValueCondition (e : AlgebraicClosureCarrier →+* ℂ) (c : SpacePtsConditionCondition g k m) : Prop :=
  ∀ i l, Y.ψ i (nNeValuation (denseInProof_2 g k) (valuationInteger l)) = e (c.value i l)

structure LinearMatrixCoverCoverData (U : FinInProof (Fin g) →ₗ[ℝ] FinInProof (Fin g)) : Prop where
  linear : ∃ T : Matrix (Fin g) (Fin g) ℂ, ∀ a,
    explicitBounds_3 Y'.cover.Ω (U a) = T *ᵥ explicitBounds_3 Y.cover.Ω a
  kernel : ∀ a, Y.cover.map a = 0 → Y'.cover.map (U a) = 0
  action : ∀ σ (n : ℕ) a a', n ≠ 0 → Y.cover.map (n • a) = 0 →
    Y.action σ (Y.cover.map a) = Y.cover.map a' →
    Y'.action σ (Y'.cover.map (U a)) = Y'.cover.map (U a')

def ArithmeticAbelianHeightsCondition_4 (d : ℕ) (S : Set (C × C')) (G : Fin m' → MvPolynomial (Fin m) ℂ) : Prop :=
  (∀ i, (G i).IsHomogeneous d) ∧ (∃ i, eval (Y.valueIdentity 0) (G i) ≠ 0) ∧
    ∀ a a', (Y.cover.map a, Y'.cover.map a') ∈ S → ∃ c : ℂ, ∀ i,
      eval (Y.valueIdentity a) (G i) = c * Y'.valueIdentity a' i

def IsDense (R : ℕ) (S : Set C) : Prop := ∀ r ≤ R, ∀ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous r →
  (∀ a, Y.cover.map a ∈ S → eval (Y.valueIdentity a) Q = 0) → ∀ a, eval (Y.valueIdentity a) Q = 0

structure InrInlCondition_4 (d : ℕ) (S : Set (C × C')) : Prop where
  zero : 0 ∈ S
  double : ∀ p ∈ S, 2 • p ∈ S
  intermediateFieldAlgebraicNumbers : ∀ σ, ∀ p ∈ S, (Y.action σ p.1, Y'.action σ p.2) ∈ S
  dense : Y.IsDense (denseInProof_5 g q d) (Prod.fst '' S)
  hMap_36 : ∃ G, Y.ArithmeticAbelianHeightsCondition_4 Y' d S G

def evalDistinctEqComapSubmodule (U : FinInProof (Fin g) →ₗ[ℝ] FinInProof (Fin g)) : Set (C × C') :=
  Set.range fun a => (Y.cover.map a, Y'.cover.map (U a))

end SubgroupRingAutCoverCoverData

variable {K : intermediateFieldInProof_5} {A : OverSpecGrpData K} {e : AlgebraicClosureCarrier →+* ℂ} {g q m : ℕ}
    (F : AlgebraicNumbersChartOpensComplex A e g)

def AlgebraicNumbersChartOpensComplex.IsThetaGenEvalIdentityActionData (Y : SubgroupRingAutCoverCoverData g q m (AdditiveOverSpecCarrier A (e.comp (algebraMap K AlgebraicClosureCarrier)))
    (subgroupRingAut_2 (e '' K))) : Prop :=
  (∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ a,
    Y.cover.map a = F.exp (N *ᵥ explicitBounds_3 Y.cover.Ω a)) ∧
    ∀ σ P, (Y.action σ P).specInProof_2 = CategoryTheory.CategoryStruct.comp
      (specInProof_5 (σ.1 : ℂ →+* ℂ)) P.specInProof_2

structure AlgebraicNumbersChartOpensComplex.IsFormImpl (Ω N : Matrix (Fin g) (Fin g) ℂ) (T : (ComplexCarrier g →
    ℝ) ≃ₗ[ℝ] FinInProof (Fin g))
    (E : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ) : Prop where
  linear : ∀ x, N *ᵥ explicitBounds_3 Ω (T x) = F.period *ᵥ fun i => (x i : ℂ)
  integral : ∀ x : ComplexCarrier g → ℤ, ∃ l, T (fun i => x i) = explicitBounds_2 l
  form : ∀ x y, explicitBounds (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.DimCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {K : intermediateFieldInProof_5} {A : OverSpecGrpData K} {e : AlgebraicClosureCarrier →+* ℂ} {g q : ℕ} (F : AlgebraicNumbersChartOpensComplex A e g)

private theorem BijectiveCondition.bEqC_5 {P : Matrix (Fin g) (ComplexCarrier g) ℂ} {j B C : Matrix (ComplexCarrier g)
    (ComplexCarrier g) ℝ} (h : BijectiveCondition P j)
    (e : P * B.map ((↑) : ℝ → ℂ) = P * C.map ((↑) : ℝ → ℂ)) : B = C := by
  ext u v
  exact congrFun (h.2.1 (a₁ := fun u => B u v) (a₂ := fun u => C u v) (funext fun i =>
    congrFun₂ e i v)) u

private theorem matrixMapMulEq_3 (B C : Matrix (ComplexCarrier g) (ComplexCarrier g) ℝ) :
    (B * C).map ((↑) : ℝ → ℂ) = B.map ((↑) : ℝ → ℂ) * C.map ((↑) : ℝ → ℂ) :=
      Matrix.map_mul (f := Complex.ofRealHom)

private theorem matrixMapMulEq_4 (B C : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ) :
    (B * C).map ((↑) : ℤ → ℝ) = B.map ((↑) : ℤ → ℝ) * C.map ((↑) : ℤ → ℝ) :=
      Matrix.map_mul (f := Int.castRingHom ℝ)

private theorem periodEq (C : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ) :
    (C.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = C.map ((↑) : ℤ → ℂ) := by
  ext
  simp

private theorem lamEqAlgebraMap (C : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ) :
    (Cᵀ * -J (Fin g) ℤ * C).map ((↑) : ℤ → ℝ) =
    (C.map ((↑) : ℤ → ℝ))ᵀ * (-J (Fin g) ℤ).map ((↑) : ℤ → ℝ) * C.map ((↑) : ℤ → ℝ) := by
  rw [matrixMapMulEq_4, matrixMapMulEq_4, transpose_map]

private theorem injectiveMulVec_9 {Ω N : Matrix (Fin g) (Fin g) ℂ} {C : Matrix (ComplexCarrier g)
    (ComplexCarrier g) ℤ}
    (hP : N * (matrixInProof_84 Ω * C.map ((↑) : ℤ → ℂ)) = F.period) :
    Function.Injective (C.map ((↑) : ℤ → ℝ)).mulVec := fun x y h => F.periodComplex.2.1 (by
  have cast (x : ComplexCarrier g → ℝ) : (C.map ((↑) : ℤ → ℂ) *ᵥ fun i => (x i : ℂ)) =
      fun i => ((C.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := funext fun i => by simp [mulVec, dotProduct]
  simp only [← hP, ← mulVec_mulVec, cast, h])

private theorem existsIsForm {Ω N : Matrix (Fin g) (Fin g) ℂ} {C : Matrix (ComplexCarrier g)
    (ComplexCarrier g) ℤ}
    (hP : N * (matrixInProof_84 Ω * C.map ((↑) : ℤ → ℂ)) = F.period) :
    ∃ T, F.IsFormImpl Ω N T (Cᵀ * -J (Fin g) ℤ * C) := by
  let T : (ComplexCarrier g → ℝ) ≃ₗ[ℝ] FinInProof (Fin g) :=
    (LinearEquiv.ofInjectiveEndo (C.map ((↑) : ℤ → ℝ)).mulVecLin
    (injectiveMulVec_9 F hP)).trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ)
  have hT (x) :
    T x = ((C.map ((↑) : ℤ → ℝ) *ᵥ x) ∘ Sum.inl, (C.map ((↑) : ℤ → ℝ) *ᵥ x) ∘ Sum.inr) := rfl
  refine ⟨T, fun x => ?_, fun m => ⟨((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr), ?_⟩, fun x y => ?_⟩
  · rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, explicitBounds_3]
    congr 3 <;> exact funext fun i => by simp [hT, explicitBounds_5, mulVec, dotProduct]
  · ext <;> simp [hT, explicitBounds_2, mulVec, dotProduct]
  · rw [lamEqAlgebraMap, Matrix.map_neg _ Int.cast_neg, show (J (Fin g) ℤ).map ((↑) : ℤ →
      ℝ) = J (Fin g) ℝ from
      map_J _ (Int.castRingHom ℝ), ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_transpose, neg_mulVec, J,
      fromBlocks_mulVec]
    simp [hT, explicitBounds, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]

private theorem matrixIdentity_924 (Ω : Matrix (Fin g) (Fin g) ℂ) (l : (Fin g → ℤ) × (Fin g →
    ℤ)) :
    explicitBounds_3 Ω (explicitBounds_2 l) = matrixInProof_84 Ω *ᵥ fun i =>
      ((Sum.elim l.1 l.2 i : ℤ) : ℂ) := by
  rw [fromCols_mulVec, one_mulVec, explicitBounds_3]
  congr 2

theorem AlgebraicNumbersChartOpensComplex.mulIdentity_200 {Γ} (X : UniformlyEncardCondition g q (AdditiveOverSpecCarrier A (e.comp (algebraMap K AlgebraicClosureCarrier)))
    Γ) {N : Matrix (Fin g) (Fin g) ℂ}
    (hN : N.det ≠ 0) (map : ∀ a, X.map a = F.exp (N *ᵥ explicitBounds_3 X.Ω a)) :
    ∃ T E, F.IsFormImpl X.Ω N T E ∧ MatrixAlternatingPosDefComplexData F.complex E (q * q).factorial := by
  obtain ⟨P, hper⟩ := X.pNeEval.existsToFunMapAdd
  obtain ⟨j, hj, qDvdA⟩ := existsMatrixOfReal X.pNeEval
  have first (u : ComplexCarrier g) :
    ∃ c : ComplexCarrier g → ℤ, N *ᵥ (matrixInProof_84 X.Ω *ᵥ fun i => (c i : ℂ)) = F.period.col u := by
    obtain ⟨a, ha⟩ := P.surjective (N⁻¹ *ᵥ F.period.col u)
    have e : N *ᵥ explicitBounds_3 X.Ω a = F.period.col u := by
      rw [← hper, ha, mulVec_mulVec, mul_nonsing_inv _ hN.isUnit, one_mulVec]
    obtain ⟨l, rfl⟩ := X.integral a (by
      rw [map, e]
      exact (F.kernel _).2 ⟨Pi.single u 1, by ext i; simp [mulVec, dotProduct, Pi.single_apply]⟩)
    exact ⟨_, matrixIdentity_924 X.Ω l ▸ e⟩
  have second (u : ComplexCarrier g) : ∃ d : ComplexCarrier g → ℤ,
      (F.period *ᵥ fun i => (d i : ℂ)) = (q • (N * matrixInProof_84 X.Ω)).col u := by
    have := X.exponent ((Pi.single u 1 : ComplexCarrier g → ℤ) ∘ Sum.inl, (Pi.single u 1 : ComplexCarrier g →
      ℤ) ∘ Sum.inr)
    rw [map_nsmul, map, ← map_nsmul, matrixIdentity_924, Sum.elim_comp_inl_inr] at this
    refine ((F.kernel _).1 this).imp fun d hd => hd.symm.trans ?_
    rw [mulVec_mulVec]
    generalize N * matrixInProof_84 X.Ω = B
    ext i
    simp [mulVec, dotProduct, Pi.single_apply]
  choose c hc using first
  choose d hd using second
  obtain ⟨C, hC⟩ :
    ∃ C : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ, N * (matrixInProof_84 X.Ω * C.map ((↑) : ℤ → ℂ)) = F.period :=
    ⟨(of c)ᵀ, Matrix.ext fun i u => congrFun (hc u) i⟩
  obtain ⟨D, hD⟩ :
    ∃ D : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ, F.period * D.map ((↑) : ℤ → ℂ) = q • (N * matrixInProof_84 X.Ω) :=
    ⟨(of d)ᵀ, Matrix.ext fun i u => congrFun (hd u) i⟩
  have cancel {B B' : Matrix (ComplexCarrier g) (ComplexCarrier g) ℝ} (h : N * (matrixInProof_84 X.Ω * B.map ((↑) : ℝ →
    ℂ)) =
      N * (matrixInProof_84 X.Ω * B'.map ((↑) : ℝ → ℂ))) : B = B' := hj.bEqC_5 (by
    simpa only [nonsing_inv_mul_cancel_left _ _ hN.isUnit] using congrArg (N⁻¹ * ·) h)
  have scalar : ((q • 1 : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ).map ((↑) : ℤ → ℝ)).map ((↑) : ℝ →
    ℂ) = q • 1 := by
    ext u v
    simp only [map_apply, Matrix.smul_apply, one_apply]
    split_ifs <;> simp
  have InlPolynomialCondition : C * D = q • 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) (cancel (by
    dsimp only
    rw [scalar, matrixMapMulEq_4, matrixMapMulEq_3, periodEq, periodEq,
      ← Matrix.mul_assoc (matrixInProof_84 _),
      ← Matrix.mul_assoc, hC, hD, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]))
  have ElimCardValuationSubringCondition : D * C = q • 1 :=
    Matrix.map_injective (Int.cast_injective (α := ℝ)) (F.periodComplex.bEqC_5 (by
    dsimp only
    rw [scalar, matrixMapMulEq_4, matrixMapMulEq_3, periodEq, periodEq, ← Matrix.mul_assoc, hD,
      Matrix.smul_mul,
      Matrix.mul_assoc, hC, Matrix.mul_smul, Matrix.mul_one]))
  have comm : C.map ((↑) : ℤ → ℝ) * F.complex = j * C.map ((↑) : ℤ → ℝ) := cancel (by
    rw [matrixMapMulEq_3, matrixMapMulEq_3, periodEq, ← Matrix.mul_assoc (matrixInProof_84 _),
      ← Matrix.mul_assoc, hC,
      F.periodComplex.1, ← Matrix.mul_assoc (matrixInProof_84 _), hj.1, Matrix.smul_mul, Matrix.mul_smul,
        hC])
  obtain ⟨T, hT⟩ := existsIsForm F hC
  obtain ⟨m, hm⟩ :=
    Nat.dvd_factorial (Nat.mul_pos (Nat.pos_of_ne_zero X.ne_zero) (Nat.pos_of_ne_zero X.ne_zero))
    le_rfl
  refine ⟨T, _, hT, ?_, ?_, m • (D * J (Fin g) ℤ * Dᵀ), ?_⟩
  · rw [transpose_mul, transpose_mul, qDvdA.alternating, transpose_transpose, Matrix.neg_mul,
      Matrix.mul_neg, mul_assoc]
  · have := qDvdA.positive.conjTranspose_mul_mul_same (injectiveMulVec_9 F hC)
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← comm, transpose_mul,
      mul_assoc,
      mul_assoc, ← mul_assoc (C.map _)ᵀ, ← lamEqAlgebraMap] at this
  · rw [smul_mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ Dᵀ, ← transpose_mul, InlPolynomialCondition,
      transpose_smul, transpose_one,
      mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc, mul_assoc D, mul_neg, J_squared,
        neg_neg, mul_one, ElimCardValuationSubringCondition,
      smul_smul, smul_smul, hm, mul_assoc, mul_comm]

theorem AlgebraicNumbersChartOpensComplex.detNeIsForm {E : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ} (alt : Eᵀ = -E)
    (pos : (F.complexᵀ * E.map ((↑) : ℤ → ℝ)).PosDef) :
      ∃ Ω N T, IsSymmPosDefCondition Ω ∧ N.det ≠ 0 ∧ F.IsFormImpl Ω N T E := by
  obtain ⟨Ω, N, C, mvPowerSeriesPderiv, hN, hP, rfl⟩ := mulIdentity_43 F.periodComplex alt pos
  obtain ⟨T, hT⟩ := existsIsForm F hP
  exact ⟨Ω, N, T, mvPowerSeriesPderiv, hN, hT⟩

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.IsOpenInterPreimageIsOpenComplTheory
namespace ExplicitAbelianVarieties

open Filter Topology

variable {g : ℕ} {ι : Type} [Fintype ι] {f Φ : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}

private theorem metricEventuallyNhdsIffBallEq {P : (Fin g → ℂ) → Fin g → ℂ} {T : (Fin g → ℂ) →L[ℂ] Fin g →
    ℂ}
    (d : HasFDerivAt P T 0) (P₀ : P 0 = 0) (k : ∀ᶠ z in 𝓝 0, P (2 • z) = 2 • P z) :
      ∀ᶠ z in 𝓝 0, P z = T z := by
  obtain ⟨r, r₀, hr⟩ := Metric.eventually_nhds_iff_ball.1 k
  filter_upwards [Metric.ball_mem_nhds 0 r₀] with z hz
  have e (n : ℕ) : (2 : ℂ) ^ n • (P (0 + ((2 : ℂ) ^ n)⁻¹ • z) - P 0) = P z := by
    rw [P₀, sub_zero, zero_add]
    induction n with
    | zero => simp
    | succ n ih =>
      have m : ((2 : ℂ) ^ (n + 1))⁻¹ • z ∈ Metric.ball (0 : Fin g → ℂ) r := by
        rw [mem_ball_zero_iff] at hz ⊢
        rw [norm_smul]
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans_lt hz
        rw [norm_inv, norm_pow, Complex.norm_two]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
      have s : 2 • ((2 : ℂ) ^ (n + 1))⁻¹ • z = ((2 : ℂ) ^ n)⁻¹ • z := by
        rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
        congr 1
        push_cast
        field_simp
        ring
      rw [← ih, ← s, hr _ m, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, pow_succ, Nat.cast_ofNat]
  have t := d.lim z (c := fun n : ℕ => (2 : ℂ) ^ n) (l := atTop) (by
    simpa using tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
  simp only [e] at t
  exact tendsto_nhds_unique tendsto_const_nhds t

theorem AddSubgroupDifferentiableData.existsExistsEtaleChartZeroSmul (h : AddSubgroupDifferentiableData f Λ) (hΦ : Differentiable ℂ Φ)
    (cone : ∀ z, ∃ w, ∃ c : ℂ, Φ z = c • f w) (ne : Φ 0 ≠ 0) (zero : ∃ c : ℂ, Φ 0 = c • f 0)
    (double : ∀ z w (c : ℂ), c ≠ 0 → Φ z = c • f w → ∃ c' : ℂ, Φ (2 • z) = c' • f (2 • w)) :
    ∃ T : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ, ∀ z, ∃ c : ℂ, Φ z = c • f (T z) := by
  obtain ⟨c, e⟩ := zero
  obtain ⟨p, q, ap, -, p₀, hx⟩ := h.exists_etaleChart 0 (c := c) fun o => ne (by rw [e, o, zero_smul])
  rw [← e] at ap p₀ hx
  have analyticAtInProof_2 : AnalyticOnNhd ℂ Φ Set.univ :=
    analyticOnNhdInProof_4 isOpen_univ hΦ.differentiableOn
  have afImpl : AnalyticOnNhd ℂ f Set.univ :=
    analyticOnNhdInProof_4 isOpen_univ h.differentiable.differentiableOn
  have depInProof_5 : AnalyticAt ℂ (fun z => p (Φ z)) 0 := ap.comp (analyticAtInProof_2 0 trivial)
  have isOpenMemTarget : ∀ᶠ z in 𝓝 0, Φ z ≠ 0 ∧ Φ z = q (Φ z) • f (p (Φ z)) :=
    (hΦ.continuous.continuousAt.eventually_ne ne).and
      ((hΦ.continuous.continuousAt.eventually hx).mono fun z hz => hz (cone z))
  have two : Tendsto (fun z : Fin g → ℂ => 2 • z) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (smul_zero _)
  have evalIff_6 : Tendsto (fun z => p (Φ z)) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, p₀] using depInProof_5.continuousAt
  have small : Tendsto (fun z => p (Φ (2 • z)) - 2 • p (Φ z)) (𝓝 0) (𝓝 0) := by
    simpa using (evalIff_6.comp two).sub (two.comp evalIff_6)
  have lin := metricEventuallyNhdsIffBallEq depInProof_5.differentiableAt.hasFDerivAt p₀ (by
    filter_upwards [isOpenMemTarget, two.eventually isOpenMemTarget,
      small.eventually (AddSubgroupDifferentiableData.vEqZero_4 h)] with z z₁ z₂ z₃
    obtain ⟨c', e'⟩ := double z _ _ (fun o => z₁.1 (by rw [z₁.2, o, zero_smul])) z₁.2
    have q₀ : q (Φ (2 • z)) ≠ 0 := fun o => z₂.1 (by rw [z₂.2, o, zero_smul])
    exact sub_eq_zero.1 (z₃ ((h.fibre _ _).1 ⟨(q (Φ (2 • z)))⁻¹ * c', by
      rw [mul_smul, ← e', eq_inv_smul_iff₀ q₀, ← z₂.2]⟩)))
  generalize fderiv ℂ (fun z => p (Φ z)) 0 = T at lin
  refine ⟨T.toLinearMap, fun z => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne_zero (T z))
  have tMembership : AnalyticOnNhd ℂ (fun z => f (T z)) Set.univ :=
    fun z _ => (afImpl _ trivial).comp (T.analyticAt z)
  have minor := AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (f := fun z => f (T z) j • Φ z)
    (g := fun z => Φ z j • f (T z)) (z₀ := 0)
    (fun z _ => (analyticAt_pi_iff.1 (tMembership z trivial) j).smul (analyticAtInProof_2 z trivial))
    (fun z _ => (analyticAt_pi_iff.1 (analyticAtInProof_2 z trivial) j).smul (tMembership z trivial)) (by
      filter_upwards [isOpenMemTarget, lin] with z z₁ z₂
      have := z₁.2
      rw [z₂] at this
      generalize q (Φ z) = a at this
      rw [this, smul_smul, Pi.smul_apply, smul_eq_mul, mul_comm])
  exact ⟨(f (T z) j)⁻¹ * Φ z j, by
    rw [mul_smul, eq_inv_smul_iff₀ hj]
    exact congrFun minor z⟩

theorem uEqV_5 {E C : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup C]
    {u v : E →+ C} (k : ∀ᶠ a in 𝓝 0, u a = v a) : u = v := by
  ext a
  have t : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • a) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const a
  obtain ⟨n, e, n₀⟩ := ((t.eventually k).and (eventually_ne_atTop 0)).exists
  have : a = n • (n : ℝ)⁻¹ • a := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]
  rw [this, map_nsmul, map_nsmul, e]

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.DimCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

theorem rangeSumIdentity_2 :
    ∃ D T : ℕ → ℕ, Computable D ∧ Computable T ∧ ∀ (g N M : ℕ) (W : ℕ → ℕ → AlgebraicClosureCarrier) (y : ℕ → AlgebraicClosureCarrier)
    (ζ : AlgebraicClosureCarrier) (e : AlgebraicClosureCarrier →+* ℂ), M ≠ 0 → 8 ∣ N → N ∣ M → e ζ = expInProof_3 (1 / M ^ 2) →
    (∀ j < M ^ g * M ^ g, y j = W (rangeSum_2 (N * M) g (castLEInProof_3 M g j) (castLEInProof_2 M g j)) 0) →
    ((∃ (Ω : _) (κ : ℂ), IsSymmPosDefCondition Ω ∧ κ ≠ 0 ∧
      ∀ (l : FactorialCarrier (Fin g) (N * M)) (b : FactorialCarrier (Fin g) N),
        valuationIdentity_4 N Ω (nNeValuation M (valuationInteger l)) b = κ * e (W (finProdFinEquivFinFunctionFinEquiv l)
          (finProdFinEquivFinFunctionFinEquiv b))) ↔
      ((CompletionCondition.SubmoduleCondition_32 fun b => y (CompletionCondition.freeChooseBasisIndex g M b) ≠ 0) ∧
        CompletionCondition.ToNatCondition_2 ζ (D (g + M)) (T (g + M)) fun b => y (CompletionCondition.freeChooseBasisIndex g M b)) ∧
        ∀ L < (N * M) ^ g * (N * M) ^ g, ∀ B < N ^ g * N ^ g, RangeSumCondition g N M ζ W L B) := by
  obtain ⟨D, hD, null⟩ := CompletionCondition.existsComputableExp
  obtain ⟨A, hA, -, distBound_76⟩ := CompletionCondition.Cone.sumEqZero_15
  refine ⟨D, fun n => A n * (D n + 1), hD,
    Primrec.nat_mul.to_comp.comp hA (Computable.succ.comp hD),
    fun g N M W y ζ e M₀ h8Impl hM z hy => ?_⟩
  have := NeZero.mk M₀
  have : NeZero N := ⟨ne_zero_of_dvd_ne_zero M₀ hM⟩
  have val (Ω) (c : FactorialCarrier (Fin g) M) :
    expInProof_6 Ω (explicitBounds_6 (explicitBounds_9 c)) = intermediateFieldInProof_3 M Ω c :=
    congrArg _ (by ext <;> simp [explicitBounds_4, explicitBounds_6, explicitBounds_9])
  have rule {κ} (infinitePlaceInProof : κ ≠ 0) (L B) :
      RangeSumCondition g N M (e ζ) (fun L B => κ * e (W L B)) L B ↔ RangeSumCondition g N M ζ W L B := by
    simp only [RangeSumCondition]
    rw [mul_assoc, mul_left_comm _ κ, mul_right_inj' infinitePlaceInProof, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
      e.injective.eq_iff]
  refine ⟨fun ⟨Ω, κ, h, infinitePlaceInProof, w⟩ => ?_, fun ⟨⟨mulIdentity_5, aevalNeEval⟩, w⟩ => ?_⟩
  · have col (r : FactorialCarrier (Fin g) M) :
      intermediateFieldInProof_3 M Ω r = κ * e (W (rangeSum_2 (N * M) g (castLEInProof_3 M g (finProdFinEquivFinFunctionFinEquiv r))
        (castLEInProof_2 M g (finProdFinEquivFinFunctionFinEquiv r))) 0) := by
      have le := Nat.le_mul_of_pos_left M (NeZero.pos N)
      have := w (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) 0
      beta_reduce at this
      rw [valuationIdentityIdentity_8 h, expDifferentiable,
        show explicitBounds_4 (0 : FactorialCarrier (Fin g) N) = 0 by
          ext <;> simp [explicitBounds_4], ← rangeSumIdentity (s := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) (symmApplyApplyEq r),
        ← rangeSumIdentity (f := 0) (f' := 0) 0 (by simp)] at this
      refine (congrArg (expInProof_6 Ω) (valuationIntegerIdentity r)).trans
        (.trans (b := expInProof_6 Ω (nNeValuation M (valuationInteger (m := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le)))) rfl ?_)
      simpa [explicitBounds, rangeSum_2, expInProof_3] using this
    have v (r : FactorialCarrier (Fin g) M) :
      expInProof_6 Ω (explicitBounds_6 (explicitBounds_9 r)) = κ * e (y (CompletionCondition.freeChooseBasisIndex g M r)) := by
      rw [val, hy _ (CompletionCondition.freeChooseBasisIndex g M r).2]
      exact col r
    refine ⟨⟨fun b => (CompletionCondition.Cone.submoduleConditionNeZero (h8Impl.trans hM) M₀ h b).imp fun c o =>
      ⟨o.1, fun q => o.2 (by rw [v, q, map_zero, mul_zero])⟩, fun l le x hx => ?_⟩, fun L hL B hB =>
        ?_⟩
    · have := distBound_76 g M l (.trans (by decide) (h8Impl.trans hM)) M₀ (fun m => e (x m)) (fun P lt => by
        simpa only [← z, CompletionCondition.piFinsetIcc_3, map_zpow₀, map_sum, map_mul, map_zero] using congrArg e
          (hx P (Nat.cast_le.2
          (lt.le.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ le)))))) Ω h
      simp only [CompletionCondition.Cone.expExplicitBounds, v, Finset.prod_mul_distrib, mul_left_comm _ (∏ _ : Fin l, κ),
        ← Finset.mul_sum, ← map_prod,
        ← map_mul, ← map_sum] at this
      exact (map_eq_zero e).1 ((mul_eq_zero.1 this).resolve_left
        (Finset.prod_ne_zero_iff.2 fun _ _ => infinitePlaceInProof))
    · obtain ⟨l, hl⟩ := (CompletionCondition.freeChooseBasisIndex g (N * M)).surjective ⟨L, hL⟩
      obtain ⟨b, hb⟩ := (CompletionCondition.freeChooseBasisIndex g N).surjective ⟨B, hB⟩
      obtain rfl : finProdFinEquivFinFunctionFinEquiv l = L := congrArg Fin.val hl
      obtain rfl : finProdFinEquivFinFunctionFinEquiv b = B := congrArg Fin.val hb
      exact (rule infinitePlaceInProof _ _).1 (z ▸ (powIffValuationIdentity hM h col l b).2 (w l b))
  obtain ⟨κ, Ω, infinitePlaceInProof, h, v⟩ :=
    null g M AlgebraicClosureCarrier e ζ z (h8Impl.trans hM) M₀ _ mulIdentity_5 fun l le x hx => aevalNeEval l le x fun P _ => hx P le_top
  exact ⟨Ω, κ, h, infinitePlaceInProof, fun l b => (powIffValuationIdentity (W := fun L B => κ * e (W L B)) hM h (fun r =>
    (val Ω r).symm.trans
    ((v r).trans (congrArg (κ * e ·) (hy _ (CompletionCondition.freeChooseBasisIndex g M r).2)))) l b).1 (z ▸ (rule infinitePlaceInProof _ _).2
      (w _ (CompletionCondition.freeChooseBasisIndex g _ l).2 _ (CompletionCondition.freeChooseBasisIndex g _ b).2))⟩

theorem AlgebraicNumbersValuationIdentity_2.evalEqN {ζ : AlgebraicClosureCarrier} {g N M : ℕ} {w : FactorialCarrier (Fin g) (N * M) →
    FactorialCarrier (Fin g) N → AlgebraicClosureCarrier}
    (h : AlgebraicNumbersValuationIdentity_2 ζ (M := M) w) (M₀ : M ≠ 0) (h8Impl : 8 ∣ N) (hM : N ∣ M) {e : AlgebraicClosureCarrier →+* ℂ}
      (he : e ζ = expInProof_3 (1 / M ^ 2)) :
    ∃ (Ω : _) (κ : ℂ), IsSymmPosDefCondition Ω ∧ κ ≠ 0 ∧ ∀ l b,
      valuationIdentity_4 N Ω (nNeValuation M (valuationInteger l)) b = κ * e (w l b) := by
  obtain ⟨D, T, -, -, key⟩ := rangeSumIdentity_2
  obtain ⟨e', Ω, κ, heImpl, k⟩ := h
  have inj (s : ℕ) : Function.Injective (finProdFinEquivFinFunctionFinEquiv : FactorialCarrier (Fin g) s → ℕ) :=
    Fin.val_injective.comp (CompletionCondition.freeChooseBasisIndex g s).injective
  obtain ⟨W, hW⟩ :
    ∃ W : ℕ → ℕ → AlgebraicClosureCarrier, ∀ l b, w l b = W (finProdFinEquivFinFunctionFinEquiv l) (finProdFinEquivFinFunctionFinEquiv b) :=
    ⟨Function.extend finProdFinEquivFinFunctionFinEquiv (fun l => Function.extend finProdFinEquivFinFunctionFinEquiv (w l) 0) 0,
      fun l b => by
      rw [(inj _).extend_apply, (inj _).extend_apply]⟩
  simp only [hW] at k ⊢
  exact (key g N M W _ ζ e M₀ h8Impl hM he fun _ _ =>
    rfl).2 ((key g N M W _ ζ e' M₀ h8Impl hM heImpl fun _ _ => rfl).1 ⟨Ω, κ, k⟩)

end ExplicitAbelianVarieties

end

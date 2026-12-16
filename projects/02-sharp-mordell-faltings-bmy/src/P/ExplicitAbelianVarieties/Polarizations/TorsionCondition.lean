import P.ExplicitAbelianVarieties.Polarizations.MatrixAddSubgroupCondition

section

open ExplicitBounds.DimCondition
namespace ExplicitAbelianVarieties

open Matrix NumberField CategoryTheory AlgebraicGeometry

abbrev ZModCarrier : Type := ∀ N : ℕ+, ZMod N

abbrev ComplexCarrier (g : ℕ) : Type := Fin g ⊕ Fin g

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {G : Type} [Group G]

structure MatrixAlternatingPosDefComplexData (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (k : ℕ) : Prop where
  alternating : Eᵀ = -E
  positive : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef
  exponent : ∃ E' : Matrix κ κ ℤ, E' * E = k • 1

def MatrixTraceCondition_2 (j : Matrix κ κ ℝ) (d : ℕ) : Prop :=
  ∀ φ : subringMatrix j →+ ℤ, ∃ b : subringMatrix j, ∀ a : subringMatrix j, (a * b : Matrix κ κ ℤ).trace = d * φ a

def ComplexCondition_2 (j j' : Matrix κ κ ℝ) (a : Matrix κ κ ℤ) : Prop := a.map (↑) * j = j' * a.map (↑)

def ComplexCondition_3 (r r' : Matrix κ κ ZModCarrier) (a a' : Matrix κ κ ℤ) : Prop :=
  r' * a.map (↑) = a'.map (↑) * r

def ComplexCondition (r : Matrix κ κ ZModCarrier) (c : ZModCarrier) (E E' : Matrix κ κ ℤ) : Prop :=
  rᵀ * E'.map (↑) * r = c • E.map (↑)

def MatrixPosDefCondition_8 (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ ZModCarrier) (χ : G →* ZModCarrier)
    (E : Matrix κ κ ℤ) : Prop :=
  (∀ s, ∃ E' : Matrix κ κ ℤ, E'ᵀ = -E' ∧ (jᵀ * E'.map ((↑) : ℤ → ℝ)).PosDef ∧
    ComplexCondition (ρ s) (χ s) E E') ∧
    ∀ s, (ρ s).map (· 16) = 1 → χ s 16 = 1 → ComplexCondition (ρ s) (χ s) E E

end

def AlgebraicNumbersCondition_2 {K : intermediateFieldInProof_5} (χ : explicitBoundsDimCondition K →* ZModCarrier) : Prop :=
  ∀ (s : explicitBoundsDimCondition K) (N : ℕ+) (ζ : AlgebraicClosureCarrier), ζ ^ (N : ℕ) = 1 → s.1 ζ = ζ ^ (χ s N).val

structure AlgebraicNumbersChartOpensComplex {K : intermediateFieldInProof_5} (A : OverSpecGrpData K) (e : AlgebraicClosureCarrier →+* ℂ) (g : ℕ) where
  chartImpl : A.X.left.Opens
  parameter : Fin g → Γ(A.X.left, chartImpl)
  exp : (Fin g → ℂ) →+ AdditiveOverSpecCarrier A (e.comp (algebraMap K AlgebraicClosureCarrier))
  period : Matrix (Fin g) (ComplexCarrier g) ℂ
  complex : Matrix (ComplexCarrier g) (ComplexCarrier g) ℝ
  torsion : (ComplexCarrier g → ℚ) →+ AlgebraMapCarrier_2 A
  law : explicitBoundsDimCondition K →* Matrix (ComplexCarrier g) (ComplexCarrier g) ZModCarrier
  dim_eq : topologicalKrullDimUnbotD A = g
  parameterExp : IntermediateFieldOpensSurjSpecData parameter exp
  periodComplex : BijectiveCondition period complex
  kernel : ∀ z, exp z = 0 ↔ ∃ m : ComplexCarrier g → ℤ, z = period *ᵥ fun i => (m i : ℂ)
  map_torsion : ∀ q, AdditiveOverSpecCarrier.toFunAdditive A e rfl (torsion q) = exp (period *ᵥ fun i => (q i : ℂ))
  complexCarrier : ∀ (s : explicitBoundsDimCondition K) (N : ℕ+) (m m' : ComplexCarrier g → ℤ),
    s • torsion (fun i => m i / N) = torsion (fun i => m' i / N) ↔
      (law s).map (· N) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N)

def NumberFieldZModCarrierCondition : Prop :=
  ∀ (K : intermediateFieldInProof_5) [NumberField K], (∃ χ : explicitBoundsDimCondition K →* ZModCarrier, AlgebraicNumbersCondition_2 χ) ∧
  ∀ (A : OverSpecGrpData K) (e : AlgebraicClosureCarrier →+* ℂ), Nonempty (AlgebraicNumbersChartOpensComplex A e (topologicalKrullDimUnbotD A)) ∧
    ∀ g (F : AlgebraicNumbersChartOpensComplex A e g) (N : ℕ+),
    ∃ Z : Finset AlgebraicClosureCarrier, ∀ s : explicitBoundsDimCondition K, (∀ z ∈ Z, s.1 z = z) → (F.law s).map (· N) = 1

def NumberFieldAlgebraicNumbersCondition : Prop :=
  ∀ (K : intermediateFieldInProof_5) [NumberField K] (A B : OverSpecGrpData K) (e : AlgebraicClosureCarrier →+* ℂ) (g : ℕ)
  (F : AlgebraicNumbersChartOpensComplex A e g)
  (F' : AlgebraicNumbersChartOpensComplex B e g) (a : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ), ComplexCondition_2 F.complex F'.complex a →
    (∀ s, ∃ a', ComplexCondition_2 F.complex F'.complex a' ∧ ComplexCondition_3 (F.law s) (F'.law s) a a') ∧
      (IsUnit a → (∀ s, ComplexCondition_3 (F.law s) (F'.law s) a a) →
        ∃ (f : A.X ≅ B.X) (φ : AlgebraMapCarrier_2 A →+ AlgebraMapCarrier_2 B),
        (∀ P, (φ P).overSpec_3 = P.overSpec_3 ≫ f.hom) ∧ ∀ q,
          φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q))

def NumberFieldAlgebraicNumbersCondition_10 : Prop :=
  ∀ (K : intermediateFieldInProof_5) [NumberField K] (A : OverSpecGrpData K) (e : AlgebraicClosureCarrier →+* ℂ) (g : ℕ)
  (F : AlgebraicNumbersChartOpensComplex A e g) χ,
  AlgebraicNumbersCondition_2 χ → ∀ E k, MatrixAlternatingPosDefComplexData F.complex E k → MatrixPosDefCondition_8 F.complex F.law χ E

def ComputableMatrixCondition_5 : Prop :=
  ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  [Fintype G] (j : Matrix κ κ ℝ) (α : G →* RingAut (subringMatrix j)) (E : G → Matrix κ κ ℤ) (t : ℕ),
    Fintype.card κ ≤ t →
  Fintype.card G ≤ t → MatrixTraceCondition_2 j t.factorial → (∀ s, MatrixAlternatingPosDefComplexData j (E s) t.factorial) →
  (∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace) →
  (∀ γ s u (a b : subringMatrix j), E u * b = (a : Matrix κ κ ℤ)ᵀ * E s →
    E (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * E (γ * s)) →
  ∃ (r : ℕ) (y : Fin r → subringMatrix j),
    MatrixAlternatingPosDefComplexData j (∑ k, ∑ s, (α s (y k) : Matrix κ κ ℤ)ᵀ * E s * α s (y k)) (H t).factorial

def ComputableMatrixCondition_3 : Prop :=
  ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ ZModCarrier) (χ : G →* ZModCarrier) (E : Matrix κ κ ℤ) (t : ℕ),
  Fintype.card κ ≤ t → MatrixTraceCondition_2 j t.factorial → MatrixAlternatingPosDefComplexData j E t.factorial →
    MatrixPosDefCondition_8 j ρ χ E →
  (∀ s a, ComplexCondition_2 j j a → ∃ a', ComplexCondition_2 j j a' ∧ ComplexCondition_3 (ρ s) (ρ s) a a') →
  ∃ E', MatrixAlternatingPosDefComplexData j E' (H t).factorial ∧ ∀ s, ComplexCondition (ρ s) (χ s) E' E'

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.DimCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix NumberField

def NumberFieldAlgebraicNumbersCondition_2 (b n : ℕ) (P : ∀ {K : intermediateFieldInProof_5} {A : OverSpecGrpData K} {e g},
    AlgebraicNumbersChartOpensComplex A e g → Prop) : Prop :=
  ∀ (K : intermediateFieldInProof_5) [NumberField K] (A : OverSpecGrpData K) (e : AlgebraicClosureCarrier →+* ℂ) (g : ℕ)
    (F : AlgebraicNumbersChartOpensComplex A e g),
    Module.finrank ℚ K ≤ b → g ≤ b → Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n →
    (∀ (w : heightOneSpectrum_2 K) (E : CharZeroIsAlgClosedCondition_7 w), n < E.p → RangePointsCondition A w) → P F

def ValuationSubringRegularOnCondition {g : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Matrix (Fin g) (Fin g) ℂ) (k : ℕ) : Prop :=
  IsSymmPosDefCondition Ω ∧
  ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ addSubgroupInProof_3 Ω) ∧ ∀ z ∈ addSubgroupInProof_3 Ω,
    k • N *ᵥ z ∈ Λ

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix CategoryTheory

section
open AlgebraicGeometry

variable {K : intermediateFieldAlgebraicClosure_2} {A B : IrredInlCondition K} {e : algebraicClosureInProof →+* ℂ} {U : A.X.left.Opens}
    {U' : B.X.left.Opens}
  {t : Fin (topologicalKrullDimUnbotD_3 A) → Γ(A.X.left, U)} {t' : Fin (topologicalKrullDimUnbotD_3 B) → Γ(B.X.left, U')}
  {u : (Fin (topologicalKrullDimUnbotD_3 A) → ℂ) →+ IsAlgClosedValuationPrimesCondition.algebraMapAlgebraicClosure A e} {u' : (Fin (topologicalKrullDimUnbotD_3 B) →
    ℂ) →+ IsAlgClosedValuationPrimesCondition.algebraMapAlgebraicClosure B e}

theorem matrixInProof_277 {φ : AlgebraMapCarrier A →+ AlgebraMapCarrier B} (h : PullbackSpecCondition φ)
    (x : AbelianVarietyToOverOpensToOverData (U := U) t u)
    (x' : AbelianVarietyToOverOpensToOverData (U := U') t' u') :
      ∃ T : Matrix _ _ ℂ, ∀ z, haveIIsDomain h e rfl rfl (u z) = u' (T *ᵥ z) :=
  let ⟨_, k⟩ := IsAlgClosedValuationPrimesCondition.existsMatrixAlgebraicClosure h ⟨U, t, fun σ =>
    opensCondition _ _ _ _ _ σ _ x⟩
    ⟨U', t', fun σ => opensCondition _ _ _ _ _ σ _ x'⟩
  ⟨_, k e _ _ rfl rfl u u' x x'⟩

theorem matrixMatrix_6 {V} {s : Fin (topologicalKrullDimUnbotD_3 A) →
    _} {v : _ →+ IsAlgClosedValuationPrimesCondition.algebraMapAlgebraicClosure A e} (x : AbelianVarietyToOverOpensToOverData (U := U) t u)
    (y : AbelianVarietyToOverOpensToOverData (U := V) s v) : ∃ T : Matrix _ _ ℂ, ∀ z, u z = v (T *ᵥ z) := by
  refine (matrixInProof_277 (addMonoidHomInProof_2 A) x y).imp fun T h z =>
    Eq.trans (AdditiveOverSpecCarrier_2.ext ?_) (h z)
  have : schemeInProof_13 (addMonoidHomInProof_2 A) = Limits.pullback.fst _ _ := fEqG_14
    ((schemeEqPullback _).trans Limits.pullback.condition.symm) fun P =>
      (ringHomEqSpec _ P).trans (pullbackEqSpec _ _ _).symm
  change _ = pointFractionRing e rfl (u z) ≫ schemeInProof_13 (addMonoidHomInProof_2 A)
  rw [this, pullbackEqSpec]

theorem matrixDim_4 [NumberField K] (x : AbelianVarietyToOverOpensToOverData (U := U) t u)
    (x' : AbelianVarietyToOverOpensToOverData (U := U') t' u')
    {T : Matrix (Fin (topologicalKrullDimUnbotD_3 B)) (Fin (topologicalKrullDimUnbotD_3 A)) ℂ} (k : ∀ z, u z = 0 →
      u' (T *ᵥ z) = 0) : ∃ φ : AlgebraMapCarrier A →+ AlgebraMapCarrier B,
      PullbackSpecCondition φ ∧ ∀ P z, AdditiveOverSpecCarrier_2.toFunAdditive A e rfl P = u z →
        AdditiveOverSpecCarrier_2.toFunAdditive B e rfl (φ P) = u' (T *ᵥ z) := by
  obtain ⟨ε, hε⟩ := CompletionCondition.existsXIdentity e
  obtain ⟨_, _, X, _, b⟩ := IsAlgClosedValuationPrimesCondition.existsNumberField_4 A hε rfl
  obtain ⟨_, _, Y, _, b'⟩ := IsAlgClosedValuationPrimesCondition.existsNumberField_4 B hε rfl
  obtain ⟨j, r, -⟩ := b.analyticAtGtPolynomial
  obtain ⟨j', r', -⟩ := b'.analyticAtGtPolynomial
  obtain ⟨_, _, v, N, y, -, hj⟩ := r.exp
  obtain ⟨_, _, v', N', y', N₀, hj'⟩ := r'.exp
  obtain ⟨J, hJImpl⟩ := matrixMatrix_6 y x
  obtain ⟨J', hJ'⟩ := matrixMatrix_6 x' y'
  obtain ⟨f, hf⟩ : ∃ f : IsAlgClosedValuationPrimesCondition.algebraMapAlgebraicClosure A e →+ IsAlgClosedValuationPrimesCondition.algebraMapAlgebraicClosure B e, ∀ z,
    f (u z) = u' (T *ᵥ z) :=
    ⟨_, u.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv x.surj)
      ⟨u'.comp T.mulVecLin.toAddMonoidHom, k⟩⟩
  obtain ⟨φ, a, c⟩ :=
    IsAlgClosedValuationPrimesCondition.existsEpiSpecSpec f fun σ s =>
    r.dimExpGt r' Y.minpolyIdentity (N := N'⁻¹ * (J' * (T * (J * N)))) (fun a a' q => by
    rw [hj, hJImpl, hf, hJ', hj', q, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      mul_nonsing_inv_cancel_left _ _ (Ne.isUnit N₀), Matrix.mul_assoc, Matrix.mul_assoc]) s
  exact ⟨φ, a, fun P z h => by rw [c, h, hf]⟩

theorem addNegEqZeroIsAlgebraicEq {φ ψ : AlgebraMapCarrier A →+ AlgebraMapCarrier B} (h : PullbackSpecCondition φ)
    (k : PullbackSpecCondition ψ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = ψ P) : φ = ψ :=
  add_neg_eq_zero.1 (IsAlgClosedValuationPrimesCondition.valueEqZero_453 (h.add k.existsCharZeroIsAlgClosed) fun P p =>
    add_neg_eq_zero.2 (z P p))

end

variable {g : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {P P' : Matrix (Fin g) κ ℂ}
    {j j' : Matrix κ κ ℝ}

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
  have mul : ∀ M N : Matrix κ κ ℝ, (M * N).map ((↑) : ℝ →
    ℂ) = M.map Complex.ofReal * N.map Complex.ofReal := fun M N =>
    Matrix.map_mul (f := Complex.ofRealHom)
  rw [ComplexCondition_2, cast]
  generalize a.map ((↑) : ℤ → ℝ) = c
  refine ⟨fun h => ?_, fun ⟨T, h⟩ => Matrix.ext_iff_mulVec.2 fun x => p'.2.1 ?_⟩
  · have key : ∀ x : κ → ℂ, P *ᵥ x = 0 → (P' * c.map Complex.ofReal) *ᵥ x = 0 := fun x hx => by
      have split : ∀ Q : Matrix (Fin g) κ ℂ, Q * j.map Complex.ofReal = Complex.I • Q →
          Q *ᵥ x = Q *ᵥ fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) :=
            fun Q q => by
        have : (fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) : κ → ℂ) =
            (fun i => ((x i).re : ℂ)) + j.map Complex.ofReal *ᵥ fun i => ((x i).im : ℂ) := by
          rw [mulVecDotProductGt_7]
          funext i
          simp
        rw [this, mulVec_add, mulVec_mulVec, q, smul_mulVec, ← mulVec_smul, ← mulVec_add]
        congr 1
        funext i
        simp [mul_comm Complex.I]
      rw [split _ (by
        rw [Matrix.mul_assoc, ← mul, h, mul, ← Matrix.mul_assoc, p'.1, Matrix.smul_mul]),
        p.2.1 (a₂ := 0) (((split P p.1).symm.trans hx).trans (mulVec_zero P).symm)]
      exact mulVec_zero _
    choose R hR using fun k : Fin g => p.2.2 (Pi.single k 1)
    have right : P * (of fun i k => (R k i : ℂ)) = 1 := by
      ext i k
      exact (congrFun (hR k) i).trans (by simp [Pi.single_apply, one_apply])
    refine ⟨P' * c.map Complex.ofReal * of fun i k => (R k i : ℂ), Matrix.ext_iff_mulVec.2 fun x =>
      sub_eq_zero.1 ?_⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec _ (P' * _), ← mulVec_sub]
    exact key _ (by rw [mulVec_sub, mulVec_mulVec, right, one_mulVec, sub_self])
  · simp only [← mulVecDotProductGt_7, mulVec_mulVec]
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mul, mul,
      ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← h, p'.1, Matrix.smul_mul, ← h, Matrix.mul_assoc, p.1, Matrix.mul_smul]

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition
namespace ExplicitAbelianVarieties

open Matrix CategoryTheory

variable {K : intermediateFieldInProof_5} {A B : OverSpecGrpData K} {e : AlgebraicClosureCarrier →+* ℂ} {g g' : ℕ}

abbrev AllDataCondition (φ : AlgebraMapCarrier_2 A →+ AlgebraMapCarrier_2 B) : Prop :=
  PullbackSpecCondition (A := IsAlgClosedValuationPrimesCondition.grpProper A) (B := IsAlgClosedValuationPrimesCondition.grpProper B) φ

private theorem injectiveRingHom :
    Function.Injective (AdditiveOverSpecCarrier.toFunAdditive A e rfl : AlgebraMapCarrier_2 A →+ _) :=
    injectiveInProof_10 (IsAlgClosedValuationPrimesCondition.grpProper A) e rfl

namespace AlgebraicNumbersChartOpensComplex

private theorem isUnitEqFinsupp (F : AlgebraicNumbersChartOpensComplex A e g) (F' : AlgebraicNumbersChartOpensComplex B e g')
    {φ : AlgebraMapCarrier_2 A →+ AlgebraMapCarrier_2 B}
    (h : AllDataCondition φ) : ∃ T : Matrix _ _ ℂ, ∀ P z, AdditiveOverSpecCarrier.toFunAdditive A e rfl P = F.exp z →
      AdditiveOverSpecCarrier.toFunAdditive B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  obtain ⟨T, k⟩ :=
    matrixInProof_277 (A := IsAlgClosedValuationPrimesCondition.grpProper A) (B := IsAlgClosedValuationPrimesCondition.grpProper B) (e := e)
    (t := F.parameter) (t' := F'.parameter)
    (u := F.exp) (u' := F'.exp) h ⟨F.parameterExp.1, F.parameterExp.2, F.parameterExp.3, F.parameterExp.4⟩
    ⟨F'.parameterExp.1, F'.parameterExp.2, F'.parameterExp.3, F'.parameterExp.4⟩
  exact ⟨T, fun P z p => (explicitBoundsAbelianVarietyEq h rfl rfl P).symm.trans ((congrArg _ p).trans (k z))⟩

private theorem injectiveEqIsPushout [NumberField K] (F : AlgebraicNumbersChartOpensComplex A e g) (F' : AlgebraicNumbersChartOpensComplex B e g')
    {T : Matrix _ _ ℂ}
    (k : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) :
      ∃ φ : AlgebraMapCarrier_2 A →+ AlgebraMapCarrier_2 B, AllDataCondition φ ∧
      ∀ P z, AdditiveOverSpecCarrier.toFunAdditive A e rfl P = F.exp z →
        AdditiveOverSpecCarrier.toFunAdditive B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  exact matrixDim_4 (A := IsAlgClosedValuationPrimesCondition.grpProper A) (B := IsAlgClosedValuationPrimesCondition.grpProper B) (u := F.exp) (u' :=
    F'.exp)
    ⟨F.parameterExp.1, F.parameterExp.2, F.parameterExp.3, F.parameterExp.4⟩ ⟨F'.parameterExp.1, F'.parameterExp.2, F'.parameterExp.3, F'.parameterExp.4⟩ k

variable (F : AlgebraicNumbersChartOpensComplex A e g) (F' : AlgebraicNumbersChartOpensComplex B e g) {a a' : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ}
    {φ φ' : AlgebraMapCarrier_2 A →+ AlgebraMapCarrier_2 B}

def TorsionCondition (φ : AlgebraMapCarrier_2 A →+ AlgebraMapCarrier_2 B) (a : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ) : Prop :=
  ∀ q, φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q)

private theorem torsionCondition {T : Matrix _ _ ℂ} (h : T * F.period = F'.period * a.map ((↑) : ℤ → ℂ))
    (k : ∀ P z, AdditiveOverSpecCarrier.toFunAdditive A e rfl P = F.exp z →
      AdditiveOverSpecCarrier.toFunAdditive B e rfl (φ P) = F'.exp (T *ᵥ z)) : TorsionCondition F F' φ a :=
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

theorem existsComplexTorsionCondition (h : AllDataCondition φ) :
    ∃ a, ComplexCondition_2 F.complex F'.complex a ∧ TorsionCondition F F' φ a := by
  obtain ⟨T, k⟩ := isUnitEqFinsupp F F' h
  choose c hc using fun l : ComplexCarrier g => (F'.kernel _).1 ((k 0 _ ((map_zero _).trans
    ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩).symm)).symm.trans (by rw [map_zero, map_zero]))
  have hT : T * F.period = F'.period * (of fun i l => c l i).map ((↑) : ℤ → ℂ) := by
    ext i l
    simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i
  exact ⟨_, (iffMatrix F.periodComplex F'.periodComplex).2 ⟨T, hT⟩, torsionCondition F F' hT k⟩

theorem torsionEqP {P : AlgebraMapCarrier_2 A} (h : IsOfFinAddOrder P) :
    ∃ (N : ℕ+) (m : ComplexCarrier g → ℤ), F.torsion (fun i => m i / N) = P := by
  obtain ⟨n, n₀, hn⟩ := h.exists_nsmul_eq_zero
  obtain ⟨z, hz⟩ := F.parameterExp.surj (AdditiveOverSpecCarrier.toFunAdditive A e rfl P)
  obtain ⟨m, hm⟩ := (F.kernel (n • z)).1 (by rw [map_nsmul, hz, ← map_nsmul, hn, map_zero])
  refine ⟨⟨n, n₀⟩, m,
    injectiveRingHom (e := e) ((F.map_torsion _).trans ((congrArg F.exp ?_).trans hz))⟩
  refine nsmul_right_injective n₀.ne' (Eq.trans ?_ hm.symm)
  beta_reduce
  rw [← mulVec_smul]
  congr 1
  funext i
  simp [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 n₀.ne' : (n : ℂ) ≠ 0)]

variable {F F'}

theorem torsionIdentity (h : TorsionCondition F F' φ a) (h' : TorsionCondition F F' φ' a') (s : explicitBoundsDimCondition K) :
    ComplexCondition_3 (F.law s) (F'.law s) a a' ↔ ∀ (N : ℕ+) (m : ComplexCarrier g → ℤ),
      s • φ (F.torsion fun i => m i / N) = φ' (s • F.torsion fun i => m i / N) := by
  have div : ∀ (c : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ) (N : ℚ) (m : ComplexCarrier g → ℤ),
      (c.map ((↑) : ℤ → ℚ) *ᵥ fun i => (m i : ℚ) / N) = fun i => ((c *ᵥ m) i : ℚ) / N :=
        fun c N m => by
    funext i
    simp [mulVec, dotProduct, add_div, Finset.sum_div, mul_div_assoc]
  have cast : ∀ (c : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ) (N : ℕ+) (m : ComplexCarrier g → ℤ),
    (fun i => ((c *ᵥ m) i : ZMod N)) =
      (c.map ((↑) : ℤ → ZModCarrier)).map (· N) *ᵥ fun i => (m i : ZMod N) := fun c N m => by
    funext i
    simp [mulVec, dotProduct]
  have mul : ∀ (N : ℕ+) (x y : Matrix (ComplexCarrier g) (ComplexCarrier g) ZModCarrier),
    (x * y).map (· N) = x.map (· N) * y.map (· N) :=
    fun N x y => Matrix.map_mul (f := Pi.evalRingHom (fun N : ℕ+ => ZMod N) N)
  have key : ∀ (N : ℕ+) (m : ComplexCarrier g → ℤ), s • φ (F.torsion fun i =>
    m i / N) = φ' (s • F.torsion fun i => m i / N) ↔
      (F'.law s * a.map ((↑) : ℤ → ZModCarrier)).map (· N) *ᵥ (fun i => (m i : ZMod N)) =
        (a'.map ((↑) : ℤ → ZModCarrier) * F.law s).map (· N) *ᵥ fun i => (m i : ZMod N) :=
          fun N m => by
    choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i =>
      (m i : ZMod N)) i)
    rw [(F.complexCarrier s N m n).2 (funext hn).symm, h, h', div, div, F'.complexCarrier, cast, cast,
      funext hn, mul,
      mul, mulVec_mulVec, ← mulVec_mulVec _ _ ((F.law s).map _)]
  simp only [key]
  refine ⟨fun k N m => by rw [show _ = _ from k], fun k => Matrix.ext fun i l => funext fun N => ?_⟩
  simpa [mulVec, dotProduct, Pi.single_apply] using congrFun (k N (Pi.single l 1)) i

private theorem pIdentity_15 {b : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ} {ψ : AlgebraMapCarrier_2 B →+ AlgebraMapCarrier_2 A}
    (p : AllDataCondition φ)
    (q : AllDataCondition ψ) (h : TorsionCondition F F' φ a) (k : TorsionCondition F' F ψ b) (one : b * a = 1)
      (P : AlgebraMapCarrier_2 A) :
    ψ (φ P) = P :=
  DFunLike.congr_fun (addNegEqZeroIsAlgebraicEq (q.comp p) (addMonoidHomInProof_2 _) fun P t => by
    obtain ⟨N, m, rfl⟩ := F.torsionEqP t
    change ψ (φ _) = _
    rw [h, k, mulVec_mulVec, show b.map ((↑) : ℤ → ℚ) * a.map (↑) = (b * a).map (↑) from
      (Matrix.map_mul (f := Int.castRingHom ℚ)).symm, one,
        Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
    rfl) P

end AlgebraicNumbersChartOpensComplex

open AlgebraicNumbersChartOpensComplex in
theorem linearUnit : NumberFieldAlgebraicNumbersCondition := by
  intro K _ A B e g F F' a linear
  obtain ⟨φ, p, h⟩ := F.existsTorsionCondition F' linear
  refine ⟨fun s => ?_, fun unit fixed => ?_⟩
  · obtain ⟨a', l', h'⟩ := F.existsComplexTorsionCondition F' (distribSMulToAddMonoidHom_2 p s)
    exact ⟨a', l', (torsionIdentity h h' s).2 fun N m =>
      congrArg (s • φ ·) (inv_smul_smul s _).symm⟩
  obtain ⟨b, right, left⟩ := isUnit_iff_exists.1 unit
  have mul : ∀ x y : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ, x * y = 1 → x.map ((↑) : ℤ → ℝ) * y.map (↑) = 1 :=
    fun x y k =>
    (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans
      (k ▸ Matrix.map_one _ Int.cast_zero Int.cast_one)
  obtain ⟨ψ, q, k⟩ := F'.existsTorsionCondition F (a := b) (by
    rw [ComplexCondition_2, ← Matrix.mul_one (_ * F'.complex), ← mul a b right, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ F'.complex, ← show _ = _ from linear, ← Matrix.mul_assoc, mul b a left,
        Matrix.one_mul])
  have smul : ∀ (s : explicitBoundsDimCondition K) P, φ (s • P) = s • φ P := fun s P => by
    have := addNegEqZeroIsAlgebraicEq (distribSMulToAddMonoidHom_2 p s⁻¹) p fun P t => by
      obtain ⟨N, m, rfl⟩ := F.torsionEqP t
      change s⁻¹ • φ (s⁻¹⁻¹ • _) = φ _
      rw [inv_inv, ← (torsionIdentity h h s).1 (fixed s), inv_smul_smul]
    have : s⁻¹ • φ (s⁻¹⁻¹ • P) = φ P := DFunLike.congr_fun this P
    rw [← this, inv_inv, smul_inv_smul]
  have one := pIdentity_15 p q h k left
  have two := pIdentity_15 q p k h right
  have isRatInProof : ∀ (s : explicitBoundsDimCondition K) P, ψ (s • P) = s • ψ P :=
    fun s P => by rw [← two P, ← smul, one, one]
  obtain ⟨f, hf⟩ :=
    overSpecIdentity_5 (A := IsAlgClosedValuationPrimesCondition.grpProper A) (B := IsAlgClosedValuationPrimesCondition.grpProper B) (φ := φ) ⟨p, smul⟩
  obtain ⟨f', hf'⟩ :=
    overSpecIdentity_5 (A := IsAlgClosedValuationPrimesCondition.grpProper B) (B := IsAlgClosedValuationPrimesCondition.grpProper A) (φ := ψ) ⟨q, isRatInProof⟩
  refine ⟨⟨f, f', uEqV_10 (A := IsAlgClosedValuationPrimesCondition.grpProper A) (B := IsAlgClosedValuationPrimesCondition.grpProper A) fun P =>
    ?_,
    uEqV_10 (A := IsAlgClosedValuationPrimesCondition.grpProper B) (B := IsAlgClosedValuationPrimesCondition.grpProper B) fun P => ?_⟩, φ, hf,
      h⟩
  · rw [← Category.assoc, ← hf, ← hf', Category.comp_id]
    exact congrArg _ (one P)
  · rw [← Category.assoc, ← hf', ← hf, Category.comp_id]
    exact congrArg _ (two P)

end ExplicitAbelianVarieties

end

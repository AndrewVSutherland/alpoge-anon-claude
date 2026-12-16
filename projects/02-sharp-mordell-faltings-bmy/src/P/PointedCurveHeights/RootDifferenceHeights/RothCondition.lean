import P.PointedCurveHeights.RootDifferenceHeights.PrimeSum
import P.PointedCurveHeights.RootDifferenceHeights.ArithmeticAbelianHeightsCondition

noncomputable section

open NumberField Height Module Polynomial

namespace Arithmetic.MilnorWood.CoversAndRothBounds

def AlgebraMapLeadingCoeffCondition {R K : Type} [CommRing R] [Field K] [Algebra R K] (f : R[X]) {d : ℕ} (α : Fin d → K) : Prop :=
  f.map (algebraMap R K) = C (algebraMap R K f.leadingCoeff) * ∏ i, (X - C (α i))

def matrixIdentity_59 {K : Type} [Field K] {d : ℕ} (w : AbsoluteValue K ℝ) (α : Fin d → K) : ℝ :=
  ⨆ p : Fin d × Fin d, w (α p.1 - α p.2)

def aevalEqZero_3 {F : Type} (L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (S : Set (FinitePlace F)) : Set (FinitePlace L) :=
  {v | ∃ w ∈ S, v.maximalIdeal.asIdeal.under (𝓞 F) = w.maximalIdeal.asIdeal}

def CharZeroFaithfulSMulCondition : Prop := ∀ (R K : Type) [CommRing R] [Field K] [CharZero K] [Algebra R K] [FaithfulSMul R K]
  (f : R[X]) (d : ℕ) (α : Fin d → K), f ≠ 0 → AlgebraMapLeadingCoeffCondition f α → f.natDegree = d ∧ algebraMap R K f.discr =
    algebraMap R K f.leadingCoeff ^ (2 * d - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2

def NumberFieldLogHeightCondition_7 : Prop := ∀ (F E ι : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Finite ι] (x : ι → F), logHeight (algebraMap F E ∘ x) = finrank F E * logHeight x

def NumberFieldFinitePlaceCondition : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (S T : Set (FinitePlace F)),
    0 ≤ primeSum S ∧ (T.Finite → S ⊆ T → primeSum S ≤ primeSum T)) ∧
  (∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (y : Fin d → F), Function.Injective y → (finitePlace y).Finite) ∧
  (∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
    aevalEqZero_3 L (Set.univ : Set (FinitePlace F)) = Set.univ ∧ (∀ S : Set (FinitePlace F), S.Finite → (aevalEqZero_3 L S).Finite) ∧
    ∀ (w : FinitePlace F) (v : FinitePlace L), v ∈ aevalEqZero_3 L {w} → ∀ x : F,
      (v (algebraMap F L x) ≤ 1 ↔ w x ≤ 1) ∧ (v (algebraMap F L x) = 1 ↔ w x = 1)) ∧
  ∀ m : ℤ, m ≠ 0 → {w : FinitePlace ℚ | w m < 1}.Finite ∧ primeSum {w : FinitePlace ℚ | w m < 1} = Real.log (idealMembership m)

def NumberFieldIsGaloisCondition_22 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L] (S : Set (FinitePlace F)), S.Finite →
  (∀ w ∉ S, Algebra.IsUnramifiedIn (𝓞 L) w.maximalIdeal.asIdeal) →
    Real.log |(NumberField.discr L : ℝ)| + primeSum (aevalEqZero_3 L S) ≤
      finrank F L * (Real.log |(NumberField.discr F : ℝ)| + primeSum S) + finrank ℚ L * Real.log (finrank F L)

def NumberFieldInjectiveCondition_9 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (d : ℕ)
  (f : F[X]) (α : Fin d → L), f ≠ 0 → AlgebraMapLeadingCoeffCondition f α → Function.Injective α → {w | ¬ MvPolynomialSubtypeCondition f w}.Finite ∧
    ∀ w, MvPolynomialSubtypeCondition f w → ∃ a b : F, a ≠ 0 ∧ ∀ v ∈ aevalEqZero_3 L {w}, ∀ i, v ((α i - algebraMap F L b) / algebraMap F L a) ≤ 1 ∧
      ∀ j, i ≠ j → v ((α i - α j) / algebraMap F L a) = 1

def NumberFieldIsGaloisCondition_40 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L] (d : ℕ) (β : Fin d → L) (w : FinitePlace F), IntermediateField.adjoin F (Set.range β) = ⊤ →
  (∀ (σ : L ≃ₐ[F] L) i, σ (β i) ∈ Set.range β) →
  (∀ v ∈ aevalEqZero_3 L {w}, ∀ i, v (β i) ≤ 1 ∧ ∀ j, i ≠ j → v (β i - β j) = 1) →
    Algebra.IsUnramifiedIn (𝓞 L) w.maximalIdeal.asIdeal

def CharZeroAbsoluteValueCondition_10 : Prop := ∀ (K : Type) [Field K] [CharZero K] (w : AbsoluteValue K ℝ) (f : ℤ[X]) (d : ℕ) (α : Fin d → K),
  IsNonarchimedean w → 2 ≤ d → f ≠ 0 → AlgebraMapLeadingCoeffCondition f α →
    w f.discr ≤ matrixIdentity_59 w α ^ (d * (d - 1)) ∧ w f.discr ≤ (w f.leadingCoeff * matrixIdentity_59 w α) ^ 2 ∧
      ∀ l : ℕ, l.Prime → w l < 1 → w (d * f.leadingCoeff) = 1 → matrixIdentity_59 w α < 1 → w f.discr ≤ w l ^ (d - 1)

def NatDegreeDiscrCondition_10 : Prop := ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ (f : ℤ[X]) (N : ℕ) (q : ℚ), f.natDegree = d →
  f.discr ≠ 0 → 0 < N → q ≠ 0 → (∀ (K : Type) [Field K] [NumberField K] (α : Fin d → K) (w : FinitePlace K),
    AlgebraMapLeadingCoeffCondition f α → w (q : K) ≤ matrixIdentity_59 w.1 α ^ N) → ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ,
      ‖α - β‖ ≤ B * idealMembership (f.leadingCoeff * f.discr) ^ (1 + ε) * |(q : ℝ)| ^ (N : ℝ)⁻¹

def AddSubmonoidCoeffCondition : Prop :=
  (∀ m : ℤ, 1 ≤ idealMembership m ∧ (m ≠ 0 → idealMembership m ≤ |(m : ℝ)|) ∧ ∀ m' : ℤ, idealMembership (m * m') ≤ idealMembership m * idealMembership m') ∧
  ∀ d : ℕ, ∃ c ≥ (1 : ℝ), ∀ f : ℤ[X], f ≠ 0 → f.natDegree = d → 1 ≤ size f ∧ (∀ i, |(f.coeff i : ℝ)| ≤ size f) ∧
    |(f.discr : ℝ)| ≤ c * size f ^ (2 * d - 2) ∧ (∀ α ∈ f.rootSet ℂ, ‖α‖ ≤ c * size f) ∧
    (∀ α : Fin d → ℂ, AlgebraMapLeadingCoeffCondition f α → |(f.leadingCoeff : ℝ)| * ∏ i, max 1 ‖α i‖ ≤ c * size f) ∧
    ∀ x y : ℤ, |(MvPolynomial.eval ![x, y] (f.homogenize d) : ℝ)| ≤ c * size f * max |(x : ℝ)| |(y : ℝ)| ^ d

def NatDegreeIsCoprimeCondition : Prop := ∀ (f : ℤ[X]) (d : ℕ) (x y V : ℤ) (α : Fin d → ℂ), f.natDegree = d → AlgebraMapLeadingCoeffCondition f α → IsCoprime x y →
  V = MvPolynomial.eval ![x, y] (f.homogenize d) → V ≠ 0 → (V : ℂ) = f.leadingCoeff * ∏ i, (x - α i * y) ∧
    ∃ (g : ℤ[X]) (β : Fin d → ℂ), g.natDegree = d ∧ g.leadingCoeff = V ∧ g.discr = f.discr ∧
      (∀ i, β i ∈ g.rootSet ℂ) ∧ ∀ i j, β i - β j = (α i - α j) / ((x - α i * y) * (x - α j * y))

def MaxIoiCondition_2 : Prop := ∀ d : ℕ, 2 ≤ d → ∃ c ≥ (0 : ℝ), ∀ (α : Fin d → ℂ) (x y : ℂ), (∀ i, x - α i * y ≠ 0) → ∃ a b,
  max ‖x‖ ‖y‖ ^ (d - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ ≤ c * (∏ i, max 1 ‖α i‖) ^ (d - 2) *
    (∏ i, ‖x - α i * y‖) * ‖(α a - α b) / ((x - α a * y) * (x - α b * y))‖

def ValuationFilterCondition : Prop := ∀ d : ℕ, ∃ c ≥ (1 : ℝ), ∀ (G : MvPolynomial (Fin 2) ℤ) (L : ℝ), G.IsHomogeneous d →
  Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
    ∃ (f : ℤ[X]) (t : ℕ), t ≤ d ∧ f ≠ 0 ∧ f.natDegree = d ∧ f.discr ≠ 0 ∧ size f ≤ c * L ∧
      ∀ x y : ℤ, MvPolynomial.eval ![x, y - t * x] (f.homogenize d) = MvPolynomial.eval ![x, y] G

def AbelianHeightsPointsCondition : Prop := AbelianHeights.NumberFieldIsGaloisCondition_28 → NumberFieldFinitePlaceCondition → NumberFieldIsGaloisCondition_22
def PointsCondition_6 : Prop := CharZeroFaithfulSMulCondition → NumberFieldFinitePlaceCondition → NumberFieldInjectiveCondition_9
def PointsCondition_5 : Prop := NumberFieldLogHeightCondition_7 → NumberFieldFinitePlaceCondition → NumberFieldIsGaloisCondition_22 → NumberFieldInjectiveCondition_9 → NumberFieldIsGaloisCondition_40 → PointsImpl →
  NumberFieldFinrankCondition_112
def SubmoduleMatrixCoreCondition_3 : Prop := NumberFieldFinitePlaceCondition → PointsImpl → InjectiveUnivCondition
def RothConditionCondition : Prop := CharZeroFaithfulSMulCondition → CharZeroAbsoluteValueCondition_10
def RothCondition_3 : Prop := CharZeroFaithfulSMulCondition → NumberFieldFinitePlaceCondition → NumberFieldFinrankCondition_112 → NatDegreeDiscrCondition_10
def RothCondition_2 : Prop := CharZeroFaithfulSMulCondition → AddSubmonoidCoeffCondition
def RothUniformConditionCondition : Prop := CharZeroFaithfulSMulCondition → AddSubmonoidCoeffCondition → CharZeroAbsoluteValueCondition_10 → NatDegreeDiscrCondition_10 → NatDegreeDiscrCondition_4
def RothUniformConditionCondition_4 : Prop := AddSubmonoidCoeffCondition → NatDegreeDiscrCondition_4 → MonicNatDegreeCondition_6
def RothUniformConditionCondition_3 : Prop := CharZeroFaithfulSMulCondition → NatDegreeIsCoprimeCondition
def RothUniformConditionCondition_2 : Prop := AddSubmonoidCoeffCondition → NatDegreeIsCoprimeCondition → NatDegreeDiscrCondition_4 → RothImpl
def UniformConditionCondition_2 : Prop := CharZeroFaithfulSMulCondition → AddSubmonoidCoeffCondition → NatDegreeIsCoprimeCondition → MaxIoiCondition_2 → NatDegreeDiscrCondition_4 → NatDegreeDiscrCondition_2
def ArithmeticAllDegreesFormCondition_4 : Prop := CharZeroFaithfulSMulCondition → ValuationFilterCondition
def UniformCondition_2 : Prop := AddSubmonoidCoeffCondition → ValuationFilterCondition → NatDegreeDiscrCondition_2 → NatDegreeCoeffCondition_6

def RothCondition : Prop := NumberFieldFinrankCondition_112 ∧ InjectiveUnivCondition ∧ NatDegreeDiscrCondition_4 ∧ MonicNatDegreeCondition_6 ∧ RothImpl ∧ NatDegreeDiscrCondition_2 ∧ NatDegreeCoeffCondition_6

theorem rothCondition_4 (mvPolynomialNorm : AbelianHeights.NumberFieldIsGaloisCondition_28) (discr : CharZeroFaithfulSMulCondition) (ext : NumberFieldLogHeightCondition_7)
    (sumsImpl : NumberFieldFinitePlaceCondition) (elimInProof_3 : AbelianHeightsPointsCondition) (good : PointsCondition_6) (valuationIdentity_20 : NumberFieldIsGaloisCondition_40)
    (divisors : PointsCondition_5) (integers : SubmoduleMatrixCoreCondition_3) (loc : RothConditionCondition) (complex : RothCondition_3) (size : RothCondition_2)
    (generatorInProof_3 : RothUniformConditionCondition) (monic : RothUniformConditionCondition_4) (transform : RothUniformConditionCondition_3) (arithmeticInProof_148 : RothUniformConditionCondition_2) (generatorInProof_4 : MaxIoiCondition_2)
    (generatorInProof_5 : UniformConditionCondition_2) (mvPolynomialDvdAeval : ArithmeticAllDegreesFormCondition_4) (integralInProof_7 : UniformCondition_2) (points : PointsImpl) : RothCondition :=
  have hd := divisors ext sumsImpl (elimInProof_3 mvPolynomialNorm sumsImpl) (good discr sumsImpl) valuationIdentity_20 points
  have hs := size discr
  have hw := generatorInProof_3 discr hs (loc discr) (complex discr sumsImpl hd)
  have ht := generatorInProof_5 discr hs (transform discr) generatorInProof_4 hw
  ⟨hd, integers sumsImpl points, hw, monic hs hw, arithmeticInProof_148 hs (transform discr) hw, ht, integralInProof_7 hs (mvPolynomialDvdAeval discr) ht⟩

end Arithmetic.MilnorWood.CoversAndRothBounds

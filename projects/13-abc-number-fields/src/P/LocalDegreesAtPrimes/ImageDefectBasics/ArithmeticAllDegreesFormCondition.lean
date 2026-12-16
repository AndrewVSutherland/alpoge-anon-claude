import P.NumberFieldAbc.NumberFieldGaussianGeometry.NumberFieldBasisCondition
import P.GaussianGeometryMethod.LiftsAndGenerators.NumberFieldCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard

def ArithmeticAllDegreesFormCondition_28 (A : SubmoduleMaskElimMaskData) : Prop := RelMatrixSubMixedEmbeddingData A.B ∧ MatrixSubCondition_2 A.dg

def degLog (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (n : A.X q) {ι : Type} [Fintype ι]
    (S : A.M.Sub ι) : ℝ :=
  A.dg.deg S + Real.log q * A.B.grpOverPrimes q S n

def logFinrank_10 (F : Type) [Field F] [NumberField F] (m r : ℕ) : ℝ :=
  r * logFinrank_6 F + 2 * (lamBinEntropy m + m * (1 + Real.log (Module.finrank ℚ F)))

def ArithmeticAllDegreesFormCondition_45 {R : Type} [CommRing R] (ℓ : ℕ) (a b : R) : Prop :=
  ∃ (x y : R) (m : ℕ), ¬ ℓ ∣ m ∧ x * a + y * b = m

def ArithmeticAllDegreesFormCondition_72 {R : Type} [CommRing R] (ℓ : ℕ) (a u : R) : Prop := ∃ m : ℕ, ¬ ℓ ∣ m ∧ a ∣ m * u

def IsCoprimeMatrixCondition : Prop := ∀ (R : Type) [CommRing R] (s Q : R), IsCoprime s Q →
  ∃ t t' : ∀ e : ℕ, Matrix (Fin e) (Fin e) R, ∀ e, t' e * t e = 1 ∧ BinaryForms.monomialRow (s, Q) e =
      BinaryForms.monomialRow ((0 : R), (1 : R)) e * t e ∧
    t (e + 1) * BinaryForms.linearMulMatrix Q (-s) e = BinaryForms.linearMulMatrix (1 : R) 0 e * t e

def MatrixCondition_38 : Prop := ∀ (R : Type) [CommRing R] (s Q : R) (e : ℕ), ∃ r :
    Matrix (Fin e) (Fin (e + 1)) R,
  r * BinaryForms.linearMulMatrix Q (-s) e = Q ^ e • (1 : Matrix (Fin e) (Fin e) R) ∧ ∀ i j, r i j = 0 ∨ ∃ a < e,
      r i j = s ^ a * Q ^ (e - 1 - a)

def PrimesIntegralIdentityCondition_7 : Prop := ∀ (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R : ℕ),
    (A.natDegreeNeEval_2 q).integralIdentity n = 0 → A.RangeStepCondition y →
  BinaryForms.IsIntegerStepWithin y R → A.logInProof_2 q n y = -∑ j ∈ Finset.range (2 * R),
      degLog A q n (y.step ((R : ℝ) - j))

def PrimesIntegralIdentityCondition_6 : Prop := ∀ (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (q : Nat.Primes) (n : A.X q),
    (A.natDegreeNeEval_2 q).integralIdentity n = 0 →
  ∑ v, -A.logInProof_2 q n (E.z v) - 720 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR) ≤
      degLog A q n (E.sections (2 * E.sumR))

def PrimesSubCondition_22 : Prop := ∀ (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (n : A.X q) (s : A.idealMvPowerSeries) (Q e : ℕ)
    (S : A.M.Sub (Fin e)), ArithmeticAllDegreesFormCondition_28 A →
  A.B.MatrixCondition_4 q n → 0 < Q → IsCoprime s Q → house (s : A.F) ≤ Q → A.B.toGaussianGeometry.IsStepGenerated S →
  degLog A q n (S.map (mvPolynomialFractionRing (BinaryForms.linearMulMatrix (Q : A.idealMvPowerSeries) (-s) e)) : A.M.Sub (Fin (e + 1))) ≤
    degLog A q n S - FiniteMassSubmoduleSystem.rank S * Real.log Q + logFinrank_10 A.F (2 * e + 1) e

def PrimesSubCondition_21 : Prop := ∀ (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (n : A.X q) (s : A.idealMvPowerSeries) (Q j : ℕ)
    (S : A.M.Sub (Fin (j + 1)))
  (𝔓 : Finset Nat.Primes), ArithmeticAllDegreesFormCondition_28 A → A.B.MatrixCondition_4 q n → 0 < Q → IsCoprime s Q →
      house (s : A.F) ≤ Q →
  A.B.toGaussianGeometry.IsStepGenerated S → q ∉ 𝔓 → let t := BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) (j + 1)
  degLog A q n S - degLog A q n (S ⊓ SubmoduleSystem.Sub.comap (mvPolynomialFractionRing t) (⊥ : A.M.Sub Unit)) -
      degLog A q n (S.map (mvPolynomialFractionRing t) : A.M.Sub Unit) + ∑ ℓ ∈ 𝔓,
          Real.log ℓ * (A.B.relGrpOver_4 ℓ t S).toReal ≤
    j * Real.log Q * FiniteMassSubmoduleSystem.rank (S.map (mvPolynomialFractionRing t) : A.M.Sub Unit) + logFinrank_10 A.F (j + 2) 1

def subInProof_103 (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (a : A.idealMvPowerSeries) (Z : ℕ → A.M.Sub Unit) (r : ℕ) :
    (A.natDegreeNeEval_2 ℓ).T.toSubmoduleSystem.Sub Unit :=
  ((Finset.range r).sup fun i => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ i) (A.B.grpOver ℓ (Z i))) ⊔
    A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ r) (A.natDegreeNeEval_2 ℓ).T.o

def PrimesSubCondition_17 : Prop := ∀ (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (a : A.idealMvPowerSeries) (Z : ℕ → A.M.Sub Unit) (r : ℕ)
    (U : A.M.Sub Unit), a ≠ 0 →
  Monotone Z → ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim *
    ∑ i ∈ Finset.range r, max (FiniteMassSubmoduleSystem.rank U - FiniteMassSubmoduleSystem.rank (Z i)) 0) ≤
        (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ U) (subInProof_103 A ℓ a Z r)

def PrimesSubCondition_8 : Prop := ∀ (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (k : ℕ) (a : Fin k → A.idealMvPowerSeries)
    (Y : Fin k → (A.natDegreeNeEval_2 ℓ).T.toSubmoduleSystem.Sub Unit)
  (X : (A.natDegreeNeEval_2 ℓ).T.toSubmoduleSystem.Sub Unit) (U : A.M.Sub Unit), (Pairwise fun v w => ArithmeticAllDegreesFormCondition_45 ℓ (a v) (a w)) →
  (∀ v, A.B.op ℓ (Matrix.of fun _ _ : Unit => a v) (A.natDegreeNeEval_2 ℓ).T.o ≤ Y v ∧ X ≤ Y v) →
  ∑ v, (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ U) (Y v) ≤ (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ U) X

def PrimesStepCondition_2 : Prop := ∀ (A : SubmoduleMaskElimMaskData) {k R H N z} (C : A.MvPolynomialPolynomialConstBallData k R H N z) (ℓ : Nat.Primes)
    (s a : A.idealMvPowerSeries) (Q e : ℕ) (v : Fin k),
  ArithmeticAllDegreesFormCondition_72 ℓ a (s - N v * Q) → A.B.op ℓ (BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) e) (A.B.grpOver ℓ (C.E.sections e)) ≤
    subInProof_103 A ℓ a (fun i => (z v).step ((R : ℝ) - i)) (2 * R)

def NumberFieldPairwiseCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (k : ℕ) (u : Fin k → 𝓞 F) (X : ℝ),
    (∀ v, u v ≠ 0) → 0 ≤ X →
  (Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ X ∧
      (D : 𝓞 F) ∈ Ideal.span {u v, u w}) →
  ∃ (𝔓 : Finset Nat.Primes) (a : Nat.Primes → Fin k → 𝓞 F),
      (∀ ℓ ∈ 𝔓, ∃ v, ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ (u v)) ∧
    (∀ ℓ v, a ℓ v ≠ 0 ∧ ArithmeticAllDegreesFormCondition_72 ℓ (a ℓ v) (u v)) ∧
        (∀ ℓ : Nat.Primes, Pairwise fun v w => ArithmeticAllDegreesFormCondition_45 ℓ (a ℓ v) (a ℓ w)) ∧
    ∀ v, let x := ∑ ℓ ∈ 𝔓, Real.log ℓ * (padicValInt ℓ
               (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ F)
      normFinrank (u v) - k * X ≤ x ∧ x ≤ normFinrank (u v)

def RangeMaxCondition : Prop := ∀ (A : SubmoduleMaskElimMaskData) (y z : A.M.F) (R' R : ℕ), BinaryForms.IsIntegerStepWithin y R' →
    BinaryForms.IsIntegerStepWithin z R →
  (R' + y.firstMoment) * (R - z.firstMoment) - radius y.shiftByNegFirstMoment * radius z.shiftByNegFirstMoment ≤ ∑ j ∈ Finset.range (2 * R'),
      ∑ i ∈ Finset.range (2 * R),
    max (FiniteMassSubmoduleSystem.rank (y.step ((R' : ℝ) - j)) - FiniteMassSubmoduleSystem.rank (z.step ((R : ℝ) - i))) 0

def SubmoduleSystemSubCondition_3 : Prop := ∀ (A : SubmoduleMaskElimMaskData) {k R H N z} (C : A.MvPolynomialPolynomialConstBallData k R H N z) (s : A.idealMvPowerSeries) (Q : ℕ),
    (∀ v, s ≠ N v * Q) → 0 < Q →
  A.RangeStepCondition (arithmeticAllDegreesForm_2 C s Q) ∧ BinaryForms.IsIntegerStepWithin (arithmeticAllDegreesForm_2 C s Q) (k * R) ∧ (arithmeticAllDegreesForm_2 C s Q).firstMoment = ∑ v, (z v).firstMoment ∧
  (∀ j : ℕ, C.E.sections (j + 1) ⊓ SubmoduleSystem.Sub.comap (mvPolynomialFractionRing (BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) (j + 1)))
      (⊥ : A.M.Sub Unit) =
      (C.E.sections j).map (mvPolynomialFractionRing (BinaryForms.linearMulMatrix (Q : A.idealMvPowerSeries) (-s) j)) ∧
    (C.E.sections (j + 1)).map (mvPolynomialFractionRing (BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) (j + 1))) =
        (arithmeticAllDegreesForm_2 C s Q).step ((k * R : ℕ) - (j : ℝ))) ∧
  ∑ j ∈ Finset.range (2 * (k * R)), (FiniteMassSubmoduleSystem.rank (C.E.sections j) - j * FiniteMassSubmoduleSystem.rank
      ((arithmeticAllDegreesForm_2 C s Q).step ((k * R : ℕ) - (j : ℝ)))) =
    radius (arithmeticAllDegreesForm_2 C s Q) ^ 2 - (k * R : ℝ) ^ 2

def IsCoprimePrimesCondition : Prop := ∀ (A : SubmoduleMaskElimMaskData) {k R H N z} (C : A.MvPolynomialPolynomialConstBallData k R H N z) (s : A.idealMvPowerSeries) (Q : ℕ),
    ArithmeticAllDegreesFormCondition_28 A → (∀ v, s ≠ N v * Q) →
  0 < Q → IsCoprime s Q → ∃ (𝔓 : Finset Nat.Primes) (x : Fin k → ℝ),
    (∀ ℓ ∈ 𝔓, ∃ v, ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ (s - N v * Q)) ∧
    (∀ v, normFinrank (s - (N v : A.idealMvPowerSeries) * (Q : A.idealMvPowerSeries)) - k * Real.log (2 * H) ≤ x v ∧ x v ≤
        normFinrank (s - (N v : A.idealMvPowerSeries) * (Q : A.idealMvPowerSeries))) ∧
    ∑ v, x v * ((k * R + (arithmeticAllDegreesForm_2 C s Q).firstMoment) * (R - (z v).firstMoment) - radius (arithmeticAllDegreesForm_2 C s Q).shiftByNegFirstMoment * radius
        (z v).shiftByNegFirstMoment) ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓,
        Real.log ℓ * (A.B.relGrpOver_4 ℓ (BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) (j + 1)) (C.E.sections (j + 1))).toReal

def PrimesBelowCondition_2 : Prop := ∀ (A : SubmoduleMaskElimMaskData) {k R H N z} (C : A.MvPolynomialPolynomialConstBallData k R H N z),
    ∃ (f : A.PrImpl → ℝ) (g : Nat.Primes → ℝ),
  A.BelowInProof f g ∧ PrimePadicValNatCondition g (2 * (k * R) * (∑ v, A.D (z v) + logInProof_6 2000 k R H)) ∧
  ∀ (P : A.PrImpl) (s : A.idealMvPowerSeries) (Q : ℕ) (σ : WittVectorSubfieldCarrier P.1), 2 * H < (P.1 : ℕ) → IsUnit (Q : WittVectorSubfieldCarrier P.1) →
      Q * σ = P.2 s →
    (∀ v, IsUnit (σ - (N v : WittVectorSubfieldCarrier P.1))) → dist (A.resInProof P (arithmeticAllDegreesForm_2 C s Q))
      (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1)) (fun v => A.resInProof P (z v)) (onePointSubfield_2 σ)) ^ 2 ≤
               4 * (k * R) * f P

def MatrixConditionCondition_9 : Prop := IsCoprimeMatrixCondition → MatrixCondition_38 → PrimesSubCondition_22
def ArithmeticAllDegreesFormCondition_73 : Prop := IsCoprimeMatrixCondition → PrimesSubCondition_21
def ArithmeticAllDegreesFormCondition_74 : Prop := PrimesSubCondition_17 → PrimesSubCondition_8 → PrimesStepCondition_2 → NumberFieldPairwiseCondition →
    RangeMaxCondition → SubmoduleSystemSubCondition_3 →
  IsCoprimePrimesCondition
def ArithmeticAllDegreesFormCondition_65 : Prop := PrimesIntegralIdentityCondition_7 → PrimesIntegralIdentityCondition_6 → PrimesSubCondition_22 → PrimesSubCondition_21 →
    SubmoduleSystemSubCondition_3 →
  IsCoprimePrimesCondition → PrimesBelowCondition_2 → ∀ A : SubmoduleMaskElimMaskData, ArithmeticAllDegreesFormCondition_28 A → FinSupportMonomialMvPolynomialData A 2000

theorem frobBGt (h : NumberFieldCondition_23) (bGt : ∀ A : SubmoduleMaskElimMaskData, ArithmeticAllDegreesFormCondition_28 A → FinSupportMonomialMvPolynomialData A 2000) :
    NumberFieldCondition_14 :=
  fun A₀ d₀ F _ _ frob =>
    let ⟨B, dg, h₁, h₂⟩ := h A₀ d₀ F frob
    ⟨B, dg, bGt _ ⟨h₁, h₂⟩⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

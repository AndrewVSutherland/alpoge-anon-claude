import P.DiophantineApplications.PolynomialValueRadicals.Frame
import P.DiophantineApplications.FourTermFunctionFields.ArithmeticCondition

noncomputable section
namespace Arithmetic.LevelSeven.Field
open Classical MvPolynomial Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven.ExplicitInequalitiesImpl IntermediateField NumberField Height Module
open IsDedekindDomain TwoAdicEighthPowers

section SectionsConesFramesSeparatesData
def NumberFieldExceptionalCondition (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F),
    (∃ H : MvPolynomial (Fin n) ℤ, H ≠ 0 ∧ Bounded (e g) H ∧ aeval x H = 0) ∨
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)
def ht {F : Type} [Field F] [NumberField F] (x : F) : ℝ := logHeight₁ x / finrank ℚ F
def count {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F) → Prop) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : P v), Real.log (Ideal.absNorm v.asIdeal)
def CastRingHomSeparableCondition_4 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable → ∀ H d n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F,
      Polynomial.aeval x (f.map (Int.castRingHom ℚ)) ≠ 0 →
      (((f.map (Int.castRingHom ℚ)).natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * ht x ≤
        (count fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨
          v.valuation F (Polynomial.aeval x (f.map (Int.castRingHom ℚ))) < 1) / finrank ℚ F +
        (A f.natDegree H d n : ℝ) * (1 + Real.log |(discr F : ℝ)|)
def NumberFieldFinrankCondition_254 : Prop := ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (i : F →+* M) (x : F),
  ht (i x) = ht x
def PlaceValuationSubringCondition (G : ℕ → ℕ) : Prop := ∀ (m : ℕ) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E],
  finrank ℚ F * finrank ℚ E ≤ m → ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : F →+* M) (_ : E →+* M),
    NumberFieldFinrankCondition_76 m (G m * (1 + Real.log |(discr F : ℝ)| + Real.log |(discr E : ℝ)|)) M
end SectionsConesFramesSeparatesData

def countHeightOneSpectrum {F : Type} [Field F] [NumberField F] (s : Fin 4 → F) : ℝ := count fun v : HeightOneSpectrum (𝓞 F) =>
  ∃ i j, (∀ k, v.valuation F (s k) ≤ v.valuation F (s j)) ∧ v.valuation F (s i / s j) < 1 ∧
    WithZero.exp (-7 : ℤ) < v.valuation F (s i / s j)
def bound (k n d : ℕ) (G G' : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ :=
  5 * k + d * (2 * boundRangeBound_2 n * ((Finset.range (6 * n ^ 2 + 1) ×ˢ Finset.range (d * boundRangeBound G n + 1)).sup fun p =>
    A p.1 (oneLeMulOfOneLeOfOneLe_3 n) p.2 (2 * boundRangeBound_2 n)) * (1 + G' (d * boundRangeBound G n) * (1 + boundRangeBound G n)) + (boundRangeBound G n + boundRange n) ^ 7)
def ArithmeticCondition_3 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (G G' : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), IsNondegenerateZeroSum s →
    (BoxCondition_2 fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨ logHeight s ≤ (2 * boundRangeBound_2 ((e 3 + 3) ^ 3) : ℕ) * countHeightOneSpectrum s +
      bound (C 3 (finrank ℚ F)) ((e 3 + 3) ^ 3) (finrank ℚ F) G G' A * (1 + Real.log |(discr F : ℝ)|)

section
variable (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) {k : Type} [Field k]
structure Frame (s : Fin 4 → k) (b x y : k) : Prop where
  size : Bounded n Ψ ∧ ∀ i j, (c i j).natAbs ≤ 2 ^ n
  vanishingIdealEqIdeal : Irreducible (map (Int.castRingHom ℚ) Ψ)
  inf : (top Ψ).natDegree = Ψ.totalDegree ∧ (top Ψ).Separable ∧ ∀ i, IsCoprime (top Ψ) (natDegreeNeEval c 0 1 Polynomial.X i)
  sum : ∀ j, ∑ i, c i j = 0
  gEqInl : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = natDegreeNeEval c z x y
  point : IsNondegenerateZeroSum s ∧ (∀ i, s i = b * natDegreeNeEval c 1 x y i) ∧ aeval ![x, y] Ψ = 0
def MatrixDerivationCondition : Prop := (f.map (Int.castRingHom ℚ)).Separable ∧ f.natDegree ≤ 6 * n ^ 2 ∧ ∀ i, |f.coeff i| ≤ oneLeMulOfOneLeOfOneLe_3 n
variable (Φ : MvPolynomial (Fin 2) k) (Q : k → Prop)
def ElimCondition_2 : Prop := ∀ x y : k, eval ![x, y] Φ = 0 → (eval ![x, y] (pderiv 1 Φ) = 0 ∨ ∃ i, natDegreeNeEval c 1 x y i = 0) →
  Polynomial.aeval x f = 0
structure CardSubmoduleCondition_3 (L : Type) [Field L] [Algebra k L] (x y : L) : Prop where
  vanishingIdealEqIdeal : Irreducible Φ ∧ Φ.totalDegree ≤ n
  inf : ∀ t : Polynomial k, t = aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) →
    t.natDegree = Φ.totalDegree ∧ t.Separable ∧ ∀ i, IsCoprime t (natDegreeNeEval c 0 1 Polynomial.X i)
  gEqInl : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = natDegreeNeEval c z x y
  cover : MatrixDerivationCondition n f ∧ ElimCondition_2 c f Φ
  field : IsCurveFunctionField k L ∧ Transcendental k x ∧ k⟮x, y⟯ = ⊤ ∧ aeval ![x, y] Φ = 0 ∧ IsNondegenerateZeroSum (natDegreeNeEval c 1 x y)
def FormsNcardCondition {L : Type} [Field L] [Algebra k L] (x y : L) : Prop := ∃ (T : Finset (Valuation L Γ))
  (cl : _ → Fin 4 × Fin 7), (∀ v, v ∈ T ↔ PlaceImpl k v ∧ (∃ t, primrecSucc (v t) = 1) ∧ v (Polynomial.aeval x f) < 1) ∧
  (∀ v ∈ T, (cl v).2 = 0 ∨ primrecSucc (v (natDegreeNeEval c 1 x y (cl v).1)) = (cl v).2) ∧
  ∑ v ∈ T, 84 / finInf (cl v).2 + 168 * Φ.totalDegree < 84 * Φ.totalDegree * f.natDegree
def sumsTailGt (P : MvPolynomial (Fin 2) k) : Prop := SubringLamCondition n k Q P ∧ ∃ r : Fin n → Polynomial k,
  (∀ j, SubringLamCondition n k Q (Polynomial.aeval (X 0) (r j))) ∧
    Φ ∣ P ^ n + ∑ j, Polynomial.aeval (X 0) (r j) * P ^ (j : ℕ) * (up f k ^ (2 * n ^ 2)) ^ (n - j)
def MonicCondition : Prop := ∃ (π g h A U : MvPolynomial (Fin 2) k) (r : Polynomial k)
    (E : Fin 4 → Fin 7 → Fin 7 → MvPolynomial (Fin 2) k),
  let F := up f k; let φ := F ^ (2 * n ^ 2); let Z := fun P => Φ ∣ P
  (∀ P ∈ [π, g, h], sumsTailGt n f Φ Q P) ∧ (∀ i a j, sumsTailGt n f Φ Q (E i a j)) ∧ SubringLamCondition n k Q A ∧ SubringLamCondition n k Q U ∧
  A.totalDegree + 2 * boundRangeBound_2 n < boundRangeBound_2 n * f.natDegree ∧ r.Monic ∧ SubringLamCondition n k Q (Polynomial.aeval (X 0) r) ∧
  Z (U * A - Polynomial.aeval (X 0) r) ∧ Z (π ^ n - F * g * φ ^ (n - 1)) ∧ Z (∑ i, ∑ a, E i a 0 - φ - F * h) ∧
  ∀ i a, (a ≠ 0 → Z (E i a 0 * natDegreeNeEval c 1 (X 0) (X 1) i * φ - π * E i a 1 - F * E i a 2 * φ) ∧
      Z (E i a 0 * π ^ (a : ℕ) - (natDegreeNeEval c 1 (X 0) (X 1) i * E i a 3 + F ^ 7 * E i a 4) * φ ^ (a : ℕ))) ∧
    Z ((E i a 0 * A - F ^ boundRangeBound_2 n * E i a 6) * φ ^ (boundRangeBound_2 n / finInf a) - π ^ (boundRangeBound_2 n / finInf a) * E i a 5)
def MvPolynomialCastRingHomCondition_3 (P : MvPolynomial (Fin 2) k → Prop) : Prop := ∃ r ≤ n, ∃ Φ : Fin r → MvPolynomial (Fin 2) k,
  ∏ j, Φ j = map (Int.castRingHom k) Ψ ∧ ∀ j, P (Φ j)
end

def TagMatrixIccData (P : ∀ {F : Type} [Field F] [NumberField F], ℕ → MvPolynomial (Fin 2) ℤ → (Fin 4 → Fin 3 → ℤ) →
    (Fin 4 → F) → F → F → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] n Ψ c (s : Fin 4 → F) b x y, Frame n Ψ c s b x y → P n Ψ c s x y

def subalgebraMvPolynomial : Prop := ∀ e C, NumberFieldExceptionalCondition e C → ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), IsNondegenerateZeroSum s →
  (∃ H : MvPolynomial (Fin 2) ℤ, H ≠ 0 ∧ Bounded (e 3) H ∧ aeval ![s 1 / s 0, s 2 / s 0] H = 0) ∨
    logHeight s ≤ 5 * countHeightOneSpectrum s + 5 * C 3 (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) + finrank ℚ F * 20
def ValuationFilterCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] m (H : MvPolynomial (Fin 2) ℤ) (s : Fin 4 → F), H ≠ 0 →
  Bounded m H → aeval ![s 1 / s 0, s 2 / s 0] H = 0 → IsNondegenerateZeroSum s → ∃ Ψ c b x y, Frame ((m + 3) ^ 3) Ψ c s b x y
def AnalyticOnNhdSubfieldCondition : Prop := TagMatrixIccData fun n Ψ c _ _ _ => ∃ f, MatrixDerivationCondition n f ∧ ElimCondition_2 c f (map (Int.castRingHom ℂ) Ψ)
def ArithmeticCondition : Prop := TagMatrixIccData fun n Ψ c _ _ _ => ∀ f, MatrixDerivationCondition n f → ElimCondition_2 c f (map (Int.castRingHom ℂ) Ψ) →
  MvPolynomialCastRingHomCondition_3 n Ψ fun Φ : MvPolynomial (Fin 2) ℂ => ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L) (x y : L), CardSubmoduleCondition_3 n c f Φ L x y
def CountImpl : Prop := ∀ n c f (Φ : MvPolynomial (Fin 2) ℂ) (L : Type) [Field L] [Algebra ℂ L] (x y : L),
  CardSubmoduleCondition_3 n c f Φ L x y → FormsNcardCondition c f Φ x y ∨ BoxCondition_2 fun i => algebraMap L (AlgebraicClosure L) (natDegreeNeEval c 1 x y i)
def CharZeroIsAlgClosedCondition_9 : Prop := ∀ n c f (Φ : MvPolynomial (Fin 2) ℂ) (L : Type) [Field L] [Algebra ℂ L] (x y : L),
  CardSubmoduleCondition_3 n c f Φ L x y → FormsNcardCondition c f Φ x y → MonicCondition n c f Φ fun _ => True
def ArithmeticActionCondition : Prop := TagMatrixIccData fun {F} _ _ _ Ψ c s _ _ => ∀ (L : Type) [Field L] [CharZero L] (x y : L),
  Transcendental ℚ x → aeval ![x, y] Ψ = 0 → BoxCondition_2 (natDegreeNeEval c 1 x y) → BoxCondition_2 fun i => algebraMap F (AlgebraicClosure F) (s i)
def ConeConeCondition : Prop := TagMatrixIccData fun n Ψ c _ _ _ => ∀ G f, MvPolynomialCardCondition_15 G → MatrixDerivationCondition n f →
  (MvPolynomialCastRingHomCondition_3 n Ψ fun Φ : MvPolynomial (Fin 2) ℂ => MonicCondition n c f Φ fun _ => True) →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E), NumberFieldFinrankCondition_76 (boundRangeBound G n) (boundRangeBound G n) E ∧
    MvPolynomialCastRingHomCondition_3 n Ψ fun Φ : MvPolynomial (Fin 2) E => MonicCondition n c f Φ fun q => logHeight₁ q ≤ boundRangeBound G n
def SupportMonomialCondition : Prop := ∀ n c f (E M : Type) [Field E] [Field M] (i : E →+* M) Φ (Q : E → Prop) (Q' : M → Prop),
  (∀ q, Q q → Q' (i q)) → MonicCondition n c f Φ Q → MonicCondition n c f (map i Φ) Q'
def NumberFieldFinrankCondition_268 : Prop := ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (i : F →+* M) (s : Fin 4 → F),
  (∀ k, s k ≠ 0) → countHeightOneSpectrum (i ∘ s) / finrank ℚ M ≤ countHeightOneSpectrum s / finrank ℚ F
def RangeBoundTopCondition_2 : Prop := TagMatrixIccData fun {F} _ _ n _ c s x y => ∀ (J : ℕ) f Φ, MatrixDerivationCondition n f → eval ![x, y] Φ = 0 →
  (MonicCondition n c f Φ fun q => ht q ≤ J) → Polynomial.aeval x f ≠ 0 → ht x ≤ (J + boundRange n) ^ 3 ∨
    boundRangeBound_2 n * (count fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨
        v.valuation F (Polynomial.aeval x f) < 1) / finrank ℚ F + (boundRangeBound_2 n + 1) * ht x ≤
      boundRangeBound_2 n * countHeightOneSpectrum s / finrank ℚ F + (J + boundRange n) ^ 6 + boundRangeBound_2 n * f.natDegree * ht x
def DepMatrixCondition : Prop := TagMatrixIccData fun {F} _ _ n _ _ s x _ => logHeight s ≤ logHeight₁ x + finrank ℚ F * (3 * n + 2) ∧
  ∀ f, MatrixDerivationCondition n f → Polynomial.aeval x f = 0 → ht x ≤ boundRange n

def LiftCountCondition : Prop := NumberFieldFinrankCondition_16 → BinaryPolynomialNatDegreeCondition → FourTermFunctionFields.GenusTranscendentalCondition → CountImpl
def CountCondition_4 : Prop := ∀ e C G G' A, NumberFieldExceptionalCondition e C → CastRingHomSeparableCondition_4 A → MvPolynomialCardCondition_15 G → PlaceValuationSubringCondition G' → NumberFieldFinrankCondition_254 → subalgebraMvPolynomial → ValuationFilterCondition →
  AnalyticOnNhdSubfieldCondition → ArithmeticCondition → CountImpl → CharZeroIsAlgClosedCondition_9 → ArithmeticActionCondition → ConeConeCondition → SupportMonomialCondition → NumberFieldFinrankCondition_268 → RangeBoundTopCondition_2 → DepMatrixCondition → ArithmeticCondition_3 e C G G' A

end Arithmetic.LevelSeven.Field

import P.DiophantineApplications.FourTermFunctionFields.OddGcd

noncomputable section
namespace Arithmetic.LevelSeven.ExplicitInequalitiesImpl
open Classical MvPolynomial Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField NumberField Height Module

section SectionsConesFramesSeparatesData
def Bounded (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g
def UnivGcdCondition_2 (e K : ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ a : Fin (n + 1) → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ Bounded (e g) H ∧ eval (Fin.init a) H = 0) ∨
      ∀ i, |(a i : ℝ)| ≤ K g * (naturalRadical (∏ j, a j).natAbs : ℝ) ^ (1 + 1 / (g + 1) : ℝ)
def CastRingHomSeparableCondition_3 (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → b * rangeNatDegree f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (K f.natDegree H n : ℝ) * (naturalRadical (b * rangeNatDegree f a b).natAbs : ℝ)
def SizedImpl (g : ℕ) (h : ℝ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ (∑ a ∈ P.support, |(P.coeff a : ℝ)|) ≤ Real.exp h
def AevalCondition_5 {σ Ω : Type} [CommRing Ω] (I : Set (MvPolynomial σ ℤ)) (u : σ → Ω) : Prop :=
  ∀ f ∈ I, MvPolynomial.aeval u f = 0
def NumberFieldFinrankCondition_76 (n : ℕ) (J : ℝ) (F : Type) [Field F] [NumberField F] : Prop :=
  finrank ℚ F ≤ n ∧ Real.log |(discr F : ℝ)| ≤ J
def MvPolynomialCardCondition_15 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (h : ℝ) (σ : Type) [Fintype σ] (I : Set (MvPolynomial σ ℤ)),
  Fintype.card σ ≤ g → 0 ≤ h → (∀ f ∈ I, SizedImpl g h f) → (∃ u : σ → AlgebraicClosure ℚ, AevalCondition_5 I u) →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (u : σ → F), NumberFieldFinrankCondition_76 (G g) (G g * (1 + h)) F ∧ AevalCondition_5 I u ∧
      ∀ i, logHeight₁ (u i) ≤ G g * (1 + h)
end SectionsConesFramesSeparatesData

def tendstoGtCompletion_2 (s : Fin 4 → ℤ) : ℕ :=
  ((∏ i, s i).natAbs.primeFactors.filter fun l : ℕ => ∃ i, (l : ℤ) ∣ s i ∧ ¬ (l : ℤ) ^ 7 ∣ s i).prod id
def boundRangeBound_2 (n : ℕ) : ℕ := 84 * (n ^ 2 + n + 1)
def boundRange (n : ℕ) : ℕ := (9 * n) ^ 7
def oneLeMulOfOneLeOfOneLe_3 (n : ℕ) : ℕ := 2 ^ (5 * n + 5) ^ 2
def boundRangeBound (G : ℕ → ℕ) (n : ℕ) : ℕ := G (boundRange n ^ 4) * (1 + boundRange n ^ 4)
def bound (k n : ℕ) (G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  (k + 2 + (Finset.range (6 * n ^ 2 + 1)).sup fun d => ρ d (oneLeMulOfOneLeOfOneLe_3 n) (2 * boundRangeBound_2 n)) ^ (4 * boundRangeBound_2 n) * 2 ^ (boundRangeBound G n + boundRange n) ^ 7
def ArithmeticCondition_3 (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ s : Fin 4 → ℤ, IsNondegenerateZeroSum s → Finset.univ.gcd s = 1 →
  Odd (tendstoGtCompletion_2 s) → ∀ i, (s i).natAbs ≤ bound (K 3) ((e 3 + 3) ^ 3) G ρ * tendstoGtCompletion_2 s ^ (2 * boundRangeBound_2 ((e 3 + 3) ^ 3))

def OddUnivCondition_2 (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (c x : Fin 4 → ℤ) (k : Fin 4 → ℕ), (∀ i, Odd (c i)) →
  (∀ i, 7 ≤ k i) → IsNondegenerateZeroSum (fun i => c i * x i ^ k i) → Finset.univ.gcd x = 1 → ∀ i, (x i ^ k i).natAbs ≤
    bound (K 3) ((e 3 + 3) ^ 3) G ρ * (∏ i, c i).natAbs ^ (2 * boundRangeBound_2 ((e 3 + 3) ^ 3) + 1)
def ArithmeticConditionCondition_124 : Prop := ∀ e K G ρ, ArithmeticCondition_3 e K G ρ → OddUnivCondition_2 e K G ρ

variable (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
def natDegreeNeEval {R : Type} [CommRing R] (z x y : R) (i : Fin 4) : R := c i 0 * z + c i 1 * x + c i 2 * y
def top : Polynomial ℚ := aeval ![1, Polynomial.X] (homogeneousComponent Ψ.totalDegree Ψ)
structure Frame (s : Fin 4 → ℤ) (a b d : ℤ) : Prop where
  size : Bounded n Ψ ∧ ∀ i j, (c i j).natAbs ≤ 2 ^ n
  vanishingIdealEqIdeal : Irreducible (map (Int.castRingHom ℚ) Ψ)
  inf : (top Ψ).natDegree = Ψ.totalDegree ∧ (top Ψ).Separable ∧ ∀ i, IsCoprime (top Ψ) (natDegreeNeEval c 0 1 Polynomial.X i)
  sum : ∀ j, ∑ i, c i j = 0
  gEqInl : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = natDegreeNeEval c z x y
  point : IsNondegenerateZeroSum s ∧ Finset.univ.gcd s = 1 ∧ s = natDegreeNeEval c b a d ∧ b ≠ 0 ∧ aeval ![(a / b : ℚ), d / b] Ψ = 0
def ElimCondition_2 : Prop := (f.map (Int.castRingHom ℚ)).Separable ∧ f.natDegree ≤ 6 * n ^ 2 ∧ (∀ i, |f.coeff i| ≤ oneLeMulOfOneLeOfOneLe_3 n) ∧
  ∀ x y : AlgebraicClosure ℚ, aeval ![x, y] Ψ = 0 → (aeval ![x, y] (pderiv 1 Ψ) = 0 ∨ ∃ i, natDegreeNeEval c 1 x y i = 0) →
    Polynomial.aeval x f = 0
def CellData (a b d : ℤ) (L : Type) [Field L] [Algebra ℚ L] (x y : L) : Prop := IsCurveFunctionField ℚ L ∧ Transcendental ℚ x ∧
  ℚ⟮x, y⟯ = ⊤ ∧ aeval ![x, y] Ψ = 0 ∧ ∃ O ∈ pointsImpl ℚ L, ∃ E : Derivation ℚ L L, E x = 1 ∧ (∀ g ∈ O, E g ∈ O) ∧
    O.valuation (x - algebraMap ℚ L (a / b)) < 1 ∧ O.valuation (y - algebraMap ℚ L (d / b)) < 1
def finInf (a : Fin 7) : ℕ := if a = 0 then 1 else (6 + (a : ℕ)) / a
def FormsNcardCondition {L : Type} [Field L] [Algebra ℚ L] (x y : L) : Prop := ∃ (T : Finset (Valuation L Γ)) (dg : _ → ℕ)
  (cl : _ → Fin 4 × Fin 7), (∀ v, v ∈ T ↔ PlaceImpl ℚ v ∧ (∃ t, primrecSucc (v t) = 1) ∧ v (Polynomial.aeval x f) < 1) ∧
  (∀ v ∈ T, ((cl v).2 = 0 ∨ primrecSucc (v (natDegreeNeEval c 1 x y (cl v).1)) = (cl v).2) ∧ ∀ g : Fin (dg v + 1) → L, (∀ j, v (g j) ≤ 1) →
    ∃ q : Fin (dg v + 1) → ℚ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1) ∧
  ∑ v ∈ T, dg v * (84 / finInf (cl v).2) + 168 * Ψ.totalDegree < 84 * Ψ.totalDegree * f.natDegree

section
variable (k : Type) [Field k] (Q : k → Prop)
def up : MvPolynomial (Fin 2) k := Polynomial.aeval (X 0) f
def SubringLamCondition (P : MvPolynomial (Fin 2) k) : Prop := P.totalDegree ≤ boundRange n ∧ ∀ m, Q (P.coeff m)
def sumsTailGt (P : MvPolynomial (Fin 2) k) : Prop := SubringLamCondition n k Q P ∧ ∃ r : Fin n → Polynomial k,
  (∀ j, SubringLamCondition n k Q (Polynomial.aeval (X 0) (r j))) ∧ map (Int.castRingHom k) Ψ ∣
    P ^ n + ∑ j, Polynomial.aeval (X 0) (r j) * P ^ (j : ℕ) * (up f k ^ (2 * n ^ 2)) ^ (n - j)
def MonicCondition : Prop := ∃ (π g h A U : MvPolynomial (Fin 2) k) (r : Polynomial k)
    (E : Fin 4 → Fin 7 → Fin 7 → MvPolynomial (Fin 2) k),
  let F := up f k; let φ := F ^ (2 * n ^ 2); let Z := fun P => map (Int.castRingHom k) Ψ ∣ P
  (∀ P ∈ [π, g, h], sumsTailGt n Ψ f k Q P) ∧ (∀ i a j, sumsTailGt n Ψ f k Q (E i a j)) ∧ SubringLamCondition n k Q A ∧ SubringLamCondition n k Q U ∧
  A.totalDegree + 2 * boundRangeBound_2 n < boundRangeBound_2 n * f.natDegree ∧ r.Monic ∧ SubringLamCondition n k Q (Polynomial.aeval (X 0) r) ∧
  Z (U * A - Polynomial.aeval (X 0) r) ∧ Z (π ^ n - F * g * φ ^ (n - 1)) ∧ Z (∑ i, ∑ a, E i a 0 - φ - F * h) ∧
  ∀ i a, (a ≠ 0 → Z (E i a 0 * natDegreeNeEval c 1 (X 0) (X 1) i * φ - π * E i a 1 - F * E i a 2 * φ) ∧
      Z (E i a 0 * π ^ (a : ℕ) - (natDegreeNeEval c 1 (X 0) (X 1) i * E i a 3 + F ^ 7 * E i a 4) * φ ^ (a : ℕ))) ∧
    Z ((E i a 0 * A - F ^ boundRangeBound_2 n * E i a 6) * φ ^ (boundRangeBound_2 n / finInf a) - π ^ (boundRangeBound_2 n / finInf a) * E i a 5)
end

def ValuationFilterCondition : Prop := ∀ m k (H : MvPolynomial (Fin 3) ℤ) (s : Fin 4 → ℤ), H ≠ 0 → H.IsHomogeneous k → Bounded m H →
  eval (Fin.init s) H = 0 → IsNondegenerateZeroSum s → Finset.univ.gcd s = 1 →
  ∃ Ψ c a b d, Frame ((m + 3) ^ 3) Ψ c s a b d
def AnalyticOnNhdSubfieldCondition : Prop := ∀ n Ψ c s a b d, Frame n Ψ c s a b d → ∃ f, ElimCondition_2 n Ψ c f
def SmoothImpl : Prop := ∀ n Ψ c f s a b d, Frame n Ψ c s a b d → ElimCondition_2 n Ψ c f → rangeNatDegree f a b ≠ 0 →
  ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (x y : L), CellData Ψ a b d L x y
def PolynomialFrameCondition : Prop := ∀ n Ψ c s a b d (L : Type) [Field L] [Algebra ℚ L] (x y t z : L) (p : Polynomial ℚ),
  Frame n Ψ c s a b d → Odd (tendstoGtCompletion_2 s) → CellData Ψ a b d L x y → Squarefree p → p.natDegree = 3 → TranscendentalAevalCondition p t z →
  ¬ LowStepFtopData (natDegreeNeEval c 1 x y) fun _ => {e | e = 0 ∨ 7 ≤ e}
def CountImpl : Prop := ∀ n Ψ c f s a b d (L : Type) [Field L] [Algebra ℚ L] (x y : L), Frame n Ψ c s a b d →
  Odd (tendstoGtCompletion_2 s) → ElimCondition_2 n Ψ c f → CellData Ψ a b d L x y → FormsNcardCondition Ψ c f x y
def CharZeroIsAlgClosedCondition_9 : Prop := ∀ n Ψ c f s a b d (L : Type) [Field L] [Algebra ℚ L] (x y : L), Frame n Ψ c s a b d →
  ElimCondition_2 n Ψ c f → CellData Ψ a b d L x y → FormsNcardCondition Ψ c f x y → MonicCondition n Ψ c f ℚ fun _ => True
def ConeConeCondition : Prop := ∀ G n Ψ c f s a b d, MvPolynomialCardCondition_15 G → Frame n Ψ c s a b d → ElimCondition_2 n Ψ c f →
  (MonicCondition n Ψ c f ℚ fun _ => True) → ∃ (F : Type) (_ : Field F) (_ : NumberField F),
    NumberFieldFinrankCondition_76 (boundRangeBound G n) (boundRangeBound G n) F ∧ MonicCondition n Ψ c f F fun q => logHeight₁ q ≤ boundRangeBound G n
def RangeBoundTopCondition_2 : Prop := ∀ n (J : ℕ) Ψ c f s a b d (F : Type) [Field F] [NumberField F] (g a' b' : ℤ),
  Frame n Ψ c s a b d → ElimCondition_2 n Ψ c f → NumberFieldFinrankCondition_76 J J F → (MonicCondition n Ψ c f F fun q => logHeight₁ q ≤ J) →
  a = g * a' → b = g * b' → IsCoprime a' b' → rangeNatDegree f a' b' ≠ 0 →
  max a'.natAbs b'.natAbs ≤ 2 ^ (J + boundRange n) ^ 3 ∨
    naturalRadical (rangeNatDegree f a' b').natAbs ^ boundRangeBound_2 n * max a'.natAbs b'.natAbs ^ (2 * boundRangeBound_2 n + 1) ≤
      tendstoGtCompletion_2 s ^ boundRangeBound_2 n * 2 ^ (J + boundRange n) ^ 6 * max a'.natAbs b'.natAbs ^ (boundRangeBound_2 n * f.natDegree)
def DepMatrixCondition : Prop := ∀ n Ψ c s a b d (g a' b' : ℤ), Frame n Ψ c s a b d → a = g * a' → b = g * b' →
  ∀ i, (s i).natAbs ≤ 2 ^ (3 * n + 2) * max a'.natAbs b'.natAbs

def CountCountConditionCondition : Prop := BaseConditionCondition → SubmonoidEndBaseConditionCondition → SubmonoidEndBaseConditionCondition_3 → PolynomialFrameCondition
def LiftCountCondition : Prop := NumberFieldFinrankCondition_16 → BinaryPolynomialNatDegreeCondition → PolynomialFrameCondition → CountImpl
def CountCondition_4 : Prop := ∀ e K G ρ, UnivGcdCondition_2 e K → CastRingHomSeparableCondition_3 ρ → MvPolynomialCardCondition_15 G → ValuationFilterCondition → AnalyticOnNhdSubfieldCondition → SmoothImpl →
  CountImpl → CharZeroIsAlgClosedCondition_9 → ConeConeCondition → RangeBoundTopCondition_2 → DepMatrixCondition → ArithmeticCondition_3 e K G ρ

end Arithmetic.LevelSeven.ExplicitInequalitiesImpl

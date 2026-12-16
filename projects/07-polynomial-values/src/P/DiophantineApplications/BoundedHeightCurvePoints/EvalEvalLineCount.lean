module
public import P.DiophantineApplications.AbcStatementSettings.ComputableCondition
public import P.DiophantineApplications.PowerSeriesAtPoints.CorollariesIntegralCondition
public import P.DiophantineApplications.CurveFunctionFields.Smooth
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Corollaries.IntegralPointsOnCurves
open NumberField Height Real Module Polynomial IsDedekindDomain IntermediateField Arithmetic.V.EffectiveForm Arithmetic.SuperellipticCurves
  Arithmetic.IsDedekindDomainHeightOneSpectrumTheory Corollaries.ModelValuationSubringFieldAdjoinData Corollaries.Curves Corollaries.EncardCoprimeTwoLeftTheory

def NatDegreeEvalCondition {m : ℕ} (I : Set (MvPolynomial (Fin m) ℚ)) (x : Fin m → ℤ) : Prop :=
  ∃ p : Fin m → ℚ[X], (∃ i, 0 < (p i).natDegree) ∧ (∀ i, (p i).eval 0 = x i) ∧ ∀ F ∈ I, MvPolynomial.aeval p F = 0

def MvPolynomialTotalDegreeCondition_16 (K : ℕ → ℕ) : Prop := ∀ n m : ℕ, m ≤ n → ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ n) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) ∧
      ¬ NatDegreeEvalCondition I x) → (T.card : ℝ) ≤ K n * X ^ (1 / (n + 1) : ℝ)

def SizedImpl (g : ℕ) (h : ℝ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ (∑ a ∈ P.support, |(P.coeff a : ℝ)|) ≤ exp h

def AevalCondition_5 {σ Ω : Type} [CommRing Ω] (I : Set (MvPolynomial σ ℤ)) (u : σ → Ω) : Prop :=
  ∀ f ∈ I, MvPolynomial.aeval u f = 0

def ValFrameCondition {σ : Type} (I : Set (MvPolynomial σ ℤ)) : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
  (u : σ → Ω), AevalCondition_5 I u → ∀ a ∈ Algebra.adjoin ℚ (Set.range u), ∀ b ∈ Algebra.adjoin ℚ (Set.range u),
    ¬ AlgebraicIndependent ℚ ![a, b]

def MvPolynomialTotalDegreeCondition_41 : Prop := ∀ (n m : ℕ) (I : Set (MvPolynomial (Fin m) ℚ)), (∀ F ∈ I, F.totalDegree ≤ n) →
  ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 → ∃ (I' : Set (MvPolynomial (Fin m) ℤ)) (h : ℝ),
    0 ≤ h ∧ (∀ f ∈ I', SizedImpl n h f) ∧ ValFrameCondition I' ∧
      ∀ x : Fin m → ℤ, (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) → AevalCondition_5 I' x

variable (G : ℕ → ℕ)

def CharZeroMvPolynomialCondition_15 : Prop := ∀ (g m : ℕ) (h : ℝ) (I : Set (MvPolynomial (Fin (m + 1)) ℤ)), m ≤ g → 0 ≤ h →
  (∀ f ∈ I, SizedImpl g h f) → (∃ f ∈ I, f ≠ 0) → ∃ (c : Fin m → ℕ) (F : (MvPolynomial (Fin m) ℤ)[X]) (a : ℤ)
    (I' : Set (MvPolynomial (Fin m) ℤ)), (∀ i, c i ≤ g) ∧ a ≠ 0 ∧ F.leadingCoeff = MvPolynomial.C a ∧ F.natDegree ≤ g ∧
      (∀ j, SizedImpl g (h + G g) (F.coeff j)) ∧ (∀ f ∈ I', SizedImpl (G g) (G g * (1 + h)) f) ∧
      ∀ (Ω : Type) [Field Ω] [CharZero Ω] (u : Fin m → Ω),
        (∀ t, AevalCondition_5 I (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω) →
          AevalCondition_5 I' u ∧ F.eval₂ (MvPolynomial.aeval u).toRingHom t = 0) ∧
        (IsAlgClosed Ω → AevalCondition_5 I' u → ∃ t, AevalCondition_5 I (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω))

def NumberFieldFinrankCondition_76 (n : ℕ) (J : ℝ) (F : Type) [Field F] [NumberField F] : Prop :=
  finrank ℚ F ≤ n ∧ log |(discr F : ℝ)| ≤ J

def MvPolynomialCardCondition_15 : Prop := ∀ (g : ℕ) (h : ℝ) (σ : Type) [Fintype σ] (I : Set (MvPolynomial σ ℤ)), Fintype.card σ ≤ g →
  0 ≤ h → (∀ f ∈ I, SizedImpl g h f) → (∃ u : σ → AlgebraicClosure ℚ, AevalCondition_5 I u) →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (u : σ → F), NumberFieldFinrankCondition_76 (G g) (G g * (1 + h)) F ∧ AevalCondition_5 I u ∧
      ∀ i, logHeight₁ (u i) ≤ G g * (1 + h)

def CardExpCondition_2 (n : ℕ) (J : ℝ) {ι : Type} (T : Finset (ι → ℤ)) : Prop := (T.card : ℝ) ≤ G n * exp (J / (n + 1)) ∨
  ∃ (p : ι → ℚ[X]) (T' : Finset (ι → ℤ)), T' ⊆ T ∧ T.card ≤ G n * T'.card ∧ (∀ i, (p i).natDegree ≤ G n) ∧
    ∀ x ∈ T', ∃ s : ℤ, |(s : ℝ)| ≤ exp (G n * J) ∧ ∀ i, (p i).eval (s : ℚ) = x i

def CountConditionCondition (P : ℚ[X][X]) (J : ℝ) (T : Finset (Fin 2 → ℤ)) : Prop :=
  ∀ z ∈ T, (∀ i, |(z i : ℝ)| ≤ exp J) ∧ P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0

def MonicDegreeLeCondition_3 : Prop := ∀ (n : ℕ) (J : ℝ) (P : ℚ[X][X]) (T : Finset (Fin 2 → ℤ)), 1 ≤ J → P.Monic → DegreeLe P n →
  CountConditionCondition P J T → CardExpCondition_2 G n J T

def MvPolynomialSizedCondition : Prop := ∀ (n m : ℕ) (J h : ℝ) (I : Set (MvPolynomial (Fin (m + 1)) ℤ)) (T : Finset (Fin (m + 1) → ℤ)),
  m ≤ n → 1 ≤ J → 0 ≤ h → (∀ f ∈ I, SizedImpl n h f) → ValFrameCondition I → (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ exp J) ∧ AevalCondition_5 I x) →
    CardExpCondition_2 G n J T

section Data
variable {k : Type} [Field k] (S : k → Prop) (d n : ℕ)

def ArithmeticAbelianHeightsCondition_14 (A : k[X][X]) (B : k[X]) : Prop := A.natDegree < d ∧ (∀ i, (A.coeff i).natDegree ≤ n) ∧ B ≠ 0 ∧
  B.natDegree ≤ n ∧ (∀ i j, S ((A.coeff i).coeff j)) ∧ ∀ j, S (B.coeff j)

def valueImpl (A : k[X][X]) (B : k[X]) (z : Fin 2 → ℤ) : k := A.evalEval (z 0 : k) (z 1 : k) / B.eval (z 0 : k)

def EvalNatDegreeCondition (T : Finset (Fin 2 → ℤ)) : Prop := ∃ (A : k[X][X]) (B p r : k[X]) (α β : k) (E : Finset ℤ),
  ArithmeticAbelianHeightsCondition_14 S d n A B ∧ (∀ c, A ≠ C (C c * B)) ∧ α ≠ β ∧ p.eval α ≠ 0 ∧ p.eval β ≠ 0 ∧ p.natDegree ≤ n ∧
    r.natDegree ≤ n ∧ S α ∧ S β ∧ (∀ j, S (p.coeff j) ∧ S (r.coeff j)) ∧ E.card ≤ n ∧ ∀ z ∈ T, z 0 ∉ E →
      B.eval (z 0 : k) ≠ 0 ∧ z 0 * (valueImpl A B z - α) * (valueImpl A B z - β) * r.eval (valueImpl A B z) = p.eval (valueImpl A B z)

def InjectiveCardCondition (T : Finset (Fin 2 → ℤ)) : Prop := ∃ (A A' : k[X][X]) (B : k[X]) (e : Fin 3 → k) (E : Finset ℤ),
  ArithmeticAbelianHeightsCondition_14 S d n A B ∧ ArithmeticAbelianHeightsCondition_14 S d n A' B ∧ (∀ c, A ≠ C (C c * B)) ∧ Function.Injective e ∧ (∀ a, S (e a)) ∧
    E.card ≤ n ∧ ∀ z ∈ T, z 0 ∉ E → B.eval (z 0 : k) ≠ 0 ∧ valueImpl A' B z ^ 2 = ∏ a, (valueImpl A B z - e a)
end Data

def NatDegreeCharZeroCondition (P : ℚ[X][X]) (n : ℕ) : Prop := ∃ (A : ℚ[X][X]) (B p q : ℚ[X]), B ≠ 0 ∧ B.natDegree ≤ n ∧
  0 < p.natDegree ∧ p.natDegree ≤ n ∧ q.natDegree ≤ n ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω] (x y : Ω),
    aevalAeval x y P = 0 → aeval x B ≠ 0 →
      aeval (aevalAeval x y A / aeval x B) p = x ∧ aeval (aevalAeval x y A / aeval x B) q = y

section Functions
variable {K : Type} [Field K] [Algebra ℚ K]

def OrderValuationSubringCondition (ι : K →ₐ[ℚ] LaurentSeries ℚ) (j : ℕ) (f : K) : Prop := -(j : ℤ) ≤ (ι f).order ∧
  ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) → f ∈ O ∨ ∀ u, u ∈ O ↔ 0 ≤ (ι u).order

def AevalCoeffCondition (ι : K →ₐ[ℚ] LaurentSeries ℚ) (x y : K) (x₀ y₀ : ℚ) : Prop :=
  ι (x - algebraMap ℚ K x₀) = HahnSeries.single 1 1 ∧ 0 < (ι (y - algebraMap ℚ K y₀)).orderTop ∧
    ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) → O.valuation (x - algebraMap ℚ K x₀) < 1 →
      O.valuation (y - algebraMap ℚ K y₀) < 1 → ∀ u, u ∈ O ↔ 0 ≤ (ι u).order
end Functions

def MonicEvalEvalCondition : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y : K) (x₀ y₀ : ℚ), P.Monic →
  IsModel P x y → P.evalEval x₀ y₀ = 0 → (derivative P).evalEval x₀ y₀ ≠ 0 →
    IsCurveFunctionField ℚ K ∧ ∃ ι : K →ₐ[ℚ] LaurentSeries ℚ, AevalCoeffCondition ι x y x₀ y₀

def LaurentSeriesMonicCondition : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y : K) (x₀ y₀ : ℚ)
  (ι : K →ₐ[ℚ] LaurentSeries ℚ), P.Monic → IsModel P x y → P.evalEval x₀ y₀ = 0 → (derivative P).evalEval x₀ y₀ ≠ 0 →
    IsCurveFunctionField ℚ K → AevalCoeffCondition ι x y x₀ y₀ → ∀ j : ℕ, ∃ V : Submodule ℚ K, j + 1 ≤ finrank ℚ V + functionFieldGenus ℚ K ∧
      ∀ f ∈ V, OrderValuationSubringCondition ι j f

def SquarefreeNatDegreeCondition : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (ι : K →ₐ[ℚ] LaurentSeries ℚ), IsCurveFunctionField ℚ K →
  (∀ j : ℕ, ∃ V : Submodule ℚ K, j ≤ finrank ℚ V ∧ ∀ f ∈ V, OrderValuationSubringCondition ι j f) →
    (∃ s, OrderValuationSubringCondition ι 1 s ∧ (ι s).order = -1 ∧ ℚ⟮s⟯ = ⊤) ∨ ∃ (u v : K) (c : ℚ[X]), OrderValuationSubringCondition ι 2 u ∧ OrderValuationSubringCondition ι 3 v ∧
      (ι u).order = -2 ∧ c.Monic ∧ c.natDegree = 3 ∧ c.Separable ∧ v ^ 2 = aeval u c

def MonicDegreeLeCondition : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y f : K) (n : ℕ), P.Monic →
  IsModel P x y → IsCurveFunctionField ℚ K → DegreeLe P n → (∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) →
    f ∈ O ∨ (x ∉ O ∧ f / x ^ 3 ∈ O)) → ∃ (A : ℚ[X][X]) (B : ℚ[X]),
      ArithmeticAbelianHeightsCondition_14 (fun _ => True) P.natDegree ((n + 2) ^ 3) A B ∧ aeval x B * f = aevalAeval x y A

def LaurentSeriesMonicCondition_2 (Q : ∀ (K : Type) [Field K] [Algebra ℚ K], (K →ₐ[ℚ] LaurentSeries ℚ) → Prop) : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y : K) (x₀ y₀ : ℚ) (ι : K →ₐ[ℚ] LaurentSeries ℚ) (n : ℕ)
    (J : ℝ) (T : Finset (Fin 2 → ℤ)), P.Monic → IsModel P x y → IsCurveFunctionField ℚ K → DegreeLe P n → AevalCoeffCondition ι x y x₀ y₀ →
      CountConditionCondition P J T → Q K ι → NatDegreeCharZeroCondition P ((n + 2) ^ 4) ∨
        EvalNatDegreeCondition (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree ((n + 2) ^ 4) T ∨
          InjectiveCardCondition (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree ((n + 2) ^ 4) T

def GeneratorsConditionArithmetic : Prop := MonicDegreeLeCondition → LaurentSeriesMonicCondition_2 fun _ _ _ ι => ∃ s, OrderValuationSubringCondition ι 1 s ∧ (ι s).order = -1 ∧ ℚ⟮s⟯ = ⊤

def OrderMonicCondition : Prop := MonicDegreeLeCondition → LaurentSeriesMonicCondition_2 fun K _ _ ι => ∃ (u v : K) (c : ℚ[X]), OrderValuationSubringCondition ι 2 u ∧
  OrderValuationSubringCondition ι 3 v ∧ (ι u).order = -2 ∧ c.Monic ∧ c.natDegree = 3 ∧ c.Separable ∧ v ^ 2 = aeval u c

def TendstoIdealMembershipCondition (D : ∀ {k : Type} [Field k], (k → Prop) → ℕ → ℕ → Finset (Fin 2 → ℤ) → Prop) : Prop :=
  ∀ (d n : ℕ) (J : ℝ) (T : Finset (Fin 2 → ℤ)), d ≤ n → 1 ≤ J → (∀ z ∈ T, ∀ i, |(z i : ℝ)| ≤ exp J) →
    D (k := AlgebraicClosure ℚ) (fun _ => True) d n T → ∃ (F : Type) (_ : Field F) (_ : NumberField F),
      NumberFieldFinrankCondition_76 (G n) (G n * J) F ∧ D (k := F) (fun c => logHeight₁ c ≤ G n * J) d (2 * n) T

def MonicDegreeLeCondition_2 : Prop := ∀ (n : ℕ) (J : ℝ) (P : ℚ[X][X]) (T : Finset (Fin 2 → ℤ)), 1 ≤ J → P.Monic →
  DegreeLe P n → CountConditionCondition P J T → NatDegreeCharZeroCondition P n → CardExpCondition_2 G n J T

def CharZeroMonicCondition : Prop := ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (P : ℚ[X][X]) (H : k[X][X]), P.Monic →
  Irreducible P → DegreeLe P n → H ≠ 0 → H.natDegree < P.natDegree → (∀ i, (H.coeff i).natDegree ≤ n) →
    {z : Fin 2 → ℤ | P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 ∧ H.evalEval (z 0 : k) (z 1 : k) = 0}.encard ≤
      (16 * n ^ 3 : ℕ)

def heightOneSpectrum_13 {L : Type} [Field L] [NumberField L] {n : ℕ} (z : Fin n → L) : Set (HeightOneSpectrum (𝓞 L)) :=
  {v | ∃ j, vAdd v (z j) ≠ 0}

def NumberFieldInfinitePlaceCondition_23 : Prop := ∀ (k n g : ℕ) (J θ : ℝ) (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L)
  (z : Fin n → L) (w : InfinitePlace L) (x₀ : L) (X : Finset L), k ≤ n → NumberFieldFinrankCondition_76 n J L → (n + 4) ^ 2 ≤ g → 1 ≤ J →
    0 < θ → θ ≤ 1 → InjectiveAevalIdentityCondition ρ → (∀ j, logHeight₁ (ρ j) ≤ J) → (∀ j, logHeight₁ (z j) ≤ J) → logHeight₁ x₀ ≤ J →
    aevalIdentity_39 ρ x₀ ≠ 0 → (∀ x ∈ X, aevalIdentity_39 ρ x ≠ 0 ∧ x ≠ x₀ ∧ logHeight₁ x ≤ J ∧
      ∀ a, w (x - x₀) ≤ θ * w (x - aevalIdentity_13 ρ a)) → G g < X.card → ∃ x ∈ X, logHeightAevalIdentity ρ x - log θ ≤
        normFinrank_2 (heightOneSpectrum_9 ρ x \ (heightOneSpectrum_7 ρ ∪ heightOneSpectrum_9 ρ x₀ ∪ heightOneSpectrum_13 z)) + (n + 4) ^ 3 * J / g + G g

def TopIntSmulSubData : Prop := ∀ (α : Type) (T : Finset α) (f : α → ℂ) (R θ : ℝ) (M : ℕ), 1 ≤ R → 0 < θ → θ ≤ 1 →
  (∀ a ∈ T, f a ≠ 0 ∧ |log ‖f a‖| ≤ R) → (∀ T' ⊆ T, (∀ a ∈ T', ∀ b ∈ T', ‖f a - f b‖ ≤ θ * ‖f a‖) → T'.card ≤ M) →
    (T.card : ℝ) ≤ 10 ^ 4 * R / θ ^ 2 * M

def NumberFieldLogHeightCondition_10 : Prop := ∀ (k n : ℕ) (J : ℝ) (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L)
  (z : Fin n → L) (X : Finset L), k ≤ n → NumberFieldFinrankCondition_76 n J L → 1 ≤ J → InjectiveAevalIdentityCondition ρ → (∀ j, logHeight₁ (ρ j) ≤ J) →
    (∀ j, logHeight₁ (z j) ≤ J) → (∀ x ∈ X, aevalIdentity_39 ρ x ≠ 0 ∧ logHeight₁ x ≤ J ∧ ∀ x₀ ∈ X,
      normFinrank_2 (heightOneSpectrum_9 ρ x \ (heightOneSpectrum_7 ρ ∪ heightOneSpectrum_9 ρ x₀ ∪ heightOneSpectrum_13 z)) ≤ logHeightAevalIdentity ρ x + n) →
        (X.card : ℝ) ≤ G n * exp (J / (n + 1))

def NumberFieldMonicCondition (D : ∀ {k : Type} [Field k], (k → Prop) → ℕ → ℕ → Finset (Fin 2 → ℤ) → Prop) : Prop :=
  ∀ (n : ℕ) (J : ℝ) (P : ℚ[X][X]) (T : Finset (Fin 2 → ℤ)) (F : Type) [Field F] [NumberField F], 1 ≤ J → P.Monic →
    Irreducible P → DegreeLe P n → CountConditionCondition P J T → NumberFieldFinrankCondition_76 n J F →
      D (k := F) (fun c => logHeight₁ c ≤ J) P.natDegree n T → (T.card : ℝ) ≤ G n * exp (J / (n + 1))

structure BirationalData : Prop where
  thin : MvPolynomialTotalDegreeCondition_41
  arithmeticEffectiveForm_2 : ∀ G G', Lift G G' → CharZeroMvPolynomialCondition_15 G'
  hcardCard_5 : ∀ G G', ClosedConditionDimCondition 1 G G' → NumberFieldIntermediateField G → CharZeroMvPolynomialCondition_15 G → MvPolynomialCardCondition_15 G'
  branch : MonicEvalEvalCondition
  rangeMemNonunits : CharZeroTranscendentalCondition → CharZeroTranscendentalCondition_3 → LaurentSeriesMonicCondition
  orderInl : SquarefreeNatDegreeCondition
  fraction : CharZeroTranscendentalCondition → MonicDegreeLeCondition
  evalEvalInProof_5 : GeneratorsConditionArithmetic
  evalEvalInProof_3 : OrderMonicCondition
  liftInProof_13 : ∀ G G', Lift G G' → MvPolynomialCardCondition_15 G → TendstoIdealMembershipCondition G' EvalNatDegreeCondition
  arithmeticEffectiveForm_11 : ∀ G G', Lift G G' → MvPolynomialCardCondition_15 G → TendstoIdealMembershipCondition G' InjectiveCardCondition
  polynomial : ∀ G G', Lift G G' → MvPolynomialCardCondition_15 G → MonicDegreeLeCondition_2 G'
  common : CharZeroMonicCondition
  cell : NumberFieldInfinitePlaceCondition_20 → ∀ G, CorollariesCondition_5 G → NumberFieldInfinitePlaceCondition_23 G
  cells : TopIntSmulSubData
  lineCount : TopIntSmulSubData → ∀ G G', Lift G G' → NumberFieldIntermediateField G → NumberFieldInfinitePlaceCondition_23 G → NumberFieldLogHeightCondition_10 G'
  univFilter_35 : CharZeroMonicCondition → ∀ G G', Lift G G' → NumberFieldLogHeightCondition_10 G → NumberFieldMonicCondition G' EvalNatDegreeCondition
  liftInProof_18 : CharZeroMonicCondition → NumberFieldAevalIdentityCondition → ∀ G G', Lift G G' → NumberFieldLogHeightCondition_10 G → NumberFieldMonicCondition G' InjectiveCardCondition
  finsuppEqAdd : MonicEvalEvalCondition → LaurentSeriesMonicCondition → SquarefreeNatDegreeCondition → MonicDegreeLeCondition → GeneratorsConditionArithmetic → OrderMonicCondition → CharZeroMonicCondition →
    ∀ G G', Lift G G' → NumberFieldGenusCondition G → TendstoIdealMembershipCondition G EvalNatDegreeCondition → TendstoIdealMembershipCondition G InjectiveCardCondition → MonicDegreeLeCondition_2 G →
      NumberFieldMonicCondition G EvalNatDegreeCondition → NumberFieldMonicCondition G InjectiveCardCondition → MonicDegreeLeCondition_3 G'
  space : ∀ G G', ClosedConditionDimCondition 1 G G' → CharZeroMvPolynomialCondition_15 G → MonicDegreeLeCondition_3 G → MvPolynomialSizedCondition G'
  top : MvPolynomialTotalDegreeCondition_41 → ∀ G G', Lift G G' → MvPolynomialSizedCondition G → MvPolynomialTotalDegreeCondition_16 G'

theorem BirationalData.rangeInProof_3 (s : BirationalData) (reduced : CharZeroTranscendentalCondition) (degreeLeGenus : CharZeroTranscendentalCondition_3) (valuationDistinct_8 : NumberFieldInfinitePlaceCondition_20)
    (meet : NumberFieldAevalIdentityCondition) (facts : LiftCondition_37) {G : ℕ → ℕ} (h : ValuationCondition G) (fibre : ChainLiftValidData G CorollariesCondition_5)
    (high : ChainLiftValidData G NumberFieldGenusCondition) : ChainLiftValidData (jump^[6] G) MvPolynomialTotalDegreeCondition_16 := by
  have up : ∀ i {G'}, (∀ b, jump^[i + 1] G b ≤ G' b) → ClosedConditionDimCondition 1 (jump^[i] G) G' := fun i _ hG =>
    ⟨h.valuationConditionEffectiveForm i, fun b => by rw [Function.iterate_one, ← Function.iterate_succ_apply' jump]; exact hG b⟩
  have le : ∀ i j b, jump^[i] G b ≤ jump^[i + j] G b := h.jumpLeRoot
  have f₁ : ChainLiftValidData (jump^[1] G) NumberFieldIntermediateField := fun _ hG => facts _ _ (up 0 hG).lift
  have e₁ : ChainLiftValidData (jump^[1] G) CharZeroMvPolynomialCondition_15 := fun _ hG => s.arithmeticEffectiveForm_2 _ _ (up 0 hG).lift
  have z₂ : MvPolynomialCardCondition_15 (jump^[2] G) := s.hcardCard_5 _ _ (up 1 (le 2 0)) (f₁ _ (le 1 0)) (e₁ _ (le 1 0))
  have l₂ : NumberFieldLogHeightCondition_10 (jump^[2] G) := s.lineCount s.cells _ _ (up 1 (le 2 0)).lift (f₁ _ (le 1 0))
    (s.cell valuationDistinct_8 _ (fibre _ (le 0 1)))
  have u₃ := (up 2 (le 3 0)).lift
  have p₄ : MonicDegreeLeCondition_3 (jump^[4] G) := s.finsuppEqAdd s.branch (s.rangeMemNonunits reduced degreeLeGenus) s.orderInl (s.fraction reduced)
    s.evalEvalInProof_5 s.evalEvalInProof_3 s.common _ _ (up 3 (le 4 0)).lift (high _ (le 0 3)) (s.liftInProof_13 _ _ u₃ z₂)
    (s.arithmeticEffectiveForm_11 _ _ u₃ z₂) (s.polynomial _ _ u₃ z₂) (s.univFilter_35 s.common _ _ u₃ l₂)
    (s.liftInProof_18 s.common meet _ _ u₃ l₂)
  exact fun _ hG => s.top s.thin _ _ (up 5 hG).lift (s.space _ _ (up 4 (le 5 0)) (e₁ _ (le 1 3)) p₄)

end Corollaries.IntegralPointsOnCurves

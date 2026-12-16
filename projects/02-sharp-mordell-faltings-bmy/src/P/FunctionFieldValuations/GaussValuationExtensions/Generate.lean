import P.SmallPlaneModels.DifferentialsAndResidues.EtaleCoordinates

noncomputable section
namespace Arithmetic.FunctionFieldValuations
open AlgebraicFunctionFields.V IsLocalRing Polynomial IntermediateField Module TensorProduct
open scoped Classical Polynomial.Bivariate

def IsAlgClosedCharZeroCondition_9 (P : ∀ (K L : Type) [Field K] [Field L] [Algebra K L], Prop) : Prop :=
  ∀ (K L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [submoduleInProof_4 K L], P K L

def ValuationSubringCondition_8 (P : ∀ {K : Type} (L : Type) [Field K] [Field L] [Algebra K L], ValuationSubring K → Prop) : Prop :=
  IsAlgClosedCharZeroCondition_9 fun K L _ _ _ => ∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → P L W

def TranscendentalCondition (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L], ValuationSubring K → L → Prop) : Prop :=
  ValuationSubringCondition_8 fun {K} L _ _ _ W => ∀ f : L, Transcendental K f → P W f

def ValuationSubringCondition_16 (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ}
    {Q : Fin m → valuationSubringInProof K L}, ValuationSubringTranscendentalPair W f Q → Prop) : Prop :=
  ValuationSubringCondition_8 fun {K} L _ _ _ W => ∀ (f : L) (m : ℕ) (Q : Fin m → valuationSubringInProof K L) (ν : ValuationSubringTranscendentalPair W f Q), P ν

def SubSumMatrixCases : Prop := ValuationSubringCondition_8 fun {K} L _ _ _ W => IsAlgClosed (ResidueField W) ∧ CharZero (ResidueField W) ∧
  (∀ V : OrderEmbOfFinCondition L W, submoduleInProof_4 (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier ∧ (∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) ∧
    (∀ x, MatrixAlgCondition K V.V x ↔ Transcendental (ResidueField W) (V.polynomialIdentity x)) ∧ ∀ x, MatrixAlgCondition K V.V x → Transcendental K x ∧
      ∀ p : K[X], aeval x p ∈ V.V ↔ ∀ n, p.coeff n ∈ W) ∧
  (∀ b : AnalyticOnNhdSubfieldCondition L W, HermiteCondition W b.ring ∧ ∀ x, ¬ MatrixAlgCondition K b.ring x ∧ (x ∈ b.ring ↔ x ∈ b.1.V ∧ b.2.1 (b.1.polynomialIdentity x) ≤ 1) ∧
    (b.ring.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.polynomialIdentity x) < 1)) ∧
  ∀ Q : valuationSubringInProof K L, HermiteCondition W (bijectiveKer W Q) ∧ ∀ x, ¬ MatrixAlgCondition K (bijectiveKer W Q) x ∧ (x ∈ bijectiveKer W Q ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W) ∧
    ((bijectiveKer W Q).valuation x < 1 ↔ Q.1 x ≤ 1 ∧ W.valuation (Q.ev x) < 1)

def ValuationSubringIdealCondition_2 : Prop := TranscendentalCondition fun {K L} _ _ _ W f => (isReducedCompleteOrthogonal W f).Finite ∧ (isReducedCompleteOrthogonal W f).Nonempty ∧ isReducedCompleteOrthogonal W f⁻¹ = isReducedCompleteOrthogonal W f ∧
  (∀ x, x ∈ subringInProof_23 (⊤ : Subring K) f ↔ ∀ Q : valuationSubringInProof K L, Q.1 f ≤ 1 → Q.1 x ≤ 1) ∧
  (∀ x, x ∈ subringInProof_23 W.toSubring f ↔ x ∈ subringInProof_23 (⊤ : Subring K) f ∧ ∀ V ∈ isReducedCompleteOrthogonal W f, x ∈ V.V) ∧
  (∀ x ∈ subringInProof_23 W.toSubring f, ∃ p, TraceAevalCondition f x p ∧ ∀ n, p.coeff n ∈ W) ∧
  (∀ x, (∀ V ∈ isReducedCompleteOrthogonal W f, x ∈ V.V) → ∃ p : K[X], (∀ V ∈ isReducedCompleteOrthogonal W f, V.V.valuation (aeval f p) = 1) ∧
    aeval f p * x ∈ subringInProof_23 W.toSubring f) ∧
  (∀ V ∈ isReducedCompleteOrthogonal W f, ∀ x ∈ V.V, ∃ s ∈ subringInProof_23 W.toSubring f, V.V.valuation s = 1 ∧ s * x ∈ subringInProof_23 W.toSubring f) ∧
  ∀ y : ∀ V : OrderEmbOfFinCondition L W, V.AlgebraicClosureMvPolynomialCarrier, ∃ x, ∀ V ∈ isReducedCompleteOrthogonal W f, x ∈ V.V ∧ V.polynomialIdentity x = y V

def Frame : Prop := TranscendentalCondition fun {K L} _ _ _ W f =>
  ∑ᶠ V ∈ isReducedCompleteOrthogonal W f, finrank (ResidueField W)⟮V.polynomialIdentity f⟯ V.AlgebraicClosureMvPolynomialCarrier = finrank K⟮f⟯ L ∧
  (∀ y ∈ subringInProof_23 W.toSubring f, (∀ β ∈ subringInProof_23 W.toSubring f, ∀ p n, TraceAevalCondition f (y * β) p → W.valuation (p.coeff n) < 1) →
    ∀ V ∈ isReducedCompleteOrthogonal W f, V.V.valuation y < 1) ∧
  ∃ (β : Basis (Fin (finrank K⟮f⟯ L)) K⟮f⟯ L) (p : Matrix _ _ K[X]) (i : ℕ), (∀ a, β a ∈ subringInProof_23 W.toSubring f) ∧
    (∀ a a', TraceAevalCondition f (β a * β a') (p a a')) ∧ SubringCondition_4 W.toSubring (p.det.coeff i) ∧
      ∀ x, (∀ V ∈ isReducedCompleteOrthogonal W f, x ∈ V.V) → ∀ a, ∀ V ∈ isReducedCompleteOrthogonal W f, (β.repr x a : L) ∈ V.V

def ModelSubmoduleCondition : Prop := TranscendentalCondition fun {K L} _ _ _ W f => ∀ E : Submodule K L, FiniteDimensional K E →
  ∃ e : Fin (finrank K E) → L, LinearIndependent K e ∧ Submodule.span K (Set.range e) = E ∧
    LinearIndependent (ResidueField W) (fun i (V : isReducedCompleteOrthogonal W f) => V.1.polynomialIdentity (e i)) ∧
      ∀ x, OfEquivEquivCondition W.toSubring e x ↔ x ∈ E ∧ ∀ V ∈ isReducedCompleteOrthogonal W f, x ∈ V.V

def IntermediateFieldAdjoinCondition_3 : Prop := ValuationSubringCondition_8 fun {K} L _ _ _ W => ∀ d : Derivation K L L, d ≠ 0 → ∀ (V : OrderEmbOfFinCondition L W) x, MatrixAlgCondition K V.V x →
  d x ≠ 0 ∧ (∀ v, d v / v / d x ∈ V.V) ∧ ∃ δ : Derivation (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier V.AlgebraicClosureMvPolynomialCarrier, δ (V.polynomialIdentity x) = 1 ∧
    ∀ y ∈ V.V, d y / d x ∈ V.V ∧ V.polynomialIdentity (d y / d x) = δ (V.polynomialIdentity y)

def ValuationSubringDetLogCondition_2 : Prop := TranscendentalCondition fun {K L} _ _ _ W f => ∀ U : ValuationSubring L, HermiteCondition W U →
  (∀ φ ∈ ({f, f⁻¹} : Set L), φ ∈ U → ∀ x, x ∈ detLog W f U ↔ ∃ s ∈ subringInProof_23 W.toSubring φ, U.valuation s = 1 ∧
    s * x ∈ subringInProof_23 W.toSubring φ) ∧ detLog W f⁻¹ U = detLog W f U ∧ detLog W f U ≤ U.toSubring ∧
  (∀ x ∈ detLog W f U, U.valuation x = 1 → x⁻¹ ∈ detLog W f U) ∧ (∀ x, IsIntegral (detLog W f U) x → x ∈ detLog W f U) ∧
  (MatrixAlgCondition K U f → detLog W f U = U.toSubring) ∧
  (¬ MatrixAlgCondition K U f → ∀ x ∈ detLog W f U, ∃ a ∈ W, U.valuation (x - algebraMap K L a) < 1) ∧
  (∀ U', HermiteCondition W U' → (detLog W f U = detLog W f U' ↔ ∀ x ∈ detLog W f U, x ∈ U' ∧ (U.valuation x < 1 → U'.valuation x < 1))) ∧
  ∀ f', Transcendental K f' → f' ∈ detLog W f U ∨ f'⁻¹ ∈ detLog W f U → detLog W f' U ≤ detLog W f U ∧
    ∀ U', HermiteCondition W U' → detLog W f U = detLog W f U' → detLog W f' U = detLog W f' U'

def ValuationSubringDetLogCondition : Prop := TranscendentalCondition fun {K L} _ _ _ W f => ∀ U : ValuationSubring L, HermiteCondition W U → ¬ MatrixAlgCondition K U f →
  (∃ b : AnalyticOnNhdSubfieldCondition L W, b.1 ∈ isReducedCompleteOrthogonal W f ∧ b.detLog f = detLog W f U) ∧ (∃ Q, detLog W f (bijectiveKer W Q) = detLog W f U) ∧
  (∀ V ∈ isReducedCompleteOrthogonal W f, detLog W f U ≤ V.V.toSubring → ∃ P, AnalyticOnNhdSubfieldCondition.detLog ⟨V, P⟩ f = detLog W f U) ∧
    ∀ Q : valuationSubringInProof K L, (∀ x ∈ detLog W f U, Q.1 x ≤ 1) → detLog W f (bijectiveKer W Q) = detLog W f U

def ValuationSubringDetLogCondition_3 : Prop := TranscendentalCondition fun {K L} _ _ _ W f => ∀ U : ValuationSubring L, HermiteCondition W U → ¬ MatrixAlgCondition K U f → ∀ x,
  (∀ b : AnalyticOnNhdSubfieldCondition L W, b.1 ∈ isReducedCompleteOrthogonal W f → b.detLog f = detLog W f U → x ∈ b.1.V) →
  (∀ Q : valuationSubringInProof K L, detLog W f (bijectiveKer W Q) = detLog W f U → Q.1 x ≤ 1) → x ∈ detLog W f U

def MvPolynomialIsPreconnectedCondition : Prop := TranscendentalCondition fun {_ L} _ _ _ W f => ∀ S ⊆ isReducedCompleteOrthogonal W f, S.Nonempty →
  (∀ b b' : AnalyticOnNhdSubfieldCondition L W, b.1 ∈ S → b'.1 ∈ isReducedCompleteOrthogonal W f → b.detLog f = b'.detLog f → b'.1 ∈ S) → S = isReducedCompleteOrthogonal W f

def ExpSymSubmoduleValuationSubringData : Prop := IsAlgClosedCharZeroCondition_9 fun K L _ _ _ => (∀ D : Dv K L, 2 * (genusImpl K L : ℤ) - 1 ≤ D.degree →
  (canonicalHeights_2 D : ℤ) + genusImpl K L = D.degree + 1) ∧ ∀ D E : Dv K L, E ≤ D → 2 * (genusImpl K L : ℤ) - 1 ≤ E.degree →
    ∀ α ∈ AdImpl D, ∃ x ∈ pImpl D, (α - fun _ => x) ∈ AdImpl E

def PrimeSubfieldCondition_3 : Prop := TranscendentalCondition fun {K _} _ _ _ W f => (∀ (c : SubringResidueFieldUnitData W f), (∀ U, HermiteCondition W U → ¬ MatrixAlgCondition K U f →
    c.t (detLog W f U) ≠ 0) ∧ ∀ x ∈ pImpl c.D, (∀ V ∈ isReducedCompleteOrthogonal W f, x ∈ V.V) →
  (∀ U, HermiteCondition W U → ¬ MatrixAlgCondition K U f → x / c.t (detLog W f U) ∈ detLog W f U) ∧ c.ValuationSubringAlgebraMapCondition_4 fun V => V.polynomialIdentity x) ∧
  (∃ c : SubringResidueFieldUnitData W f, (∀ O, c.t O = if f ∈ O then 1 else f) ∧ c.D = (natDegreeBound K f)⁻ ∧
    ∀ V ∈ isReducedCompleteOrthogonal W f, c.E V = (natDegreeBound (ResidueField W) (V.polynomialIdentity f))⁻) ∧
  ∀ (c c' : SubringResidueFieldUnitData W f) (n : ℤ), ∃ c'' : SubringResidueFieldUnitData W f, (∀ O, c''.t O = c.t O * c'.t O ^ n) ∧ c''.D = c.D + n • c'.D ∧
    ∀ V, c''.E V = c.E V + n • c'.E V

def ModelCondition_4 : Prop := TranscendentalCondition fun {K L} _ _ _ W f => ∀ (c : SubringResidueFieldUnitData W f) (N : Finset (AnalyticOnNhdSubfieldCondition L W)),
  (∀ b ∈ N, b.1 ∈ isReducedCompleteOrthogonal W f) → c.D.degree + ∑ᶠ V ∈ isReducedCompleteOrthogonal W f, (V.g - 1) + N.card ≤
    ∑ᶠ V ∈ isReducedCompleteOrthogonal W f, (c.E V).degree + ((genusImpl K L : ℤ) - 1) + (N.image fun b => b.detLog f).card

def ValuationSubringMvPolynomial : Prop := ValuationSubringCondition_16 fun {K L} _ _ _ {W f _ Q} ν => 2 * (genusImpl K L : ℤ) - 2 = ∑ᶠ V ∈ isReducedCompleteOrthogonal W f, (2 * V.g - 2) +
  ν.N.card ∧ (∀ b b' : AnalyticOnNhdSubfieldCondition L W, b.1 ∈ isReducedCompleteOrthogonal W f → b'.1 ∈ isReducedCompleteOrthogonal W f → b.detLog f = b'.detLog f → b ≠ b' → b ∈ ν.N ∧
    ∀ b'' : AnalyticOnNhdSubfieldCondition L W, b''.1 ∈ isReducedCompleteOrthogonal W f → b.detLog f = b''.detLog f → b'' = b ∨ b'' = b') ∧
  (∀ c : SubringResidueFieldUnitData W f, c.D.degree = ∑ᶠ V ∈ isReducedCompleteOrthogonal W f, (c.E V).degree) ∧
  ∃ ν' : ValuationSubringTranscendentalPair W f⁻¹ Q, ν'.N = ν.N ∧ ν'.logLeLogHeight = ν.logLeLogHeight

def Lift : Prop := ValuationSubringCondition_16 fun {_ L} _ _ _ {W f _ _} ν => ∀ (c : SubringResidueFieldUnitData W f) (S : Set (OrderEmbOfFinCondition L W)),
  (∀ V ∈ S, V.g = 0 ∧ c.E V = 0) → (∀ b ∈ ν.N, ∀ b' ∈ ν.N, b.1 ∈ S → b'.1 ∈ S → b.detLog f = b'.detLog f → b = b') →
  (∀ V ∈ isReducedCompleteOrthogonal W f, V ∉ S → 2 * V.g - 1 + ν.rangeBound V ≤ (c.E V).degree) →
    ∀ y, c.ValuationSubringAlgebraMapCondition_4 y → ∃ x ∈ pImpl c.D, ∀ V ∈ isReducedCompleteOrthogonal W f, x ∈ V.V ∧ V.polynomialIdentity x = y V

def OrderCoeffCondition : Prop := TranscendentalCondition fun {_ L} _ _ _ W f => ∃ s : Finset L, ↑s ⊆ (subringInProof_23 W.toSubring f : Set L) ∧
  ∀ x ∈ subringInProof_23 W.toSubring f, x ∈ Submodule.span (gen W.toSubring {f}) (s : Set L)

def ValuationSubringFintyCondition : Prop := ValuationSubringCondition_16 fun {K L} _ _ _ {W f _ _} ν => (∀ y : ∀ V : OrderEmbOfFinCondition L W, V.AlgebraicClosureMvPolynomialCarrier,
  (∀ b : AnalyticOnNhdSubfieldCondition L W, b.1 ∈ isReducedCompleteOrthogonal W f → f ∈ b.ring → b.2.1 (y b.1) ≤ 1) → (∀ b ∈ ν.N, ∀ b' ∈ ν.N, f ∈ b.ring →
    b.detLog f = b'.detLog f → b.2.ev (y b.1) = b'.2.ev (y b'.1)) →
      ∃ x ∈ subringInProof_23 W.toSubring f, ∀ V ∈ isReducedCompleteOrthogonal W f, V.polynomialIdentity x = y V) ∧
  ∀ b : AnalyticOnNhdSubfieldCondition L W, b.1 ∈ isReducedCompleteOrthogonal W f → b ∉ ν.N → ∀ Q : valuationSubringInProof K L, detLog W f (bijectiveKer W Q) = b.detLog f →
    (∃ c : SubringResidueFieldUnitData W f, c.D = mvPolynomialEqAeval Q ∧ c.E b.1 = mvPolynomialEqAeval b.2 ∧ ∀ V ≠ b.1, c.E V = 0) ∧
    ∀ u ∈ b.detLog f, b.2.valuationIdentity (b.1.polynomialIdentity u) = 1 → Q.1 u < 1 → Q.valuationIdentity u = 1 ∧
      ∀ Q' : valuationSubringInProof K L, detLog W f (bijectiveKer W Q') = b.detLog f → Q'.1 u < 1 → Q' = Q

def SubTranscendentalCondition : Prop := ValuationSubringCondition_8 fun {K} L _ _ _ W => ∀ s : Finset L, s.Nonempty → (∀ x ∈ s, Transcendental K x) →
  ∃ f, Transcendental K f ∧ isReducedCompleteOrthogonal W f = ⋃ x ∈ s, isReducedCompleteOrthogonal W x ∧ ∀ U, HermiteCondition W U → ∀ x ∈ s, x ∈ detLog W f U ∨ x⁻¹ ∈ detLog W f U

def PairSpaceCondition_2 : Prop := IsAlgClosedCharZeroCondition_9 fun K L _ _ _ => ∀ x : L, Transcendental K x → ∃ T₀ : Finset K, ∀ (T : Finset K)
  (A : Finset (valuationSubringInProof K L)), (∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T) →
    (finrank K⟮x⟯ L : ℤ) * (T.card - 1) ≤ 2 * (genusImpl K L : ℤ) - 2 + A.card ∧
      (T₀ ⊆ T → (finrank K⟮x⟯ L : ℤ) * (T.card - 1) = 2 * (genusImpl K L : ℤ) - 2 + A.card)

def ValuationSubringInjectiveCondition : Prop := ValuationSubringCondition_8 fun {K} L _ _ _ W => ∀ (m : ℕ) (Q : Fin m → valuationSubringInProof K L), Function.Injective Q →
  ∃ f, Nonempty (ValuationSubringTranscendentalPair W f Q)

def ArithmeticAbelianHeightsCondition_15 : Prop := ValuationSubringCondition_16 fun {K L} _ _ _ {W f m Q} ν => 2 < 2 * genusImpl K L + m → ¬ ν.MatrixCondition_4 →
  ∃ f', Nonempty (ValuationSubringTranscendentalPair W f' Q) ∧ (isReducedCompleteOrthogonal W f').ncard < (isReducedCompleteOrthogonal W f).ncard

def EtaleCoordinatesFrameCurParData : Prop := ValuationSubringCondition_16 fun {_ L} _ _ _ {W f _ Q} ν => ∀ c : SubringResidueFieldUnitData W f,
  (∀ V ∈ isReducedCompleteOrthogonal W f, 2 * V.g + 2 * ν.formallySmoothIsLocalRing V + 2 ≤ (c.E V).degree) → ∃ (η f' : L) (ν' : ValuationSubringTranscendentalPair W f' Q),
    natDegreeBound _ η + c.D = (natDegreeBound _ f')⁻ ∧ isReducedCompleteOrthogonal W f' = isReducedCompleteOrthogonal W f ∧ ν'.N = ν.N ∧ ν'.logLeLogHeight = ν.logLeLogHeight ∧ ν'.ContinuousOnClosedBallCondition ∧
      ∀ V ∈ isReducedCompleteOrthogonal W f, V.V.valuation η = 1 ∧ (natDegreeBound (ResidueField W) (V.polynomialIdentity f'))⁻.degree = (c.E V).degree

def EtaleCoordinates.AlgebraMapHahnSeriesCondition {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} (c : EtaleCoordinates K L m) (W : ValuationSubring K)
    (U : ValuationSubring L) : Prop := c.z ∈ subringInProof_23 W.toSubring c.φ ∧ subringInProof_23 W.toSubring c.φ ≤ c.ring W.toSubring ∧
  c.ring W.toSubring ≤ U.toSubring

def ComputableIrreducibleCondition : Prop := ValuationSubringCondition_16 fun {K L} _ _ _ {W f m _} ν => ∀ b : AnalyticOnNhdSubfieldCondition L W, b.1 ∈ isReducedCompleteOrthogonal W f → f ∈ b.ring →
  (∀ b' ∈ ν.N, b'.detLog f = b.detLog f → ∃ a ∈ W, b'.2.valuationIdentity (b'.1.polynomialIdentity (f - algebraMap K L a)) = 1) →
  ∃ c : EtaleCoordinates K L m, c.φ = f ∧ c.AlgebraMapHahnSeriesCondition W b.ring ∧ c.G.Monic ∧ c.G.natDegree = finrank K⟮f⟯ L ∧ c.val c.G = 0 ∧
    K⟮f, c.z⟯ = ⊤ ∧ (∀ i j, (c.G.coeff i).coeff j ∈ W ∧ (c.h.coeff i).coeff j ∈ W) ∧ c.val c.h ≠ 0

def MonicSubalgebraMetricCondition {K L : Type} [Field K] [Field L] [Algebra K L] (W : ValuationSubring K) (d : Derivation K L L) (k : ℕ)
    (D : Dv K L) (φ η : L) : Prop := (∀ V ∈ isReducedCompleteOrthogonal W φ, V.V.valuation (η / d φ ^ k) = 1) ∧
  ∀ P : valuationSubringInProof K L, P.1 φ ≤ 1 → P.valuationIdentity η = -(k • D) P

def MatrixLinearIndependentCondition : Prop := ValuationSubringCondition_16 fun {K L} _ _ _ {W f m Q} ν => ν.ContinuousOnClosedBallCondition → ∀ (d : Derivation K L L) C, d ≠ 0 → ValuationSubringValuationIdentity d C →
  (∃ ν' : ValuationSubringTranscendentalPair W f⁻¹ Q, ν'.N = ν.N ∧ ν'.logLeLogHeight = ν.logLeLogHeight ∧ ν'.ContinuousOnClosedBallCondition) ∧ (∃ c : SubringResidueFieldUnitData W f,
    c.D = C + ∑ j, mvPolynomialEqAeval (Q j) + natDegreeBound K (d f) ∧ ∀ V ∈ isReducedCompleteOrthogonal W f, (c.E V).degree = 2 * V.g - 2 + ν.formallySmoothIsLocalRing V) ∧
  ∀ k η, MonicSubalgebraMetricCondition W d k (C + ∑ j, mvPolynomialEqAeval (Q j)) f η → ∀ U, HermiteCondition W U → ¬ MatrixAlgCondition K U f → f ∈ U → ∃ c : EtaleCoordinates K L m,
    c.φ = f ∧ c.AlgebraMapHahnSeriesCondition W U ∧ c.ValuationCondition W.toSubring Q ∧ SubringCondition_4 (c.ring W.toSubring) (η / c.valuationBound_8 Q d ^ k)

def AtTopHQCondition : Prop := ValuationSubringCondition_16 fun {K L} _ _ _ {W f m Q} ν => ν.ContinuousOnClosedBallCondition → ∀ (d : Derivation K L L) C, d ≠ 0 → ValuationSubringValuationIdentity d C →
  ∀ k η, MonicSubalgebraMetricCondition W d k (C + ∑ j, mvPolynomialEqAeval (Q j)) f η → ∃ (c : EtaleCoordinates K L m) (p : K[X]), c.φ = f ∧ p.Monic ∧
    c.h = Polynomial.C p ∧ c.AlgebraMapHahnSeriesCondition W ⊤ ∧ c.ValuationCondition W.toSubring Q ∧ SubringCondition_4 (c.ring W.toSubring) (η / c.valuationBound_8 Q d ^ k)

def GenerateImpl : Prop := ValuationSubringCondition_16 fun {K _} _ _ _ {W f _ _} ν =>
  (∀ V ∈ isReducedCompleteOrthogonal W f, 2 * V.g - 1 + ν.rangeBound V ≤ (natDegreeBound (ResidueField W) (V.polynomialIdentity f))⁻.degree) →
    subringInProof_23 W.toSubring f ≤ gen W.toSubring {x | x ∈ pImpl (2 • (natDegreeBound K f)⁻) ∧ ∀ V ∈ isReducedCompleteOrthogonal W f, x ∈ V.V}

def DepStdCondition : Prop := ValuationSubringCondition_8 fun {K} L _ _ _ W => ∀ (m : ℕ) (Q : Fin m → valuationSubringInProof K L) (d : Derivation K L L),
  Function.Injective Q → 2 < 2 * genusImpl K L + m → d ≠ 0 → ∃ Δ : BaseRedAlgebraMapOnFunData K L m, Δ.ValuationCondition W.toSubring Q d 16

def ValuationSubringSubringCondition : Prop := IsAlgClosedCharZeroCondition_9 fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → valuationSubringInProof K L) (R : Subring K) (c : EtaleCoordinates K L m),
  c.ValuationCondition R Q → (∀ p, c.val p = 0 ↔ c.G ∣ p) ∧ c.val (derivative c.G) ≠ 0 ∧
    (∀ y, y ∈ gen R {c.φ, c.z} ↔ ∃ p : K[X][Y], p.degree < c.G.degree ∧ (∀ i j, (p.coeff i).coeff j ∈ R) ∧ c.val p = y) ∧
    (∀ y, y ∈ c.ring R ↔ ∃ n : ℕ, c.val c.h ^ n * y ∈ gen R {c.φ, c.z}) ∧ ∀ R', R ≤ R' →
      ∀ [Algebra R R'], (∀ a : R, (algebraMap R R' a : K) = a) → ∃ e : R' ⊗[R] c.ring R ≃+* c.ring R',
        ∀ a y, (e (a ⊗ₜ y) : L) = algebraMap K L a * y

def SubringCondition_21 {K : Type} [Field K] (P : Subring K → Prop) : Prop :=
  ∀ R, P R → ∃ s : Finset K, ↑s ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑s ⊆ (R' : Set K) → P R'

def UnivFilterCondition : Prop := IsAlgClosedCharZeroCondition_9 fun K L _ _ _ => (∀ (s : Set L) y, SubringCondition_21 fun R : Subring K => y ∈ gen R s) ∧ ∀ (m : ℕ)
  (Q : Fin m → valuationSubringInProof K L) d k (Δ : BaseRedAlgebraMapOnFunData K L m), (SubringCondition_21 fun R => Δ.ValuationCondition R Q d k) ∧ ∀ R R', Δ.ValuationCondition R Q d k → R ≤ R' →
    ∀ [Algebra R R'], (∀ a : R, (algebraMap R R' a : K) = a) → ∀ s ∈ ({Set.range fun i => Δ.e i / Δ.u false,
      Set.range fun i => Δ.e i / Δ.u true, Set.range fun x : _ × _ => Δ.e x.1 / Δ.u x.2} : Set (Set L)),
        ∃ e : R' ⊗[R] gen R s ≃+* gen R' s, ∀ a y, (e (a ⊗ₜ y) : L) = algebraMap K L a * y

def CombCondition : Prop := ValuationSubringCondition_8 fun {K} L _ _ _ W => ∀ (m : ℕ) (Q : Fin m → valuationSubringInProof K L) d k (Δ : BaseRedAlgebraMapOnFunData K L m), d ≠ 0 →
  Δ.ValuationCondition W.toSubring Q d k → (∀ b, Δ.ring W.toSubring b = subringInProof_23 W.toSubring (Δ.φ b)) ∧ ∀ y, OfEquivEquivCondition W.toSubring Δ.e y ↔
    y ∈ Submodule.span K (Set.range Δ.e) ∧ ∀ (V : OrderEmbOfFinCondition L W) x, MatrixAlgCondition K V.V x → y / d x ^ k ∈ V.V

def ValuationSubringCondition_3 : Prop := ∀ (K : Type) [Field K], (∀ (R : Subring K) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (ψ : R →+* Ω),
  ∃ (W : ValuationSubring K) (h : R ≤ W.toSubring) (ψ' : W →+* Ω), (∀ a : R, ψ' ⟨a, h a.2⟩ = ψ a) ∧
    ∀ a : W, ψ' a = 0 ↔ W.valuation (a : K) < 1) ∧ ∀ (A : Set K) (s : ValuationSubring K → Finset K),
  (∀ W : ValuationSubring K, A ⊆ W → ↑(s W) ⊆ (W : Set K)) → ∃ T : Finset (ValuationSubring K),
    (∀ W ∈ T, A ⊆ W) ∧ ∀ W' : ValuationSubring K, A ⊆ W' → ∃ W ∈ T, ↑(s W) ⊆ (W' : Set K)

def ValuationSubringSubringCondition_2 : Prop := IsAlgClosedCharZeroCondition_9 fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → valuationSubringInProof K L) d k (Δ : BaseRedAlgebraMapOnFunData K L m) (R : Subring K),
  d ≠ 0 → (∀ q : ℚ, (q : K) ∈ R) → Δ.ValuationCondition R Q d k → ∀ (Ω : Type) [Field Ω] [Algebra R Ω]
    (h : ∀ b, Δ.ring R b ≤ gen R (Set.range fun x : _ × _ => Δ.e x.1 / Δ.u x.2)), Nontrivial (Ω ⊗[R] Δ.ring R false) ∧
    ∀ ε : ∀ b, Ω ⊗[R] Δ.ring R b, (∀ b, IsIdempotentElem (ε b)) →
      Algebra.TensorProduct.map (AlgHom.id R Ω) (genInProof_3 (h false)) (ε false) =
        Algebra.TensorProduct.map (AlgHom.id R Ω) (genInProof_3 (h true)) (ε true) → (∀ b, ε b = 0) ∨ ∀ b, ε b = 1

def CharZeroLinearIndependentCondition_2 : Prop := ∀ (K L ι : Type) [Field K] [CharZero K] [Field L] [Algebra K L] [Fintype ι] (s : ι → Finset K)
  (n : ι → ℕ) (e : ∀ i, Fin (n i) → L), (∀ i, LinearIndependent K (e i)) →
  (∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → (∃ i, ↑(s i) ⊆ (W : Set K)) ∧ ∀ i i', ↑(s i) ⊆ (W : Set K) →
    ↑(s i') ⊆ (W : Set K) → ∀ a, OfEquivEquivCondition W.toSubring (e i) (e i' a)) → ∃ (N : ℕ) (ρ r : Fin N → K) (J : Finset (Fin N))
    (τ : Fin N → ι), (∀ i, ∃ j ∈ J, τ j = i) ∧ (∀ j ∈ J, ρ j ≠ 0 ∧ r j ≠ 0 ∧ ↑(s (τ j)) ⊆ (natDegreeLtDerivative ρ j : Set K)) ∧
    (∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → ∃ j ∈ J, natDegreeLtDerivative ρ j ≤ W.toSubring) ∧ ∀ j ∈ J, ∀ j' ∈ J,
      r j' / r j ∈ natDegreeLtDerivative ρ j ∧ ∀ a, OfEquivEquivCondition (natDegreeLtDerivative ρ j) (e (τ j)) ((r j' / r j) • e (τ j') a)

def NumberFieldEqnConditionCondition : Prop := IsAlgClosedCharZeroCondition_9 fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → valuationSubringInProof K L) (d : Derivation K L L) (Δ : BaseRedAlgebraMapOnFunData K L m)
  (s : Finset K), Function.Injective Q → 2 < 2 * genusImpl K L + m → d ≠ 0 → Δ.ValuationCondition ⊤ Q d 16 →
    ∃ A : GenIndexLocRedData Q d 16, ∃ j ∈ A.J, A.Δ j = Δ ∧ ↑s ⊆ (natDegreeLtDerivative A.ρ j : Set K)

end Arithmetic.FunctionFieldValuations

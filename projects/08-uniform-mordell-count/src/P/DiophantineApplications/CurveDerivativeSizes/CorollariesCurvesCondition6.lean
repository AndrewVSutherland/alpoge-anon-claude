module
public import P.DiophantineApplications.PlaneModelHeights.LiftCondition

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData Finset

section Table
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def dualAlgebraMap (𝓑 : MatrixIsSymmHermiteHermiteData k K) (e : ℕ) (a b : Fin (𝓑.m + 1)) : K :=
  (∑ l, 𝓑.dual l * algebraMap k K ((𝓑.table l b a).eval (e : k))) / (algebraMap k K (e : k) - 𝓑.t)

end Table

section Defs
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def matrixCardCarrier (𝓑 : MatrixIsSymmHermiteHermiteData F K) (q : 𝓑.CardCarrier → pointsImpl F K) : Matrix 𝓑.CardCarrier 𝓑.CardCarrier F :=
  (Matrix.of fun j b => valueImpl (q j) (𝓑.s b))⁻¹

def algebraMapInProof_30 (𝓑 : MatrixIsSymmHermiteHermiteData F K) (q : 𝓑.CardCarrier → pointsImpl F K) (j : 𝓑.CardCarrier) : K :=
  ∑ a, algebraMap F K (matrixCardCarrier 𝓑 q a j) * 𝓑.s a

def algebraMapValue (𝓑 : MatrixIsSymmHermiteHermiteData F K) (q : 𝓑.CardCarrier → pointsImpl F K) (j : 𝓑.CardCarrier) : K :=
  (∑ l, algebraMap F K (valueImpl (q j) (𝓑.dual l)) * 𝓑.ω l) / (𝓑.t - algebraMap F K (valueImpl (q j) 𝓑.t))

def DualCardCondition (𝓑 : MatrixIsSymmHermiteHermiteData F K) (q : 𝓑.CardCarrier → pointsImpl F K) (c : F) : Prop :=
  (∃ j f, (f = 𝓑.t ∨ (∃ l, f = 𝓑.ω l ∨ f = 𝓑.dual l) ∨ (∃ a, f = 𝓑.s a) ∨
      ∃ e ≤ Fintype.card 𝓑.CardCarrier, ∃ a b, f = dualAlgebraMap 𝓑 e a b) ∧ c = valueImpl (q j) f) ∨
    (∃ a j, c = matrixCardCarrier 𝓑 q a j) ∨
    ∃ e ≤ Fintype.card 𝓑.CardCarrier, (∃ j, c = ((e : F) - valueImpl (q j) 𝓑.t)⁻¹) ∨
      c = ∏ j, ((e : F) - valueImpl (q j) 𝓑.t) ∨ c = (∏ j, ((e : F) - valueImpl (q j) 𝓑.t))⁻¹

def DualAlgebraMapCondition (𝓑 : MatrixIsSymmHermiteHermiteData F K) (q : 𝓑.CardCarrier → pointsImpl F K) (Γ : Finset K) : Prop :=
  𝓑.t ∈ Γ ∧ (∀ l, 𝓑.ω l ∈ Γ ∧ 𝓑.dual l ∈ Γ) ∧ (∀ a, 𝓑.s a ∈ Γ) ∧
    (∀ j, algebraMapInProof_30 𝓑 q j ∈ Γ ∧ algebraMapValue 𝓑 q j ∈ Γ) ∧
    (∀ e ≤ Fintype.card 𝓑.CardCarrier, ∀ a b, dualAlgebraMap 𝓑 e a b ∈ Γ) ∧
    ∀ c, DualCardCondition 𝓑 q c → algebraMap F K c ∈ Γ

end Defs

def CharZeroPointCondition_7 : Prop := ∀ (L F M : Type) [Field L] [CharZero L] [Field F] [CharZero F] (N : ℕ)
  (S : ProjectiveVarietiesCondition_2 F M N) (z : PointImpl L F), (∀ j : ℕ, j ≤ N → (j : L)⁻¹ ∈ z.A ∧ z.val (j : L)⁻¹ = (j : F)⁻¹) →
    ∃ S' : ProjectiveVarietiesCondition_2 L M N, ∀ α ρ l a, a ∈ S'.V α ρ l ↔ a ∈ z.A ∧ z.val a ∈ S.V α ρ l

def NumberFieldCardCarrierCondition_6 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : MatrixIsSymmHermiteHermiteData F K) (q : 𝓑.CardCarrier → pointsImpl F K) (M : Type) [Fintype M] [DecidableEq M] (x : M → pointsImpl F K)
  (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ Empty)) (z : PointImpl P.L F) (P' : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M)) (z' : PointImpl P'.L F),
    DerivationRangeCondition → (∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) → ConstAlgebraMapClosedNData 𝓑 q → (∀ j b, 𝓑.s b ∈ (q j).1) →
      (∀ i a, 𝓑.s a ∈ (x i).1) →
      DerivationPointPointsErrData P z (Sum.elim q Empty.elim) → DerivationPointPointsErrData P' z' (Sum.elim q x) → ∀ (e D : ℕ) (β : M →₀ ℕ),
        (filterInProof_3 (fun i => inlIdentity P' (.inr i)) (mvPolynomialCardCarrier P' e D)).coeff β ∈ z'.A ∧
          z'.val ((filterInProof_3 (fun i => inlIdentity P' (.inr i)) (mvPolynomialCardCarrier P' e D)).coeff β) =
            (filterInProof_3 (fun i a => valueImpl (x i) (𝓑.s a)) (onePointZMod_6 z (mvPolynomialCardCarrier P e D))).coeff β

def ValuationConditionNumberField_3 : Prop := ∀ G : ℕ → ℕ, ValuationCondition G → ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : MatrixIsSymmHermiteHermiteData F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.CardCarrier → pointsImpl F K),
    SizedImpl 𝓑 P₀ y g H → (∀ j, MvPolynomialLenData 𝓑 y H (q j)) → ConstAlgebraMapClosedNData 𝓑 q → ∃ Γ : Finset K, Γ.card ≤ G g ∧
      (∀ f ∈ Γ, InlCondition F 𝓑.t y (G (G g)) (G (G g) * (1 + H)) f) ∧ DualAlgebraMapCondition 𝓑 q Γ ∧ 𝓑.m ≤ G g

def NumberFieldCardCarrierCondition_10 : Prop := DerivationValuationCondition → CardNatAbsCondition_2 → ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : MatrixIsSymmHermiteHermiteData F K) (y : K) (H : ℝ) (q : 𝓑.CardCarrier → pointsImpl F K) (Γ : Finset K) (M : Type) [Fintype M]
  [DecidableEq M] (x : M → pointsImpl F K) (L : ℕ) (S : ProjectiveVarietiesCondition_2 F M L) (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M)) (z : PointImpl P.L F)
  (Y : EtaleCoordinatesCoordConstPrimesData P) (𝒪 : primeAlgebraicNumbers Y), (∀ j, MvPolynomialLenData 𝓑 y H (q j)) → ConstAlgebraMapClosedNData 𝓑 q → DualAlgebraMapCondition 𝓑 q Γ →
    (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → DerivationPointPointsErrData P z (Sum.elim q x) → CardCarrierPointsDerivErrData 𝓑 q x Γ S →
      ∀ (l : M) (n : ℕ) (i : M) (j : ℕ), n + j + 1 ≤ L → 𝒪.coeff (.inr i) j (Y.aevalIffInr l n i) ∈ z.A ∧
        z.val (𝒪.coeff (.inr i) j (Y.aevalIffInr l n i)) ∈
          S.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 6 (16 * (𝓑.m + Fintype.card 𝓑.CardCarrier + n + j + 4))

def CharZeroCardCarrierCondition_5 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : MatrixIsSymmHermiteHermiteData k K)
  (ι : Type) [DecidableEq ι] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)) (Y : EtaleCoordinatesCoordConstPrimesData P) (e : ℕ),
    ∃ Φ : ModelValuationSubringFieldAdjoinData Y e, ∀ p a b, Φ.matrixInProof_169 (Y.kernel p) a b = P.x p (dualAlgebraMap 𝓑 e a b)

def NumberFieldCardCarrierCondition_9 : Prop := DerivationValuationCondition → CardNatAbsCondition_2 → ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : MatrixIsSymmHermiteHermiteData F K) (y : K) (H : ℝ) (q : 𝓑.CardCarrier → pointsImpl F K) (Γ : Finset K) (M : Type) [Fintype M]
  [DecidableEq M] (x : M → pointsImpl F K) (L : ℕ) (S : ProjectiveVarietiesCondition_2 F M L) (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M)) (z : PointImpl P.L F)
  (Y : EtaleCoordinatesCoordConstPrimesData P) (e : ℕ) (Φ : ModelValuationSubringFieldAdjoinData Y e), (∀ j, MvPolynomialLenData 𝓑 y H (q j)) → ConstAlgebraMapClosedNData 𝓑 q → DualAlgebraMapCondition 𝓑 q Γ →
    (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → DerivationPointPointsErrData P z (Sum.elim q x) → CardCarrierPointsDerivErrData 𝓑 q x Γ S →
    e ≤ Fintype.card 𝓑.CardCarrier → (∀ p a b, Φ.matrixInProof_169 (Y.kernel p) a b = P.x p (dualAlgebraMap 𝓑 e a b)) →
      ∀ (l : M) (n : ℕ) a b, n + 1 ≤ L → Φ.matrixInProof_169 (Y.valuationEqOne_2 l n) a b ∈ z.A ∧
        z.val (Φ.matrixInProof_169 (Y.valuationEqOne_2 l n) a b) ∈ S.V (Pi.single l (n + 1 : ℤ)) 6 (16 * (𝓑.m + Fintype.card 𝓑.CardCarrier + n + 4))

def ValuationConditionCharZeroCondition_2 : Prop := ∀ G : ℕ → ℕ, ValuationCondition G → PowerSeriesCardCondition G → PowerSeriesConstantCoeffCondition → CardNatAbsCondition_2 → MvPolynomialCoeffCondition_2 →
  CharZeroCardCarrierCondition_3 → CharZeroCardCarrierCondition_2 → CardCarrierPowerSeriesCondition → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (𝓑 : MatrixIsSymmHermiteHermiteData k K) (M : Type) [Fintype M] [DecidableEq M] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M)) (Y : EtaleCoordinatesCoordConstPrimesData P)
  (𝒪 : primeAlgebraicNumbers Y) (e : ℕ) (Φ : ModelValuationSubringFieldAdjoinData Y e) (Φ₀ : ModelValuationSubringFieldAdjoinData Y 0) (c k' D L : ℕ) (S : ProjectiveVarietiesCondition_2 P.L M L),
    G^[2] (Fintype.card M + 𝓑.m + k') ≤ D → 4 * D ≤ L →
    (∀ (l : M) (n : ℕ) (i : M) (j : ℕ), n + j + 1 ≤ L → 𝒪.coeff (.inr i) j (Y.aevalIffInr l n i) ∈
      S.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 6 (c + 16 * (n + j))) →
    (∀ (l : M) (n : ℕ) a b, n + 1 ≤ L → Φ.matrixInProof_169 (Y.valuationEqOne_2 l n) a b ∈ S.V (Pi.single l (n + 1 : ℤ)) 6 (c + 16 * n) ∧
      Φ₀.matrixInProof_169 (Y.valuationEqOne_2 l n) a b ∈ S.V (Pi.single l (n + 1 : ℤ)) 6 (c + 16 * n)) →
    (∀ i, (P.x (.inr i) 𝓑.t - (e : P.L))⁻¹ ∈ S.V (Pi.single i 1) 0 0 ∧
      (P.x (.inr i) 𝓑.t)⁻¹ ∈ S.V (Pi.single i 1) 0 0) →
    formallyUnramifiedIdeal P e / formallyUnramifiedIdeal P 0 ∈ S.V 0 2 c → formallyUnramifiedIdeal P 0 / formallyUnramifiedIdeal P e ∈ S.V 0 2 c → ∀ β : M →₀ ℕ,
      (filterInProof_3 (fun i => inlIdentity P (.inr i)) (mvPolynomialCardCarrier P e D)).coeff β ∈
        S.V (fun i => β i) ((D : ℝ) ^ 2 / (k' + 1)) (G^[3] (c + Fintype.card M + 𝓑.m + D))

def CorollariesCurvesCondition_15 : Prop := DerivationValuationCondition → CharZeroPointCondition_7 → NumberFieldCardCarrierCondition_6 → ValuationConditionNumberField_3 →
  NumberFieldCardCarrierCondition_10 → CharZeroCardCarrierCondition_5 → NumberFieldCardCarrierCondition_9 → ValuationConditionCharZeroCondition_2 → MatrixLiftCondition_5

end Corollaries.Curves

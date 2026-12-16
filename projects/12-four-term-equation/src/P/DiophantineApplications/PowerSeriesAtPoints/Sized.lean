module
public import P.DiophantineApplications.PowerSeriesAtPoints.CorollariesIntegralCondition
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition
public import P.DiophantineApplications.PowerSeriesAtPoints.Base
public import P.DiophantineApplications.PowerSeriesAtPoints.ResidualByPow

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData Finset

section Defs
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

open Classical in
def valueImpl (O : pointsImpl F K) (f : K) : F := if h : f ∈ O.1 then (O.2.2 f h).choose else 0

def InlCondition (F : Type) [Field F] [NumberField F] [Algebra F K] (t y : K) (g : ℕ) (H : ℝ) (f : K) : Prop :=
  ∃ (A : F[X][X]) (B : F[X]), B ≠ 0 ∧ DegreeLe A g ∧ B.natDegree ≤ g ∧ (∀ i j, ht ((A.coeff i).coeff j) ≤ H) ∧
    (∀ j, ht (B.coeff j) ≤ H) ∧ aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y

structure SizedImpl (𝓑 : MatrixIsSymmHermiteHermiteData F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ) : Prop where
  aevalEqAlgebraMap : IsCurveFunctionField F K
  model : IsModel P 𝓑.t y
  degree : DegreeLe P g
  height_le : height P ≤ H
  smooth : 𝓑.SmoothImpl
  integral : ∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t}) f →
    ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l
  integral_inv : ∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t⁻¹}) f →
    ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)
  card_le : Fintype.card 𝓑.CardCarrier ≤ g
  cardBound_5 : ∀ l, 𝓑.d l ≤ g
  basis : ∀ l, InlCondition F 𝓑.t y g H (𝓑.ω l) ∧ InlCondition F 𝓑.t y g H (𝓑.dual l)
  table : ∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ H

def MvPolynomialLenData (𝓑 : MatrixIsSymmHermiteHermiteData F K) (y : K) (H : ℝ) (O : pointsImpl F K) : Prop := (∀ f ∈ O.1, 𝓑.D f ∈ O.1) ∧
  (Matrix.of fun l l' => 𝓑.table l l' 0).det.eval (valueImpl O 𝓑.t) ≠ 0 ∧
  ∀ f, f = 𝓑.t ∨ f = y ∨ f ∈ Set.range 𝓑.ω ∨ f ∈ Set.range 𝓑.dual → f ∈ O.1 ∧ ht (valueImpl O f) ≤ H

def ConstAlgebraMapClosedNData (𝓑 : MatrixIsSymmHermiteHermiteData F K) (q : 𝓑.CardCarrier → pointsImpl F K) : Prop :=
  Function.Injective (fun j => valueImpl (q j) 𝓑.t) ∧ (∀ j, ∀ e ≤ Fintype.card 𝓑.CardCarrier, valueImpl (q j) 𝓑.t ≠ (e : ℕ)) ∧
    (Matrix.of fun j b => valueImpl (q j) (𝓑.s b)).det ≠ 0

structure DerivationPointPointsErrData {D : Derivation F K K} {ι : Type} [DecidableEq ι] (P : PadicAlgClCondition D ι) (z : PointImpl P.L F)
    (O : ι → pointsImpl F K) : Prop where
  mem : ∀ i, ∀ f ∈ (O i).1, P.x i f ∈ z.A ∧ z.val (P.x i f) = valueImpl (O i) f
  const : ∀ c : F, algebraMap F P.L c ∈ z.A ∧ z.val (algebraMap F P.L c) = c
  intermediateFieldAlgebraicNumbers : ∀ i, ∀ a ∈ z.A, P.pd i a ∈ z.A
  inv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A

def onePointZMod_6 {L A : Type} [Field L] (z : PointImpl L F) (H : MvPolynomial A L) : MvPolynomial A F :=
  ∑ β ∈ H.support, MvPolynomial.monomial β (z.val (H.coeff β))

structure CardCarrierPointsDerivErrData (𝓑 : MatrixIsSymmHermiteHermiteData F K) (q : 𝓑.CardCarrier → pointsImpl F K) {M : Type} [DecidableEq M] (x : M → pointsImpl F K)
    (Γ : Finset K) {L : ℕ} (S : ProjectiveVarietiesCondition_2 F M L) : Prop where
  deriv : ∀ i, ∀ f ∈ Γ, f ∈ (x i).1 ∧ ∀ j : ℕ, j ≤ L → valueImpl (x i) (𝓑.D^[j] f) ∈ S.V (Pi.single i (j : ℤ)) 1 0
  diff : ∀ i (c : F), (∃ l ≠ i, c = valueImpl (x l) 𝓑.t) ∨ (∃ j, c = valueImpl (q j) 𝓑.t) ∨
    (∃ e ≤ Fintype.card 𝓑.CardCarrier, c = (e : ℕ)) → valueImpl (x i) 𝓑.t ≠ c ∧ (valueImpl (x i) 𝓑.t - c)⁻¹ ∈ S.V (Pi.single i 1) 0 0
end Defs

variable (G : ℕ → ℕ)

def hspanFinrank (g : ℕ) : ℕ := 12 * g ^ 3

def SubmonoidConditionRepCondition : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P : F[X][X]) (t y : K)
  (D : Derivation F K K) (g : ℕ) (H : ℝ), IsModel P t y → D t = 1 → DegreeLe P g → height P ≤ H →
    {O : pointsImpl F K | ¬ (t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)}.encard ≤ G g ∧
    ∀ a b, InlCondition F t y g H a → InlCondition F t y g H b →
      (∀ f, f = a + b ∨ f = a * b ∨ f = a⁻¹ ∨ f = D a → InlCondition F t y (G g) (G g * (1 + H)) f) ∧
      (a ≠ 0 → {O : pointsImpl F K | valueImpl O a = 0 ∨
        G g * (1 + H + ht (valueImpl O t) + ht (valueImpl O y)) < ht (valueImpl O a)}.encard ≤ G g) ∧
      (D a ≠ 0 → {O : pointsImpl F K | G g * (1 + H + ht (valueImpl O a)) < ht (valueImpl O b)}.encard ≤ G g) ∧
      ∀ O : pointsImpl F K, t ∈ O.1 → ht (valueImpl O a) ≤ G g * (1 + H + ht (valueImpl O t))

def NumberFieldDegreeLeCondition : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P₀ : F[X][X]) (t₀ y₀ : K)
  (g : ℕ) (H : ℝ), IsCurveFunctionField F K → IsModel P₀ t₀ y₀ → DegreeLe P₀ g → height P₀ ≤ H →
    ∃ (𝓑 : MatrixIsSymmHermiteHermiteData F K) (P : F[X][X]) (y : K), SizedImpl 𝓑 P y (G g) (G g * (1 + H)) ∧
      InlCondition F 𝓑.t y (G g) (G g * (1 + H)) t₀ ∧ InlCondition F 𝓑.t y (G g) (G g * (1 + H)) y₀

def NumberFieldSizedCondition : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : MatrixIsSymmHermiteHermiteData F K)
  (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), SizedImpl 𝓑 P y g H → ∃ (Ξ : Finset K) (S : Finset F), Ξ.card + S.card ≤ G g ∧
    (∀ u ∈ Ξ, 𝓑.D u ≠ 0 ∧ InlCondition F 𝓑.t y (G g) (G g * (1 + H)) u) ∧ (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ G g * (1 + H)) ∧
    ∀ (O : pointsImpl F K) (H' : ℝ), MvPolynomialLenData 𝓑 y H' O → (∀ u ∈ Ξ, valueImpl O u ≠ 0) → ∀ w : AbsoluteValue F ℝ,
      (∀ ν : ℝ, 1 ≤ ν → (∀ c ∈ S, w c ≤ ν) → ∃ u ∈ Ξ, ∀ a,
        IsNonarchimedeanCondition w (G g) (valueImpl O (𝓑.s a)) (ν ^ G g * w (valueImpl O (𝓑.D u / u)))) ∧
      (IsNonarchimedean w → (∀ c ∈ S, w c ≤ 1) → ∃ u ∈ Ξ, w (valueImpl O u) = 1 ∧ ∀ a b,
        w (valueImpl O (𝓑.s a)) ≤ w (valueImpl O (𝓑.D u)) ∧
          w (valueImpl O (𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a))) ≤ w (valueImpl O (𝓑.D u)) ^ 3)

def NumberFieldDerivationCondition : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (D : Derivation F K K)
  (ι : Type) [Fintype ι] [DecidableEq ι] (P : PadicAlgClCondition D ι) (O : ι → pointsImpl F K), (∀ i, ∀ f ∈ (O i).1, D f ∈ (O i).1) →
    ∃ z, DerivationPointPointsErrData P z O

def NumberFieldCardCarrierCondition_2 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : MatrixIsSymmHermiteHermiteData F K)
  (P₀ : F[X][X]) (y : K) (g D₀ : ℕ) (H : ℝ) (q : 𝓑.CardCarrier → pointsImpl F K) (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ Empty))
  (z : PointImpl P.L F), SizedImpl 𝓑 P₀ y g H → (∀ j, MvPolynomialLenData 𝓑 y H (q j)) → ConstAlgebraMapClosedNData 𝓑 q → DerivationPointPointsErrData P z (Sum.elim q Empty.elim) →
    ∀ v : 𝓑.CardCarrier → AlgebraicClosure F, (∀ e ≤ Fintype.card 𝓑.CardCarrier, ∀ D, D₀ ≤ D → D ≤ G (g + D₀) →
      MvPolynomial.aeval v (onePointZMod_6 z (mvPolynomialCardCarrier P e D)) = 0) → v = 0

def NumberFieldCardCarrierCondition : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : MatrixIsSymmHermiteHermiteData F K)
  (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.CardCarrier → pointsImpl F K) (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ Empty))
  (z : PointImpl P.L F), SizedImpl 𝓑 P₀ y g H → (∀ j, MvPolynomialLenData 𝓑 y H (q j)) → ConstAlgebraMapClosedNData 𝓑 q → DerivationPointPointsErrData P z (Sum.elim q Empty.elim) →
    ∀ e ≤ Fintype.card 𝓑.CardCarrier, ∀ D β, ht ((onePointZMod_6 z (mvPolynomialCardCarrier P e D)).coeff β) ≤ G (g + D) * (1 + H)

def NumberFieldCardCarrierCondition_3 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : MatrixIsSymmHermiteHermiteData F K)
  (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.CardCarrier → pointsImpl F K) (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ Empty))
  (z : PointImpl P.L F), SizedImpl 𝓑 P₀ y g H → (∀ j, MvPolynomialLenData 𝓑 y H (q j)) → ConstAlgebraMapClosedNData 𝓑 q → DerivationPointPointsErrData P z (Sum.elim q Empty.elim) →
    ∃ Γ : Finset K, Γ.card ≤ G g ∧ (∀ f ∈ Γ, InlCondition F 𝓑.t y (G g) (G g * (1 + H)) f) ∧
      ∀ (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] (x : M → pointsImpl F K) (k D L : ℕ) (S : ProjectiveVarietiesCondition_2 F M L),
        Fintype.card M ≤ g → (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → G (g + k) ≤ D → 4 * D ≤ L → CardCarrierPointsDerivErrData 𝓑 q x Γ S →
          ∀ e ≤ Fintype.card 𝓑.CardCarrier, ∀ β : M →₀ ℕ,
            (filterInProof_3 (fun i a => valueImpl (x i) (𝓑.s a)) (onePointZMod_6 z (mvPolynomialCardCarrier P e D))).coeff β ∈
              S.V (fun i => β i) (D ^ 2 / (k + 1)) (G (g + D))

def ErrNumberFieldCondition_4 : Prop := ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), MvPolynomialTotalDegreeCondition_19 N Q err →
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P₀ : F[X][X]) (t y : K) (D : Derivation F K K)
    (g g' : ℕ) (H : ℝ) (A M φ : Type) [Fintype A] [Fintype M] [Fintype φ] [DecidableEq A] [DecidableEq M]
    (P : PadicAlgClCondition D (A ⊕ M)) (q : A → pointsImpl F K) (Φ : φ → K) (𝒰 : Finset P.L) (S : Finset F) (T : Set (pointsImpl F K)),
    IsModel P₀ t y → D t = 1 → DegreeLe P₀ g → height P₀ ≤ H → (∀ j, ∀ f ∈ (q j).1, D f ∈ (q j).1) →
    Fintype.card M + Fintype.card φ + 𝒰.card + S.card ≤ g → (∀ f, InlCondition F t y g H (Φ f)) →
    (∀ u ∈ 𝒰, u ≠ 0 ∧ QuotOfSize g (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) u) → (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ H) →
    G g ≤ g' → Q g' (finrank ℚ F) → G (g + N g') < T.encard →
      ∃ (x : M → pointsImpl F K) (z : PointImpl P.L F), (∀ i, x i ∈ T ∧ (∀ f, Φ f ∈ (x i).1) ∧ ∀ f ∈ (x i).1, D f ∈ (x i).1) ∧
        DerivationPointPointsErrData P z (Sum.elim q x) ∧ (∀ u ∈ 𝒰, z.val u ≠ 0) ∧ ∀ Ξ : M → Finset P.L, FromBlocksDetCondition (P.pd ∘ Sum.inr) Ξ →
          (∀ i, ∀ u ∈ Ξ i, u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰) →
            MatrixDerivationCondition (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) Ξ
              (G g * (1 + H + ∑ i, (ht (valueImpl (x i) t) + ht (valueImpl (x i) y))) / (g' + 1) +
                max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)))

def NumberFieldCardCarrierCondition_5 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : MatrixIsSymmHermiteHermiteData F K)
  (P₀ : F[X][X]) (y : K) (g k : ℕ) (H₀ H : ℝ) (q : 𝓑.CardCarrier → pointsImpl F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M)) (j : 𝓑.CardCarrier ↪ M) (o : M) (a₀ a₁ : 𝓑.CardCarrier), SizedImpl 𝓑 P₀ y g H₀ → H₀ ≤ H →
    (∀ b, MvPolynomialLenData 𝓑 y H (q b)) → ConstAlgebraMapClosedNData 𝓑 q → Fintype.card M ≤ g → o ∉ Set.range j → a₀ ≠ a₁ →
    ∃ (n : ℕ) (Φ : Fin n → K) (𝒰 : Finset P.L) (S : Finset F) (Ξ hyInProof_2 : M → Finset P.L) (B : Set (pointsImpl F K)),
      n + 𝒰.card + S.card ≤ G (g + k) ∧ (∀ f, InlCondition F 𝓑.t y (G (g + k)) (G (g + k) * (1 + H)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ QuotOfSize (G (g + k)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧
      (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ G (g + k) * (1 + H)) ∧ FromBlocksDetCondition (P.pd ∘ Sum.inr) Ξ ∧ FromBlocksDetCondition (P.pd ∘ Sum.inr) hyInProof_2 ∧
      (∀ i, ∀ u, u ∈ Ξ i ∨ u ∈ hyInProof_2 i → u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰) ∧ B.encard ≤ G g ∧
      ∀ (x : M → pointsImpl F K) (z : PointImpl P.L F) (E : ℝ), 0 ≤ E → (∀ i, x i ∉ B ∧ MvPolynomialLenData 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        DerivationPointPointsErrData P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) →
        MatrixDerivationCondition (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) Ξ E →
        MatrixDerivationCondition (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) hyInProof_2 E →
          (∀ i, ht (valueImpl (x i) 𝓑.t) ≤ G g * (1 + H₀ + E + H / (k + 1)) + G (g + k)) ∧
          (Matrix.of fun b c => valueImpl (x (j c)) (𝓑.s b)).det ≠ 0 ∧ (∀ a, z.val (subalgebraOpensDualNumber P j a o) ≠ 0) ∧
          ∀ i ∉ insert o (Set.range j), z.val (subalgebraOpensDualNumber P j a₀ i) ≠ 0 ∧ z.val (valuationIdentity_5 P j o a₀ a₁ i) ≠ 0 ∧
            (∀ a, ht (z.val (matrixIdentity_3 P j o a₀ a i)) ≤ G g * (E + H / (k + 1)) + G (g + k)) ∧
            ∀ i' ∉ insert o (Set.range j), (i ≠ i' → z.val (matrixIdentity_3 P j o a₀ a₁ i) ≠ z.val (matrixIdentity_3 P j o a₀ a₁ i')) ∧
              ht (z.val (valuationIdentity_5 P j o a₀ a₁ i) / z.val (valuationIdentity_5 P j o a₀ a₁ i')) ≤ G g * (E + H / (k + 1)) + G (g + k)

def NumberFieldCardCarrierCondition_4 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : MatrixIsSymmHermiteHermiteData F K) (y : K)
  (H B : ℝ) (q : 𝓑.CardCarrier → pointsImpl F K) (M : Type) [Fintype M] [DecidableEq M] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M))
  (j : 𝓑.CardCarrier ↪ M) (o : M) (a₀ a₁ : 𝓑.CardCarrier) (x : M → pointsImpl F K) (z : PointImpl P.L F), IsCurveFunctionField F K → 𝓑.SmoothImpl →
    o ∉ Set.range j → functionFieldGenus F K + 2 * hspanFinrank (functionFieldGenus F K) ^ 2 + 2 ≤ Fintype.card M → (∀ i, MvPolynomialLenData 𝓑 y H (x i)) →
    DerivationPointPointsErrData P z (Sum.elim q x) → (Matrix.of fun b c => valueImpl (x (j c)) (𝓑.s b)).det ≠ 0 →
    (∀ a, z.val (subalgebraOpensDualNumber P j a o) ≠ 0) →
    (∀ i ∉ insert o (Set.range j), z.val (subalgebraOpensDualNumber P j a₀ i) ≠ 0 ∧ z.val (valuationIdentity_5 P j o a₀ a₁ i) ≠ 0 ∧
      (∀ a, ht (z.val (matrixIdentity_3 P j o a₀ a i)) ≤ B) ∧ ∀ i' ∉ insert o (Set.range j),
        (i ≠ i' → z.val (matrixIdentity_3 P j o a₀ a₁ i) ≠ z.val (matrixIdentity_3 P j o a₀ a₁ i')) ∧
          ht (z.val (valuationIdentity_5 P j o a₀ a₁ i) / z.val (valuationIdentity_5 P j o a₀ a₁ i')) ≤ B) →
      ∃ (P' : F[X][X]) (t' y' : K), IsModel P' t' y' ∧ DegreeLe P' (hspanFinrank (functionFieldGenus F K)) ∧
        height P' ≤ G (functionFieldGenus F K) * (1 + B)

def ErrNumberFieldCondition_2 : Prop := ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), MvPolynomialTotalDegreeCondition_19 N Q err →
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P : F[X][X]) (t y : K) (g g' : ℕ), IsCurveFunctionField F K →
    2 ≤ functionFieldGenus F K → IsModel P t y → DegreeLe P g → G g ≤ g' → Q g' (finrank ℚ F) →
      {O : pointsImpl F K | G g * (1 + height P + max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|))) <
        ht (valueImpl O t) + ht (valueImpl O y)}.encard ≤ G (g + N g')

def ErrNumberFieldCondition : Prop := ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), MvPolynomialTotalDegreeCondition_19 N Q err →
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P : F[X][X]) (t y : K) (g k g' : ℕ) (H E : ℝ)
    (T : Set (pointsImpl F K)), IsCurveFunctionField F K → 2 ≤ functionFieldGenus F K → IsModel P t y → DegreeLe P g → height P ≤ H →
    (∀ O ∈ T, ht (valueImpl O t) ≤ H) → G (g + k) ≤ g' → Q g' (finrank ℚ F) → G (g + k + N g') < T.encard →
    H / (k + 1) + G g * max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) + G (g + k) ≤ E →
      (∃ (P' : F[X][X]) (t' y' : K), IsModel P' t' y' ∧ DegreeLe P' (hspanFinrank (functionFieldGenus F K)) ∧ height P' ≤ E) ∧
        ∃ O ∈ T, ht (valueImpl O t) + ht (valueImpl O y) ≤ G g * height P + E

end Corollaries.Curves

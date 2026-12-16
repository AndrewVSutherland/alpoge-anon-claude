module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.CoeffHeight
public import P.EffectiveFaltingsCosets.EffectiveCosetList.GPointConditionCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm

def mvPolynomialDomain {r : ℕ} {L : Type} [Field L] (Λ : Finset (Fin (r + 1))) (b : Fin (r + 1)) (x : Fin (r + 1) → L)
    (c : Fin (r + 1) → L) (D : L → L) : L :=
  ∑ l, c l * if l ∈ Λ then D (x l / x b) / (x l / x b) else D (x l / x b)

def UltrafilterTendstoTendstoCharZero.AevalDerivationCondition (S : UltrafilterTendstoTendstoCharZero) {ι' : Type} (σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k) {p : ℕ}
    (c : Fin p → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k) : Prop :=
  ∃ μ : Fin S.ω.g → Fin p → S.E, ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (o : Fin (S.r + 1)) (x : Fin (S.r + 1) → L), S.ω.Λ o = ∅ → x o = 1 → (∀ i, aeval x (σ i) = 0) →
    S.ω.AevalCondition o x ∧ ∀ D : Derivation S.E L L,
      (∀ a, S.ω.value a o x D = ∑ i, μ a i • ∑ l, aeval x (c i o l) * D (x l)) ∧
      ∀ i b, x b ≠ 0 → ∑ l, aeval x (c i o l) * D (x l) =
        mvPolynomialDomain (S.ω.Λ b) b x (fun l => aeval (fun j => x j / x b) (c i b l)) D

variable (G G' : ℕ → ℕ)

def CharZeroIsAlgClosedCondition_100 : Prop :=
  ∀ (g : ℕ) (γ ι E : Type) [Fintype γ] [Fintype ι] [DecidableEq ι] [Field E] [CharZero E] [IsAlgClosed E]
    [Algebra.IsAlgebraic ℚ E] (c : γ → E) (x : ι → E), Fintype.card γ + Fintype.card ι ≤ g →
    ∃ (m : ℕ) (K K₀ : Type) (_ : Field K) (_ : CharZero K) (_ : Field K₀) (_ : Algebra E K₀) (W : γ ⊕ ι → K)
      (U : Finset γ) (T : Finset ι) (mvPolynomialInProof_1018 : ι → K₀) (D : T → Derivation ℚ K K) (D₀ : T → Derivation E K₀ K₀)
      (z : Arithmetic.V.PointImpl K K₀),
      let v : U ⊕ T → K := Sum.elim (fun j => W (.inl j)) fun t => W (.inr t)
      g ≤ m ∧ G^[30] m ≤ G' g ∧ gen W = ⊤ ∧ AlgebraicIndependent ℚ v ∧ (∀ i, AlgOfSize m v (W i)) ∧
      (∀ t, (∀ j, D t (W (.inl j)) = 0) ∧ ∀ t' : T, D t (W (.inr t')) = if t = t' then 1 else 0) ∧
      Specialises W (Sum.elim c x) ∧
      (∀ h : MvPolynomial (γ ⊕ ι) ℤ, Bounded (G^[30] m) h → aeval W h ≠ 0 → aeval (Sum.elim c x) h ≠ 0) ∧
      IntermediateField.adjoin E (Set.range mvPolynomialInProof_1018) = ⊤ ∧ IsTranscendenceBasis E (fun t : T => mvPolynomialInProof_1018 t) ∧
      MvPolynomialAevalCondition_3 E mvPolynomialInProof_1018 x ∧ (∀ j, z.val (W (.inl j)) = algebraMap E K₀ (c j)) ∧ (∀ l, z.val (W (.inr l)) = mvPolynomialInProof_1018 l) ∧
      (∀ t, ∀ a ∈ z.A, D t a ∈ z.A ∧ z.val (D t a) = D₀ t (z.val a)) ∧
      ∀ a, AlgOfSize (G^[25] m) v a → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0)

def CharZeroModelCondition_8 : Prop :=
  ∀ (g r p : ℕ) (γ K : Type) [Fintype γ] [Field K] [CharZero K] (W : γ ⊕ Fin (r + 1) → K) (U : Finset γ)
    (T : Finset (Fin (r + 1))) (D : T → Derivation ℚ K K) (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (o : Fin (r + 1))
    (q : Fin p → Fin (r + 1) → Fin (r + 1) → MvPolynomial (γ ⊕ Fin (r + 1)) ℤ) (J : Option T → T → Fin p),
    let v : U ⊕ T → K := Sum.elim (fun j => W (.inl j)) fun t => W (.inr t)
    let ξ : Fin (r + 1) → K := fun l => W (.inr l)
    let w : Fin p → T → K := fun i t => ∑ l, aeval W (q i o l) * D t (ξ l)
    let f : Option T → K := fun s => (Matrix.of fun t t' => w (J s t) t').det
    Fintype.card γ + r + p + 1 ≤ g → gen W = ⊤ → AlgebraicIndependent ℚ v → (∀ i, AlgOfSize g v (W i)) →
    (∀ t, (∀ j, D t (W (.inl j)) = 0) ∧ ∀ t' : T, D t (ξ t') = if t = t' then 1 else 0) →
    (∀ i b l, Bounded g (q i b l)) → ξ o = 1 →
    (∀ b, ξ b ≠ 0 → (∀ l ∈ Λ b, ξ l ≠ 0) ∧ ∀ i t, w i t = mvPolynomialDomain (Λ b) b ξ
      (fun l => aeval (Sum.elim (fun j => W (.inl j)) fun j => ξ j / ξ b) (q i b l)) (D t)) →
    f none ≠ 0 → (Matrix.of fun s t : T => D t (f (some s) / f none)).det ≠ 0 →
    ∃ h : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, Bounded (G g) h ∧ aeval W h ≠ 0 ∧
      ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : Fin (r + 1) → F), Specialises W (Sum.elim c x) →
        aeval (Sum.elim c x) h ≠ 0 → ∀ V : Finset (FinitePlace F), (∀ u ∉ V, GCondition_3 Λ u x) →
        logHeight x ≤ G g * (∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) + ∑ j, logHeight₁ (c j)) +
          G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def PointGeneratesCondition_6 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.Point K),
    S.GeneratesInProof P → ∀ D ≠ 0, DerivationIntegralIdentityCondition (fun D : Derivation S.E K K => S.homogeneousRestrictScalars D P) D → Infinite (S.addSubgroupPoint P)

def MvPolynomialHomogeneousCondition_5 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (g p : ℕ) (ι' : Type) [Fintype ι'] (σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k)
    (c : Fin p → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k), Homogeneous σ → S.AevalDerivationCondition σ c →
    Fintype.card ι' + S.r + p ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ i b l, (c i b l).totalDegree ≤ g) →
    ∀ (z : Fin (S.r + 1) → S.k) (P : S.G.Point S.E), P.SrcCompatAevalIffTgtData (fun l => algebraMap S.k S.E (z l)) → P.subringInProof_3 σ →
      (∃ H : AddSubgroup (S.G.Point S.E), Infinite H ∧ ∀ b ∈ H, (P + b).subringInProof_3 σ) ∨
        logHeight z ≤ G g * (S.ω.heightOneSpectrumValuation_2 z + ∑ i, coeffHeight (σ i) + ∑ a, ∑ b, ∑ l, coeffHeight (c a b l)) +
          G (g + finrank ℚ S.k) * (1 + Real.log |(discr S.k : ℝ)|)

def NumberFieldMvPolynomialCondition_139 : Prop :=
  ∀ (g m : ℕ) (F ι κ : Type) [Field F] [NumberField F] [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι F),
    Fintype.card ι + Fintype.card κ + m ≤ g → (∀ i, (f i).IsHomogeneous m) →
    (∀ x : ι → AlgebraicClosure F, (∀ i, aeval x (f i) = 0) → x = 0) → ∀ b, ∃ (N : ℕ) (a : κ → MvPolynomial ι F),
      ∑ i, a i * f i = X b ^ N ∧ ∀ i, (a i).totalDegree ≤ G g ∧
        coeffHeight (a i) ≤ G g * (∑ j, coeffHeight (f j) + finrank ℚ F)

def MvPolynomialLawCondition_2 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (g m n : ℕ) (σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k)
    (law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k), (∀ b, S.ω.Λ b = ∅) →
    Homogeneous σ → (∀ y : Fin (S.r + 1) → S.E, y ≠ 0 → (∀ i, aeval y (σ i) = 0) → ∃ P : S.G.Point S.E, P.SrcCompatAevalIffTgtData y) →
    (∀ (P Q : S.G.Point S.E) x y, P.subringInProof_3 σ → Q.subringInProof_3 σ → P.SrcCompatAevalIffTgtData x → Q.SrcCompatAevalIffTgtData y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).SrcCompatAevalIffTgtData fun l => aeval (Sum.elim x y) (law j l)) →
    m + n + S.r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∃ c : Fin (S.r + 1) → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k, S.AevalDerivationCondition σ c ∧
      ∀ i b l, (c i b l).totalDegree ≤ G g ∧
        coeffHeight (c i b l) ≤ G g * (∑ i, coeffHeight (σ i) + ∑ j, ∑ l, coeffHeight (law j l) + finrank ℚ S.k)

def ValuationConditionFramesCondition : Prop := ∀ G G', ValuationCondition G → BallEtaleSizedIteratesData G → CharZeroCardCondition_2 G G' → CharZeroIsAlgClosedCondition_100 G G'
def FramesCondition_2 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G → CharZeroModelCondition_8 G'
def GCondition_14 : Prop := CharZeroMvPolynomialCondition_19 → CharZeroMvPolynomialCondition_6 → PointGeneratesCondition_2 → PointGeneratesCondition_6
def GCondition_9 : Prop := PointGeneratesCondition_6 → ∀ G G' G'', ClosedConditionDimCondition 1 G G' → ClosedConditionDimCondition 1 G' G'' → BallEtaleSizedIteratesData G →
  CharZeroIsAlgClosedCondition_100 G G' → CharZeroModelCondition_8 G → MvPolynomialHomogeneousCondition_5 G''
def CorollariesLogCotangentCondition_28 : Prop := ∀ G, MvPolynomialHomogeneousCondition_5 G → CosetsUniform G (atSum G)
def CorollariesLogCotangentCondition_11 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → NumberFieldMvPolynomialCondition_139 G'
def CorollariesLogCotangentCondition_32 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → NumberFieldMvPolynomialCondition_139 G → MvPolynomialLawCondition_2 G'

end Corollaries.LogCotangent

import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.PrimcodableAlgebraicNumbersCondition
import P.EffectiveAbelianVarieties.RiemannForms.PrimcodableAlgebraicCondition
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SubIffIdeal

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix GaloisIsCommMonObjOfIsProperOfTheory NumberField IntermediateField

def ToLexCondition {p g : ℕ} [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p) (y : toLexInProof (Fin g) 9 → AlgebraicNumbers) : Prop :=
  ∀ a b : toLexInProof (Fin g) 9, ∃ b' t, SpanBoundArithmeticActionCondition.up b' = SpanBoundArithmeticActionCondition.up b + 3 • t ∧ y b' ≠ 0 ∧ ‖ι (y a)‖ ≤ ‖ι (y b')‖

def SubmoduleCondition_3 {p g : ℕ} [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p) (θ : ChartsAndUniformization.ZmultiplesCarrier (Fin g) → AlgebraicNumbers) (a₀ : ChartsAndUniformization.ZmultiplesCarrier (Fin g)) : Prop :=
  θ a₀ ≠ 0 ∧ ∀ a, ‖ι (θ a)‖ ≤ ‖ι (θ a₀)‖ ∧ ∃ b, 3 • b ∈ ChartsAndUniformization.submoduleInProof_19 (Fin g) ∧ ‖ι (θ (a + b))‖ = ‖ι (θ a₀)‖

def TableCondition {K : snocLast} (A : OverSpecGrpGaloisData K) : Prop := ∀ e g (F : AlgebraicNumbersChartOpensComplex A e g), ∃ k, ∃ X : UniformlyEncardCondition g k _ _, F.ChartMvPolynomialChartAtSourceData X

structure SpacePtsConditionCondition.AlgebraicNumbersDistIdentityTable {g k m : ℕ} (c : SpacePtsConditionCondition g k m) (K : snocLast) (δ : AlgebraicNumbers) : Prop where
  distIdentity_20 : ∀ l, SpanBoundArithmeticActionCondition.up l = 0 → ∀ a b : toLexInProof (Fin g) (16 * k), (∃ t, SpanBoundArithmeticActionCondition.up a = (16 * k / 9) • t) →
    (∃ t, SpanBoundArithmeticActionCondition.up b = (16 * k / 9) • t) →
      PrimeAlgebraicNumbersCondition_3 δ (c.table l a) (c.table l '' {b' | ∃ t, SpanBoundArithmeticActionCondition.up b' = SpanBoundArithmeticActionCondition.up b + (16 * k / 3) • t})
  fixed : ∀ l, ∀ a ∈ c.classes, ∀ t, SpanBoundArithmeticActionCondition.up l = (16 * denseInProof_2 g k / 3) • (SpanBoundArithmeticActionCondition.up a + k • t) →
    ∀ i j, PrimeAlgebraicNumbersCondition_4 K δ (c.value i l / c.value j l)

def ComputableNumberFieldCondition_13 (β : ℕ → ℕ) : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (K : snocLast) [NumberField K] n (A : OverSpecGrpGaloisData K),
  2 ≤ n → Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → DimCondition_2 (β n) n A →
    ∃ k m, ∃ c : SpacePtsConditionCondition (dim A) k m, 9 ∣ k ∧ c.IsAdmissibleImpl K n ∧ c.MatrixDerivationCondition (H n) ∧ c.DenMinpolyCondition A

def PrimcodableAlgebraicNumbersCondition_3 : Prop := ∀ [Primcodable AlgebraicNumbers], ComputableAlgebraicNumbersCondition →
  ∃ R : ((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ × ℕ → List AlgebraicNumbersCarrier, Computable R ∧ ∀ α δ n g H,
    (∀ x ∈ R (((α, δ), n), g, H), ∃ k m, ∃ c : SpacePtsConditionCondition g k m, 9 ∣ k ∧ c.IsAdmissibleImpl ℚ⟮α⟯ n ∧ c.AlgebraicNumbersFixedClassesPadic ℚ⟮α⟯ (2 * δ) ∧
      c.AlgebraicNumbersDistIdentityTable ℚ⟮α⟯ (3 * δ) ∧ ∀ A : OverSpecGrpGaloisData ℚ⟮α⟯, c.DenMinpolyCondition A → XIdentityGetCondition x A) ∧
    ∀ k m (c : SpacePtsConditionCondition g k m), 9 ∣ k → c.IsAdmissibleImpl ℚ⟮α⟯ n → c.AlgebraicNumbersFixedClassesPadic ℚ⟮α⟯ (2 * δ) → c.AlgebraicNumbersDistIdentityTable ℚ⟮α⟯ (3 * δ) →
      c.MatrixDerivationCondition H → ∃ x ∈ R (((α, δ), n), g, H), ∀ A : OverSpecGrpGaloisData ℚ⟮α⟯, c.DenMinpolyCondition A → XIdentityGetCondition x A

end ExplicitAbelianVarieties

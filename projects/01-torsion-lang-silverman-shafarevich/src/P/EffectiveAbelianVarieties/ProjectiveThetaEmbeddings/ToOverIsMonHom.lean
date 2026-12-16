import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.Embedding
import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.Base
import P.EffectiveAbelianVarieties.ComputableUniformBounds.Dense
import P.FaltingsHeightBounds.GaussValuationResidues.MonotoneFactorialCondition
import P.FaltingsHeightBounds.NeronModels.ArithmeticAbelianHeightsCondition
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights
open CategoryTheory AlgebraicGeometry AlgebraicNumberSetting ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 ThetaConstants ThetaConstants.repEqZero Matrix Module Additive NumberField
open Arithmetic.AbelianHeights (AbelianVariety TopFormModel)
open Arithmetic.AbelianHeights.AbelianVariety (sectionValue)
def CutOutInWeightEvenCondition : Prop := UniformBoundsCondition fun {h _} _ x _ _ => CutOutInWeightImpl (ExplicitAbelianVarieties.denseInProof h 4) x
def EvenArithmeticCondition : Prop := SubringSubmoduleCondition_2 fun _ W ε θ => ∀ R H, 0 < R → Even R → mvPolynomialWittVector_2 (subIffIdeal 4 ε θ) H → Arithmetic.AbelianHeights.Dual.GroundNumberFieldCondition_3 W R (2 * H)
variable {K : Ground} {A : AbelianVariety K} {m : ℕ}
abbrev avImpl (A : AbelianVariety K) : OverSpecGrpGaloisData K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
abbrev MatrixMvPolynomialMatrixZeroLocus (A : AbelianVariety K) : Type := AllData.MatrixMvPolynomialMatrixZeroLocus (avImpl A)
abbrev subalgebraEnd_2 (A : AbelianVariety K) : Type := A.toOver ⟶ A.toOver
abbrev matrixInProof_25 (g h : ℕ) : Type := ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin h)
abbrev MvPolynomialTotalDegreeCondition_33 (h : ℕ) : Type := V (Fin h) ⧸ addSubgroupInProof h
def up (A : AbelianVariety K) : RationalPointInProof A →+ MatrixMvPolynomialMatrixZeroLocus A := AllData.Pt.map (avImpl A) (i := RingHom.id K) (algebraMap K Q) (RingHom.comp_id _)
def overSpec {k : intermediateFieldAlgebraicNumbers_2} (l : K ≤ k) (s : Q ≃ₐ[k] Q) : DualCondition K := ⟨s.toRingEquiv, fun z m => s.commutes ⟨z, l m⟩⟩
def DerivationIsTranscendenceBasisDual (c : Embedding A m) (y : MatrixMvPolynomialMatrixZeroLocus A → Fin m → Q) : Prop := ∀ P : MatrixMvPolynomialMatrixZeroLocus A, ∃ j, SubalgebraCondition (A := A) (i := algebraMap K Q) P (c.U j) ∧
  y P = fun i => sectionValue P.xIdentity_2 _ (c.s j i)
def push (f : A.toOver ⟶ A.toOver) (P : MatrixMvPolynomialMatrixZeroLocus A) : MatrixMvPolynomialMatrixZeroLocus A := ofMul (P.hom ≫ f)
def submoduleCompletion {e : Q →+* ℂ} {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ EncArrTopEncData (avImpl A) e) (Λ : AddSubgroup (Fin g → ℂ))
    (u : AddSubgroup ((Fin g → ℂ) × MatrixMvPolynomialMatrixZeroLocus A)) : Prop := (∀ a, mapsToIdentity Ω a ∈ Λ ↔ j a = 0) ∧
  ∀ a P, (mapsToIdentity Ω a, P) ∈ u ↔ j a = AllData.Pt.map (avImpl A) e rfl P
structure RankMatrixCondition (c : Embedding A m) (e : Q →+* ℂ) (y : MatrixMvPolynomialMatrixZeroLocus A → Fin m → Q) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ)
    (j : V (Fin A.dim) →+ EncArrTopEncData (avImpl A) e) (Λ : AddSubgroup (Fin A.dim → ℂ)) (u : AddSubgroup ((Fin A.dim → ℂ) × MatrixMvPolynomialMatrixZeroLocus A)) : Prop where
  isTranscendenceBasisEqTrdeg : DerivationIsTranscendenceBasisDual c y
  tr : subringInProof_7 (avImpl A) Ω j
  grImpl : submoduleCompletion Ω j Λ u
  base : Base Λ u
  polynomialMvPolynomial : ∃ H ϑ, AddSubgroupMatrixWIdentityData Λ H ϑ ∧ (∀ a b, (relIndexIdentity H (mapsToIdentity Ω a) (mapsToIdentity Ω b)).im = sym a b) ∧ (∀ z, ϑ z ≠ 0) ∧
    (∀ z P, (z, P) ∈ u → ∃ κ : ℂ, ϑ z = κ • (e ∘ y P)) ∧ (∀ z w (κ : ℂ), ϑ z = κ • ϑ w → z - w ∈ Λ) ∧
    ∀ z (κ : ℂ) η, ϑ z = κ • (e ∘ η) → ∃ P, (z, P) ∈ u
def elimInr (P : ∀ {K : Ground} [NumberField K] {A : AbelianVariety K} {m : ℕ}, Embedding A m → Prop) : Prop :=
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K) (m : ℕ) (c : Embedding A m), P c
def ElimInrInjectiveCondition : Prop := elimInr fun {K _ A _} c => (∃ y, DerivationIsTranscendenceBasisDual c y) ∧ Function.Injective (up A) ∧ ∀ y, DerivationIsTranscendenceBasisDual c y → (∀ P, y P ≠ 0) ∧
  (∀ P P', IdealIndRenameBindData (y P) (y P') → P = P') ∧ (∀ (s : DualCondition K) P, IdealIndRenameBindData (y (s • P)) (s.1 ∘ y P)) ∧ (∀ P, ht (y (up A P)) = c.height P) ∧
  ∀ S : Set (RationalPointInProof A), (∀ O : A.toOver.left.Opens, Nonempty O → ∃ P ∈ S, SubalgebraCondition P O) → ∀ P, P ∈ isAlgClosedIsLocalRing y (up A '' S)
def ElimInrEmbeddingCondition : Prop := elimInr fun c => ∀ e, ∃ y Ω j Λ u, RankMatrixCondition c e y Ω j Λ u
structure EmbeddingDimAddSubgroupToOverData (c : Embedding A m) where
  (e : Q →+* ℂ) (ε : ℚ → Q) (M k : snocLast) (X : Ab M e ε (Fin A.dim)) (y : MatrixMvPolynomialMatrixZeroLocus A → Fin m → Q) (j : V (Fin A.dim) →+ EncArrTopEncData (avImpl A) e)
  (Λ : AddSubgroup (Fin A.dim → ℂ)) (u : AddSubgroup ((Fin A.dim → ℂ) × MatrixMvPolynomialMatrixZeroLocus A)) (π : ZmultiplesCarrier (Fin A.dim) →+ MatrixMvPolynomialMatrixZeroLocus A)
  (W : Matrix (Fin (8 * A.dim)) (Fin (8 * A.dim)) ℂ) (φ : Fin 8 → ZmultiplesCarrier (Fin (8 * A.dim)) →ₗ[ℚ] ZmultiplesCarrier (Fin A.dim)) (l : ℕ) (κ : ℂ)
  (θ : ZmultiplesCarrier (Fin (8 * A.dim)) → Q)
  existsNumberFieldFinrank : NumberField M
  emb : RankMatrixCondition c e y X.Ω j Λ u
  analyticAtGtPolynomial : ∀ a, AllData.Pt.map (avImpl A) e rfl (π a) = j (existsEncArr a)
  un : subfieldInProof_2 X π W φ l
  mvPolynomialDvdAeval : Arithmetic.AbelianHeights.Dual.MatrixCastAddCondition_2 π.ker φ
  minpolyIdentity : AlgebraicNumbersMatrixIntermediate e W κ ε θ
  le : K ≤ k
  fd : FiniteDimensional ℚ k ∧ finrank ℚ k ≤ mapDomainEqDegree 1 A.dim * finrank ℚ K
  fix : ∀ (s : Q ≃ₐ[k] Q) (P : MatrixMvPolynomialMatrixZeroLocus A), 8 • P = 0 → overSpec le s • P = P
  law : subringInProof k ε θ fun s N U => ∀ a, N • a ∈ submoduleInProof_19 _ → ∀ i, overSpec le s • π (φ i a) = π (φ i (U a))
def ElimInrGroundCondition : Prop := elimInr fun c => Nonempty (EmbeddingDimAddSubgroupToOverData c)
def DerivationSubringCondition (P : ∀ {K : Ground} [NumberField K] {A : AbelianVariety K} {m : ℕ} {c : Embedding A m}, EmbeddingDimAddSubgroupToOverData c → Prop) : Prop :=
  elimInr fun c => ∀ s : EmbeddingDimAddSubgroupToOverData c, P s
variable {c : Embedding A m}
def EmbeddingDimAddSubgroupToOverData.Hom (s : EmbeddingDimAddSubgroupToOverData c) : Set (ZmultiplesCarrier (Fin A.dim) →ₗ[ℚ] ZmultiplesCarrier (Fin (8 * A.dim))) := {ψ | MatrixCondition_7 s.X.Ω s.W ψ ∧ ∀ a, s.π a = 0 → ψ a ∈ submoduleInProof_19 _}
def MatrixDimCondition : Prop := DerivationSubringCondition fun {_ _ A _ _} s => ∃ ψ : Fin 8 → matrixInProof_25 A.dim (8 * A.dim), (∀ i, ψ i ∈ s.Hom ∧ MatrixSymCondition s.X.Ω s.W 1 (ψ i)) ∧ (∀ b, b = ∑ i, ψ i (s.φ i b)) ∧
  (∀ a, ψ 4 a ∈ submoduleInProof_19 _ → s.π a = 0) ∧ (∀ C y, MatrixSymCondition s.W s.W C y → MatrixSymCondition s.X.Ω s.W C (y ∘ₗ ψ 4)) ∧
  ∀ (f : subalgebraEnd_2 A) i, IsMonHom f → ∃ (a : matrixInProof_25 A.dim A.dim) (y : matrixInProof_25 (8 * A.dim) (8 * A.dim)), MatrixCondition_7 s.X.Ω s.X.Ω a ∧ (∀ b, push f (s.π b) = s.π (a b)) ∧ MatrixCondition_7 s.W s.W y ∧
    (∀ b ∈ submoduleInProof_19 _, y b ∈ submoduleInProof_19 _) ∧ y ∘ₗ ψ 4 = s.l • (ψ i ∘ₗ a)
def IsAlgClosedCharZeroCondition_4 : Prop := DerivationSubringCondition fun s => ∀ ψ ∈ s.Hom, ∀ (γ : Q ≃ₐ[s.k] Q) a a', overSpec s.le γ • s.π a = s.π a' →
  IdealIndRenameBindData (subIffIdeal 4 s.ε s.θ (ψ a')) (γ ∘ subIffIdeal 4 s.ε s.θ (ψ a))
def UniformBoundsGeneralPosition_2 (P : ∀ {K : Ground} [NumberField K] {A : AbelianVariety K} {m : ℕ} {c : Embedding A m} (_ : EmbeddingDimAddSubgroupToOverData c) {T : Type}
    [AddCommGroup T], (T → toLexInProof (Fin (8 * A.dim)) 4 → Q) → (ZmultiplesCarrier (Fin (8 * A.dim)) →+ T) → (T →+ MvPolynomialTotalDegreeCondition_33 (8 * A.dim)) → Prop) : Prop :=
  DerivationSubringCondition fun s => ∀ (T : Type) [AddCommGroup T] x τ ρ, MvPolynomialAevalCondition (T := T) s.e s.W x τ ρ → P s x τ ρ
def AlgebraicIndependentIntermediate (s : EmbeddingDimAddSubgroupToOverData c) {T : Type} [AddCommGroup T] (ρ : T →+ MvPolynomialTotalDegreeCondition_33 (8 * A.dim)) (ψ : matrixInProof_25 A.dim (8 * A.dim)) (f : MatrixMvPolynomialMatrixZeroLocus A →+ T) : Prop :=
  ∀ N : Matrix _ _ ℂ, (∀ a, mapsToIdentity s.W (existsEncArr (ψ a)) = N *ᵥ mapsToIdentity s.X.Ω (existsEncArr a)) → ∀ z P (b : V (Fin (8 * A.dim))), (z, P) ∈ s.u → mapsToIdentity s.W b = N *ᵥ z → ρ (f P) = b
def BallAlgebraicIndependentCondition : Prop := UniformBoundsGeneralPosition_2 fun {_ _ A _ _} s T _ x τ ρ => ∃ F : matrixInProof_25 A.dim (8 * A.dim) → MatrixMvPolynomialMatrixZeroLocus A →+ T, (∀ ψ ∈ s.Hom, AlgebraicIndependentIntermediate s ρ ψ (F ψ) ∧ CoeffEvalCondition s.y (x ∘ F ψ) ∧
    (∀ a, F ψ (s.π a) = τ (ψ a)) ∧ ((∀ a, ψ a ∈ submoduleInProof_19 _ → s.π a = 0) → Function.Injective (F ψ)) ∧
    (∀ ψ' ∈ s.Hom, F (ψ - ψ') = F ψ - F ψ') ∧ ∀ (f : subalgebraEnd_2 A) (a : matrixInProof_25 A.dim A.dim), IsMonHom f → ψ ∘ₗ a ∈ s.Hom → (∀ b, push f (s.π b) = s.π (a b)) →
      ∀ P, F (ψ ∘ₗ a) P = F ψ (push f P))
def SubmoduleCondition_7 : Prop := UniformBoundsGeneralPosition_2 fun s _ _ x _ ρ => ∀ ψ ∈ s.Hom, ∀ f (C : ℕ), AlgebraicIndependentIntermediate s ρ ψ f → MatrixSymCondition s.X.Ω s.W C ψ →
  ∀ P, subringMonomial (ht ∘ x) (f P) ≤ (16 * C + 1) * subringMonomial (ht ∘ s.y) P
def ToOverIsMonHomCondition : Prop := DerivationSubringCondition fun {K _ A _ _} s => ∀ f : A.toOver ⟶ A.toOver, IsMonHom f → (∀ P P', push f (P + P') = push f P + push f P') ∧
  (∀ (γ : DualCondition K) P, push f (γ • P) = γ • push f P) ∧ (∀ P : RationalPointInProof A, up A (ofMul (toMul P ≫ f)) = push f (up A P)) ∧
  ∃ N : Matrix _ _ ℂ, ∀ z P, (z, P) ∈ s.u → (N *ᵥ z, push f P) ∈ s.u
def SubfieldSubringCondition : Prop := DerivationSubringCondition fun {_ _ A _ _} s => ∀ S : Set (RationalPointInProof A), GeneratesInProof S → ∀ p n : ℕ, p.Prime → ¬ p ∣ n → ∀ P : MatrixMvPolynomialMatrixZeroLocus A, n • P = 0 →
  P ∈ AddSubgroup.closure {P' | ∃ (f : subalgebraEnd_2 A) (b : MatrixMvPolynomialMatrixZeroLocus A) (n' : ℕ), IsMonHom f ∧ b ∈ isAlgClosedIsLocalRing s.y (AddSubgroup.closure (up A '' S)) ∧ ¬ p ∣ n' ∧ n' • b = 0 ∧
    P' = push f b}
def integralBound (g d B : ℕ) : ℕ := (B + 2 * d) ^ ack 8 g
def AlgebraicNumbersIsAlgebraicCondition : Prop := UniformBoundsGeneralPosition_2 fun {_ _ A _ _} s _ _ x τ _ => A.dim ≠ 0 →
  FiniteDimensionalCardInjAckData s.k (ack 5 A.dim) (ExplicitAbelianVarieties.denseInProof (8 * A.dim) 4) x (subIffIdeal 4 s.ε s.θ) τ
def HeightCanonCondition : Prop := DerivationSubringCondition fun {_ _ A _ c} s => arithmeticAbelianHeights_3 c.height ∧ ∀ P, c.canonInProof P = subringMonomial (ht ∘ s.y) (up A P)
def MvPolynomialAnalyticOnNhdCondition : Prop := UniformBoundsGeneralPosition_2 fun {_ _ A _ c} s _ _ x _ ρ => ∀ ψ ∈ s.Hom, ∀ f C, AlgebraicIndependentIntermediate s ρ ψ f → MatrixSymCondition s.X.Ω s.W C ψ → ∀ P : RationalPointInProof A,
  subringMvPolynomial_3 s.k (x (f (up A P))) ∧ subringMonomial (ht ∘ x) (f (up A P)) ≤ (16 * C + 1) * c.canonInProof P
def IsAlgClosedMvPolynomialCondition_2 : Prop := DerivationSubringCondition fun {K _ A _ c} s => A.dim ≠ 0 → ∀ B (t : ℝ), Lw (ack 5 A.dim) (mapDomainEqDegree 1 A.dim * finrank ℚ K) B →
  GeneratesInProof {P | c.canonInProof P ≤ t} → 1 ≤ integralBound A.dim (finrank ℚ K) B * t ∧ mvPolynomialWittVector_2 (subIffIdeal 4 s.ε s.θ) (integralBound A.dim (finrank ℚ K) B * t)
def ElimInrAckCondition : Prop := SmallPointsDescent.Small → elimInr fun {K _ A _} c =>
  {P | (ack 11 (A.dim + finrank ℚ K) : ℕ) * c.canonInProof P ≤ 1}.encard ≤ (ack 11 (A.dim + finrank ℚ K) : ℕ)
def DimGeneratesCondition_2 : Prop := DerivationSubringCondition fun {K _ A _ c} s => A.dim ≠ 0 → ∀ t H : ℝ, 0 ≤ t → GeneratesInProof {P | c.canonInProof P ≤ t} → mvPolynomialWittVector_2 (subIffIdeal 4 s.ε s.θ) H →
  ∃ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.AlgebraicClosureIsInertiaAtCondition w) ∧
    ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ integralBound A.dim (finrank ℚ K) 0 * (H + t + 1)
def DimTopFormModelCondition : Prop := DerivationSubringCondition fun {K _ A _ _} s => A.dim ≠ 0 → ∀ H, mvPolynomialWittVector_2 (subIffIdeal 4 s.ε s.θ) H → ∀ ω : TopFormModel K A.functionField A.dim,
  ω.Regular → Arithmetic.AbelianHeights.Neron.EventuallyDegreeBelowCondition ω (H + (ack 31 A.dim : ℕ))
def GroundNumberFieldCondition_4 : Prop := ∀ (K : Ground) [NumberField K] (A : AbelianVariety K) (H H' : ℝ), (H ≤ H' → Below A H → Below A H') ∧
  ∀ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)), 1 ≤ H → (∀ w ∉ S, A.AlgebraicClosureIsInertiaAtCondition w) → ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ H → H' ≤ H →
    (∀ ω : TopFormModel K A.functionField A.dim, ω.Regular → Arithmetic.AbelianHeights.Neron.EventuallyDegreeBelowCondition ω H') → Below A H
def GroundAbelianVarietyCondition_3 : Prop := ∀ (K : Ground) (A : AbelianVariety K) (S S' : Set (RationalPointInProof A)) (N : ℕ), N ≠ 0 →
  (∀ P ∈ S, N • P ∈ AddSubgroup.closure S') → GeneratesInProof S → GeneratesInProof S'
def PrimrecPrimrecRelCondition_2 : Prop := ∀ g d, 4 * ack 11 (g + d) ^ 3 + ack 31 g * ack 11 (g + d) ≤ ack 32 (g + d) ∧
  integralBound g d (ack 7 (ack 5 g + mapDomainEqDegree 1 g * d)) ≤ ack 11 (g + d)
def GroundNumberFieldCondition_14 : Prop := NumberFieldFinrankCondition_21
def GroundNumberFieldCondition_28 : Prop := ∀ (K : Ground) [NumberField K] (A : AbelianVariety K), (∃ m, Nonempty (Embedding A m)) ∧
  ∃ ω : TopFormModel K A.functionField A.dim, ω.Regular

end CanonicalHeights

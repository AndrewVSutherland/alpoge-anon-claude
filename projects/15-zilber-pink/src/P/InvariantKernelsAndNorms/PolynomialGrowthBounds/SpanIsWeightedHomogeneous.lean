import P.PureShimuraBounds.PolydiscPointCounting.Nonnegative
import P.InvariantKernelsAndNorms.FixedLocusForms.SpanDifferentiableOn
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.SubmonoidEndIntermediateField

set_option autoImplicit false
noncomputable section
namespace PureShimura.AevalIdentityDenseConditionCondition
open Matrix Complex MvPolynomial
open W hiding MvPolynomialSubringCondition_3 PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open AutomorphicForms (Bd adjoinEqA StarCastGtCondition cardEqT kroneckerMapEqTrace)
open InvariantKernel hiding SubsemiringDepCoprimeCondition LocMeasureCondition_3 AddSubgroupFamCondition AddSubgroupLinearIndependent HImageDisjointAckConditionCondition SubsemiringDepMatrixCondition_2
open FixedLocusForms (AddSubgroupDiffDifferentiableData rootsInProof)
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity spanBound matrixInProof_36 toR derivationInProof SubringIsHomogeneousOneData PrimesPminLogPminData)

def logBound_19 : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ τ ∈ pNeEval g, ∀ N : ℕ, 0 < N → ∃ T : Finset ℂ, T.card ≤ 8 * (M * N) ^ (4 * g + 2) ∧
  ∀ σ : ℂ ≃+* ℂ, (∀ z, z ^ (2 * (M * N) ^ 2) = 1 → σ z = z) → SiegelModularVarieties.IdealIndRenameBindData (spanBound M τ) (σ ∘ spanBound M τ) → ∀ i j,
    σ (spanBound (M * N) τ i / spanBound (M * N) τ j) ∈ T
def SubmoduleMvPolynomialCondition {A κ : Type} [Fintype κ] (X : Set A) (B : ℝ) (k : ℕ) (a : A → ℂ) (b : A → κ → ℂ) : Prop := W.SubmoduleMvPolynomialCondition X B k a b ∧
  ∀ y ∈ X, ∀ (l : ℂ) (β : ℝ), (∀ i, PowLePowRightOneLeTwoCondition β (l * b y i)) → PowLePowRightOneLeTwoCondition (B + k * β) (l ^ k * a y)
section
variable {A κ : Type} (X : Set A)
structure subringInProof_5 (wt : κ → ℕ) (z : A → κ → ℂ) (e Δ Q : ℕ) (B : ℝ) : Prop where
  vanishingIdealEqIdeal : ∀ j j' P P', IsWeightedHomogeneous wt P j → IsWeightedHomogeneous wt P' j' → (∀ y ∈ X, eval (z y) (P * P') = 0) →
    (∀ y ∈ X, eval (z y) P = 0) ∨ ∀ y ∈ X, eval (z y) P' = 0
  deg : ∀ j n (P : Fin n → MvPolynomial κ ℂ), (∀ i, IsWeightedHomogeneous wt (P i) j) →
    LinearIndependent ℂ (fun i (y : X) => eval (z y) (P i)) → n ≤ Δ * (j + 1) ^ e
  pts : ∃ S ⊆ X, (∀ y ∈ S, ∃ l : ℂ, l ≠ 0 ∧ ∀ i, PowLePowRightOneLeTwoCondition B (l ^ wt i * z y i)) ∧ ∀ j ≤ Q, ∀ P, IsWeightedHomogeneous wt P j →
    (∀ y ∈ S, eval (z y) P = 0) → ∀ y ∈ X, eval (z y) P = 0
end
def MvPolynomialCardCondition : Prop := ∀ e, ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (X : Set A) (a : A → ℂ) (b : A → κ → ℂ) (k Δ : ℕ) (B : ℝ),
  0 < k → 0 ≤ B → subringInProof_5 X (fun o : Option κ => o.elim k fun _ => 1) (fun y o => o.elim (a y) (b y)) e Δ ((Δ + k + 2) ^ c) B →
  (∃ I : Fin (e + 1) → κ, AlgebraicIndependentIntermediate X fun y => b y ∘ I) → Int X Set.univ k a b → ∃ d, d ≠ 0 ∧
    PowLePowRightOneLeTwoCondition ((Δ + k + Fintype.card κ + B + 2) ^ c) d ∧ SubmoduleMvPolynomialCondition X ((Δ + k + Fintype.card κ + B + 2) ^ c) k (fun y => d * a y) b
def CardConditionSpanBoundCondition : Prop := ∀ g, SiegelModularVarieties.PrimesPminLogPminData fun M => ∃ c : ℕ, ∀ τ ∈ SiegelModularVarieties.pNeEval g, ∀ (B : ℝ) (N : ℕ), 0 ≤ B → 0 < N → CardCondition B (SiegelModularVarieties.spanBound M τ) →
  CardCondition ((B + N + 2) ^ c) (SiegelModularVarieties.spanBound (M * N) τ) ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ i j, (α i j).den ∣ N) →
    CardCondition ((B + N + 2) ^ c) (Sum.elim (fun i => SiegelModularVarieties.spanBound M (SiegelModularVarieties.castToBlocks α τ) i ^ 2)
      fun i => ((matrixInProof_8 α).toBlocks₂₁ * τ + (matrixInProof_8 α).toBlocks₂₂).det * SiegelModularVarieties.spanBound M τ i ^ 2)
def CastTraceCondition : Prop := ∀ g, SiegelModularVarieties.PrimesPminLogPminData fun M => ∃ c : ℕ, ∀ τ ∈ SiegelModularVarieties.pNeEval g, ∀ (N : ℕ) (U : Set (SiegelModularVarieties.matrixSymplecticGroup g ℤ)),
  (∀ A ∈ U, (∀ A' ∈ U, A * A' = A' * A) ∧ SiegelModularVarieties.ofRealIdentity τ * A.map Int.cast = A.map Int.cast * SiegelModularVarieties.ofRealIdentity τ ∧
    -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ N) →
  SiegelModularVarieties.ofRealIdentity τ ∈ Submodule.span ℝ ((fun A => A.map Int.cast) '' U) → CardCondition ((N + 2) ^ c) (SiegelModularVarieties.spanBound M τ)
def ContainsSpecialLinearCardCondition_2 : Prop := ∀ g, PrimesPminLogPminData fun M => ∃ c : ℕ, ∀ τ ∈ pNeEval g, ∀ τ' ∈ pNeEval g, ∀ φ (N : ℕ) (B : ℝ) (Λ : Pt g), 0 ≤ B → DetToRCondition N τ τ' φ →
  matrixInProof_36 τ' * matrixInProof_8 φ = Λ * matrixInProof_36 τ → CardCondition B (spanBound M τ) →
    CardCondition ((B + N + 2) ^ c) (Sum.elim (fun i => spanBound M τ i ^ 2) fun i => Λ.det * spanBound M τ' i ^ 2)
def PosDefSubmoduleCondition : Prop := ∀ m, ∃ c : ℕ, ∀ (Q A : FlipCondition m ℝ) (U : Set (FlipCondition m ℤ)) (B : ℕ), Q.PosDef → A ^ 3 = -A →
  A ∈ Submodule.span ℝ (SiegelModularVarieties.matrixInProof_33 '' U) → (∀ u ∈ U, (∀ i j, |u i j| ≤ B) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧
    (SiegelModularVarieties.matrixInProof_33 u)ᵀ * Q = -(Q * SiegelModularVarieties.matrixInProof_33 u)) → ∃ d : ℕ, 0 < d ∧ d ≤ (B + 2) ^ c ∧ ∀ i j, PowLePowRightOneLeTwoCondition (c * Real.log (B + 2)) (d * (I * A i j)) ∧
      ∀ σ : ℂ ≃+* ℂ, (σ (I * A i j)).re = 0
section
variable {g : ℕ} (D : Dt) (τ : MatrixMvPolynomialCondition D.n ℝ → Pt g)
def BtImpl (B₀ : FrameMatrix D.L D.y₀) (p b : ℕ) (𝒥 : MatrixMvPolynomialCondition D.n ℝ → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) (T : ℕ) (B : ℝ) : Prop := CardCondition B (Sum.elim
  (fun S : {S : Matrix (Fin D.n) (Fin (existsFderivContDiff D)) ℤ // ∀ j, instValuationSubringMax D y (cardIdentity_2 (Sᵀ j)) ≤ T} => 𝒥 y * mulIdentity_5 D B₀ y S ^ p)
  fun S : {S : Matrix (idealMvPowerSeries_2 g) (Fin g) ℤ // ∀ j, |(fun i => (S i j : ℝ)) ⬝ᵥ (J (Fin g) ℝ * ofRealIdentity (τ y)) *ᵥ fun i => (S i j : ℝ)| ≤ T} =>
    psImpl (τ y) S ^ b)
variable (M p b : ℕ) (𝒥 : MatrixMvPolynomialCondition D.n ℝ → ℂ) (Γ : Subgroup (memPts D.n)) (B c : ℕ)
def ModelEmbZetaZetaData : Prop := ∀ γ ∈ Γ, ∀ T y, submoduleAddSubmonoid D T y →
  CardCondition ((B + T + 2) ^ c) (Sum.elim (fderivEqAdd D τ M b 𝒥 (arithmeticAction γ y)) (D.castGt (adjoinEqA D γ) y ^ p • fderivEqAdd D τ M b 𝒥 y))
def MvPolynomialMemEvalIsPrimeData (l : FlipCondition D.n ℚ) (k : ℕ) : Prop := ∃ m ≤ (B + k + 2) ^ c, ∃ φ : MatrixMvPolynomialCondition D.n ℝ → Fin m → ℂ,
  Span D (subgroupRingAut D (matrixInProof_6 l)) (mvPowerSeries_2 D Γ l (p * k)) φ ∧ ∀ T y, aevalIff_2 l y = y → submoduleAddSubmonoid D T y →
    CardCondition ((B + T + k + 2) ^ c) (Sum.elim (fun i => fderivEqAdd D τ M b 𝒥 y i ^ k) (φ y))
end
def IntermediateFieldAevalIffCondition : Prop := ∀ p b, ElimInrCondition_3 fun c _ D _ l _ τ B => ∀ 𝒥 B₀, IsFrame D.L D.y₀ D.y₀ B₀ → intermediateFieldInProof D l τ p b 𝒥 → ∃ s : ℂ, s ≠ 0 ∧
  ∀ T y, aevalIff_2 l y = y → submoduleAddSubmonoid D T y → ∀ T' ≥ (B + T + 2) ^ c, BtImpl D τ B₀ p b (fun x => s * 𝒥 x) y T' ((T' + 2) ^ c)
def IsHomogeneousAdjoinCondition : Prop := ∀ e, ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (X : Set A) (z : A → κ → ℂ) (Δ : ℕ) (B : ℝ), 0 ≤ B →
  subringInProof_5 X (fun _ => 1) z e Δ ((Δ + 2) ^ c) B → AnalyticAtInjectiveCondition_2 X z e → ∃ (δ m : ℕ) (𝒟 : Fin m → MvPolynomial κ ℂ), δ + m ≤ (Δ + 2) ^ c ∧
    (∀ y ∈ X, ∃ j, eval (z y) (𝒟 j) ≠ 0) ∧ ∀ j, (𝒟 j).IsHomogeneous δ ∧ (∀ μ, PowLePowRightOneLeTwoCondition ((Δ + Fintype.card κ + B + 2) ^ c) ((𝒟 j).coeff μ)) ∧
      ∀ k f i (P Q : MvPolynomial κ ℂ), Int X Set.univ k f z → P.IsHomogeneous (i + k) → Q.IsHomogeneous i → (∃ y ∈ X, eval (z y) Q ≠ 0) →
        (∀ y ∈ X, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ, R.IsHomogeneous (δ + k) ∧
          ∀ y ∈ X, eval (z y) Q ≠ 0 → f y * eval (z y) (𝒟 j) = eval (z y) R
def SubmonoidEndIntermediateField : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ q p b c₁, 0 < b → ArithmeticActionDenCondition g M b → FinrankConditionDimCondition fun c D B _ t => ∀ r τ 𝒥 Γ k,
  submonoidEnd_2 (g := g) D 1 r τ B q → intermediateFieldInProof D 1 τ p b 𝒥 → MatrixZModCondition D Γ B → ModelEmbZetaZetaData D τ M p b 𝒥 Γ B c₁ →
  (∀ i B' l, KInProof D B' (t i) l → MvPolynomialMemEvalIsPrimeData D τ M p b 𝒥 Γ (B + B') c₁ l k) → MvPolynomialMemEvalIsPrimeData D τ M p b 𝒥 Γ B c 1 k
def ContainsSpecialLinearSubmonoidEnd : Prop := ∀ g, SiegelModularVarieties.PrimesPminLogPminData fun M => ∀ D₀ n q p b c₁, IsStarProjectionCondition D₀ → ContainsSpecialLinearImpl D₀ → 0 < b → 0 < p → ArithmeticActionDenCondition g M b → ∃ c : ℕ,
  ∀ D ι r τ B 𝒥 Γ d k, IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι B B → submonoidEnd_2 (g := g) D 1 r τ B q → intermediateFieldInProof D 1 τ p b 𝒥 → MatrixZModCondition D Γ B → d ≤ B →
    SubmoduleLiftCondition D 1 τ (fun _ => Γ) D.X d → ModelEmbZetaZetaData D τ M p b 𝒥 Γ B c₁ → MvPolynomialMemEvalIsPrimeData D τ M p b 𝒥 Γ B c 1 k
section
variable (D : Dt) (y₀ : MatrixMvPolynomialCondition D.n ℝ) (t : Fin 2 → FlipCondition D.n ℚ) (η : ℝ) (Γ : Subgroup (memPts D.n)) (B T k : ℕ)
def FamImpl (β : ℝ) (F : AddSubgroupDiffDifferentiableData D) : Prop := (∀ l x, (∀ i, KInProof D B (t i) (l i)) → AevalIffSubgroupCondition D y₀ t η T l x → CardCondition β fun i => F i (l i) x) ∧
  ∀ i l, KInProof D B (t i) l → ∃ (m : ℕ) (φ : MatrixMvPolynomialCondition D.n ℝ → Fin m → ℂ), m ≤ β ∧ Span D (subgroupRingAut D (matrixInProof_6 l)) (mvPowerSeries_2 D Γ l k) φ ∧
    ∀ y, aevalIff_2 l y = y → submoduleAddSubmonoid D T y → F i l y ≠ 0 ∧ (CardCondition β fun o : Option (Fin m) => o.elim (F i l y) (φ y)) ∧
      ∀ γ ∈ Γ, CardCondition β ![F i (isAlgebraicIff γ * l * isAlgebraicIff γ⁻¹) (arithmeticAction γ y), D.castGt (adjoinEqA D γ) y ^ k * F i l y]
end
def NumberFieldGeneralPositionCondition : Prop := ∀ η > 0, FinrankConditionDimCondition fun c D X y₀ t => ∀ Γ Y B k β F, MatrixZModCondition D Γ Y → (X + Y + k + 2) ^ c ≤ B → 0 ≤ β →
  FamImpl D y₀ t η Γ B (B ^ c) k β F → ∃ (r : ℕ) (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) (w : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧
    Span D D.X (mvPowerSeries_2 D Γ 1 k) z ∧ w ≤ (X + Y + k + 2) ^ c ∧ rootsInProof D Γ w v ∧ ∀ l y, KInProof D B (t 0) l → aevalIff_2 l y = y → submoduleAddSubmonoid D B y → v y ≠ 0 →
      CardCondition ((B + β + 2) ^ c) fun o : Option (Fin r) => o.elim (F 0 l y) (z y)
def DetSubmonoidEndCondition : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ n q p b c₁, ∃ c : ℕ, ∀ (D : Dt) l l' r r' τ τ' B B₀ 𝒥 zetaInProof_4 γ φ y, D.n ≤ n → IsStarProjectionCondition D →
  |(isKillingDistinct D.L ℤ).det| ≤ (B : ℕ) → IsFrame D.L D.y₀ D.y₀ B₀ → submonoidEnd_2 (g := g) D l r τ B q → submonoidEnd_2 D l' r' τ' B q → γ ∈ D.subMembership 3 → aevalIff_2 l y = y →
  aevalIff_2 l' (arithmeticAction γ y) = arithmeticAction γ y → submoduleAddSubmonoid D B y → DetToRCondition B (τ y) (τ' (arithmeticAction γ y)) φ → 𝒥 y ≠ 0 → zetaInProof_4 (arithmeticAction γ y) ≠ 0 → (∀ T ≥ (B + 2) ^ c₁,
    BtImpl D τ B₀ p b 𝒥 y T ((T + 2) ^ c₁) ∧ BtImpl D τ' B₀ p b zetaInProof_4 (arithmeticAction γ y) T ((T + 2) ^ c₁)) →
  CardCondition ((B + 2) ^ c) (Sum.elim (fderivEqAdd D τ' M b zetaInProof_4 (arithmeticAction γ y)) (D.castGt (adjoinEqA D γ) y ^ p • fderivEqAdd D τ M b 𝒥 y))
def AddSubgroupFamCondition : Prop := IsAlgClosedIsTranscendenceBasis addSubgroupInProof_2 (fun τ : ℕ × ℝ => 0 < τ.1 ∧ 0 < τ.2) fun c τ D X y₀ t => ∀ M k B T, 0 < M → 3 ∣ M →
  ∃ F, FamImpl D y₀ t τ.2 (D.subMembership M) B T (τ.1 * k) ((X + M + k + B + T + 2) ^ c) F
def AddSubgroupLinearIndependent : Prop := IsAlgClosedIsTranscendenceBasis addSubgroupInProof_2 (fun w₀ : ℕ => 0 < w₀) fun c w₀ D X _ t => ∀ M w B, 0 < M → 3 ∣ M → w₀ ∣ w →
  ∃ (r : ℕ) (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) (w' : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.subringInProof_4 M w) z ∧
    w' ≤ (X + M + w + 2) ^ c ∧ rootsInProof D (D.subMembership M) w' v ∧ ∀ l y, KInProof D B (t 0) l → aevalIff_2 l y = y → submoduleAddSubmonoid D B y → v y ≠ 0 → z y ≠ 0 →
      CardCondition ((X + M + w + B + 2) ^ c) (z y)

end PureShimura.AevalIdentityDenseConditionCondition

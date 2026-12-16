import P.InvariantKernelsAndNorms.InvariantDistanceBounds.InfDistIsBounded

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel
open Matrix Complex
open W hiding PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open AutomorphicForms (Bd adjoinEqA StarCastGtCondition cardEqT kroneckerMapEqTrace)
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity spanBound matrixInProof_36 toR derivationInProof SubringIsHomogeneousOneData PrimesPminLogPminData)
open MvPolynomial

section
variable {g : ℕ}
def traceLeMul {R : Type} [CommRing R] (A : matrixSymplecticGroup g R) : R := -(J (Fin g) R * Aᵀ * J (Fin g) R * A).trace
def TrdegOverCondition {a b : Type} (N : ℕ) (A : Matrix a b ℚ) : Prop := ∃ q, 0 < q ∧ q ≤ N ∧ ∀ i j, (A i j).den ∣ q
def DetToRCondition (N : ℕ) (τ τ' : Pt g) (φ : matrixSymplecticGroup g ℚ) : Prop := φ.det ≠ 0 ∧ TrdegOverCondition N φ ∧ traceLeMul φ ≤ N ∧ toR φ * ofRealIdentity τ = ofRealIdentity τ' * toR φ
variable (D : Dt) (l : FlipCondition D.n ℚ) (r : Fin D.n → matrixSymplecticGroup g ℚ) (τ : MatrixMvPolynomialCondition D.n ℝ → Pt g)
def rangeInclusion (x : MatrixMvPolynomialCondition D.n ℝ) : matrixSymplecticGroup g ℝ := ∑ k, x k • toR (r k)
structure submonoidEnd_2 (B : ℕ) (q : ℚ) : Prop where
  inv : D.subsemiringDep D l ∧ l * l = 1 ∧ DenMatrixCondition B l ∧ (∀ k, TrdegOverCondition B (r k)) ∧ 0 < q
  lie : ∀ x x', aevalIff_2 l x = x → aevalIff_2 l x' = x' → SubringIsHomogeneousOneData (rangeInclusion D r x) ∧
    rangeInclusion D r x * rangeInclusion D r x' - rangeInclusion D r x' * rangeInclusion D r x = rangeInclusion D r (ad D.L ℝ x *ᵥ x')
  cenImpl : ∃ (ζ : matrixSymplecticGroup g ℝ) (Z : Set (matrixSymplecticGroup g ℤ)), ζ ∈ Submodule.span ℝ (SiegelModularVarieties.matrixInProof_33 '' Z) ∧ (∀ A ∈ Z, traceLeMul A ≤ B ∧ SubringIsHomogeneousOneData A ∧
    (∀ A' ∈ Z, A * A' = A' * A) ∧ ∀ x, aevalIff_2 l x = x → SiegelModularVarieties.matrixInProof_33 A * rangeInclusion D r x = rangeInclusion D r x * SiegelModularVarieties.matrixInProof_33 A) ∧
      ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), τ y ∈ pNeEval g ∧ ofRealIdentity (τ y) = (2 : ℝ) • rangeInclusion D r y + ζ
  totalDegreeEqTrace : ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), ∀ v, aevalIff_2 l v = v → (v ∈ D.pp y → (rangeInclusion D r v ^ 2).trace = q * instValuationSubringMax D y v) ∧
    (ad D.L ℝ y *ᵥ v = 0 → -(rangeInclusion D r v ^ 2).trace ≤ B * instValuationSubringMax D y v)
structure intermediateFieldInProof (p b : ℕ) (𝒥 : MatrixMvPolynomialCondition D.n ℝ → ℂ) : Prop where
  differentiableAtGtTop : D.OpensDifferentiableAtToMulData 𝒥 ∧ ∀ i j, ∃ f, D.OpensDifferentiableAtToMulData f ∧ ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), τ y i j = f y
  idealEqLog : ∃ C > 0, ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), ‖𝒥 y‖ ^ 2 * cardEqT D y ^ p = C * ((τ y).map im).det ^ b
  eqv : ∀ γ ∈ D.subMembership 3, ∀ δ : SiegelModularVarieties.submoduleAddSubmonoid g, SiegelModularVarieties.CoreCondition 3 δ.1 1 → isAlgebraicIff γ * l = l * isAlgebraicIff γ → (∀ y ∈ subgroupRingAut D (matrixInProof_6 l), τ (arithmeticAction γ y) = SiegelModularVarieties.arithmeticActionImpl δ.1 (τ y)) →
    ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), 𝒥 (arithmeticAction γ y) * (SiegelModularVarieties.den δ.1 (τ y)).det ^ b = D.castGt (adjoinEqA D γ) y ^ p * 𝒥 y
def mulIdentity_5 (B₀ : FrameMatrix D.L D.y₀) (y : MatrixMvPolynomialCondition D.n ℝ) (S : Matrix (Fin D.n) (Fin (existsFderivContDiff D)) ℤ) : ℂ :=
  Matrix.det ((S.map (Int.cast : ℤ → ℂ))ᵀ * isKillingDistinct D.L ℂ * mvPolynomialInProof_2.starIdentity_3 D B₀ y :)
def psImpl (σ : Pt g) (S : Matrix (idealMvPowerSeries_2 g) (Fin g) ℤ) : ℂ := Matrix.det (matrixInProof_36 σ * S.map (Int.cast : ℤ → ℂ) :)
def BtImpl (B₀ : FrameMatrix D.L D.y₀) (p b : ℕ) (𝒥 : MatrixMvPolynomialCondition D.n ℝ → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) (T : ℕ) (B : ℝ) : Prop := CardCondition B (Sum.elim
  (fun S : {S : Matrix (Fin D.n) (Fin (existsFderivContDiff D)) ℤ // ∀ j, instValuationSubringMax D y (cardIdentity_2 (Sᵀ j)) ≤ T} => 𝒥 y * mulIdentity_5 D B₀ y S ^ p)
  fun S : {S : Matrix (idealMvPowerSeries_2 g) (Fin g) ℤ // ∀ j, |(fun i => (S i j : ℝ)) ⬝ᵥ (J (Fin g) ℝ * ofRealIdentity (τ y)) *ᵥ fun i => (S i j : ℝ)| ≤ T} =>
    psImpl (τ y) S ^ b)
def SubmoduleLiftCondition (Γ : ℕ → Subgroup (memPts D.n)) (A : Set (MatrixMvPolynomialCondition D.n ℝ)) (d : ℕ) : Prop := 0 < d ∧ ∀ N, 0 < N → 3 ∣ N → ∀ x ∈ A, ∀ x' ∈ A,
  ∀ δ : SiegelModularVarieties.submoduleAddSubmonoid g, SiegelModularVarieties.CoreCondition (d * N) δ.1 1 → τ x' = SiegelModularVarieties.arithmeticActionImpl δ.1 (τ x) → ∃ γ ∈ Γ N, isAlgebraicIff γ * l = l * isAlgebraicIff γ ∧ arithmeticAction γ '' A = A ∧
    arithmeticAction γ x = x' ∧ ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), τ (arithmeticAction γ y) = SiegelModularVarieties.arithmeticActionImpl δ.1 (τ y)
def fderivEqAdd (M b : ℕ) (𝒥 : MatrixMvPolynomialCondition D.n ℝ → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) (i : SiegelModularVarieties.toLexInProof g M) : ℂ := 𝒥 y * spanBound M (τ y) i ^ (2 * b)
end
def ArithmeticActionDenCondition (g M b : ℕ) : Prop := ∀ (δ : SiegelModularVarieties.submoduleAddSubmonoid g) (s : ℂ), ∀ τ ∈ pNeEval g, δ ∈ SiegelModularVarieties.adjoinLeSubmodule g M → spanBound M (SiegelModularVarieties.arithmeticActionImpl δ.1 τ) = s • spanBound M τ →
  s ^ (2 * b) = (SiegelModularVarieties.den δ.1 τ).det ^ b
def ElimInrCondition_3 (P : ℕ → ℚ → ∀ (D : Dt) {g : ℕ}, FlipCondition D.n ℚ → (Fin D.n → matrixSymplecticGroup g ℚ) → (MatrixMvPolynomialCondition D.n ℝ → Pt g) → ℕ → Prop) : Prop :=
  ∀ n g q, ∃ c : ℕ, ∀ (D : Dt) l r τ B, D.n ≤ n → IsStarProjectionCondition D → |(isKillingDistinct D.L ℤ).det| ≤ (B : ℕ) → submonoidEnd_2 (g := g) D l r τ B q → P c q D l r τ B

def SubringSubalgebraCondition_2 : Prop := ∀ g, PrimesPminLogPminData fun M => (∃ b > 0, ArithmeticActionDenCondition g M b) ∧ ∀ δ : SiegelModularVarieties.submoduleAddSubmonoid g, SiegelModularVarieties.CoreCondition (2 * M ^ 2) δ.1 1 → δ ∈ SiegelModularVarieties.adjoinLeSubmodule g M
def SymplecticGroupDenCondition : Prop := ∀ g, PrimesPminLogPminData fun M => ∃ c : ℕ, ∀ N : ℕ, 0 < N → ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ i j, (α i j).den ∣ N) →
  ∃ (A : Matrix (SiegelModularVarieties.toLexInProof g M) (SiegelModularVarieties.toLexInProof g (M * N ^ c)) ℂ) (d : ℂ), d ≠ 0 ∧ PowLePowRightOneLeTwoCondition ((N + 2) ^ c) d ∧ (∀ i j, PowLePowRightOneLeTwoCondition ((N + 2) ^ c) (A i j)) ∧
    ∀ τ ∈ pNeEval g, ∀ i, d * spanBound M (SiegelModularVarieties.castToBlocks α τ) i ^ 2 =
      ((matrixInProof_8 α).toBlocks₂₁ * τ + (matrixInProof_8 α).toBlocks₂₂).det * (A *ᵥ spanBound (M * N ^ c) τ) i ^ 2
def SpanBoundCondition : Prop := ∀ g, PrimesPminLogPminData fun M => ∃ c : ℕ, ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ PowLePowRightOneLeTwoCondition ((N + 2) ^ c) d ∧
  ∀ i, SubmoduleMvPolynomialCondition (pNeEval g) ((N + 2) ^ c) 1 (fun τ => d * spanBound (M * N) τ i) (spanBound M)
def MatrixCardConditionCondition_2 : Prop := SiegelModularVarieties.SubringBaseCondition → SymplecticGroupDenCondition → SpanBoundCondition → CardConditionSpanBoundCondition
def ContainsSpecialLinearCardCondition_2 : Prop := ∀ g, PrimesPminLogPminData fun M => ∃ c : ℕ, ∀ τ ∈ pNeEval g, ∀ τ' ∈ pNeEval g, ∀ φ (N : ℕ) (B : ℝ) (Λ : Pt g), 0 ≤ B → DetToRCondition N τ τ' φ →
  matrixInProof_36 τ' * matrixInProof_8 φ = Λ * matrixInProof_36 τ → CardCondition B (spanBound M τ) →
    CardCondition ((B + N + 2) ^ c) (Sum.elim (fun i => spanBound M τ i ^ 2) fun i => Λ.det * spanBound M τ' i ^ 2)
def DetRankCondition : Prop := CardConditionSpanBoundCondition → SpectrumCastCondition → ContainsSpecialLinearCardCondition_2
def SubmoduleMvPolynomialCondition_2 : Prop := ∀ m, ∃ c : ℕ, ∀ (ψ e : FlipCondition m ℚ) g B, ψᵀ = -ψ → ψ.det ≠ 0 → DenMatrixCondition B ψ → DenMatrixCondition B ψ⁻¹ → DenMatrixCondition B e → e * e = e →
  eᵀ * ψ = ψ * e → e.rank = 2 * g → ∃ (σ : Matrix (idealMvPowerSeries_2 g) (Fin m) ℚ) (σ' : Matrix (Fin m) (idealMvPowerSeries_2 g) ℚ), σ * σ' = 1 ∧ σ' * σ = e ∧
    σ'ᵀ * ψ * σ' = J (Fin g) ℚ ∧ TrdegOverCondition ((B + 2) ^ c) σ ∧ TrdegOverCondition ((B + 2) ^ c) σ'
def PosDefSubmoduleCondition : Prop := ∀ m, ∃ c : ℕ, ∀ (Q A : FlipCondition m ℝ) (U : Set (FlipCondition m ℤ)) (B : ℕ), Q.PosDef → A ^ 3 = -A →
  A ∈ Submodule.span ℝ (SiegelModularVarieties.matrixInProof_33 '' U) → (∀ u ∈ U, (∀ i j, |u i j| ≤ B) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧
    (SiegelModularVarieties.matrixInProof_33 u)ᵀ * Q = -(Q * SiegelModularVarieties.matrixInProof_33 u)) → ∃ d : ℕ, 0 < d ∧ d ≤ (B + 2) ^ c ∧ ∀ i j, PowLePowRightOneLeTwoCondition (c * Real.log (B + 2)) (d * (I * A i j)) ∧
      ∀ σ : ℂ ≃+* ℂ, (σ (I * A i j)).re = 0

def MatrixInjOnCondition : Prop := ElimInrCondition_3 fun c _ D g l r τ B => (∀ i j, ∃ f, D.OpensDifferentiableAtToMulData f ∧ ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), τ y i j = f y) ∧
  Set.InjOn τ (subgroupRingAut D (matrixInProof_6 l)) ∧ ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), (∀ x ∈ subgroupRingAut D (matrixInProof_6 l), ∃ Λ : Pt g, Λ.det ≠ 0 ∧
    matrixInProof_36 (τ x) * (1 + ∑ k, D.co y x k • matrixInProof_8 (r k)) = Λ * matrixInProof_36 (τ y)) ∧ ∀ Z, SecNilIsNilpotentSecData D Z y → (∃ δ : SiegelModularVarieties.submoduleAddSubmonoid g, ∀ i j,
      |ofRealIdentity (SiegelModularVarieties.arithmeticActionImpl δ.1 (τ y)) i j| ≤ (B + Z + 2) ^ c) ∧ (submoduleAddSubmonoid D Z y → ∃ U : Set (matrixSymplecticGroup g ℤ), ofRealIdentity (τ y) ∈ Submodule.span ℝ (SiegelModularVarieties.matrixInProof_33 '' U) ∧
        ∀ A ∈ U, SubringIsHomogeneousOneData A ∧ traceLeMul A ≤ (B + Z + 2) ^ c ∧ ∀ A' ∈ U, A * A' = A' * A)
def SubmonoidEndMatrixCondition_2 : Prop := SiegelModularVarieties.SubmoduleIsHomogeneousCondition → PrimrecPrimrecRelCondition_2 → MemPtsSubMembershipCondition → ContainsSpecialLinearCardCondition_4 → MatrixInjOnCondition
def AnalyticOnNhdSymCondition : Prop := ∀ n g q, ∃ p b : ℕ, 0 < p ∧ 0 < b ∧ ∀ (D : Dt) l r τ B, D.n ≤ n → IsStarProjectionCondition D → submonoidEnd_2 (g := g) D l r τ B q →
  ∃ 𝒥, D.OpensDifferentiableAtToMulData 𝒥 ∧ ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), ‖𝒥 y‖ ^ 2 * cardEqT D y ^ p = ((τ y).map im).det ^ b
def IntermediateFieldAevalIffCondition : Prop := ∀ p b, ElimInrCondition_3 fun c _ D _ l _ τ B => ∀ 𝒥 B₀, IsFrame D.L D.y₀ D.y₀ B₀ → intermediateFieldInProof D l τ p b 𝒥 → ∃ s : ℂ, s ≠ 0 ∧
  ∀ T y, aevalIff_2 l y = y → submoduleAddSubmonoid D T y → ∀ T' ≥ (B + T + 2) ^ c, BtImpl D τ B₀ p b (fun x => s * 𝒥 x) y T' ((T' + 2) ^ c)
def CoreConditionArithmeticAction_3 : Prop := PrimrecPrimrecRelCondition_2 → MemPtsSubMembershipCondition → ContainsSpecialLinearCardCondition_4 → SubsemiringDepMatrixCondition → SubsemiringDepAevalIffCondition_2 → PosDefSubmoduleCondition → MatrixInjOnCondition → IntermediateFieldAevalIffCondition
def CoreConditionArithmeticAction : Prop := ElimInrCondition_3 fun c _ D g l _ τ B => l = 1 → ∀ N : ℕ, 0 < N → ∃ Γ, MatrixZModCondition D Γ ((B + N + 2) ^ c) ∧ ∀ γ ∈ Γ, ∃ δ : SiegelModularVarieties.submoduleAddSubmonoid g,
  SiegelModularVarieties.CoreCondition N δ.1 1 ∧ ∀ y ∈ D.X, τ (arithmeticAction γ y) = SiegelModularVarieties.arithmeticActionImpl δ.1 (τ y)
def SubmonoidEndIntermediateField_7 : Prop := PrimrecPrimrecRelCondition_2 → MemPtsSubMembershipCondition → SubsemiringDepMatrixCondition → MatrixInjOnCondition → CoreConditionArithmeticAction
def IsAlgClosedMvPolynomialCondition : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ (D : Dt) r τ B q p b 𝒥, IsStarProjectionCondition D → submonoidEnd_2 (g := g) D 1 r τ B q → intermediateFieldInProof D 1 τ p b 𝒥 →
  (∀ N : ℕ, 0 < N → ∀ P : MvPolynomial _ ℂ, P.IsHomogeneous (2 * b) → (fun y => 𝒥 y * eval (spanBound (M * N) (τ y)) P) ∈ D.castGtDet) ∧
    ∀ Γ Y k f, MatrixZModCondition D Γ Y → mvPowerSeries_2 D Γ 1 (p * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖fderivEqAdd D τ M b 𝒥 y‖ ^ k
def GeneralPositionBoundedDegree : Prop := SiegelModularVarieties.SubringBaseCondition → SiegelModularVarieties.SubmoduleIsHomogeneousCondition → CardMatrixConditionCondition → MatrixConditionLieCondition → FinrankAddSubgroupCondition → MatrixInjOnCondition → IsAlgClosedMvPolynomialCondition

def AnalyticAtInjectiveCondition_2 {A κ : Type} [Fintype κ] (X : Set A) (z : A → κ → ℂ) (e : ℕ) : Prop := ∀ y ∈ X, ∃ Φ : (Fin (e + 1) → ℂ) → κ → ℂ,
  AnalyticAt ℂ Φ 0 ∧ Φ 0 = z y ∧ z y ≠ 0 ∧ Function.Injective (fderiv ℂ Φ 0) ∧ Filter.map Φ (nhds 0) = nhdsWithin (z y)
    {x | ∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous j → (∀ y ∈ X, eval (z y) P = 0) → eval x P = 0}
def IsHomogeneousAdjoinCondition : Prop := ∀ e, ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (X : Set A) (z : A → κ → ℂ) (Δ : ℕ) (B : ℝ), 0 ≤ B →
  subringInProof_5 X (fun _ => 1) z e Δ ((Δ + 2) ^ c) B → AnalyticAtInjectiveCondition_2 X z e → ∃ (δ m : ℕ) (𝒟 : Fin m → MvPolynomial κ ℂ), δ + m ≤ (Δ + 2) ^ c ∧
    (∀ y ∈ X, ∃ j, eval (z y) (𝒟 j) ≠ 0) ∧ ∀ j, (𝒟 j).IsHomogeneous δ ∧ (∀ μ, PowLePowRightOneLeTwoCondition ((Δ + Fintype.card κ + B + 2) ^ c) ((𝒟 j).coeff μ)) ∧
      ∀ k f i (P Q : MvPolynomial κ ℂ), Int X Set.univ k f z → P.IsHomogeneous (i + k) → Q.IsHomogeneous i → (∃ y ∈ X, eval (z y) Q ≠ 0) →
        (∀ y ∈ X, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ, R.IsHomogeneous (δ + k) ∧
          ∀ y ∈ X, eval (z y) Q ≠ 0 → f y * eval (z y) (𝒟 j) = eval (z y) R
def SubmonoidEndIntermediateField_8 : Prop := RangeFinrankCondition → MvPolynomialCardCondition → IsHomogeneousAdjoinCondition
def SmoothAdjoinCondition : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ (D : Dt) r τ B q p b 𝒥 Γ Y d, IsStarProjectionCondition D → submonoidEnd_2 (g := g) D 1 r τ B q → intermediateFieldInProof D 1 τ p b 𝒥 →
  ArithmeticActionDenCondition g M b → MatrixZModCondition D Γ Y → SubmoduleLiftCondition D 1 τ (fun _ => Γ) D.X d → let z := fun y => spanBound (M * (3 * d)) (τ y)
  AnalyticAtInjectiveCondition_2 D.X z (existsFderivContDiff D) ∧ ∀ k f, mvPowerSeries_2 D Γ 1 (p * k) f → Int D.X Set.univ (2 * b * k) (fun y => f y / 𝒥 y ^ k) z ∧ ∃ (i : ℕ) (P Q : MvPolynomial _ ℂ),
    P.IsHomogeneous (i + 2 * b * k) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧
      ∀ y ∈ D.X, f y / 𝒥 y ^ k * eval (z y) Q = eval (z y) P
def SubgroupMemPtsCondition_4 : Prop := SiegelModularVarieties.SubringBaseCondition → SubringSubalgebraCondition_2 → SiegelModularVarieties.CharZeroFamCondition → SiegelModularVarieties.IsCompactRelBoundCondition → MatrixInjOnCondition → CoreConditionArithmeticAction → IsAlgClosedMvPolynomialCondition → AtTopSubmonoidCondition → SmoothAdjoinCondition
section
variable {g : ℕ} (D : Dt) (τ : MatrixMvPolynomialCondition D.n ℝ → Pt g) (M p b : ℕ) (𝒥 : MatrixMvPolynomialCondition D.n ℝ → ℂ) (Γ : Subgroup (memPts D.n)) (B c : ℕ)
def ModelEmbZetaZetaData : Prop := ∀ γ ∈ Γ, ∀ T y, submoduleAddSubmonoid D T y →
  CardCondition ((B + T + 2) ^ c) (Sum.elim (fderivEqAdd D τ M b 𝒥 (arithmeticAction γ y)) (D.castGt (adjoinEqA D γ) y ^ p • fderivEqAdd D τ M b 𝒥 y))
def MvPolynomialMemEvalIsPrimeData (l : FlipCondition D.n ℚ) (k : ℕ) : Prop := ∃ m ≤ (B + k + 2) ^ c, ∃ φ : MatrixMvPolynomialCondition D.n ℝ → Fin m → ℂ,
  Span D (subgroupRingAut D (matrixInProof_6 l)) (mvPowerSeries_2 D Γ l (p * k)) φ ∧ ∀ T y, aevalIff_2 l y = y → submoduleAddSubmonoid D T y →
    CardCondition ((B + T + k + 2) ^ c) (Sum.elim (fun i => fderivEqAdd D τ M b 𝒥 y i ^ k) (φ y))
end
def GeneralTypeCardCondition : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ D₀ n q p b c₁, IsStarProjectionCondition D₀ → ContainsSpecialLinearImpl D₀ → 0 < b → ArithmeticActionDenCondition g M b → ∃ c : ℕ, ∀ D ι r τ B 𝒥 Γ d k,
  IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι B B → submonoidEnd_2 (g := g) D 1 r τ B q → intermediateFieldInProof D 1 τ p b 𝒥 → MatrixZModCondition D Γ B → d ≤ B →
  SubmoduleLiftCondition D 1 τ (fun _ => Γ) D.X d → ModelEmbZetaZetaData D τ M p b 𝒥 Γ B c₁ → MvPolynomialMemEvalIsPrimeData D τ M p b 𝒥 Γ B c 1 k
def SubmonoidEndIntermediateField_6 : Prop := SiegelModularVarieties.SubringBaseCondition → SubringSubalgebraCondition_2 → CardConditionSpanBoundCondition → CastTraceCondition → MatrixInjOnCondition → CoreConditionArithmeticAction → IsAlgClosedMvPolynomialCondition → SmoothAdjoinCondition → IsHomogeneousAdjoinCondition → LieCardCondition → ContainsSpecialLinearCondition_2 → FlipConditionCondition_2 → RangeFinrankCondition → GeneralTypeCardCondition
def SubmonoidEndIntermediateField : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ q p b c₁, 0 < b → ArithmeticActionDenCondition g M b → FinrankConditionDimCondition fun c D B _ t => ∀ r τ 𝒥 Γ k,
  submonoidEnd_2 (g := g) D 1 r τ B q → intermediateFieldInProof D 1 τ p b 𝒥 → MatrixZModCondition D Γ B → ModelEmbZetaZetaData D τ M p b 𝒥 Γ B c₁ →
  (∀ i B' l, KInProof D B' (t i) l → MvPolynomialMemEvalIsPrimeData D τ M p b 𝒥 Γ (B + B') c₁ l k) → MvPolynomialMemEvalIsPrimeData D τ M p b 𝒥 Γ B c 1 k

end PureShimura.InvariantKernel

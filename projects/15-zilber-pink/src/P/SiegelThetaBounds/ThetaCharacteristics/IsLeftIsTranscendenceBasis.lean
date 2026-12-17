import P.SiegelModularVarieties.ThetaCharacteristicMaps.CanonicalHeights
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity submoduleInProof_13)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl HsImpl submoduleInProof_10)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def SubfieldCountableCondition_3 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (K : Subfield ℂ), Countable K →
  (∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → ∀ p ∈ X, ∃ p', F.ClosedConditionDimCondition_2 X θ σ p p') → F.MvPolynomialIsHomogeneousCondition_9 θ K X
def SubringMvPolynomialCondition_3 : Prop := ∀ g M, subringInProof g M → ∀ c₀ : toLexInProof g M, ∃ 𝓔 : Finset (MvPolynomial (Option (toLexInProof g M)) ℤ),
  (∀ τ ∈ pNeEval g, spanBound M τ c₀ ≠ 0 → ∀ f ∈ 𝓔,
    MvPolynomial.aeval (fun o : Option (toLexInProof g M) => o.elim (ex (1 / (8 * M ^ 2))) (matrixIdentity_3 M c₀ τ)) f = 0) ∧
  ∀ x : toLexInProof g M → ℂ, (∀ f ∈ 𝓔, MvPolynomial.aeval (fun o : Option (toLexInProof g M) => o.elim (ex (1 / (8 * M ^ 2))) x) f = 0) →
    (∃ T, CardSubalgebraCondition T ∧ ∀ c ∈ T, x c ≠ 0) → ∃ τ ∈ pNeEval g, spanBound M τ c₀ ≠ 0 ∧ matrixIdentity_3 M c₀ τ = x
def MvPolynomialCardCondition : Prop := ∀ m : ℕ, ∃ c : ℕ, ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Y Z : ℕ) (T : σ → L) ξ ev N,
  ModelInProof S X Z T ξ ev N → 2 ≤ Y → X ≤ Y → Y ^ c ≤ Z → ∀ f : MvPolynomial (Fin m) ℤ, submoduleInProof_10 f Y (2 ^ Y) →
    MvPolynomial.aeval S f = 0 → MvPolynomial.aeval ξ f = 0
def CharZeroIsAlgClosedCondition_45 : Prop := ∀ g M m : ℕ, ∃ c : ℕ, ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Z : ℕ) (T : σ → L) ξ ev N
  (I : CardZModCondition g M m) t, ModelInProof S X Z T ξ ev N → 2 ≤ X → X ^ c ≤ Z → Is I X S t → Is I X ξ t
def CharZeroIsAlgClosedCondition_11 : Prop := ∀ n q : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (κ : Type) [Fintype κ] (b : κ → L) (N : κ → ℕ) (e : κ → ℕ) (Y : ℕ), Fintype.card κ ≤ q → 2 ≤ Y →
  (∀ k, 0 < N k ∧ HsImpl T (N k * T 0 ^ e k * b k) Y (2 ^ Y) ∧ IntegralClosureBounds.asIdealEqP T (b k) ≤ Y) →
  ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (a : ℕ) (Q : SequenceOfBlowupsCondition.MvPolynomialTotalDegreeCondition_2 (Option (Fin n)) κ), ¬ MvPolynomial.X 0 ∣ J ∧
    submoduleInProof_10 J (Y ^ c) (2 ^ Y ^ c) ∧ Q.h = mvPolynomialInProof_16 (mvPolynomialInProof_26 J) ^ (a + 1) ∧ (∀ k, (Q.P k).natDegree ≤ Y) ∧
    (∀ (φ : subringInProof_12 T →+* ℂ) k (y : ℂ), N k * val φ (T 0) ^ e k * y = val φ (N k * T 0 ^ e k * b k) →
      SequenceOfBlowupsCondition.subInProof_4 (Q.P k) (padicIntDistinct fun i => val φ (T i)) y = 0) ∧
    ∀ (σ : L ≃ₐ[submoduleMatrix_5 T] L) k, σ (b k) ≠ b k → ∃ x ∈ subringInProof_12 T, ∃ i : ℕ, (σ (b k) - b k) * x = (T 0 * mvPolynomialInProof_8 T J) ^ i
def CharZeroIsAlgClosedCondition_5 : Prop := ∀ (σ κ : Type) [Fintype σ] [Fintype κ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (ξ : κ → L) (φ₀ : subringInProof_12 T →+* ℂ), (∀ k, ξ k ∈ subringInProof_12 T) → ∀ W ∈ 𝓝 fun k => val φ₀ (ξ k),
    ∀ᶠ w in 𝓝 fun i => val φ₀ (T i), ∃ φ : subringInProof_12 T →+* ℂ, (∀ i, val φ (T i) = w i) ∧ (fun k => val φ (ξ k)) ∈ W
def SubringCharZeroCondition : Prop := ∀ g M m n, subringInProof g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CardZModCondition g M m) c₀ t τ τ' S X Z
  (T : Fin (n + 1) → L) ξ ev N, CardSubMembershipCondition I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ,
    MvPolynomialSubmoduleSubgroupData I c₀ T ξ (X ^ c) J 𝒮 Γ ρ ∧ ∃ p ∈ 𝒮, p.1 = padicIntDistinct (fun i => val ev (T i)) ∧ linearIndependentIff p.2 = τ ∧ spanIff p.2 = τ' ∧ p.2.2 = S
def SubringCharZeroCondition_4 : Prop := ∀ g M m n, subringInProof g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CardZModCondition g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N Y J 𝒮 Γ ρ,
  ModelInProof (F := ℂ) S X Z T ξ ev N → 2 ≤ X → X ≤ Y → MvPolynomialSubmoduleSubgroupData I c₀ T ξ Y J 𝒮 Γ ρ → LieSymCondition c Y 𝒮
def CharZeroIsAlgClosedCondition_23 : Prop := ∀ g M m n, 16 ∣ M → 0 < M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CardZModCondition g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : GeneralPositionImpl g L), ModelInProof (F := ℂ) S X Z T ξ ev N → 2 ≤ X → Odd l → G.SubringLamCondition I c₀ l ξ →
  (∀ k, G.ζ k ∈ subringInProof_15 T) ∧ (∀ a, 2 ^ g * N * G.U a ∈ subringInProof_15 T ∧ 2 ^ g * N * G.U' a ∈ subringInProof_15 T) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → L), Fintype.card κ ≤ (X + l) ^ c ∧
    G.K T ξ = IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range x) ∧ ∀ i, HsImpl T (x i) (X ^ c) (2 ^ X ^ c)
def SpanIffSubringCondition {g M m n : ℕ} {L : Type} [Field L] [CharZero L] (G : GeneralPositionImpl g L) (c₀ : toLexInProof g M) (l : ℕ) (T : Fin (n + 1) → L)
    (ξ : Fin m → L) (φ : L → ℂ) (p : submoduleInProof_26 g n m) : Prop :=
  p.1 = padicIntDistinct (fun i => φ (T i)) ∧ (∀ i, p.2.2 i = φ (ξ i)) ∧ G.MatrixGeneralPositionCondition c₀ l φ (linearIndependentIff p.2) (spanIff p.2)
def SubringCharZeroCondition_3 : Prop := ∀ g M m n, subringInProof g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CardZModCondition g M m) c₀ (T : Fin (n + 1) → L) ξ Y J 𝒮 Γ ρ (l : ℕ),
  IsTranscendenceBasis ℚ T → (∀ i, ξ i ∈ subringInProof_12 T) → MvPolynomialSubmoduleSubgroupData I c₀ T ξ Y J 𝒮 Γ ρ → Odd l → ∀ p₀ ∈ 𝒮, AlgebraicIndependent ℚ p₀.1 →
  ∃ G : GeneralPositionImpl g L, G.SubringLamCondition I c₀ l ξ ∧ SpanIffSubringCondition G c₀ l T ξ G.j p₀ ∧ (∀ p ∈ 𝒮, ∃ φ : subringInProof_12 T →+* ℂ, SpanIffSubringCondition G c₀ l T ξ (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) ∧
    ∀ p ∈ 𝒮, p.1 = p₀.1 → ∃ σ : L ≃ₐ[submoduleMatrix_5 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧
      SpanIffSubringCondition G c₀ l T ξ (fun a => G.j (σ a)) p
def AddSubgroupRowCondition : Prop := ∀ g M m n, subringInProof g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CardZModCondition g M m) c₀ (T : Fin (n + 1) → L) ξ Y J 𝒮 Γ ρ (l : ℕ) (G : GeneralPositionImpl g L),
  IsTranscendenceBasis ℚ T → (∀ i, ξ i ∈ subringInProof_12 T) → (∀ a, G.U a ∈ subringInProof_12 T ∧ G.U' a ∈ subringInProof_12 T) → MvPolynomialSubmoduleSubgroupData I c₀ T ξ Y J 𝒮 Γ ρ →
  0 < l → G.SubringLamCondition I c₀ l ξ → (∀ p ∈ 𝒮, ∃ φ : subringInProof_12 T →+* ℂ, SpanIffSubringCondition G c₀ l T ξ (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) →
  ∀ σ : L ≃ₐ[submoduleMatrix_5 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) → ∃ p ∈ 𝒮, SpanIffSubringCondition G c₀ l T ξ (fun a => G.j (σ a)) p
open Classical in
def CharZeroIsAlgClosedCondition_8 : Prop := ∀ (n : ℕ) (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (E : IntermediateField (submoduleMatrix_5 T) L) [FiniteDimensional (submoduleMatrix_5 T) E] (O : ValuationSubring L) (I₀ : Finset (E →ₐ[submoduleMatrix_5 T] L)),
  IntegralClosureBounds.Over (mvPolynomialInProof_8 T) (MvPolynomial.X 0) O →
  (∀ ι, ι ∈ I₀ ↔ ∃ σ : L ≃ₐ[submoduleMatrix_5 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = finrankBound E σ) →
  (∀ ι : E →ₐ[submoduleMatrix_5 T] L, ∃ ι₀ ∈ I₀, ∀ a, ι a ∈ O ↔ ι₀ a ∈ O) ∧
  ∀ B, IsSaturatedImpl O B → B.card * I₀.card = (B ∩ I₀).card * Module.finrank (submoduleMatrix_5 T) E
def AnalyticOnNhdPolynomialCondition {d : Type} (r : ℝ) (y : d → ℂ) (f : ℂ → ℂ) : Prop := AnalyticOnNhd ℂ f HsInProof ∧
  ∃ P : Polynomial (MvPolynomial (Option d) ℚ), P.Monic ∧ ∀ u ∈ HsInProof,
    P.eval₂ (MvPolynomial.aeval (mvPolynomialEqLam r y u) : MvPolynomial (Option d) ℚ →ₐ[ℚ] ℂ).toRingHom (f u) = 0
def TendstoComapCondition (f : ℂ → ℂ) (ρ : ℚ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun u => f u / ex (ρ * u)) (comap im atTop) (𝓝 c)
def AlgebraicIndependentValuation : Prop := ∀ (d : Type) [Fintype d] (r : ℝ) (y : d → ℂ) (f : ℂ → ℂ), AnalyticOnNhdPolynomialCondition r y f → (∃ u ∈ HsInProof, f u ≠ 0) →
  ∃ ρ : ℚ, 0 ≤ ρ ∧ TendstoComapCondition f ρ
def AlgebraicIndependentValuation_2 : Prop := ∀ (n : ℕ) (r : ℝ) (y : Fin n → ℂ), 0 < r → AlgebraicIndependent ℚ y → ∃ u₀,
  AlgebraicIndependent ℚ (mvPolynomialEqLam r y u₀) ∧ ∃ O : ValuationSubring ℂ,
    IntegralClosureBounds.Over (mvPolynomialInProof_8 fun i => mvPolynomialEqLam r y u₀ (finSuccEquiv n i)) (MvPolynomial.X 0) O ∧ u₀ ∈ HsInProof ∧
    (∀ f, AnalyticOnNhdPolynomialCondition r y f → f u₀ = 0 → ∀ u ∈ HsInProof, f u = 0) ∧ ∀ f f' ρ ρ', AnalyticOnNhdPolynomialCondition r y f → AnalyticOnNhdPolynomialCondition r y f' → TendstoComapCondition f ρ → TendstoComapCondition f' ρ' →
      (O.valuation (f u₀) ≤ O.valuation (f' u₀) ↔ ρ' ≤ ρ)
def SubringSpanBoundCondition : Prop := ∀ g M, subringInProof g M → ∀ (σ : ℂ ≃+* ℂ) (c₀ : toLexInProof g M), ∀ τ ∈ pNeEval g, ∀ τ' ∈ pNeEval g, spanBound M τ c₀ ≠ 0 →
  σ (ex (1 / (8 * M ^ 2))) = ex (1 / (8 * M ^ 2)) → (∀ c, σ (matrixIdentity_3 M c₀ τ c) = matrixIdentity_3 M c₀ τ' c) →
  ∃ u, SrcTgtCoreConditionToRData σ τ τ' u ∧ CoreCondition (2 * M) (u (2 * M)) 1 ∧ ∃ k : ℕ, ∀ l N : ℕ, 0 < N → 32 * l ^ 2 ∣ N → ∀ a,
    σ (detNeAlgebraMap l c₀ τ a) = ex (1 / (8 * M ^ 2)) ^ k * detNeAlgebraMap l c₀ τ' (u N *ᵥ a)
def BinaryPolynomialIsAlgClosedCondition : Prop := ∀ g M m n, subringInProof g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CardZModCondition g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : GeneralPositionImpl g L), ModelInProof (F := ℂ) S X Z T ξ ev N → 2 ≤ X → 0 < l → G.SubringLamCondition I c₀ l ξ →
  FiniteDimensional (submoduleMatrix_5 T) (G.K T ξ) ∧ Module.finrank (submoduleMatrix_5 T) (G.K T ξ) ≤ (X + l) ^ c
def SubringCharZeroCondition_6 : Prop := ∀ g M m n, subringInProof g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CardZModCondition g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N
  Y J 𝒮 Γ ρ (l : ℕ) (G : GeneralPositionImpl g L), CardSubMembershipCondition I c₀ t τ τ' S X Z T ξ ev N → MvPolynomialSubmoduleSubgroupData I c₀ T ξ Y J 𝒮 Γ ρ → l.Prime → Odd l →
  G.SubringLamCondition I c₀ l ξ → SubmoduleLiftCondition T (G.K T ξ) (T 0 * MvPolynomial.aeval T J)
def SubringCharZeroCondition_5 : Prop := ∀ g M m n, subringInProof g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CardZModCondition g M m) c₀ (T : Fin (n + 1) → L) ξ Y J 𝒮 Γ ρ r y β,
  IsTranscendenceBasis ℚ T → (∀ i, ξ i ∈ subringInProof_12 T) → MvPolynomialSubmoduleSubgroupData I c₀ T ξ Y J 𝒮 Γ ρ → AnalyticOnNhdSubfieldCondition 𝒮 r y β →
  (∀ i, AnalyticOnNhdPolynomialCondition r y fun u => (β u).2 i) ∧ ∀ l : ℕ, 0 < l → ∀ a,
    AnalyticOnNhdPolynomialCondition r y (fun u => detNeAlgebraMap l c₀ (linearIndependentIff (β u)) a) ∧ AnalyticOnNhdPolynomialCondition r y fun u => detNeAlgebraMap l c₀ (spanIff (β u)) a
def SubringCharZeroCondition_2 : Prop := ∀ g M m n, subringInProof g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CardZModCondition g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N
  (Y : ℕ) J 𝒮 Γ ρ r y k β mapsToIdentity R, CardSubMembershipCondition I c₀ t τ τ' S X Z T ξ ev N → MvPolynomialSubmoduleSubgroupData I c₀ T ξ Y J 𝒮 Γ ρ →
  MvPolynomialSubgroupIndKroneckerData (mvPolynomialInProof_16 (mvPolynomialInProof_26 J)) 𝒮 Γ ρ Y r y k β mapsToIdentity R → ∀ i, (∃ s, 0 < s ∧ TendstoComapCondition (fun u => (β i u).2 I.z) s) →
  (t.isLeft → ∃ κ ∈ adjoinLeSubmodule g M, CoreCondition 32 κ.1 1 ∧ ∃ b, spanBound M (sym b) c₀ ≠ 0 ∧ subfieldInProof_3 (fun u => symSubmatrix false (β i u).1) b ∧
    subfieldInProof_3 (fun u => symSubmatrix true (β i u).1) (submoduleInProof_13 κ b)) ∧ (t.isRight → ρ false (R i) ≠ 1)
def LamSubgroupCondition : Prop := ∀ (G Ω : Type) [Group G] [Finite Ω] (π : G → Ω) (lam : G → Prop) (B : Set Ω) (K c : ℕ)
  (H : Subgroup G) [H.Normal] [H.FiniteIndex], (∀ a b x, π a = π b → π (x * a) = π (x * b)) →
  (∀ a, ∀ h ∈ H, π (h * a) = π a) → (∀ a, π a ∈ B → lam a) → ArithmeticSubmoduleMatrixCondition K c lam →
  (B ∩ Set.range π).ncard * K ≤ c * (Set.range π).ncard
def SubringPrimeCondition_2 : Prop := ∀ g M, subringInProof g M → ∀ (c₀ : toLexInProof g M) (τ : ℂ → Pt g) (z : ℂ → ℂ) (R : submoduleAddSubmonoid g) (e l : ℕ) (s₀ : ℚ) (N : matrixSymplecticGroup g ℤ)
  (s : ℤ), l.Prime → M < l → 0 < e → R ∈ adjoinLeSubmodule g M → CoreCondition 4 R.1 1 → (R.1 - 1) * (R.1 - 1) = 0 → SubringIsHomogeneousOneData (R.1 - 1) →
  (∀ u ∈ HsInProof, τ u ∈ pNeEval g ∧ spanBound M (τ u) c₀ ≠ 0 ∧ τ (u + e) = arithmeticActionImpl R.1 (τ u) ∧ z (u + e) = z u) →
  TendstoComapCondition z s₀ → Dv l (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) →
  (∀ a, ∃ (η : LtImpl g) (D k : ℕ) (q : ℚ), 0 < D ∧ TendstoComapCondition (fun u => detNeAlgebraMap l c₀ (τ u) ((4 : ℤ) • a + (2 * l : ℤ) • η)) q ∧
    D * q = k * s₀ ∧ AevalIdentitySubmoduleSystem l N s a D k) → ∃ b : ℤ, Dv l (s • (R.1 - 1) - b • N)
def AnalyticOnNhdSymCondition : Prop := ∀ g (y : idealMvPowerSeries_2 g → ℚ), AnalyticOnNhd ℂ (fun v : submoduleInProof_9 g => polynomialMvPolynomial (sym v) y) (SequenceOfBlowupsCondition.submoduleInProof_11 g)
def SubringCoreConditionCondition : Prop := ∀ g M, subringInProof g M → ∀ (c₀ : toLexInProof g M) (γ : submoduleAddSubmonoid g), γ ∈ adjoinLeSubmodule g M → CoreCondition 4 γ.1 1 → CoreCondition (2 * M) γ.1 1 ∧
  ∃ k : ℕ, ∀ τ ∈ pNeEval g, spanBound M τ c₀ ≠ 0 → spanBound M (arithmeticActionImpl γ.1 τ) c₀ ≠ 0 ∧ matrixIdentity_3 M c₀ (arithmeticActionImpl γ.1 τ) = matrixIdentity_3 M c₀ τ ∧
    ∀ l : ℕ, 0 < l → (∀ a, detNeAlgebraMap l c₀ τ a = ex (1 / (8 * M ^ 2)) ^ k * detNeAlgebraMap l c₀ (arithmeticActionImpl γ.1 τ) (γ.1 *ᵥ a)) ∧
      (CoreCondition (32 * l ^ 2 * M ^ 2) γ.1 1 → detNeAlgebraMap l c₀ (arithmeticActionImpl γ.1 τ) = detNeAlgebraMap l c₀ τ)
def ValuationSubringComapCondition : Prop := ∀ g M (E F : Type) [Field E] [Field F] (ι : E →+* F) (O : ValuationSubring F) l v v' (ω z : E)
  (U U' : LtImpl g → E) (t : PrimrecPrimrecRelCondition g M), ((O.comap ι).valuation z < 1 ↔ O.valuation (ι z) < 1) ∧
  (SubmonoidSubmoduleCondition ω U U' (O.comap ι) ↔ SubmonoidSubmoduleCondition (ι ω) (ι ∘ U) (ι ∘ U') O) ∧
  (ThetaSymplecticWitness l v v' ω z U U' (O.comap ι) t ↔ ThetaSymplecticWitness l v v' (ι ω) (ι z) (ι ∘ U) (ι ∘ U') O t)
def ValuationLamCondition {n : ℕ} (r : ℝ) (y : Fin n → ℂ) (u₀ : ℂ) (O : ValuationSubring ℂ) : Prop := u₀ ∈ HsInProof ∧
  (∀ f, AnalyticOnNhdPolynomialCondition r y f → f u₀ = 0 → ∀ u ∈ HsInProof, f u = 0) ∧ ∀ f f' ρ ρ', AnalyticOnNhdPolynomialCondition r y f → AnalyticOnNhdPolynomialCondition r y f' → TendstoComapCondition f ρ → TendstoComapCondition f' ρ' →
    (O.valuation (f u₀) ≤ O.valuation (f' u₀) ↔ ρ' ≤ ρ)
def lam {g M : ℕ} {Γ : Type} [Group Γ] (ρ : Bool → Γ →* submoduleAddSubmonoid g) (l : ℕ) (v v' : DerivationConstLinOrdCases g ℤ) (κ : submoduleAddSubmonoid g) (R : Γ) (γ : Γ) :
    PrimrecPrimrecRelCondition g M → Prop
  | .inl _ => Dv l (kroneckerMapCast_2 (ρ true γ * κ * (ρ false γ)⁻¹) * v - v' * kroneckerMapCast_2 (ρ true γ * κ * (ρ false γ)⁻¹))
  | .inr _ => Dv l (kroneckerMapCast ((ρ false (γ * R * γ⁻¹)).1 - 1) * v - v * kroneckerMapCast ((ρ false (γ * R * γ⁻¹)).1 - 1))
def SubringCharZeroCondition_7 : Prop := ∀ g M m n, subringInProof g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : CardZModCondition g M m) c₀ t X (T : Fin (n + 1) → L) ξ
  (Y : ℕ) J 𝒮 (Γ : Subgroup (submoduleAddSubmonoid (g + g))) ρ r y β (e l : ℕ) (R γ : Γ) (κ : submoduleAddSubmonoid g) u₀ O v v', IsTranscendenceBasis ℚ T →
  (∀ i, ξ i ∈ subringInProof_12 T) → Is I X ξ t → ξ I.z ≠ 0 → MvPolynomialSubmoduleSubgroupData I c₀ T ξ Y J 𝒮 Γ ρ → AnalyticOnNhdSubfieldCondition 𝒮 r y β → ValuationLamCondition r y u₀ O →
  (β u₀).2 I.z ≠ 0 → l.Prime → M < l → 0 < e → (∀ u ∈ HsInProof, β (u + e) = inrIdentity R.1 (β u)) →
  ((ρ false R).1 - 1) * ((ρ false R).1 - 1) = 0 → SubringIsHomogeneousOneData ((ρ false R).1 - 1) →
  (t.isLeft → κ ∈ adjoinLeSubmodule g M ∧ CoreCondition 32 κ.1 1 ∧ ∃ b, spanBound M (sym b) c₀ ≠ 0 ∧ subfieldInProof_3 (fun u => symSubmatrix false (β u).1) b ∧
    subfieldInProof_3 (fun u => symSubmatrix true (β u).1) (submoduleInProof_13 κ b)) →
  (t.isLeft → SubmonoidSubmoduleCondition ((β u₀).2 I.ζ) (detNeAlgebraMap l c₀ (linearIndependentIff (inrIdentity γ.1 (β u₀)))) (detNeAlgebraMap l c₀ (spanIff (inrIdentity γ.1 (β u₀)))) O) ∧
  (ThetaSymplecticWitness l v v' ((β u₀).2 I.ζ) ((β u₀).2 I.z) (detNeAlgebraMap l c₀ (linearIndependentIff (inrIdentity γ.1 (β u₀)))) (detNeAlgebraMap l c₀ (spanIff (inrIdentity γ.1 (β u₀)))) O t →
    lam ρ l v v' κ R γ t)
def DisjointNcardCondition : Prop := ∀ (Ω : Type) [Finite Ω] (k K c : ℕ) (A : Fin k → Set Ω) (B : Set Ω),
  (∀ i i', A i = A i' ∨ Disjoint (A i) (A i')) → (∀ i, (B ∩ A i).ncard * K ≤ c * (A i).ncard) →
  (B ∩ ⋃ i, A i).ncard * K ≤ c * (⋃ i, A i).ncard
end SiegelModularVarieties.GaloisOrbitLemmas

import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm
import P.SiegelThetaBounds.ThetaNullValues.OddIsLeft
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex SiegelModularVarieties NumberField Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl HsImpl submoduleInProof_10)
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 mvPolynomialPolynomial_3 relIndexIdentity matrixInProof_49 CardSubalgebraCondition Dv Bd CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialInProof_26 padicIntDistinct CardInrIdentityCondition AnalyticOnNhdSubfieldCondition mvPolynomialEqLam ExpElimCondition ArithmeticSubmoduleMatrixCondition finrankBound FamImpl SubGenBotBotMemCases SubringValuationCondition AnalyticOnNhdPolynomialCondition TendstoComapCondition ValuationLamCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}
open SiegelOptimalBounds (E ContainsSpecialLinearImpl)

def SubNumberFieldCondition_4 (j b : ℕ) (g r M : ℕ) (P : Pt (g + r) → Pt (g + r) → ValuationSubring ℂ → Prop) : Prop :=
  ∃ c : ℕ, c ≤ b ∧ ∀ A : ℝ, 2 ≤ A → ∃ B : ℕ, B ≤ E j (b + ⌈A⌉₊) ∧
  ∀ (𝔲 : Sub r) (T T' : Pt (g + r)) (k : snocLast) [NumberField k] y y', IsSymmSubCondition 𝔲 →
    MvPolynomialAevalCondition M T k y → MvPolynomialAevalCondition M T' k y' →
    (submoduleInProof_3 k (fun O => NotInPrimeSubalgebraCondition (rtImpl (OptimalSubvarieties.co M T)) (rtImpl (OptimalSubvarieties.co M T')) O ∧ P T T' O) (ht y / A + A ^ c) ∨ LieTCondition 𝔲 (A ^ c) T T') ∧
    (submoduleInProof_3 k (fun O => NotInPrimeSubalgebraCondition (rtImpl (OptimalSubvarieties.co M T)) (rtImpl (OptimalSubvarieties.co M T')) O ∧ P T T' O ∧
      (T' ∉ fixedFieldMemIcc (subgroupInProof_5 g r M) (OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) T) ∨ DimFinrankCondition M 𝔲 T' O)) (ht y / A + A ^ c) ∨ SubValuationSubringCondition 𝔲 B T')
def ContainsSpecialLinearCharZero_6 (g r M b : ℕ) : Prop := ∀ m n, ∀ R₀ : ℕ, ContainsSpecialLinearImpl R₀ → b ≤ R₀ → m ≤ R₀ → n ≤ R₀ → ∃ C c : ℕ, C ≤ E 10 R₀ ∧ c ≤ E 10 R₀ ∧
  ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : submoduleSubmoduleZMod g r M m) c₀ t T₁ T₂ S X Z (T : Fin (n + 1) → 𝕃) ξ ev N,
  Dt I C t S X Z T ξ ev N → PairThetaRatioTuple I c₀ T₁ T₂ S → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ, CastCharZeroIntegerData I c₀ T ξ c (X ^ c) J 𝒮 Γ ρ ∧
    ∃ p ∈ 𝒮, p.1 = padicIntDistinct (fun i => val ev (T i)) ∧ tj false p.2.1 = T₁ ∧ tj true p.2.1 = T₂ ∧ p.2.2 = S
def ContainsSpecialLinearSubCondition : Prop := ∀ g r M (Y : ℕ), ∀ R₀ : ℕ, ContainsSpecialLinearImpl R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → Y ≤ R₀ → ∃ B : ℕ, B ≤ E 20 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* submoduleAddSubmonoid (g + r)) π 𝒯 (𝔲 : Sub r) b
  (κ : submoduleAddSubmonoid (g + r)) (N : ℕ) t, MemBaseVarCoeffMembershipData ρ π 𝒯 → IsSymmSubCondition 𝔲 → baseVarInProof κ → Bd Y κ.1 → b ∈ detEqUniv g r →
  (fun j => cond j (arithmeticActionImpl κ.1 b) b) ∈ closure 𝒯 → ∀ a ∈ 𝒯, TotalDegreeCondition (closedBallMembership ⊥ (boundedDegreeMembership (a false) (a true))) N →
  SubmoduleSpanCondition (closedBallMembership ⊥ (boundedDegreeMembership (a false) (a true))).toSubmodule Y → (∀ T ∈ 𝒯, OptimalSubvarieties.IntegralIdentityLogCondition (closedBallMembership ⊥ (boundedDegreeMembership (a false) (a true))) (boundedDegreeMembership (T false) (T true))) →
  ∀ s ∈ 𝒯, (∀ γ, SiegelModularVarieties.numberFieldHeight (derivationInProof (ρ true γ * κ * (ρ false γ)⁻¹).1) (closedBallMembership 𝔲 (s false)) (closedBallMembership 𝔲 (s true))) →
    ∀ α : Bool → submoduleAddSubmonoid (g + r), (∀ j, baseVarInProof (α j)) → (α true)⁻¹ * κ * α false ∈ subgroupInProof_5 g r M →
      PostCarrier (M := M) 𝔲 N B (arithmeticActionImpl (α false)⁻¹.1 (s false)) (arithmeticActionImpl (α true)⁻¹.1 (s true)) (.inl t)
def ContainsSpecialLinearCardCondition_22 : Prop := ∀ (p : Type) [Fintype p], ∀ R₀ : ℕ, ContainsSpecialLinearImpl R₀ → Fintype.card p ≤ R₀ → ∃ c : ℕ, c ≤ E 3 R₀ ∧
  ∀ (G : Type) [Group G] (y : G → p → ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → SiegelModularVarieties.GaloisOrbitLemmas.SubmonoidCondition_2 y → 2 ≤ B → (∀ k γ, SubGenBotBotMemCases A k γ → ∀ i, |(y γ i : ℝ)| ≤ B ^ (k + 1)) →
  ∃ mulIdentity : ℕ, 0 < mulIdentity ∧ (mulIdentity : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ mulIdentity → ∀ φ : (p → ℤ) →+ ℤ, (∀ γ, φ (y γ) = 0) ∨
    ∃ j : ℕ, ArithmeticSubmoduleMatrixCondition K c fun γ => ∃ γ', ∃ s : ℤ, (∀ i, (l : ℤ) ∣ y γ i - s * y γ' i) ∧ (l : ℤ) ^ (j + 1) ∣ φ (y γ')
def ContainsSpecialLinearCoeffCondition : Prop := ∀ g r, ∀ R₀ : ℕ, ContainsSpecialLinearImpl R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ E 20 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* submoduleAddSubmonoid (g + r)) π 𝒯 (R : G) (N : ℕ), MemBaseVarCoeffMembershipData ρ π 𝒯 →
  ((ρ true R).1 - 1) * ((ρ true R).1 - 1) = 0 → SubringIsHomogeneousOneData ((ρ true R).1 - 1) → coeffMembership (ρ true R).1 ≠ 1 →
  ∀ a ∈ 𝒯, TotalDegreeCondition (closedBallMembership ⊥ (boundedDegreeMembership (a false) (a true))) N → (∀ T ∈ 𝒯, OptimalSubvarieties.IntegralIdentityLogCondition (closedBallMembership ⊥ (boundedDegreeMembership (a false) (a true))) (boundedDegreeMembership (T false) (T true))) →
  ∀ s ∈ 𝒯, (∀ γ, derivationInProof ((ρ true (γ * R * γ⁻¹)).1 - 1) ∈ (closedBallMembership (subInProof_28 r) (s true)).normalizer) → ArtinLSeriesCarrier ((N + 2) ^ c) (s true)
def ContainsSpecialLinearCardCondition_18 : Prop := ∀ (g r c₀ : ℕ) (d : Type) [Fintype d], ∀ R₀ : ℕ, ContainsSpecialLinearImpl R₀ → g ≤ R₀ → r ≤ R₀ → c₀ ≤ R₀ → Fintype.card d ≤ R₀ → ∃ c : ℕ, c ≤ E 40 R₀ ∧
  ∀ (X : ℕ) (e : Type) [Fintype e]
  (h : MvPolynomial (Option d) ℤ) (S : Set (inrIdentitySubmodule (subgroupEquiv g r) (Option d) e)) Γ ρ, 2 ≤ X → MvPolynomial.X none ∣ h →
  submonoidEnd_2 c₀ X h S Γ ρ → ∃ s y n β mapsToIdentity T π, ∃ (A : Set Γ) (α : Bool → submoduleAddSubmonoid (g + r)), PullBindCondition (mvPolynomialInProof_16 h) S Γ ρ X s y n β mapsToIdentity T ∧
    MemBaseVarCoeffMembershipData ρ π (adjoinMembership_2 S) ∧ Submonoid.closure A = ⊤ ∧ (∀ j, baseVarInProof (α j) ∧ ∀ γ ∈ A ∪ Set.range T,
      Bd (2 ^ X ^ c) (α j * ρ j γ * (α j)⁻¹).1 ∧ Bd (2 ^ X ^ c) (α j * (ρ j γ)⁻¹ * (α j)⁻¹).1) ∧
    (∀ i (κ : submoduleAddSubmonoid (g + r)) b, baseVarInProof κ → TendstoAtTopCondition (fun u => tj false (β i u).1) b → TendstoAtTopCondition (fun u => tj true (β i u).1) (arithmeticActionImpl κ.1 b) →
      Bd (2 ^ X ^ c) (α true * κ * (α false)⁻¹).1) ∧ ∃ a ∈ adjoinMembership_2 S, TotalDegreeCondition (closedBallMembership ⊥ (boundedDegreeMembership (a false) (a true))) (X ^ c) ∧
      SubmoduleSpanCondition (closedBallMembership ⊥ (boundedDegreeMembership (arithmeticActionImpl (α false).1 (a false)) (arithmeticActionImpl (α true).1 (a true)))).toSubmodule (2 ^ X ^ c) ∧
      ∀ P ∈ adjoinMembership_2 S, OptimalSubvarieties.IntegralIdentityLogCondition (closedBallMembership ⊥ (boundedDegreeMembership (a false) (a true))) (boundedDegreeMembership (P false) (P true))
def ContainsSpecialLinearSubCondition_2 : Prop := ∀ g r, ∀ R₀ : ℕ, ContainsSpecialLinearImpl R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ E 2 R₀ ∧
  ∀ (X : ℝ) (𝔲 : Sub r), IsSymmSubCondition 𝔲 → ∀ T ∈ detEqUniv g r, ArtinLSeriesCarrier X T → SubValuationSubringCondition 𝔲 (⌊(X + 2) ^ c⌋₊) T
def ContainsSpecialLinearCardCondition_30 : Prop := ∀ (g r M c₀ : ℕ) (d : Type) [Fintype d], ∀ R₀ : ℕ, ContainsSpecialLinearImpl R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → c₀ ≤ R₀ → Fintype.card d ≤ R₀ → ∃ c : ℕ, c ≤ E 42 R₀ ∧
  ∀ X : ℕ, 2 ≤ X → ∃ B : ℕ, B ≤ E 21 (E 42 R₀ + X) ∧ ∀ (e : Type) [Fintype e]
  (h : MvPolynomial (Option d) ℤ) (S : Set (inrIdentitySubmodule (subgroupEquiv g r) (Option d) e)) Γ ρ, MvPolynomial.X none ∣ h → submonoidEnd_2 c₀ X h S Γ ρ →
  ∃ s y n β mapsToIdentity T, PullBindCondition (mvPolynomialInProof_16 h) S Γ ρ X s y n β mapsToIdentity T ∧ ∀ (K : ℕ) (κ : Fin n → submoduleAddSubmonoid (g + r)) (t : ExpCondition_3 g r M), ∃ mulIdentity : ℕ, 0 < mulIdentity ∧
    (mulIdentity : ℝ) ≤ Real.exp ((X + K) ^ c) ∧ ∀ p ∈ S, ∀ 𝔲 : Sub r, IsSymmSubCondition 𝔲 →
      Module.finrank ℚ (closedBallMembership 𝔲 (tj false p.2.1)) = Module.finrank ℚ (closedBallMembership 𝔲 (tj true p.2.1)) →
      PostCarrier 𝔲 (X ^ c) B (tj false p.2.1) (tj true p.2.1) t ∨ ∀ l : ℕ, l.Prime → ¬ l ∣ mulIdentity → ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ i,
        endInProof ρ (fun u => (β i u).1) (κ i) (T i) t → ArithmeticSubmoduleMatrixCondition K c fun γ : Γ => ∃ γ', AtTopCondition l t.isLeft (avImpl ρ (κ i) (T i) γ t)
          (avImpl ρ (κ i) (T i) γ' t) ∧ submoduleInProof_44 (l ^ n₀) 𝔲 (tj false p.2.1) (tj true p.2.1) t (avImpl ρ (κ i) (T i) γ' t)
def ContainsSpecialLinearCharZero_9 : Prop := ∀ g r M m n, Lw g M → ∀ R₀ : ℕ, ContainsSpecialLinearImpl R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ E 3 R₀ ∧
  ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : submoduleSubmoduleZMod g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N
  (G : subgroupInProof_3 g r 𝕃) (L : ℕ), Dt I C t S X Z T ξ ev N → Odd L → G.SubringLamCondition I c₀ ξ → (∀ k, G.ζ L k ∈ subringInProof_15 T) ∧
  (∀ a, submoduleInProof_39 L a → ∀ e, (t.isLeft ∨ X ^ c ≤ e) → (2 * N) ^ X ^ c * T 0 ^ e * G.U L a ∈ subringInProof_15 T ∧
    (2 * N) ^ X ^ c * T 0 ^ e * G.U' L a ∈ subringInProof_15 T) ∧ FiniteDimensional (submoduleMatrix_5 T) (G.K L T ξ) ∧
  Module.finrank (submoduleMatrix_5 T) (G.K L T ξ) ≤ (X + L) ^ c ∧ (∀ l, l ∣ L → G.K l T ξ ≤ G.K L T ξ) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → 𝕃), Fintype.card κ ≤ (X + L) ^ c ∧
    G.K L T ξ = IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range x) ∧ ∀ i, HsImpl T (x i) (X ^ c) (2 ^ X ^ c)
def ContainsSpecialLinearCharZero_12 : Prop := ∀ g r M m n, Lw g M → ∀ R₀ : ℕ, ContainsSpecialLinearImpl R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → m ≤ R₀ → n ≤ R₀ → ContainsSpecialLinearCharZero_6 g r M R₀ →
  ∃ C c : ℕ, C ≤ E 10 R₀ ∧ c ≤ E 54 R₀ ∧ ∀ X : ℕ, ∃ B : ℕ, B ≤ E 22 (E 54 R₀ + X) ∧
  ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : submoduleSubmoduleZMod g r M m) c₀ t T₁ T₂ S Z
  (T : Fin (n + 1) → 𝕃) ξ ev N 𝔲 (K : ℕ), Dt I C t S X Z T ξ ev N → PairThetaRatioTuple I c₀ T₁ T₂ S → X ^ c ≤ Z → IsSymmSubCondition 𝔲 →
  Module.finrank ℚ (closedBallMembership 𝔲 T₁) = Module.finrank ℚ (closedBallMembership 𝔲 T₂) → PostCarrier 𝔲 (X ^ c) B T₁ T₂ t ∨
  ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (mulIdentity : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧ 0 < mulIdentity ∧
    mulIdentity ≤ 2 ^ (X + K) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ mulIdentity → X ^ c < l → ∃ (n₀ e : ℕ) (G : subgroupInProof_3 g r 𝕃) (evalEqZero_5 : subringInProof_12 T →+* ℂ)
      (O : ValuationSubring 𝕃) (𝓑 : Finset (G.K l T ξ →ₐ[submoduleMatrix_5 T] 𝕃)), 0 < n₀ ∧ Dt I C t S X Z T ξ evalEqZero_5 N ∧ G.SubringLamCondition I c₀ ξ ∧
      G.MatrixGeneralPositionCondition c₀ (T 0) e (l ^ n₀) (val evalEqZero_5) T₁ T₂ ∧
      (∀ a, submoduleInProof_39 (l ^ n₀) a → T 0 ^ e * G.U (l ^ n₀) a ∈ subringInProof_12 T ∧ T 0 ^ e * G.U' (l ^ n₀) a ∈ subringInProof_12 T) ∧
      SubmoduleLiftCondition T (G.K l T ξ) (T 0 * MvPolynomial.aeval T J) ∧ IntegralClosureBounds.Over (mvPolynomialInProof_8 T) (MvPolynomial.X 0) O ∧
      𝓑.card * K ≤ X ^ c * Module.finrank (submoduleMatrix_5 T) (G.K l T ξ) ∧ IsSaturatedImpl O 𝓑 ∧ ∀ σ : 𝕃 ≃ₐ[submoduleMatrix_5 T] 𝕃, O.valuation (σ (ξ I.z)) < 1 →
        (t.isLeft → SubmonoidSubmoduleCondition (l ^ n₀) (ξ I.ζ) (G.U (l ^ n₀)) (G.U' (l ^ n₀)) (SiegelModularVarieties.GaloisOrbitLemmas.natDegreeNeEval_2 O σ) M) ∧
        (ThetaSymplecticWitness (l ^ n₀) (submoduleInProof_44 (l ^ n₀) 𝔲 T₁ T₂ t) (ξ I.ζ) (ξ I.z) (G.U (l ^ n₀)) (G.U' (l ^ n₀)) (SiegelModularVarieties.GaloisOrbitLemmas.natDegreeNeEval_2 O σ) t → finrankBound (G.K l T ξ) σ ∈ 𝓑)
def ContainsSpecialLinearSubCondition_4 : Prop := ∀ g r M m, Lw g M → ∀ R₀ : ℕ, ContainsSpecialLinearImpl R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → m ≤ R₀ → ContainsSpecialLinearCharZero_6 g r M R₀ →
  ∃ C c : ℕ, C ≤ E 11 R₀ ∧ c ≤ E 66 R₀ ∧ ∀ P : ℕ, 2 ≤ P → ∃ B : ℕ, B ≤ E 25 (E 66 R₀ + P) ∧
  ∀ (I : submoduleSubmoduleZMod g r M m) (c₀ : toLexInProof g M) t
  (T T' : Pt (g + r)) (𝔲 : Sub r) (k : snocLast) [NumberField k] (y : Fin m → k), PairThetaRatioTuple I c₀ T T' (fun i => y i) → Is I C P y t →
  y I.z ≠ 0 → IsSymmSubCondition 𝔲 → Module.finrank ℚ (closedBallMembership 𝔲 T) = Module.finrank ℚ (closedBallMembership 𝔲 T') → PostCarrier 𝔲 (P ^ c) B T T' t ∨
    submoduleInProof_3 k (fun O => (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ,
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → ∀ l n : ℕ, l.Prime → P + M + 2 * (g + r) < l → 0 < n →
        O'.valuation (l : ℂ) = 1 → subalgebraInProof_6 (l ^ n) (submoduleInProof_44 (l ^ n) 𝔲 T T' t) (y I.ζ : ℂ) (y I.z : ℂ) (mulNotMemNonunits (l ^ n) c₀ T)
          (mulNotMemNonunits (l ^ n) c₀ T') O' t) (ht y / P + P ^ c)
def ContainsSpecialLinearNumberField_2 : Prop := ∀ g M, Lw g M → ∀ r, ∀ R₀ : ℕ, ContainsSpecialLinearImpl R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ContainsSpecialLinearCharZero_6 g r M R₀ → ∃ c : ℕ, c ≤ E 70 R₀ ∧
  ∀ A : ℝ, 2 ≤ A → ∀ (T : Pt (g + r)) (k : snocLast) [NumberField k] y,
  MvPolynomialAevalCondition M T k y → submoduleInProof_3 k (fun O => ¬ ValuationCondition_3 M T O) (ht y / A + A ^ c) ∨ ArtinLSeriesCarrier (A ^ c) T
def ContainsSpecialLinearValuation : Prop := ∀ g M, Lw g M → ∀ r, ∀ R₀ : ℕ, ContainsSpecialLinearImpl R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ContainsSpecialLinearCharZero_6 g r M R₀ →
  SubNumberFieldCondition_4 27 (E 70 R₀) g r M fun _ T' O => ValuationCondition_3 M T' O ∧ ¬ DimFinrankCondition M ⊥ T' O
end OptimalSubvarieties.ThetaGaloisOrbits

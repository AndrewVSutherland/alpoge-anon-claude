import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.SubmonoidNormalizer
import P.MixedShimuraVarieties.MixedSiegelBounds.CutOutInWeight2

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex SiegelModularVarieties NumberField Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl HsImpl submoduleInProof_10)
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 mvPolynomialPolynomial_3 relIndexIdentity matrixInProof_49 CardSubalgebraCondition Dv Bd CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialInProof_26 padicIntDistinct CardInrIdentityCondition AnalyticOnNhdSubfieldCondition mvPolynomialEqLam ExpElimCondition ArithmeticSubmoduleMatrixCondition finrankBound natDegreeNeEval_2 FamImpl SubGenBotBotMemCases SubringValuationCondition AnalyticOnNhdPolynomialCondition TendstoComapCondition ValuationLamCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}

def SubmonoidClosureCondition_2 : Prop := ∀ (p : Type) [Fintype p], ∃ c : ℕ, ∀ (G : Type) [Group G] (y : G → p → ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → SiegelModularVarieties.GaloisOrbitLemmas.SubmonoidCondition_2 y → 2 ≤ B → (∀ k γ, SubGenBotBotMemCases A k γ → ∀ i, |(y γ i : ℝ)| ≤ B ^ (k + 1)) →
  ∃ mulIdentity : ℕ, 0 < mulIdentity ∧ (mulIdentity : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ mulIdentity → ∀ φ : (p → ℤ) →+ ℤ, (∀ γ, φ (y γ) = 0) ∨
    ∃ j : ℕ, ArithmeticSubmoduleMatrixCondition K c fun γ => ∃ γ', ∃ s : ℤ, (∀ i, (l : ℤ) ∣ y γ i - s * y γ' i) ∧ (l : ℤ) ^ (j + 1) ∣ φ (y γ')
structure MemBaseVarCoeffMembershipData {G : Type} [Group G] (ρ : Bool → G →* submoduleAddSubmonoid (g + r)) (π : Bool → G →* submoduleAddSubmonoid g) (𝒯 : Set (Bool → Pt (g + r))) : Prop where
  mem : ∀ T ∈ 𝒯, ∀ j, T j ∈ detEqUniv g r
  baseVarInProof_4 : ∀ j γ, baseVarInProof (ρ j γ) ∧ (π j γ).1 = coeffMembership (ρ j γ).1
  adjoinLeSubmodule : ∀ γ, ∀ T ∈ 𝒯, (fun j => arithmeticActionImpl (ρ j γ).1 (T j)) ∈ 𝒯
  pure : FamImpl π ((fun T j => rankLeMinpoly (T j)) '' 𝒯)
  mon : ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → G), ∀ Y : matrixSymplecticGroup (subgroupEquiv g r) ℚ, LowLieCondition Y →
    let D := grImpl (boundedDegreeMembership (T false) (T true)) - grImpl (boundedDegreeMembership (T' false) (T' true))
    D * toC Y - toC Y * D = ∑ i, c i • toC (derivationInProof (rootMultiplicityEqD (ρ false (γ i)).1 (ρ true (γ i)).1) * Y *
      derivationInProof (rootMultiplicityEqD (ρ false (γ i))⁻¹.1 (ρ true (γ i))⁻¹.1) - Y)
def SubLieCondition : Prop := ∀ g r (G : Type) [Group G] (ρ : Bool → G →* submoduleAddSubmonoid (g + r)) π 𝒯 (𝔲 : Sub r), MemBaseVarCoeffMembershipData ρ π 𝒯 → IsSymmSubCondition 𝔲 → ∀ s ∈ 𝒯,
  ∃ 𝔞 : Lie (g + r), (∀ A, A ∈ 𝔞 ↔ ∀ γ, derivationInProof (ρ true γ).1 * A * derivationInProof (ρ true γ)⁻¹.1 ∈ closedBallMembership 𝔲 (s true)) ∧
    (∀ T ∈ 𝒯, OptimalSubvarieties.SubSubmoduleCondition 𝔞 (T true)) ∧ OptimalSubvarieties.submoduleSubmodule 𝔞 (s true) ⊆ OptimalSubvarieties.submoduleSubmodule (lieInProof_2 𝔲 (s true)) (s true) ∧
    ∀ A, LowLieCondition A → A ∈ (closedBallMembership 𝔲 (s true)).normalizer → A ∈ closedBallMembership 𝔲 (s true)
def SubmoduleFinrankCondition_2 : Prop := ∀ g r (G : Type) [Group G] (ρ : Bool → G →* submoduleAddSubmonoid (g + r)) π 𝒯 (𝔲 : Sub r) b, MemBaseVarCoeffMembershipData ρ π 𝒯 → IsSymmSubCondition 𝔲 →
  b ∈ detEqUniv g r → (fun _ => b) ∈ closure 𝒯 → ∀ s ∈ 𝒯,
  (∀ γ, SiegelModularVarieties.numberFieldHeight (derivationInProof (ρ true γ * (ρ false γ)⁻¹).1) (closedBallMembership 𝔲 (s true)) (closedBallMembership 𝔲 (s true))) →
    ∀ T ∈ 𝒯, grImpl (T true) - grImpl (T false) ∈ integralBound (closedBallMembership 𝔲 (s true))
def SubBaseVarCondition : Prop := ∀ g r M (Y : ℕ), ∃ B : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* submoduleAddSubmonoid (g + r)) π 𝒯 (𝔲 : Sub r) b
  (κ : submoduleAddSubmonoid (g + r)) (N : ℕ) t, MemBaseVarCoeffMembershipData ρ π 𝒯 → IsSymmSubCondition 𝔲 → baseVarInProof κ → Bd Y κ.1 → b ∈ detEqUniv g r →
  (fun j => cond j (arithmeticActionImpl κ.1 b) b) ∈ closure 𝒯 → ∀ a ∈ 𝒯, TotalDegreeCondition (closedBallMembership ⊥ (boundedDegreeMembership (a false) (a true))) N →
  SubmoduleSpanCondition (closedBallMembership ⊥ (boundedDegreeMembership (a false) (a true))).toSubmodule Y → (∀ T ∈ 𝒯, OptimalSubvarieties.IntegralIdentityLogCondition (closedBallMembership ⊥ (boundedDegreeMembership (a false) (a true))) (boundedDegreeMembership (T false) (T true))) →
  ∀ s ∈ 𝒯, (∀ γ, SiegelModularVarieties.numberFieldHeight (derivationInProof (ρ true γ * κ * (ρ false γ)⁻¹).1) (closedBallMembership 𝔲 (s false)) (closedBallMembership 𝔲 (s true))) →
    ∀ α : Bool → submoduleAddSubmonoid (g + r), (∀ j, baseVarInProof (α j)) → (α true)⁻¹ * κ * α false ∈ subgroupInProof_5 g r M →
      PostCarrier (M := M) 𝔲 N B (arithmeticActionImpl (α false)⁻¹.1 (s false)) (arithmeticActionImpl (α true)⁻¹.1 (s true)) (.inl t)
def IsAlgClosedCharZeroCondition_4 : Prop := ∀ g (𝔥 : Lie g) (τ : Pt g) (ν : matrixSymplecticGroup g ℚ), SiegelModularVarieties.IntegralIdentityLogCondition 𝔥 τ → ν ∈ 𝔥.normalizer → SubringIsHomogeneousOneData ν → IsNilpotent ν → ν ≠ 0 →
  ∃ (𝔰 : Lie g) (ε : matrixSymplecticGroup g ℚ), (∀ 𝔞 : Lie g, ν ∈ 𝔞 → SiegelModularVarieties.subDep τ ≤ 𝔞.normalizer → SiegelModularVarieties.minpolyIdentity 𝔥 τ = SiegelModularVarieties.sd τ → 𝔰 ≤ 𝔞) ∧ 𝔰 ≤ 𝔥 ∧
    ε * ε = ε ∧ εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε ∧ ε ∈ Algebra.adjoin ℚ (𝔰 : Set (matrixSymplecticGroup g ℚ)) ∧
    (∀ A ∈ 𝔥, A * ε = ε * A) ∧ (∀ A ∈ 𝔰, ε * A = A) ∧
    (∀ (κ : Type) (U : Submodule ℚ (Matrix (idealMvPowerSeries_2 g) κ ℚ)), (∀ A ∈ 𝔰, ∀ v ∈ U, A * v ∈ U) → ∀ v ∈ U,
      ε * v ∈ Submodule.span ℚ {x | ∃ A ∈ 𝔰, ∃ w ∈ U, x = A * w}) ∧
    ∀ τ', SiegelModularVarieties.IntegralIdentityLogCondition 𝔥 τ' → 0 < SiegelModularVarieties.minpolyIdentity 𝔰 τ' ∧ ∀ Y ∈ submoduleInProof_2 𝔥 ⊓ normLeSingle τ', toR ε * Y ∈ submoduleInProof_2 𝔰
def CoeffMembershipCondition : Prop := ∀ g r, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* submoduleAddSubmonoid (g + r)) π 𝒯 (R : G) (N : ℕ), MemBaseVarCoeffMembershipData ρ π 𝒯 →
  ((ρ true R).1 - 1) * ((ρ true R).1 - 1) = 0 → SubringIsHomogeneousOneData ((ρ true R).1 - 1) → coeffMembership (ρ true R).1 ≠ 1 →
  ∀ a ∈ 𝒯, TotalDegreeCondition (closedBallMembership ⊥ (boundedDegreeMembership (a false) (a true))) N → (∀ T ∈ 𝒯, OptimalSubvarieties.IntegralIdentityLogCondition (closedBallMembership ⊥ (boundedDegreeMembership (a false) (a true))) (boundedDegreeMembership (T false) (T true))) →
  ∀ s ∈ 𝒯, (∀ γ, derivationInProof ((ρ true (γ * R * γ⁻¹)).1 - 1) ∈ (closedBallMembership (subInProof_28 r) (s true)).normalizer) → ArtinLSeriesCarrier ((N + 2) ^ c) (s true)
def adjoinMembership_2 {d e : Type} (S : Set (inrIdentitySubmodule (subgroupEquiv g r) d e)) : Set (Bool → Pt (g + r)) := (fun p j => tj j p.2.1) '' S
def MvPolynomialSubgroupEquivCondition_2 : Prop := ∀ (g r c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ (X : ℕ) (e : Type) [Fintype e]
  (h : MvPolynomial (Option d) ℤ) (S : Set (inrIdentitySubmodule (subgroupEquiv g r) (Option d) e)) Γ ρ, 2 ≤ X → MvPolynomial.X none ∣ h →
  submonoidEnd_2 c₀ X h S Γ ρ → ∃ s y n β mapsToIdentity T π, ∃ (A : Set Γ) (α : Bool → submoduleAddSubmonoid (g + r)), PullBindCondition (mvPolynomialInProof_16 h) S Γ ρ X s y n β mapsToIdentity T ∧
    MemBaseVarCoeffMembershipData ρ π (adjoinMembership_2 S) ∧ Submonoid.closure A = ⊤ ∧ (∀ j, baseVarInProof (α j) ∧ ∀ γ ∈ A ∪ Set.range T,
      Bd (2 ^ X ^ c) (α j * ρ j γ * (α j)⁻¹).1 ∧ Bd (2 ^ X ^ c) (α j * (ρ j γ)⁻¹ * (α j)⁻¹).1) ∧
    (∀ i (κ : submoduleAddSubmonoid (g + r)) b, baseVarInProof κ → TendstoAtTopCondition (fun u => tj false (β i u).1) b → TendstoAtTopCondition (fun u => tj true (β i u).1) (arithmeticActionImpl κ.1 b) →
      Bd (2 ^ X ^ c) (α true * κ * (α false)⁻¹).1) ∧ ∃ a ∈ adjoinMembership_2 S, TotalDegreeCondition (closedBallMembership ⊥ (boundedDegreeMembership (a false) (a true))) (X ^ c) ∧
      SubmoduleSpanCondition (closedBallMembership ⊥ (boundedDegreeMembership (arithmeticActionImpl (α false).1 (a false)) (arithmeticActionImpl (α true).1 (a true)))).toSubmodule (2 ^ X ^ c) ∧
      ∀ P ∈ adjoinMembership_2 S, OptimalSubvarieties.IntegralIdentityLogCondition (closedBallMembership ⊥ (boundedDegreeMembership (a false) (a true))) (boundedDegreeMembership (P false) (P true))
def SubmonoidConditionLieCondition : Prop := SiegelModularVarieties.GaloisOrbitLemmas.CoreConditionSpanInsertCondition → SiegelModularVarieties.GaloisOrbitLemmas.SubmonoidCondition → SubDerivationCondition → LieCondition → SubmonoidClosureCondition_2 → SubBaseVarCondition → CoeffMembershipCondition → MvPolynomialSubgroupEquivCondition_2 → MvPolynomialSubgroupEquivCondition

def kroneckerMapTraceEnd : Prop := ∀ (k : snocLast) [NumberField k], (∀ (ι : Type) (s : Finset ι) (P : ι → ValuationSubring ℂ → Prop) (t : ι → ℝ) Q,
    (∀ i ∈ s, submoduleInProof_3 k (P i) (t i)) → (∀ O, (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → Q O → ∃ i ∈ s, P i O) →
      submoduleInProof_3 k Q (∑ i ∈ s, t i)) ∧
  (∀ N : ℕ, 0 < N → submoduleInProof_3 k (fun O => O.valuation (N : ℂ) < 1) (Real.log N)) ∧
  (∀ (x : k) (A : ℕ), x ≠ 0 → 0 < A → submoduleInProof_3 k (fun O => ∃ π : k, O.valuation (π : ℂ) < 1 ∧
    O.valuation (x : ℂ) ≤ O.valuation (π : ℂ) ^ A) (Height.logHeight₁ x / Module.finrank ℚ k / A)) ∧
  ∀ (k' : snocLast) [NumberField k'] P t (e : ℕ), k ≤ k' → (submoduleInProof_3 k P t → submoduleInProof_3 k' P t) ∧
    (Module.finrank ℚ k' ≤ e * Module.finrank ℚ k → submoduleInProof_3 k' P t → submoduleInProof_3 k P (e * t))
def NumberFieldIsAlgebraicCondition_2 : Prop := ∀ (k : snocLast) [NumberField k] (κ : Type) [Fintype κ] (y : κ → k) (z : k) (x : ℂ) (D M₀ : ℕ) (B : ℝ),
  x ≠ 0 → IsAlgebraic ℚ x → 1 ≤ B → 0 < M₀ →
  (∀ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (y i : ℂ) ≤ γ) → O.valuation x ≤ γ ^ D) →
  (∀ (σ : ℂ ≃+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖σ (y i)‖ ≤ ρ) → ‖σ x‖ ≤ B * ρ ^ D) →
  submoduleInProof_3 k (fun O => O.valuation (z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ, O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) →
    O'.valuation x ≤ O'.valuation (z : ℂ) ^ M₀) ((Real.log B + D * ht y) / M₀)
def NumberFieldValuationSubringCondition_2 : Prop := ∀ g M, Lw g M → ∀ r (T : Pt (g + r)) (k : snocLast) [NumberField k] y (O : ValuationSubring ℂ) (π : k)
  (c : Ox r → toLexInProof g M) (κ : subalgebraInProof_3 r ℚ) (a : PrimrecConstCondition r → ℤ), MvPolynomialAevalCondition M T k y → O.valuation (M : ℂ) = 1 → ValuationCondition_3 M T O →
  O.valuation (π : ℂ) < 1 → π ≠ 0 → κ.IsSymm → (∀ o c', O.valuation (OptimalSubvarieties.co M T (o, c')) ≤ O.valuation (OptimalSubvarieties.co M T (o, c o))) →
  (∀ o, idealSpan_2 κ o = a o ∧ O.valuation (OptimalSubvarieties.co M T (some o, c (some o)) / OptimalSubvarieties.co M T (none, c none)) = O.valuation (π : ℂ) ^ a o) →
    analyticAtIdentity 0 0 0 κ ∈ OptimalSubvarieties.subDep T
def SubNumberFieldCondition : Prop := ∀ g r, ∃ c : ℕ, ∀ (X : ℝ) (𝔲 : Sub r), IsSymmSubCondition 𝔲 → ∀ T ∈ detEqUniv g r, ArtinLSeriesCarrier X T → SubValuationSubringCondition 𝔲 (⌊(X + 2) ^ c⌋₊) T
def NumberFieldSubCondition : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ r, ∃ c : ℕ, ∀ (X : ℝ) (T : Pt (g + r)) (k : snocLast) [NumberField k] y, 2 ≤ X →
  MvPolynomialAevalCondition M T k y → ArtinLSeriesCarrier X T → ∃ g₀ < g, ∃ (T₀ : Pt (g₀ + r)) (subInProof_23 : Sub r) (k₀ : snocLast) (_ : NumberField k₀) (y₀ : _ → k₀), k ≤ k₀ ∧
    (Module.finrank ℚ k₀ : ℝ) ≤ X ^ c * Module.finrank ℚ k ∧ MvPolynomialAevalCondition M T₀ k₀ y₀ ∧ ht y₀ ≤ X ^ c * (ht y + 1) ∧ IsSymmSubCondition subInProof_23 ∧
    ∀ (σ : ℂ ≃+* ℂ) T' imageInProof_22 𝔲 (Y : ℝ), IsSymmSubCondition 𝔲 → σ (ThetaGaloisOrbits.mvPolynomialInProof_7 M) = ThetaGaloisOrbits.mvPolynomialInProof_7 M → F.ClosedConditionDimCondition_2 (detEqUniv g r) (OptimalSubvarieties.co M) σ T T' →
      F.ClosedConditionDimCondition_2 (detEqUniv g₀ r) (OptimalSubvarieties.co M) σ T₀ imageInProof_22 → LieTCondition (𝔲 ⊔ subInProof_23) Y imageInProof_22 T₀ → LieTCondition 𝔲 ((X + Y) ^ c) T' T
def TightValInvCornerData : Prop := ∀ g, PrimesPminLogPminData (Lw g)
def LieConditionCondition_2 : Prop := TightValInvCornerData → kroneckerMapTraceEnd → NumberFieldValuationSubringCondition_2 → B1Impl → MBImpl → MorGtIsSymmCondition → LieIntegralBoundCondition → IsSymmSubDepCondition → LieCondition → SubmoduleSpanCondition_6 → ValuationConditionCondition_3 → ValuationConditionCondition_30
def NormalizerConditionInProof : Prop := TightValInvCornerData → kroneckerMapTraceEnd → MvPolynomialCondition → SubMembershipValuationCondition → SubNumberFieldCondition → NumberFieldSubCondition → ValuationConditionCondition_30 → NumberFieldSubmoduleCondition_11 → NumberFieldLieCondition
end OptimalSubvarieties.ThetaGaloisOrbits

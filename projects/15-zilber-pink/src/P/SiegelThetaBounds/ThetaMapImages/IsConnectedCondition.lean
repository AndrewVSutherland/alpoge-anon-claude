import P.SiegelThetaBounds.ThetaMapImages.CanonicalHeights

set_option autoImplicit false
noncomputable section
namespace PureShimura.H
open Matrix Complex MvPolynomial PureShimura.Dt Filter Topology Metric NumberField
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 HsImpl submoduleInProof_10 ModelInProof SubmoduleLiftCondition)
open SiegelModularVarieties.GaloisOrbitLemmas (CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialEqLam SubringValuationCondition padicIntDistinct mvPolynomialInProof_26 IsAlgebraicValuationCondition AnalyticOnNhdPolynomialCondition TendstoComapCondition ValuationLamCondition)
open SiegelModularVarieties.SequenceOfBlowupsCondition (HsInProof)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData inrIdentity submoduleAddSubmonoid)
def supportMonomialSubalgebraCondition : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ (β : ℂ → MatrixMvPolynomialCondition D.n ℝ) z (R : ℝ), Set.MapsTo β (ball z R) D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z R) → ∀ t ∈ ball z R, Eqv D ((R / (R - ‖t - z‖)) ^ c) (β z) (β t)
def MvPolynomialIsConnectedCondition_3 : Prop := ∀ (D : Dt) (g : MatrixMvPolynomialMatrixZeroLocus) (R : PrImpl D g) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (inrIdentitySubmodule g d e)) Γ j, MvPolynomialSubgroupMemZeroLocusData h S Γ → IsConnected S →
    ∃ U, MonodromyFramework.ProjectiveVarietiesCondition D ((fun p => R.pt j p.2.1) '' S) ((fun γ => (R.ρ j γ).1) '' Γ) U
def ContainsSpecialLinearCardCondition : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ U V y N, D.SubSubmoduleCondition U y → D.SubSubmoduleCondition V y → V ≤ U → (∀ x ∈ U, ∀ x' ∈ V, ad D.L ℚ x *ᵥ x' ∈ V) →
  D.aevalEqPolynomial V = V → D.MatrixSubmoduleCondition U N → ∃ N' ≤ (N + 2) ^ c, D.MatrixSubmoduleCondition V N'
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {m n : ℕ} (I : CardZModCondition C m) {L : Type} [Field L] [CharZero L] {g : MatrixMvPolynomialMatrixZeroLocus}
abbrev submoduleInProof_26 (g : MatrixMvPolynomialMatrixZeroLocus) (n m : ℕ) := inrIdentitySubmodule g (Option (Fin n)) (Fin m)
structure MvPolynomialSubmoduleSubgroupData (ζ : ℂ) (T : Fin (n + 1) → L) (ξ : Fin m → L) (Y : ℕ) (J : MvPolynomial (Fin (n + 1)) ℤ) (R : PrImpl D g)
    (S : Set (submoduleInProof_26 g n m)) (Γ : Subgroup (submoduleAddSubmonoid g)) : Prop where
  bas : IsTranscendenceBasis ℚ T ∧ ∀ i, ξ i ∈ subringInProof_12 T
  nd : ¬ X 0 ∣ J ∧ CardNatAbsCondition Y (mvPolynomialInProof_26 J) ∧ J.totalDegree ≤ Y
  evalEqFderiv : MvPolynomialSubgroupMemZeroLocusData (mvPolynomialInProof_16 (mvPolynomialInProof_26 J)) S Γ ∧ IsConnected S ∧ CardInrIdentityCondition Y S Γ ∧ ∀ γ ∈ Γ, ∀ j, expSym 4 (R.ρ j γ).1.1 1
  pts : ∀ p ∈ S, PairThetaRatioTuple I ζ (R.pt · p.2.1) p.2.2 ∧ ∃ φ : subringInProof_12 T →+* ℂ, p.1 = padicIntDistinct (fun i => val φ (T i)) ∧ ∀ i, p.2.2 i = val φ (ξ i)
  sep : ∀ (σ : L ≃ₐ[submoduleMatrix_5 T] L) i, σ (ξ i) ≠ ξ i → ∃ b ∈ subringInProof_12 T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * mvPolynomialInProof_8 T J) ^ k
def SpanIffSubringCondition {ζ m₀ l Y} {Λ : Ls C ζ m₀ l Y} (G : subgroupInProof_3 Λ L) (T : Fin (n + 1) → L) (ξ : Fin m → L) (R : PrImpl D g) (φ : L → ℂ) (p : submoduleInProof_26 g n m) :
    Prop := p.1 = padicIntDistinct (fun i => φ (T i)) ∧ (∀ i, p.2.2 i = φ (ξ i)) ∧ G.MatrixGeneralPositionCondition I φ (R.pt · p.2.1)
def CharZeroLieRingCondition (P : ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) (_ : ℂ) (m n : ℕ) (L : Type) [Field L] [CharZero L],
    CardZModCondition C m → (Fin (n + 1) → L) → (Fin m → L) → ℕ → Prop) : Prop := SubmonoidEndCondition fun D C ζ => ∀ m n, SubalgebraSubIffCondition C → ∃ c : ℕ,
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] I T ξ, P D C ζ m n L I T ξ c
def ExpSpanBoundCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData), ∃ c : ℝ, ∀ y ∈ D.X, ∀ Y : ℝ, 0 ≤ Y → Real.exp (-Y) ≤ castSubsemiringDep D (C.θ 3) (C.𝒯 3) y →
  ∃ γ ∈ D.subMembership 3, ‖arithmeticAction γ y‖ ≤ c * (1 + Y)
def SubringSpanBoundCondition : Prop := SubmonoidEndCondition fun D C ζ => ∀ (σ : ℂ ≃+* ℂ) c₀, ∀ x ∈ D.X, ∀ x' ∈ D.X, C.θ 3 x c₀ ≠ 0 → σ ζ = ζ →
  (∀ c, σ (totalDegreeEqAeval (C.θ 3) c₀ x c) = totalDegreeEqAeval (C.θ 3) c₀ x' c) → ∃ u, C.SrcTgtCoreConditionToRData σ x x' u
def SubringCharZeroCondition : Prop := CharZeroLieRingCondition fun D _ ζ _ _ _ _ _ I T ξ c => ∀ x S X Z ev N, CardSubMembershipCondition I ζ x S X Z T ξ ev N → X ^ c ≤ Z → ∃ (g : MatrixMvPolynomialMatrixZeroLocus) (R : PrImpl D g),
  ∃ J 𝒮 Γ, MvPolynomialSubmoduleSubgroupData I ζ T ξ (X ^ c) J R 𝒮 Γ ∧ ∃ p ∈ 𝒮, p.1 = padicIntDistinct (fun i => val ev (T i)) ∧ (R.pt · p.2.1) = x ∧ p.2.2 = S
def SubringCharZeroCondition_4 : Prop := CharZeroLieRingCondition fun D _ ζ _ _ _ _ _ I T ξ c => ∀ S X Z ev N Y J g (R : PrImpl D g) 𝒮 Γ,
  ModelInProof (F := ℂ) S X Z T ξ ev N → 2 ≤ X → X ≤ Y → MvPolynomialSubmoduleSubgroupData I ζ T ξ Y J R 𝒮 Γ → LieSymCondition R c Y 𝒮
def SubgroupModelCondition : Prop := CharZeroLieRingCondition fun _ C ζ _ _ L _ _ I T ξ c => ∀ S X Z ev N m₀ l Y (Λ : Ls C ζ m₀ l Y) (G : subgroupInProof_3 Λ L),
  ModelInProof (F := ℂ) S X Z T ξ ev N → 2 ≤ X → G.SubringLamCondition I ξ → (∀ j a, HsImpl T (N ^ Y * G.U j a) ((X + Y) ^ c) (2 ^ (X + Y) ^ c)) ∧
    FiniteDimensional (submoduleMatrix_5 T) (G.K T ξ) ∧ Module.finrank (submoduleMatrix_5 T) (G.K T ξ) ≤ X * Y ^ 2
def SubringCharZeroCondition_3 : Prop := CharZeroLieRingCondition fun D C ζ _ _ L _ _ I T ξ _ => ∀ Y J g (R : PrImpl D g) 𝒮 Γ m₀ l Y' (Λ : Ls C ζ m₀ l Y'), MvPolynomialSubmoduleSubgroupData I ζ T ξ Y J R 𝒮 Γ →
  ∀ p₀ ∈ 𝒮, AlgebraicIndependent ℚ p₀.1 → ∃ G : subgroupInProof_3 Λ L, G.SubringLamCondition I ξ ∧ SpanIffSubringCondition I G T ξ R G.j p₀ ∧
    (∀ p ∈ 𝒮, ∃ φ : subringInProof_12 T →+* ℂ, SpanIffSubringCondition I G T ξ R (val φ) p) ∧
    (∀ p ∈ 𝒮, p.1 = p₀.1 → ∃ σ : L ≃ₐ[submoduleMatrix_5 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ SpanIffSubringCondition I G T ξ R (fun a => G.j (σ a)) p) ∧
    ∀ σ : L ≃ₐ[submoduleMatrix_5 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) → ∃ p ∈ 𝒮, SpanIffSubringCondition I G T ξ R (fun a => G.j (σ a)) p
def SubringCharZeroCondition_6 : Prop := CharZeroLieRingCondition fun D C ζ _ _ L _ _ I T ξ _ => ∀ x S X Z ev N Y J g (R : PrImpl D g) 𝒮 Γ m₀ l Y' (Λ : Ls C ζ m₀ l Y') (G : subgroupInProof_3 Λ L),
  CardSubMembershipCondition I ζ x S X Z T ξ ev N → MvPolynomialSubmoduleSubgroupData I ζ T ξ Y J R 𝒮 Γ → 2 ≤ Y' → G.SubringLamCondition I ξ → SubmoduleLiftCondition T (G.K T ξ) (T 0 * aeval T J)
def SubfieldArithmeticActionCondition (R : PrImpl D g) (β : ℂ → ZModTailDistSigData g (Fin m)) (κ : D.subMembership 3) : Prop := ∃ b, C.θ 3 b I.c₀ ≠ 0 ∧
  subfieldInProof_3 D (fun u => R.pt false (β u).1) b ∧ subfieldInProof_3 D (fun u => R.pt true (β u).1) (arithmeticAction κ.1 b)
def SubringCharZeroCondition_2 : Prop := CharZeroLieRingCondition fun D _ ζ _ _ _ _ _ I T ξ _ => ∀ X (Y : ℕ) J g (R : PrImpl D g) 𝒮 Γ r y k β mapsToIdentity M, Is I X ξ →
  MvPolynomialSubmoduleSubgroupData I ζ T ξ Y J R 𝒮 Γ → MvPolynomialSubgroupIndKroneckerData R (mvPolynomialInProof_16 (mvPolynomialInProof_26 J)) 𝒮 Γ Y r y k β mapsToIdentity M → ∀ i, AnalyticOnNhdPolynomialCondition r y (fun u => (β i u).2 I.z) ∧
    ((∃ s, 0 < s ∧ TendstoComapCondition (fun u => (β i u).2 I.z) s) → (I.t → ∃ κ, SubfieldArithmeticActionCondition I R (β i) κ) ∧ (¬ I.t → R.ρ false (M i) ≠ 1))
def SubringCharZeroCondition_7 : Prop := CharZeroLieRingCondition fun D C ζ _ _ _ _ _ I T ξ _ => ∀ Y J g (R : PrImpl D g) 𝒮 (Γ : Subgroup (submoduleAddSubmonoid g)) r y β (e : ℕ) (M γ : Γ) κ u₀ O
  m₀ l Y' (Λ : Ls C ζ m₀ l Y') v v', MvPolynomialSubmoduleSubgroupData I ζ T ξ Y J R 𝒮 Γ → AnalyticOnNhdSubfieldCondition 𝒮 r y β → ValuationLamCondition r y u₀ O → l.Prime →
  (∀ u ∈ HsInProof, β (u + e) = inrIdentity M.1 (β u)) → IsNilpotent ((R.ρ false M).1.1 - 1) → (I.t → SubfieldArithmeticActionCondition I R β κ) →
  let U := fun j => Λ.U I.c₀ (R.pt j (inrIdentity γ.1 (β u₀)).1)
  (I.t → ∃ g, ValuationSubmonoidCondition Λ U O g) ∧ (ConjugateOrCentralizeCase Λ v v' (β u₀).2 U O I.t → lam R l v v' κ M γ I.t)
def CanonicalHeightsCondition : Prop := IdealMvPolynomialCondition_8 → SubringCharZeroCondition → SubringCharZeroCondition_4 → SubgroupModelCondition → SubringCharZeroCondition_3 → SubringCharZeroCondition_6 → SubringCharZeroCondition_2 → SubringCharZeroCondition_7 → SiegelModularVarieties.GaloisOrbitLemmas.CharZeroIsAlgClosedCondition_8 → SiegelModularVarieties.GaloisOrbitLemmas.AlgebraicIndependentValuation → SiegelModularVarieties.GaloisOrbitLemmas.AlgebraicIndependentValuation_2 → SiegelModularVarieties.GaloisOrbitLemmas.LamSubgroupCondition →
  SiegelModularVarieties.GaloisOrbitLemmas.DisjointNcardCondition → MonodromyFramework.MatrixIntermediateFieldCondition_3 → CanonicalHeightsImpl
def CanonicalHeightsPowerSeriesCondition : Prop := SiegelModularVarieties.IntegralClosureBounds.CharZeroIsAlgClosedCondition_20 → SiegelModularVarieties.IntegralClosureBounds.CharZeroIsAlgClosedCondition_10 → SiegelModularVarieties.IntegralClosureBounds.CharZeroIsAlgClosedCondition_4 → SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialCardCondition → SiegelModularVarieties.GaloisOrbitLemmas.SubalgebraIsTranscendenceBasis → SiegelModularVarieties.GaloisOrbitLemmas.FiniteDimensionalFinrankCondition_2 → SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldIsAlgebraicCondition → CharZeroIsAlgClosedCondition_17 → SubgroupModelCondition → CanonicalHeightsImpl → SubringNumberFieldCondition
def ExpSymCharZeroCondition (C : D.BaseBaseIsAlgebraicYData) : Prop := ∀ σ y u U N v, C.SrcTgtCoreConditionToRData σ y y u → LieValuationPrimesCondition_3 D U y → D.AddSubmonoidFormIsHomogeneousData U N v → ∀ M, 0 < M → expSym M (u M * v) (v * u M)
def CharZeroIsAlgClosedCondition_26 : Prop := F.LieSubmoduleCondition → LieValuationPrimesCondition_2 → CoreConditionSpanInsertCondition → ∀ (S : EvenAevalIdentityValuationData) D, ExpSymCharZeroCondition (S.C D)
open Classical in
def FrameConditionCondition : Prop := SubmonoidEndCondition fun D C ζ => ∀ (m₀ n N e M : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (j : K →+* ℂ)
  (Ψ : Finset K) (t : Fin n → K) (b : Option (Fin (C.r 3)) → K) c₀, ∀ p ∈ D.X, ExpSymCharZeroCondition C → 0 < N → 0 < e → 0 < M → C.θ 3 p c₀ ≠ 0 →
  IsTranscendenceBasis ℚ t → (∀ o, b o ∈ insert 0 Ψ ∧ j (b o) = M * o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ p)) → ∃ c : ℕ,
  ∀ a m (I : CardZModCondition C m) (s : K → Fin m) (s' : Fin n → Fin m) x (k : snocLast) [NumberField k] (y : Fin m → k) U (N₀ P : ℕ) v
    (𝒬 : Finset ℕ) (w : ℕ → ValuationSubring k), DepCondition Ψ N e a t → I.c₀ = c₀ → ¬ I.t → PairThetaRatioTuple I ζ x (fun i => y i) → c ≤ P → y I.z ≠ 0 →
    LieValuationPrimesCondition_3 D U (x false) → D.AddSubmonoidFormIsHomogeneousData U N₀ v → (∀ f : MvPolynomial ↥(insert 0 Ψ) ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => y (s ψ.1)) f = 0) →
    (∀ o, y (s (b o)) = M * y (o.elim I.ζ (I.u false))) → (∀ i, y (s (t i)) = y I.z ^ a (t i) * y (s' i)) →
    (∀ p ∈ 𝒬, p.Prime ∧ (w p).valuation (p : k) < 1 ∧ (∀ i, y i ∈ w p) ∧
      (∀ ψ ∈ Ψ, a ψ < P ∧ (w p).valuation (y (s ψ)) = (w p).valuation (y I.z) ^ a ψ) ∧ ∃ (π : k) (i : ℕ), 0 < i ∧ i ≤ P ∧
        (w p).valuation π < 1 ∧ (∀ z, (w p).valuation z < 1 → (w p).valuation z ≤ (w p).valuation π) ∧
        (w p).valuation (y I.z) = (w p).valuation π ^ i) → PrimeValuationCondition I ζ m₀ c P x y v 𝒬 w
def SubalgebraFinrankCondition_4 : Prop := SubringSpanBoundCondition → MvPolynomialAevalCondition_10 → RangeGenCondition → CharZeroIsAlgClosedCondition_17 → ForAllDataIsLocalRingCondition → ForAllDataValuationSubringCondition → N.ValueGroupValuationSubringCondition → FrameConditionCondition
def arithmeticActionSubring (t : Bool) : Prop := SubmonoidEndCondition fun D C ζ => ∀ m₀, ExpSymCharZeroCondition C → ∃ m c : ℕ, ∀ y (k : snocLast) (η : ℝ) U (N P : ℕ) v (𝒬 : Finset ℕ), C.subalgebraInProof k y →
  C.DerivationMvPolynomialCondition k y η → LieValuationPrimesCondition_3 D U y → D.AddSubmonoidFormIsHomogeneousData U N v → 2 ≤ P → Module.finrank ℚ k ≤ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (notInPrime C y O ↔ ¬ t) ∧ (t → ∃ σ, IsAlgebraicValuationCondition O σ ∧ ∃ a ∈ k, σ a ≠ a ∧ GeneralPositionImpl C k y)) →
  ∃ ℱ : Finset (Finset ℕ), ℱ.card ≤ P ^ c ∧ ∑ p ∈ 𝒬 \ ℱ.sup id, Real.log p ≤ η / P + P ^ c ∧ ∀ cardSup ∈ ℱ,
    ∃ (I : CardZModCondition C m) (x : _) (k' : snocLast) (_ : NumberField k') (y' : Fin m → k') (w : _), x false = y ∧ PairThetaRatioTuple I ζ x (fun i => y' i) ∧
      y' I.z ≠ 0 ∧ Module.finrank ℚ k' ≤ P ^ c ∧ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y') ≤ P ^ c * (η + 1) ∧
      ∀ P', P ^ c ≤ P' → Is I P' y' ∧ PrimeValuationCondition I ζ m₀ c P' x y' v cardSup w
def ValuationCondition_19 : Prop := SubringSpanBoundCondition → RangeGenCondition → SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldValuationSubringCondition → SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearCardCondition_5 → arithmeticActionSubring true
def SubmoduleConditionTorsionPoints : Prop := CardAlgebraicIndependentCondition → SubringMvPolynomialCondition_3 → CharZeroIsAlgClosedCondition_32 → FrameConditionCondition → SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldFinrankCondition_2 → SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearCardCondition_5 → arithmeticActionSubring false
def IsConnectedCondition_2 : Prop := F.LieSubmoduleCondition → SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldPrimeCondition → SubringNumberFieldCondition → arithmeticActionSubring true → arithmeticActionSubring false → ∀ S : EvenAevalIdentityValuationData, (∀ D, ExpSymCharZeroCondition (S.C D)) → SubmoduleSubringCondition S → ContainsSpecialLinearCondition S → SubringNumberFieldCondition_3 S
end PureShimura.H

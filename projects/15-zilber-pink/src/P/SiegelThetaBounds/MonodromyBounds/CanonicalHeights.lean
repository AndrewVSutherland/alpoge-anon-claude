import P.MixedShimuraVarieties.MixedShimuraData.KinLcm
import P.SiegelModularVarieties.ProductLieSubalgebras.NormalizerCondition

set_option autoImplicit false
noncomputable section
namespace MixedShimura.R
open Matrix Complex MvPolynomial PureShimura PureShimura.H PureShimura.Dt NumberField
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 SubmoduleLiftCondition IsSaturatedImpl)
open SiegelModularVarieties.GaloisOrbitLemmas (CardNatAbsCondition mvPolynomialInProof_16 ArithmeticSubmoduleMatrixCondition finrankBound)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus inrIdentitySubmodule MvPolynomialSubgroupMemZeroLocusData submoduleAddSubmonoid)
open OptimalSubvarieties.ThetaGaloisOrbits (rtImpl ht submoduleInProof_3 NotInPrimeSubalgebraCondition)
abbrev valuationSubringInProof := ValuationSubring ℂ → Prop
def CsImpl (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) (v : FlipCondition D.n ℤ) : Submodule ℤ (FlipCondition D.n ℤ) := Submodule.span ℤ {w | ValuationPrimesCastCondition D y v w}
def IdealMvPolynomialCondition_8 : Prop := ∀ (D : Dt) (c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (R : PrImpl D g) (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (inrIdentitySubmodule g (Option d) e)) (Γ : Subgroup (submoduleAddSubmonoid g)), 2 ≤ X → CardNatAbsCondition X h →
  MvPolynomial.X none ∣ h → MvPolynomialSubgroupMemZeroLocusData (mvPolynomialInProof_16 h) S Γ → IsConnected S → (∀ γ ∈ Γ, ∀ j, expSym 4 (R.ρ j γ).1.1 1) → CardInrIdentityCondition X S Γ →
  LieSymCondition R c₀ X S → ∃ r y n β mapsToIdentity T, MvPolynomialSubgroupIndKroneckerData R (mvPolynomialInProof_16 h) S Γ X r y n β mapsToIdentity T ∧
    ∀ s ∈ S, ∀ U (N : ℕ) v (K : ℕ) (κ : Fin n → D.subMembership 3), LieValuationPrimesCondition_3 D U (R.pt false s.2.1) → D.AddSubmonoidFormIsHomogeneousData U N v →
      MatrixDerivationCondition D (R.pt false s.2.1) (X ^ c) ∨ ∃ mulIdentity : ℕ, 0 < mulIdentity ∧ (mulIdentity : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ mulIdentity → ∃ w ∈ CsImpl D (R.pt false s.2.1) v, ∀ i v',
          ((∃ b, subfieldInProof_3 D (fun u => R.pt false (β i u).1) b ∧ subfieldInProof_3 D (fun u => R.pt true (β i u).1) (arithmeticAction (κ i).1 b)) →
            R.pt true s.2.1 ≠ arithmeticAction (κ i).1 (R.pt false s.2.1) → ArithmeticSubmoduleMatrixCondition K c fun γ : Γ => lam R l (fractionRingAlgebraMap l w) v' (κ i) (T i) γ true) ∧
          (R.ρ false (T i) ≠ 1 → ArithmeticSubmoduleMatrixCondition K c fun γ : Γ => lam R l (fractionRingAlgebraMap l w) v' (κ i) (T i) γ false)
def CanonicalHeightsImpl : Prop := SubmonoidEndCondition fun D C ζ => ∀ m n, SubalgebraSubIffCondition C → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : CardZModCondition C m) x S X Z (T : Fin (n + 1) → L) ξ ev N U N₀ v (K : ℕ), CardSubMembershipCondition I ζ x S X Z T ξ ev N → X ^ c ≤ Z →
  LieValuationPrimesCondition_3 D U (x false) → D.AddSubmonoidFormIsHomogeneousData U N₀ v →
  MatrixDerivationCondition D (x false) (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (mulIdentity : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < mulIdentity ∧ mulIdentity ≤ 2 ^ (X + K) ^ c ∧ ∀ m₀ l Y (Λ : Ls C ζ m₀ l Y), l.Prime → ¬ l ∣ mulIdentity → 2 ≤ Y → ∃ w ∈ CsImpl D (x false) v,
    ∃ (G : subgroupInProof_3 Λ L) (evalEqZero_5 : subringInProof_12 T →+* ℂ) (O : ValuationSubring L), CardSubMembershipCondition I ζ x S X Z T ξ evalEqZero_5 N ∧ G.SubringLamCondition I ξ ∧ G.MatrixGeneralPositionCondition I (val evalEqZero_5) x ∧
      SubmoduleLiftCondition T (G.K T ξ) (T 0 * aeval T J) ∧ SiegelModularVarieties.IntegralClosureBounds.Over (mvPolynomialInProof_8 T) (MvPolynomial.X 0) O ∧
      (I.t → ∀ σ : L ≃ₐ[submoduleMatrix_5 T] L, O.valuation (σ (ξ I.z)) < 1 → ∃ g, ValuationSubmonoidCondition Λ G.U (SiegelModularVarieties.GaloisOrbitLemmas.natDegreeNeEval_2 O σ) g) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[submoduleMatrix_5 T] L), B.card * K ≤ c * Module.finrank (submoduleMatrix_5 T) (G.K T ξ) ∧ IsSaturatedImpl O B ∧
        ∀ σ : L ≃ₐ[submoduleMatrix_5 T] L, O.valuation (σ (ξ I.z)) < 1 → ConjugateOrCentralizeCase Λ (fractionRingAlgebraMap l w) v' ξ G.U (SiegelModularVarieties.GaloisOrbitLemmas.natDegreeNeEval_2 O σ) I.t → finrankBound (G.K T ξ) σ ∈ B
def PrimeValuationCondition {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {m : ℕ} (I : CardZModCondition C m) (ζ : ℂ) (m₀ c₁ P : ℕ) (x : Bool → MatrixMvPolynomialCondition D.n ℝ) {k : snocLast} (y : Fin m → k) (𝒬 : valuationSubringInProof) : Prop :=
  (∀ O, 𝒬 O → (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1) ∧
  ∀ l Y (Λ : Ls C ζ m₀ l Y), l.Prime → P < l → 2 ≤ Y → ∃ N₁ : ℕ, 0 < N₁ ∧ N₁ ≤ 2 ^ (P + Y) ^ c₁ ∧ ∀ v, TwoNegPosLieSubalgebraData C (x false) v → ∃ v',
    ∀ O O' : ValuationSubring ℂ, 𝒬 O → (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → O.valuation (N₁ : ℂ) = 1 →
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → subalgebraInProof_6 I Λ (fractionRingAlgebraMap l v) v' P x (fun i => y i) O' I.t
def SubringNumberFieldCondition : Prop := SubmonoidEndCondition fun D C ζ => ∀ m₀ m c₁, SubalgebraSubIffCondition C → CanonicalHeightsCondition_2 C ζ m₀ → ExpSymCharZeroCondition C → ∃ c : ℕ, ∀ (I : CardZModCondition C m) x (k : snocLast) [NumberField k]
  (y : Fin m → k) (P : ℕ) 𝒬, PairThetaRatioTuple I ζ x (fun i => y i) → Is I P y → y I.z ≠ 0 → 2 ≤ P → PrimeValuationCondition I ζ m₀ c₁ P x y 𝒬 →
  MatrixDerivationCondition D (x false) (P ^ c) ∨ submoduleInProof_3 k 𝒬 (ht y / P + P ^ c)
open Classical in
def FrameConditionCondition : Prop := SubmonoidEndCondition fun D C ζ => ∀ (m₀ n N e M : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (j : K →+* ℂ)
  (Ψ : Finset K) (t : Fin n → K) (b : Option (Fin (C.r 3)) → K) c₀, ∀ p ∈ D.X, 0 < N → 0 < e → 0 < M → C.θ 3 p c₀ ≠ 0 →
  IsTranscendenceBasis ℚ t → (∀ o, b o ∈ insert 0 Ψ ∧ j (b o) = M * o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ p)) → ∃ c : ℕ,
  ∀ a m (I : CardZModCondition C m) (s : K → Fin m) (s' : Fin n → Fin m) x (k : snocLast) [NumberField k] (y : Fin m → k) (P : ℕ) (𝒬 : valuationSubringInProof),
    DepCondition Ψ N e a t → I.c₀ = c₀ → ¬ I.t → PairThetaRatioTuple I ζ x (fun i => y i) → c ≤ P → y I.z ≠ 0 →
    (∀ f : MvPolynomial ↥(insert 0 Ψ) ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => y (s ψ.1)) f = 0) →
    (∀ o, y (s (b o)) = M * y (o.elim I.ζ (I.u false))) → (∀ i, y (s (t i)) = y I.z ^ a (t i) * y (s' i)) →
    (∀ O, 𝒬 O → let w := O.comap (algebraMap k ℂ); (∀ i, y i ∈ w) ∧
      (∀ ψ ∈ Ψ, a ψ < P ∧ w.valuation (y (s ψ)) = w.valuation (y I.z) ^ a ψ) ∧ ∃ (π : k) (i : ℕ), 0 < i ∧ i ≤ P ∧
        w.valuation π < 1 ∧ (∀ z, w.valuation z < 1 → w.valuation z ≤ w.valuation π) ∧ w.valuation (y I.z) = w.valuation π ^ i) →
    PrimeValuationCondition I ζ m₀ c P x y 𝒬
def arithmeticActionSubring (t : Bool) : Prop := SubmonoidEndCondition fun D C ζ => ∀ m₀, ∃ m c : ℕ, ∀ y y' (k : snocLast) [NumberField k] ξ (P : ℕ), SubalgebraNumberFieldCondition_2 C y k ξ → C.subalgebraInProof k y' → 2 ≤ P →
  ∃ ℱ : Finset valuationSubringInProof, ℱ.card ≤ P ^ c ∧ submoduleInProof_3 k (fun O => (notInPrime C y O ↔ ¬ t) ∧
      (t → NotInPrimeSubalgebraCondition (rtImpl (C.θ 3 y)) (rtImpl (C.θ 3 y')) O ∧ y' ∉ fixedFieldMemIcc (D.subMembership 3) {y}) ∧ ∀ 𝒬 ∈ ℱ, ¬ 𝒬 O) (ht ξ / P + P ^ c) ∧
    ∀ 𝒬 ∈ ℱ, ∃ (I : CardZModCondition C m) (x : _) (k' : snocLast) (_ : NumberField k') (η : Fin m → k'), k ≤ k' ∧ x false = y ∧ PairThetaRatioTuple I ζ x (fun i => η i) ∧
      η I.z ≠ 0 ∧ Module.finrank ℚ k' ≤ P ^ c * Module.finrank ℚ k ∧ ht η ≤ P ^ c * (ht ξ + 1) ∧
      ∀ P', P ^ c ≤ P' → Is I P' η ∧ PrimeValuationCondition I ζ m₀ c P' x η 𝒬
def UniqCondition : Prop := SubgroupSubalgebraStabCondition → IdealMvPolynomialCondition_8
def CanonicalHeightsCondition : Prop := IdealMvPolynomialCondition_8 → CanonicalHeightsImpl
def CanonicalHeightsPowerSeriesCondition : Prop := OptimalSubvarieties.ThetaGaloisOrbits.kroneckerMapTraceEnd → OptimalSubvarieties.ThetaGaloisOrbits.NumberFieldIsAlgebraicCondition_2 → SubgroupSubalgebraStabCondition_2 → CanonicalHeightsImpl → SubringNumberFieldCondition
def SubmoduleConditionTorsionPoints : Prop := OptimalSubvarieties.ThetaGaloisOrbits.kroneckerMapTraceEnd → OptimalSubvarieties.ThetaGaloisOrbits.submoduleField → FrameConditionCondition → arithmeticActionSubring false
def PowerSeriesSubIffCondition : Prop := OptimalSubvarieties.ThetaGaloisOrbits.kroneckerMapTraceEnd → SubringNumberFieldCondition → arithmeticActionSubring true → arithmeticActionSubring false → ∀ S : EvenAevalIdentityValuationData, (∀ D, ExpSymCharZeroCondition (S.C D)) → SubmoduleSubringCondition S → ContainsSpecialLinearCondition S → NumberFieldSubalgebraCondition_4 S
end MixedShimura.R

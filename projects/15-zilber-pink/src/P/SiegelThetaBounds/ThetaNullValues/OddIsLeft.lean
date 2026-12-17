import P.SiegelThetaBounds.ThetaNullValues.SubIffHscalarCondition
import P.SiegelModularVarieties.ProductLieSubalgebras.NormalizerCondition

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex SiegelModularVarieties NumberField Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl HsImpl submoduleInProof_10)
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 mvPolynomialPolynomial_3 relIndexIdentity matrixInProof_49 CardSubalgebraCondition Dv Bd CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialInProof_26 padicIntDistinct CardInrIdentityCondition AnalyticOnNhdSubfieldCondition mvPolynomialEqLam ExpElimCondition ArithmeticSubmoduleMatrixCondition finrankBound FamImpl SubGenBotBotMemCases SubringValuationCondition AnalyticOnNhdPolynomialCondition TendstoComapCondition ValuationLamCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}

structure PureEvenAevalIdentityOddData {F : Type} [CommRing F] (h : ℤ) (ζ : ℤ → F) (u : LtImpl (g + r) → F) : Prop where
  pure : SiegelModularVarieties.GaloisOrbitLemmas.EvenAevalIdentityValuationData h ζ fun a => u (inrGtEqMatrix a)
  even : ∀ a, u (-a) = u a
  mapsToIdentity : ∀ a n, u (a + (2 * h) • inrGtEqMatrix n) = ζ (4 * h ^ 2 * mvPolynomialPolynomial_3 n + 2 * h * aevalIdentity_2 (inrGtEqMatrix n) a) * u a
  low : ∀ a j, u (a + low ℤ g j) = ζ (aevalIdentity_2 (low ℤ g j) a) * u a
  cardEqSum : ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 → 2 ^ g * (u a * u b * u c * u d) = ∑ e : idealMvPowerSeries_2 g → Fin 2,
    ζ (2 * h * aevalIdentity_2 y (inrGtEqMatrix (relIndexIdentity e))) * (u (a + y + h • inrGtEqMatrix (relIndexIdentity e)) * u (b + y + h • inrGtEqMatrix (relIndexIdentity e)) * u (c + y + h • inrGtEqMatrix (relIndexIdentity e)) *
      u (d + y + h • inrGtEqMatrix (relIndexIdentity e)))
  nz : ∀ a, ∃ e, u (a + h • inrGtEqMatrix e) ≠ 0
def MatrixCoreConditionCondition : Prop := ∀ g r (h : ℕ), 0 < h → ∀ T ∈ detEqUniv g r, PureEvenAevalIdentityOddData h (matrixInProof_49 h) fun a => linearIndependentEqInl T fun i => (a i : ℚ) / (2 * h)
def matrixInProof_40 (L : ℕ) (a : matrixSymplecticGroup (g + r) ℤ) : Prop := CoreCondition 32 (coeffMembership a) 1 ∧
  CoreCondition (32 * L ^ 2) (aᵀ * J (Fin (g + r)) ℤ * a) (J (Fin (g + r)) ℤ) ∧
  ∀ j, a (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1 ∧ ∀ i, (16 : ℤ) ∣ a (e3Impl g r (.inl i)) (.inr (Fin.natAdd g j))
def TwoFamGenSymData (c₀ : toLexInProof g M) (T : Pt (g + r)) (O : ValuationSubring ℂ) : Prop := (∀ c, F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) T c ∈ O) ∧
  ∃ U : Finset (elimAddCases g r M), ExpConditionInlCondition U ∧ ∀ c ∈ U, O.valuation (F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) T c) = 1
def OddValuationSubringCondition : Prop := ∀ g r M (L : ℕ) (c₀ : toLexInProof g M), 64 ∣ M → Odd L → ∀ T ∈ detEqUniv g r, ∀ (κ : ℂ) (O : ValuationSubring ℂ)
  (a b : matrixSymplecticGroup (g + r) ℤ), O.valuation (M * L : ℂ) = 1 → O.valuation κ = 1 → TwoFamGenSymData c₀ T O → matrixInProof_40 L a → matrixInProof_40 L b →
  (∀ x, submoduleInProof_39 L x → O.valuation (mulNotMemNonunits L c₀ T (a *ᵥ x) - κ * mulNotMemNonunits L c₀ T (b *ᵥ x)) < 1) → CoreCondition L a b ∧
    ((∃ e : ℕ, κ ^ (M * L) ^ e = 1) → ∀ x, submoduleInProof_39 L x → mulNotMemNonunits L c₀ T (a *ᵥ x) = κ * mulNotMemNonunits L c₀ T (b *ᵥ x))
def MvPolynomialCondition_4 : Prop := ∀ g r M, Lw g M → ∀ (σ : ℂ ≃+* ℂ) (c₀ : toLexInProof g M), ∀ T ∈ detEqUniv g r, ∀ T' ∈ detEqUniv g r,
  OptimalSubvarieties.co M T (none, c₀) ≠ 0 → σ (ThetaGaloisOrbits.mvPolynomialInProof_7 M) = ThetaGaloisOrbits.mvPolynomialInProof_7 M → (∀ c, σ (F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) T c) = F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) T' c) →
  ∃ u, SrcTgtPureClsData σ T T' u ∧ ∃ k : ℕ, ∀ L N : ℕ, 0 < N → 32 * L ^ 2 ∣ N → (σ (matrixInProof_49 (2 * L) 1) = matrixInProof_49 (2 * L) 1 → matrixInProof_40 L (u N)) ∧
    ∀ a, σ (mulNotMemNonunits L c₀ T a) = ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ k * mulNotMemNonunits L c₀ T' (u N *ᵥ a)
def SubgroupCoreConditionCondition_2 : Prop := ∀ g r M, Lw g M → ∀ (c₀ : toLexInProof g M) (γ : submoduleAddSubmonoid (g + r)), γ ∈ subgroupInProof_5 g r M → CoreCondition 4 (coeffMembership γ.1) 1 → mvPolynomialInProof_2 M γ ∧
  (∀ L, matrixInProof_40 L γ.1) ∧ ∃ k : ℕ, ∀ T ∈ detEqUniv g r, OptimalSubvarieties.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L →
    (∀ a, mulNotMemNonunits L c₀ T a = ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ k * mulNotMemNonunits L c₀ (arithmeticActionImpl γ.1 T) (γ.1 *ᵥ a)) ∧
    (CoreCondition (32 * L ^ 2 * M ^ 2) γ.1 1 → mulNotMemNonunits L c₀ (arithmeticActionImpl γ.1 T) = mulNotMemNonunits L c₀ T)
def ValuationSubringRelativeInequality_2 : Prop := ∀ g r M m, Lw g M → ∀ (I : submoduleSubmoduleZMod g r M m) c₀ a T T' (S : Fin m → ℂ) C X 𝔲 (L : ℕ) (O : ValuationSubring ℂ) σ,
  PairThetaRatioTuple I c₀ T T' S → Is I C X S (.inl a) → (∀ i, IsAlgebraic ℚ (S i)) → IsSymmSubCondition 𝔲 → Odd L → O.valuation (M * L : ℂ) = 1 →
  (∀ i, S i ∈ O) → IsAlgebraicValuationCondition O σ → (∀ c, σ (S (I.u c)) = S (I.u' c)) →
    subalgebraInProof_6 L (submoduleInProof_44 L 𝔲 T T' (.inl a)) (S I.ζ) (S I.z) (mulNotMemNonunits L c₀ T) (mulNotMemNonunits L c₀ T') O (.inl a : ExpCondition_3 g r M)
def NumberFieldValuationSubringCondition_5 : Prop := ∀ g r M, Lw g M → ∀ (c₀ : toLexInProof g M) (T : Pt (g + r)) (k : snocLast) [NumberField k] y 𝔲 (l n a₁ : ℕ)
  (O : ValuationSubring ℂ) (z π : ℂ), MvPolynomialAevalCondition M T k y → OptimalSubvarieties.co M T (none, c₀) ≠ 0 → IsSymmSubCondition 𝔲 → l.Prime → M + 2 * (g + r) < l →
  O.valuation (M * l : ℂ) = 1 → π ∈ k → π ≠ 0 → O.valuation π < 1 →
  (∀ x ∈ k, O.valuation x < 1 → O.valuation x ≤ O.valuation π) → O.valuation z = O.valuation π ^ a₁ → ¬ l ∣ a₁ →
  ∃ N, ∃ s : ℤ, IsCoprime s ((l ^ n : ℕ) : ℤ) ∧ idealInProof_8 (l ^ n) N ∧ LamMatrixCondition (l ^ n) (closedBallMembership 𝔲 T) N ∧
    ∀ a η D j, ValuationIsCoprimeCondition (l ^ n) z (mulNotMemNonunits (l ^ n) c₀ T) O a η D j → AevalIdentitySubmoduleSystem (l ^ n) N s a D j

section
variable {n : ℕ} {𝕃 : Type} [Field 𝕃] [CharZero 𝕃]
structure subgroupInProof_3 (g r : ℕ) (𝕃 : Type) [Field 𝕃] where
  ζ : ℕ → ℤ → 𝕃
  (U U' : ℕ → LtImpl (g + r) → 𝕃)
  j : 𝕃 →+* ℂ
  (T T' : Pt (g + r))
def subgroupInProof_3.MatrixGeneralPositionCondition (G : subgroupInProof_3 g r 𝕃) (c₀ : toLexInProof g M) (w : 𝕃) (e L : ℕ) (φ : 𝕃 → ℂ) (T T' : Pt (g + r)) : Prop :=
  (∀ k, φ (G.ζ L k) = matrixInProof_49 (2 * L) k) ∧ ∀ a, submoduleInProof_39 L a →
    φ (w ^ e * G.U L a) = φ w ^ e * mulNotMemNonunits L c₀ T a ∧ φ (w ^ e * G.U' L a) = φ w ^ e * mulNotMemNonunits L c₀ T' a
def subgroupInProof_3.SubringLamCondition (G : subgroupInProof_3 g r 𝕃) (I : submoduleSubmoduleZMod g r M m) (c₀ : toLexInProof g M) (ξ : Fin m → 𝕃) : Prop := PairThetaRatioTuple I c₀ G.T G.T' (fun i => G.j (ξ i)) ∧
  ∀ L, Odd L → (∀ k, G.j (G.ζ L k) = matrixInProof_49 (2 * L) k) ∧ ∀ a, G.j (G.U L a) = mulNotMemNonunits L c₀ G.T a ∧ G.j (G.U' L a) = mulNotMemNonunits L c₀ G.T' a
def subgroupInProof_3.K (G : subgroupInProof_3 g r 𝕃) (L : ℕ) (T : Fin (n + 1) → 𝕃) (ξ : Fin m → 𝕃) : IntermediateField (submoduleMatrix_5 T) 𝕃 :=
  IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range ξ ∪ Set.range (G.ζ L) ∪ G.U L '' {a | submoduleInProof_39 L a} ∪ G.U' L '' {a | submoduleInProof_39 L a})
structure Dt (I : submoduleSubmoduleZMod g r M m) (C : ℕ) (t : ExpCondition_3 g r M) (S : Fin m → ℂ) (X Z : ℕ) (T : Fin (n + 1) → 𝕃) (ξ : Fin m → 𝕃)
    (ev : subringInProof_12 T →+* ℂ) (N : ℕ) : Prop where
  two : 2 ≤ X
  mod : ModelInProof S X Z T ξ ev N
  div : ∃ Q : MvPolynomial (Fin m) ℤ, submoduleInProof_10 Q X (2 ^ X) ∧ T 0 = ξ I.z * MvPolynomial.aeval ξ Q
  ty : Is I C X ξ t
  ne : S I.z ≠ 0
abbrev TM (g r n m : ℕ) := inrIdentitySubmodule (subgroupEquiv g r) (Option (Fin n)) (Fin m)
structure CastCharZeroIntegerData (I : submoduleSubmoduleZMod g r M m) (c₀ : toLexInProof g M) (T : Fin (n + 1) → 𝕃) (ξ : Fin m → 𝕃) (c Y : ℕ) (J : MvPolynomial (Fin (n + 1)) ℤ)
    (S : Set (TM g r n m)) (Γ : Subgroup (submoduleAddSubmonoid (subgroupEquiv g r))) (ρ : Bool → Γ →* submoduleAddSubmonoid (g + r)) : Prop where
  nd : ¬ MvPolynomial.X 0 ∣ J
  comapIffValuation : submonoidEnd_2 c Y (mvPolynomialInProof_26 J) S Γ ρ
  st : ∀ j γ, mvPolynomialInProof_2 M (ρ j γ)
  pts : ∀ p ∈ S, PairThetaRatioTuple I c₀ (tj false p.2.1) (tj true p.2.1) p.2.2 ∧ ∃ φ : subringInProof_12 T →+* ℂ,
    p.1 = padicIntDistinct (fun i => val φ (T i)) ∧ ∀ i, p.2.2 i = val φ (ξ i)
  sep : ∀ (σ : 𝕃 ≃ₐ[submoduleMatrix_5 T] 𝕃) i, σ (ξ i) ≠ ξ i → ∃ b ∈ subringInProof_12 T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * mvPolynomialInProof_8 T J) ^ k
def subfieldInProof_2 (G : subgroupInProof_3 g r 𝕃) (c₀ : toLexInProof g M) (e L : ℕ) (T : Fin (n + 1) → 𝕃) (ξ : Fin m → 𝕃) (φ : 𝕃 → ℂ) (p : TM g r n m) : Prop :=
  p.1 = padicIntDistinct (fun i => φ (T i)) ∧ (∀ i, p.2.2 i = φ (ξ i)) ∧ G.MatrixGeneralPositionCondition c₀ (T 0) e L φ (tj false p.2.1) (tj true p.2.1)
end
def CharZeroIsAlgClosedCondition_65 : Prop := ∀ g r M m n, Lw g M → ∃ C c : ℕ, ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : submoduleSubmoduleZMod g r M m) c₀ t T₁ T₂ S X Z (T : Fin (n + 1) → 𝕃) ξ ev N,
  Dt I C t S X Z T ξ ev N → PairThetaRatioTuple I c₀ T₁ T₂ S → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ, CastCharZeroIntegerData I c₀ T ξ c (X ^ c) J 𝒮 Γ ρ ∧
    ∃ p ∈ 𝒮, p.1 = padicIntDistinct (fun i => val ev (T i)) ∧ tj false p.2.1 = T₁ ∧ tj true p.2.1 = T₂ ∧ p.2.2 = S
def CharZeroIsAlgClosedCondition_28 : Prop := ∀ g r M m n, Lw g M → ∃ c : ℕ, ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : submoduleSubmoduleZMod g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N
  (G : subgroupInProof_3 g r 𝕃) (L : ℕ), Dt I C t S X Z T ξ ev N → Odd L → G.SubringLamCondition I c₀ ξ → (∀ k, G.ζ L k ∈ subringInProof_15 T) ∧
  (∀ a, submoduleInProof_39 L a → ∀ e, (t.isLeft ∨ X ^ c ≤ e) → (2 * N) ^ X ^ c * T 0 ^ e * G.U L a ∈ subringInProof_15 T ∧
    (2 * N) ^ X ^ c * T 0 ^ e * G.U' L a ∈ subringInProof_15 T) ∧ FiniteDimensional (submoduleMatrix_5 T) (G.K L T ξ) ∧
  Module.finrank (submoduleMatrix_5 T) (G.K L T ξ) ≤ (X + L) ^ c ∧ (∀ l, l ∣ L → G.K l T ξ ≤ G.K L T ξ) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → 𝕃), Fintype.card κ ≤ (X + L) ^ c ∧
    G.K L T ξ = IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range x) ∧ ∀ i, HsImpl T (x i) (X ^ c) (2 ^ X ^ c)
def CharZeroIsAlgClosedCondition_37 : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : submoduleSubmoduleZMod g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N c Y J 𝒮 Γ ρ
  (G : subgroupInProof_3 g r 𝕃) (l : ℕ), Dt I C t S X Z T ξ ev N → CastCharZeroIntegerData I c₀ T ξ c Y J 𝒮 Γ ρ → Odd l → G.SubringLamCondition I c₀ ξ →
    SubmoduleLiftCondition T (G.K l T ξ) (T 0 * MvPolynomial.aeval T J)
def CharZeroIsAlgClosedCondition_43 : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : submoduleSubmoduleZMod g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N c Y J 𝒮 Γ ρ,
  Dt I C t S X Z T ξ ev N → CastCharZeroIntegerData I c₀ T ξ c Y J 𝒮 Γ ρ → ∀ p₀ ∈ 𝒮, AlgebraicIndependent ℚ p₀.1 → ∃ (G : subgroupInProof_3 g r 𝕃) (e₀ : ℕ),
    G.SubringLamCondition I c₀ ξ ∧ G.T = tj false p₀.2.1 ∧ G.T' = tj true p₀.2.1 ∧ p₀.1 = padicIntDistinct (fun i => G.j (T i)) ∧ ∀ L, Odd L → ∀ e, e₀ ≤ e →
      (∀ p ∈ 𝒮, ∃ φ : subringInProof_12 T →+* ℂ, subfieldInProof_2 G c₀ e L T ξ (val φ) p) ∧
      (∀ p ∈ 𝒮, p.1 = p₀.1 → ∃ σ : 𝕃 ≃ₐ[submoduleMatrix_5 T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ subfieldInProof_2 G c₀ e L T ξ (fun a => G.j (σ a)) p) ∧
      ∀ σ : 𝕃 ≃ₐ[submoduleMatrix_5 T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) → ∃ p ∈ 𝒮, subfieldInProof_2 G c₀ e L T ξ (fun a => G.j (σ a)) p
def CharZeroIsAlgClosedCondition_48 : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : submoduleSubmoduleZMod g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N c (Y : ℕ) J 𝒮 Γ ρ
  s y k β mapsToIdentity R, Dt I C t S X Z T ξ ev N → CastCharZeroIntegerData I c₀ T ξ c Y J 𝒮 Γ ρ → PullBindCondition (mvPolynomialInProof_16 (mvPolynomialInProof_26 J)) 𝒮 Γ ρ Y s y k β mapsToIdentity R → ∀ i,
    (∀ j, AnalyticOnNhdPolynomialCondition s y fun u => (β i u).2 j) ∧ ((∃ q, 0 < q ∧ TendstoComapCondition (fun u => (β i u).2 I.z) q) →
      ∃ κ, endInProof ρ (fun u => (β i u).1) κ (R i) t)
def CharZeroIsAlgClosedCondition_46 : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : submoduleSubmoduleZMod g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N c (Y : ℕ) J 𝒮
  (Γ : Subgroup (submoduleAddSubmonoid (subgroupEquiv g r))) ρ s y k β mapsToIdentity R i (γ : Γ) κ u₀ O (l n₀ : ℕ) 𝓗, Dt I C t S X Z T ξ ev N →
  CastCharZeroIntegerData I c₀ T ξ c Y J 𝒮 Γ ρ → PullBindCondition (mvPolynomialInProof_16 (mvPolynomialInProof_26 J)) 𝒮 Γ ρ Y s y k β mapsToIdentity R → ValuationLamCondition s y u₀ O → O.valuation ((β i u₀).2 I.z) < 1 →
  endInProof ρ (fun u => (β i u).1) κ (R i) t → l.Prime → M + Y < l → (∀ a b, AtTopCondition (l ^ n₀) t.isLeft a b → 𝓗 b → 𝓗 a) →
    let q := inrIdentity γ.1 (β i u₀)
    (ThetaSymplecticWitness (l ^ n₀) 𝓗 (q.2 I.ζ) (q.2 I.z) (mulNotMemNonunits (l ^ n₀) c₀ (tj false q.1)) (mulNotMemNonunits (l ^ n₀) c₀ (tj true q.1)) O t ↔
      𝓗 (avImpl ρ κ (R i) γ t))
def CharZeroIsAlgClosedCondition_36 : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : submoduleSubmoduleZMod g r M m) c₀ C t T₁ T₂ S X Z (T : Fin (n + 1) → 𝕃) ξ ev N (L e : ℕ)
  (G : subgroupInProof_3 g r 𝕃) 𝓗 (w : ValuationSubring ℂ) (O : ValuationSubring 𝕃), Dt I C t S X Z T ξ ev N → PairThetaRatioTuple I c₀ T₁ T₂ S → Odd L →
  G.SubringLamCondition I c₀ ξ → G.MatrixGeneralPositionCondition c₀ (T 0) e L (val ev) T₁ T₂ → (∀ a, submoduleInProof_39 L a → T 0 ^ e * G.U L a ∈ subringInProof_12 T ∧ T 0 ^ e * G.U' L a ∈ subringInProof_12 T) →
  val ev (T 0) ≠ 0 → w.valuation (M * N : ℂ) = 1 → (∀ i, S i ∈ w) → subalgebraInProof_6 L 𝓗 (S I.ζ) (S I.z) (mulNotMemNonunits L c₀ T₁) (mulNotMemNonunits L c₀ T₂) w t →
  IntegralClosureBounds.Over (mvPolynomialInProof_8 T) (MvPolynomial.X 0) O → O.valuation (ξ I.z) < 1 → SubringValuationCondition T (G.K L T ξ) ev w O →
  (t.isLeft → SubmonoidSubmoduleCondition L (ξ I.ζ) (G.U L) (G.U' L) O M) → ThetaSymplecticWitness L 𝓗 (ξ I.ζ) (ξ I.z) (G.U L) (G.U' L) O t
def CharZeroIsAlgClosedCondition_61 : Prop := ∀ g r M m n, Lw g M → ∃ C c : ℕ, ∀ X : ℕ, ∃ B : ℕ, ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : submoduleSubmoduleZMod g r M m) c₀ t T₁ T₂ S Z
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
def OddCondition_3 : Prop := MvPolynomialSubgroupEquivCondition → CharZeroIsAlgClosedCondition_65 → CharZeroIsAlgClosedCondition_28 → CharZeroIsAlgClosedCondition_37 → CharZeroIsAlgClosedCondition_43 → CharZeroIsAlgClosedCondition_48 → CharZeroIsAlgClosedCondition_46 → SubgroupCoreConditionCondition_2 → SiegelModularVarieties.GaloisOrbitLemmas.CharZeroIsAlgClosedCondition_8 → SiegelModularVarieties.GaloisOrbitLemmas.AlgebraicIndependentValuation → SiegelModularVarieties.GaloisOrbitLemmas.AlgebraicIndependentValuation_2 →
  SiegelModularVarieties.GaloisOrbitLemmas.LamSubgroupCondition → SiegelModularVarieties.GaloisOrbitLemmas.DisjointNcardCondition → CharZeroIsAlgClosedCondition_61
def OddCondition : Prop := IntegralClosureBounds.CharZeroIsAlgClosedCondition_20 → IntegralClosureBounds.CharZeroIsAlgClosedCondition_10 → IntegralClosureBounds.CharZeroIsAlgClosedCondition_4 → SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialCardCondition → CharZeroIsAlgClosedCondition_61 → CharZeroIsAlgClosedCondition_28 → CharZeroIsAlgClosedCondition_36 → SiegelModularVarieties.GaloisOrbitLemmas.SubalgebraIsTranscendenceBasis → SiegelModularVarieties.GaloisOrbitLemmas.FiniteDimensionalFinrankCondition_2 → NumberFieldIsAlgebraicCondition_2 → kroneckerMapTraceEnd →
  SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialCardCondition_6 → SubNumberFieldCondition_3
def LieConditionCondition : Prop := TightValInvCornerData → SubNumberFieldCondition_3 → ValuationSubringRelativeInequality_2 → MvPolynomialCondition_4 → SubFinrankCondition → SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldValuationSubringCondition → kroneckerMapTraceEnd → MBImpl → LieCondition → ValuationConditionCondition_3
def OddCondition_2 : Prop := SubNumberFieldCondition_3 → NumberFieldValuationSubringCondition_5 → kroneckerMapTraceEnd → B1Impl → MorGtIsSymmCondition → NumberFieldSubmoduleCondition_11
end OptimalSubvarieties.ThetaGaloisOrbits

import P.SiegelThetaBounds.ThetaCharacteristics.IsLeftIsTranscendenceBasis
import P.SiegelModularVarieties.LieNormalizers.TSub
import P.SiegelModularVarieties.LieNormalizers.TU

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex SiegelModularVarieties NumberField Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl)
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 matrixInProof_49 CardSubalgebraCondition Dv Bd CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialInProof_26 padicIntDistinct CardInrIdentityCondition AnalyticOnNhdSubfieldCondition mvPolynomialEqLam ExpElimCondition ArithmeticSubmoduleMatrixCondition finrankBound natDegreeNeEval_2 FamImpl)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}

def subInProof_28 (r : ℕ) : Sub r := Submodule.span ℚ {S | S.IsSymm}
def closedBallMembership (𝔲 : Sub r) (T : Pt (g + r)) : Lie (g + r) := (lieInProof_2 𝔲 T).normalizer ⊓ LieSubalgebra.lieSpan ℚ _ {A | LowLieCondition A}
def NumberFieldFinrankCondition_74 (g M : ℕ) : Prop := ∀ r, ∃ c : ℕ, ∀ (T : Pt (g + r)) (k : snocLast) [NumberField k] y, MvPolynomialAevalCondition M T k y →
  ∃ N : ℕ, TotalDegreeCondition (closedBallMembership ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ c
def SubringNumberFieldCondition_2 : Prop := ∀ g, PrimesPminLogPminData (NumberFieldFinrankCondition_74 g)
def Lw (g M : ℕ) : Prop := 64 ∣ M ∧ (∀ G, G = g ∨ G = g + g → ∃ c 𝒯, ValuationCondition G M c 𝒯 ∧ ∀ U, U ∈ 𝒯 ↔ CardSubalgebraCondition U) ∧ NumberFieldFinrankCondition_74 (g + g) M
def TwoNegPosLieSubalgebraData {G : ℕ} (L : ℕ) (𝔥 lieInProof_140 : Lie G) (u : matrixSymplecticGroup G ℤ) : Prop :=
  ∀ A, derivationInProof A ∈ 𝔥 → ∃ B, derivationInProof B ∈ lieInProof_140 ∧ CoreCondition L (u * A) (B * u)
def LamMatrixCondition {G : ℕ} (L : ℕ) (𝔥 : Lie G) (N : matrixSymplecticGroup G ℤ) : Prop := ∀ A, derivationInProof A ∈ 𝔥 → ∃ B, derivationInProof B ∈ 𝔥 ∧ CoreCondition L (N * A - A * N) B
def SubFinrankCondition : Prop := ∀ g r σ (T T' : Pt (g + r)) u (𝔲 : Sub r), SrcTgtPureClsData σ T T' u → IsSymmSubCondition 𝔲 →
  Module.finrank ℚ (closedBallMembership 𝔲 T) = Module.finrank ℚ (closedBallMembership 𝔲 T') ∧ ∀ L, 0 < L → TwoNegPosLieSubalgebraData L (closedBallMembership 𝔲 T) (closedBallMembership 𝔲 T') (u L)
def CutOutInWeightImpl (N : ℕ) (T : Pt (g + r)) : Prop := ∃ (e : matrixSymplecticGroup g ℤ) (𝔨 : Lie g) (B : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)) (v₀ : OptimalSubvarieties.subringInProof_9 g r ℤ),
  0 < N ∧ e * e = N • e ∧ eᵀ * J (Fin g) ℤ = J (Fin g) ℤ * e ∧ Bd (N ^ 2) e ∧ Bd (N ^ 2) v₀ ∧ MatrixMatrixCondition 𝔨 ∧
  SubmoduleSpanCondition 𝔨.toSubmodule N ∧ SubmoduleSpanCondition B N ∧ (∀ A ∈ 𝔨, derivationInProof e * A = N • A ∧ ∀ b ∈ B, A * b ∈ B) ∧
  (∀ b ∈ B, derivationInProof e * b = N • b ∧ analyticAtIdentity 0 0 b 0 ∈ lieInProof_2 (subInProof_28 r) T) ∧ toR (derivationInProof e) * ofRealIdentity (rankLeMinpoly T) ∈ submoduleInProof_2 𝔨 ∧
  toR (derivationInProof e) * morGt T - v₀.map Int.cast ∈ submoduleMatrix_6 ℝ B ∧ SiegelModularVarieties.submoduleSubmodule 𝔨 (rankLeMinpoly T) ⊆ SiegelModularVarieties.submoduleSubmodule (SiegelModularVarieties.subDep (rankLeMinpoly T)) (rankLeMinpoly T) ∧
  ∃ τ' ∈ SiegelModularVarieties.submoduleSubmodule 𝔨 (rankLeMinpoly T), τ' ≠ rankLeMinpoly T
def ArtinLSeriesCarrier (X : ℝ) (T : Pt (g + r)) : Prop := ∃ (γ : submoduleAddSubmonoid (g + r)) (N : ℕ), baseVarInProof γ ∧ (N : ℝ) ≤ X ∧ CutOutInWeightImpl N (arithmeticActionImpl γ.1 T)
def NumberFieldSubmoduleCondition_11 : Prop := ∀ g M, Lw g M → ∀ r, ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ (T : Pt (g + r)) (k : snocLast) [NumberField k] y,
  MvPolynomialAevalCondition M T k y → submoduleInProof_3 k (fun O => ¬ ValuationCondition_3 M T O) (ht y / A + A ^ c) ∨ ArtinLSeriesCarrier (A ^ c) T

def mulNotMemNonunits (L : ℕ) (c₀ : toLexInProof g M) (T : Pt (g + r)) (y : LtImpl (g + r)) : ℂ :=
  linearIndependentEqInl T (fun i => (y i : ℚ) / (4 * L)) / OptimalSubvarieties.co M T (none, c₀)
def addSubgroupInProof (L : ℕ) (y : LtImpl (g + r)) : Prop := ∃ (o : Ox r) (μ : ℤ), |μ| ≤ L ∧ ∀ j, (y (.inr (Fin.natAdd g j)) : ℚ) = μ * inlIdentity o j
def submoduleInProof_39 (L : ℕ) (y : LtImpl (g + r)) : Prop := ∃ a, addSubgroupInProof L a ∧ ∀ j, y (.inr (Fin.natAdd g j)) = 4 * a (.inr (Fin.natAdd g j))
def inrGtEqMatrix (η : LtImpl g) : LtImpl (g + r) := Sum.elim η 0 ∘ (e3Impl g r).symm
structure submoduleSubmoduleZMod (g r M m : ℕ) where
  (z ζ χ χ' : Fin m)
  (u u' ρ ρ' : elimAddCases g r M → Fin m)
abbrev ExpCondition_3 (g r M : ℕ) := (Finset (elimAddCases g r M) × elimAddCases g r M) ⊕ (Finset (elimAddCases g r M) × (elimAddCases g r M → ℕ) × toLexInProof g M)
def ExpConditionInlCondition (U : Finset (elimAddCases g r M)) : Prop := (∃ U₀, CardSubalgebraCondition U₀ ∧ ∀ c ∈ U₀, (none, c) ∈ U) ∧ ∀ o, ∃ c, (o, c) ∈ U
def Is {F : Type} [CommRing F] (I : submoduleSubmoduleZMod g r M m) (C X : ℕ) (ξ : Fin m → F) : ExpCondition_3 g r M → Prop
  | .inl (U, c₁) => ExpConditionInlCondition U ∧ ξ I.χ * ∏ c ∈ U, ξ (I.u c) = 1 ∧ ξ I.χ' * ∏ c ∈ U, ξ (I.u' c) = 1 ∧
      ξ I.z = ξ (I.u c₁) - ξ (I.u' c₁) ∧ ∀ c, ξ (I.u c) - ξ (I.u' c) = ξ I.z * ξ (I.ρ c)
  | .inr (Z, a, c₁) => (none, c₁) ∉ Z ∧ 0 < a (none, c₁) ∧ (∀ c, a c ≤ X) ∧ ξ I.z = ξ (I.u (none, c₁)) ∧
      (∀ c, ξ (I.u' c) = ξ (I.u c)) ∧ (∀ c ∈ Z, ξ (I.u c) = 0) ∧
      (∀ c ∉ Z, ξ (I.u c) ^ a (none, c₁) = ξ I.z ^ a c * ξ (I.ρ c) ∧ ξ (I.ρ c) * ξ (I.ρ' c) = 1) ∧
      (∃ U, ExpConditionInlCondition U ∧ Disjoint U Z) ∧ (∃ b : LtImpl g, ∀ c, SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialSubringCondition b c → (none, c) ∈ Z ∨ 0 < a (none, c)) ∧
      ∃ N₀ : ℕ, ∀ c ∉ Z, C * |(a c : ℚ) - N₀ * a (none, c₁) * (inlIdentity c.1 ⬝ᵥ inlIdentity c.1)| ≤ N₀
def PairThetaRatioTuple (I : submoduleSubmoduleZMod g r M m) (c₀ : toLexInProof g M) (T T' : Pt (g + r)) (ξ : Fin m → ℂ) : Prop :=
  T ∈ detEqUniv g r ∧ T' ∈ detEqUniv g r ∧ OptimalSubvarieties.co M T (none, c₀) ≠ 0 ∧ OptimalSubvarieties.co M T' (none, c₀) ≠ 0 ∧ ξ I.ζ = ThetaGaloisOrbits.mvPolynomialInProof_7 M ∧
    ∀ c, ξ (I.u c) = F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) T c ∧ ξ (I.u' c) = F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) T' c
section
variable {F : Type} [Field F] (L : ℕ) (𝓗 : matrixSymplecticGroup (g + r) ℤ → Prop) (ω z : F) (U U' : LtImpl (g + r) → F) (O : ValuationSubring F)
def ValuationSubmonoidCondition (a : matrixSymplecticGroup (g + r) ℤ) : Prop := ∃ k : ℕ, ∀ x, submoduleInProof_39 L x → O.valuation (U x - ω ^ k * U' (a *ᵥ x)) < 1
def mvPolynomialInProof_2 (M : ℕ) (γ : submoduleAddSubmonoid (g + r)) : Prop := γ ∈ subgroupInProof_5 g r M ∧ CoreCondition 32 (coeffMembership γ.1) 1
def SubmonoidSubmoduleCondition (M : ℕ) : Prop := ∃ γ, mvPolynomialInProof_2 M γ ∧ ValuationSubmonoidCondition L ω U U' O γ.1
def idealInProof_8 (N : matrixSymplecticGroup (g + r) ℤ) : Prop :=
  Dv L (Nᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * N) ∧ ∀ j i, (L : ℤ) ∣ (N *ᵥ low ℤ g j) i
def ValuationIsCoprimeCondition (a : LtImpl (g + r)) (η : LtImpl g) (D : ℕ) (k : ℤ) : Prop :=
  0 < D ∧ O.valuation (U ((4 : ℤ) • a + (2 * L : ℤ) • inrGtEqMatrix η)) ^ D = O.valuation z ^ k
def AevalIdentitySubmoduleSystem (N : matrixSymplecticGroup (g + r) ℤ) (s : ℤ) (a : LtImpl (g + r)) (D : ℕ) (k : ℤ) : Prop :=
  ∃ b t : ℤ, IsCoprime t L ∧ t * (s * L ^ 2 * k - D * aevalIdentity_2 (N *ᵥ a) a) = D * L * b
def ThetaSymplecticWitness : ExpCondition_3 g r M → Prop
  | .inl _ => ∃ γ, mvPolynomialInProof_2 M γ ∧ ValuationSubmonoidCondition L ω U U' O γ.1 ∧ 𝓗 γ.1
  | .inr _ => ∃ N, ∃ s : ℤ, IsCoprime s L ∧ idealInProof_8 L N ∧ 𝓗 N ∧ ∀ a, addSubgroupInProof L a → ∃ η D k, ValuationIsCoprimeCondition L z U' O a η D k ∧ AevalIdentitySubmoduleSystem L N s a D k
def subalgebraInProof_6 : ExpCondition_3 g r M → Prop
  | .inl _ => ∀ γ, mvPolynomialInProof_2 M γ → ValuationSubmonoidCondition L ω U U' O γ.1 → 𝓗 γ.1
  | .inr _ => ∃ N, ∃ s : ℤ, IsCoprime s L ∧ idealInProof_8 L N ∧ 𝓗 N ∧ ∀ a η D k, addSubgroupInProof L a → ValuationIsCoprimeCondition L z U' O a η D k → AevalIdentitySubmoduleSystem L N s a D k
end
def submoduleInProof_44 (L : ℕ) (𝔲 : Sub r) (T T' : Pt (g + r)) : ExpCondition_3 g r M → matrixSymplecticGroup (g + r) ℤ → Prop
  | .inl _ => TwoNegPosLieSubalgebraData L (closedBallMembership 𝔲 T) (closedBallMembership 𝔲 T')
  | .inr _ => LamMatrixCondition L (closedBallMembership (subInProof_28 r) T')
def PostCarrier (𝔲 : Sub r) (Y : ℝ) (B : ℕ) (T T' : Pt (g + r)) : ExpCondition_3 g r M → Prop
  | .inl _ => LieTCondition 𝔲 Y T T' ∧ ∃ 𝔫, OptimalSubvarieties.SubSubmoduleCondition 𝔫 T' ∧ (∀ A ∈ 𝔫, ∀ j, A *ᵥ low ℚ g j = 0) ∧ TotalDegreeCondition 𝔫 B ∧
      OptimalSubvarieties.submoduleSubmodule 𝔫 T' ⊆ OptimalSubvarieties.submoduleSubmodule (lieInProof_2 𝔲 T') T' ∧ T ∈ fixedFieldMemIcc (subgroupInProof_5 g r M) (OptimalSubvarieties.submoduleSubmodule 𝔫 T')
  | .inr _ => ArtinLSeriesCarrier Y T'
def SubNumberFieldCondition_3 : Prop := ∀ g r M m, Lw g M → ∃ C c : ℕ, ∀ P : ℕ, 2 ≤ P → ∃ B : ℕ, ∀ (I : submoduleSubmoduleZMod g r M m) (c₀ : toLexInProof g M) t
  (T T' : Pt (g + r)) (𝔲 : Sub r) (k : snocLast) [NumberField k] (y : Fin m → k), PairThetaRatioTuple I c₀ T T' (fun i => y i) → Is I C P y t →
  y I.z ≠ 0 → IsSymmSubCondition 𝔲 → Module.finrank ℚ (closedBallMembership 𝔲 T) = Module.finrank ℚ (closedBallMembership 𝔲 T') → PostCarrier 𝔲 (P ^ c) B T T' t ∨
    submoduleInProof_3 k (fun O => (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ,
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → ∀ l n : ℕ, l.Prime → P + M + 2 * (g + r) < l → 0 < n →
        O'.valuation (l : ℂ) = 1 → subalgebraInProof_6 (l ^ n) (submoduleInProof_44 (l ^ n) 𝔲 T T' t) (y I.ζ : ℂ) (y I.z : ℂ) (mulNotMemNonunits (l ^ n) c₀ T)
          (mulNotMemNonunits (l ^ n) c₀ T') O' t) (ht y / P + P ^ c)

abbrev subgroupEquiv (g r : ℕ) := (g + g) + (r + r)
def ixImpl (j : Bool) (i : Fin (g + r)) : Fin (subgroupEquiv g r) := elimBoxEq g r g r (cond j (.inr i) (.inl i))
def tj (j : Bool) (v : submoduleInProof_9 (subgroupEquiv g r)) : Pt (g + r) := (sym v).submatrix (ixImpl j) (ixImpl j)
structure submonoidEnd_2 {d e : Type} [Fintype d] [Fintype e] (c₀ : ℕ) (X : ℝ) (h : MvPolynomial d ℤ) (S : Set (inrIdentitySubmodule (subgroupEquiv g r) d e))
    (Γ : Subgroup (submoduleAddSubmonoid (subgroupEquiv g r))) (ρ : Bool → Γ →* submoduleAddSubmonoid (g + r)) : Prop where
  size : CardNatAbsCondition X h
  evalEqFderiv : MvPolynomialSubgroupMemZeroLocusData (mvPolynomialInProof_16 h) S Γ
  conn : IsConnected S
  detEqFromCols : ∀ p ∈ S, sym p.2.1 ∈ detEqUniv (g + g) (r + r) ∧ sym p.2.1 = boundedDegreeMembership (tj false p.2.1) (tj true p.2.1)
  grp : ∀ γ : Γ, γ.1.1 = rootMultiplicityEqD (ρ false γ).1 (ρ true γ).1 ∧ CoreCondition 4 γ.1.1 1 ∧ ∀ j, baseVarInProof (ρ j γ)
  valuationInProof_11 : CardInrIdentityCondition X S Γ
  low : ∀ p ∈ S, ∀ R : ℝ, 1 ≤ R → ‖p.1‖ ≤ Real.exp R → ∀ j,
    ((ssImpl (tj j p.2.1)).map im + (X * R) • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef
  two : ∃ C : ℝ, ∀ p ∈ S, ∀ R : ℝ, 1 ≤ R → ‖p.1‖ ≤ Real.exp R → Real.exp (-R) ≤ ‖MvPolynomial.eval p.1 (mvPolynomialInProof_16 h)‖ →
    ∀ j i i', |(ssImpl (tj j p.2.1) i i').im| ≤ C * R
  isIntegralDistinct : ∀ Z : ℝ, 0 ≤ Z → ∀ p ∈ S, ExpElimCondition Z p.1 → (∃ N : ℕ, TotalDegreeCondition (closedBallMembership ⊥ (sym p.2.1 : Pt (subgroupEquiv g r))) N ∧ (N : ℝ) ≤ (X + Z) ^ c₀) ∧
    ∀ j, ∃ α : submoduleAddSubmonoid (g + r), baseVarInProof α ∧ Bd (Real.exp ((X + Z) ^ c₀)) (grImpl (arithmeticActionImpl α.1 (tj j p.2.1)))
def TendstoAtTopCondition (β : ℂ → Pt (g + r)) (b : Pt (g + r)) : Prop := b ∈ detEqUniv g r ∧ Tendsto (fun y : ℝ => β (y * I)) atTop (𝓝 b)
def AtTopBaseVarCondition (β : ℂ → Pt (g + r)) : Prop :=
  ∃ B : ℝ, ∃ᶠ y : ℝ in atTop, ∃ γ : submoduleAddSubmonoid (g + r), baseVarInProof γ ∧ Bd B (grImpl (arithmeticActionImpl γ.1 (β (y * I))))
structure PullBindCondition {d e : Type} [Fintype e] (h : MvPolynomial (Option d) ℂ) (S : Set (inrIdentitySubmodule (subgroupEquiv g r) (Option d) e))
    (Γ : Subgroup (submoduleAddSubmonoid (subgroupEquiv g r))) (ρ : Bool → Γ →* submoduleAddSubmonoid (g + r)) (X s : ℝ) (y : d → ℂ) (n : ℕ)
    (β : Fin n → ℂ → ZModTailDistSigData (subgroupEquiv g r) e) (mapsToIdentity : Fin n → ℕ) (T : Fin n → Γ) : Prop where
  ind : AlgebraicIndependent ℚ y
  pos : 0 < s
  ne : ∀ u ∈ HsInProof, MvPolynomial.eval (mvPolynomialEqLam s y u) h ≠ 0
  card : (n : ℝ) ≤ X
  colIdentity : ∀ i, AnalyticOnNhdSubfieldCondition S s y (β i)
  all : ∀ β', AnalyticOnNhdSubfieldCondition S s y β' → ∃ i, ∃ γ ∈ Γ, ∀ u ∈ HsInProof, β' u = inrIdentity γ (β i u)
  finrankBound_3 : ∀ u ∈ HsInProof, ∀ q, (mvPolynomialEqLam s y u, q) ∈ S → ∃ β', AnalyticOnNhdSubfieldCondition S s y β' ∧ β' u = q
  mapsToIdentity : ∀ i, 0 < mapsToIdentity i ∧ (mapsToIdentity i : ℝ) ≤ X ∧ ∀ u ∈ HsInProof, β i (u + mapsToIdentity i) = inrIdentity (T i).1 (β i u)
  aevalIdentity : ∀ i j, ((ρ j (T i)).1 - 1) * ((ρ j (T i)).1 - 1) = 0 ∧ SubringIsHomogeneousOneData ((ρ j (T i)).1 - 1)
  lim : ∀ i j, (AtTopBaseVarCondition (fun u => tj j (β i u).1) → ∃ b, TendstoAtTopCondition (fun u => tj j (β i u).1) b) ∧
    (coeffMembership (ρ j (T i)).1 = 1 → ∃ b ∈ pNeEval g, Tendsto (fun y : ℝ => rankLeMinpoly (tj j (β i (y * I)).1)) atTop (𝓝 b))
def avImpl {Γ : Type} [Group Γ] (ρ : Bool → Γ →* submoduleAddSubmonoid (g + r)) (κ : submoduleAddSubmonoid (g + r)) (R γ : Γ) : ExpCondition_3 g r M → matrixSymplecticGroup (g + r) ℤ
  | .inl _ => (ρ true γ * κ * (ρ false γ)⁻¹).1
  | .inr _ => (ρ true (γ * R * γ⁻¹)).1 - 1
def AtTopCondition {G : ℕ} (l : ℕ) (b : Bool) (x y : matrixSymplecticGroup G ℤ) : Prop := ∃ s : ℤ, IsCoprime s l ∧ (b = true → s = 1) ∧ CoreCondition l x (s • y)
def endInProof {Γ : Type} [Group Γ] (ρ : Bool → Γ →* submoduleAddSubmonoid (g + r)) (β : ℂ → submoduleInProof_9 (subgroupEquiv g r)) (κ : submoduleAddSubmonoid (g + r)) (R : Γ) : ExpCondition_3 g r M → Prop
  | .inl _ => mvPolynomialInProof_2 M κ ∧ ∃ b, TendstoAtTopCondition (fun u => tj false (β u)) b ∧ TendstoAtTopCondition (fun u => tj true (β u)) (arithmeticActionImpl κ.1 b)
  | .inr _ => coeffMembership (ρ true R).1 ≠ 1
def MvPolynomialSubgroupEquivCondition : Prop := ∀ (g r M c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ X : ℕ, 2 ≤ X → ∃ B : ℕ, ∀ (e : Type) [Fintype e]
  (h : MvPolynomial (Option d) ℤ) (S : Set (inrIdentitySubmodule (subgroupEquiv g r) (Option d) e)) Γ ρ, MvPolynomial.X none ∣ h → submonoidEnd_2 c₀ X h S Γ ρ →
  ∃ s y n β mapsToIdentity T, PullBindCondition (mvPolynomialInProof_16 h) S Γ ρ X s y n β mapsToIdentity T ∧ ∀ (K : ℕ) (κ : Fin n → submoduleAddSubmonoid (g + r)) (t : ExpCondition_3 g r M), ∃ mulIdentity : ℕ, 0 < mulIdentity ∧
    (mulIdentity : ℝ) ≤ Real.exp ((X + K) ^ c) ∧ ∀ p ∈ S, ∀ 𝔲 : Sub r, IsSymmSubCondition 𝔲 →
      Module.finrank ℚ (closedBallMembership 𝔲 (tj false p.2.1)) = Module.finrank ℚ (closedBallMembership 𝔲 (tj true p.2.1)) →
      PostCarrier 𝔲 (X ^ c) B (tj false p.2.1) (tj true p.2.1) t ∨ ∀ l : ℕ, l.Prime → ¬ l ∣ mulIdentity → ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ i,
        endInProof ρ (fun u => (β i u).1) (κ i) (T i) t → ArithmeticSubmoduleMatrixCondition K c fun γ : Γ => ∃ γ', AtTopCondition l t.isLeft (avImpl ρ (κ i) (T i) γ t)
          (avImpl ρ (κ i) (T i) γ' t) ∧ submoduleInProof_44 (l ^ n₀) 𝔲 (tj false p.2.1) (tj true p.2.1) t (avImpl ρ (κ i) (T i) γ' t)
end OptimalSubvarieties.ThetaGaloisOrbits

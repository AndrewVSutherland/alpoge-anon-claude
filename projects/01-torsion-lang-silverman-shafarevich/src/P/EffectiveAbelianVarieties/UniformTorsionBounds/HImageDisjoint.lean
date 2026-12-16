import P.SiegelModularVarieties.AnalyticDiscs.IsSaturated

set_option autoImplicit false
noncomputable section
namespace TorsionPoints
open Matrix Module
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity SrcTgtCoreConditionToRData submoduleInProof_3)
open SiegelModularVarieties.MumfordTateBounds (snocLast)
open SiegelOptimalBounds (ContainsSpecialLinearImpl)
open Fintype (card)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def EvalDetLogCondition : Prop := (∀ x, x ∈ subringZMod ↔ ∀ (N N' : ℕ+) (m : ℤ), (N : ℕ) ∣ N' → x N' = m → x N = m) ∧
  (∀ (m : ℤ) (x : subringZMod), m ≠ 0 → m • x = 0 → x = 0) ∧ (∀ (n : ℕ+) (x : subringZMod), x.1 n = 0 ↔ ∃ y, x = (n : ℕ) • y) ∧
  (∀ (a b : ℤ) (x : subringZMod), a • x = b → a ∣ b) ∧ ∀ x : subringZMod, (∀ n, IsUnit (x.1 n)) → IsUnit x
def IsSaturatedAddSubmonoidCondition : Prop := KeepKeepData fun {Γ ι κ} _ _ _ _ _ L L' => (∀ Δ, IsSaturatedImpl (Hom L L' Δ)) ∧ CardSubringZModCondition L L ∧
  (CardSubringZModCondition L L' → CardSubringZModCondition L' L ∧ (∀ L₁ : EvenAevalIdentityValuationData Γ ι, CardSubringZModCondition L₁ L → CardSubringZModCondition L₁ L') ∧ ∀ χ, addSubmonoidInProof χ L' → addSubmonoidInProof χ L) ∧
  (∀ (L₁ : EvenAevalIdentityValuationData Γ ι) (L₁' : EvenAevalIdentityValuationData Γ κ), CardSubringZModCondition L₁ L → CardSubringZModCondition L₁' L' → CardSubringZModCondition (L₁.mprInProof L₁') (L.mprInProof L')) ∧
  ∀ χ E E', IsAlgebraicInlIdentityCondition χ L E → IsAlgebraicInlIdentityCondition χ L' E' → IsAlgebraicInlIdentityCondition χ (L.mprInProof L') (fromBlocks E 0 0 E')
def AddSubmonoidOneCondition_2 : Prop := KeepKeepData fun L L' => (CardSubringZModCondition L L' → SubSubmoduleCondition L' L' → SubSubmoduleCondition L L) ∧
  (SubSubmoduleCondition L L → SubSubmoduleCondition L L' → SubSubmoduleCondition L' L → SubSubmoduleCondition L' L' → SubSubmoduleCondition (L.mprInProof L') (L.mprInProof L')) ∧
  ∀ (μ : Type) [Fintype μ] [DecidableEq μ], (SubSubmoduleCondition L L → SubSubmoduleCondition (L.pow μ) (L.pow μ)) ∧ ∀ χ, addSubmonoidInProof χ L → addSubmonoidInProof χ (L.pow μ)
def OneTraceCondition : Prop := One fun L => ∀ χ E Δ, IsAlgebraicInlIdentityCondition χ L E → InrInlCondition_2 (L.jᵀ * adjoinEqA ℝ E) (Hom L L Δ) ∧
  ∀ y ∈ Hom L L Δ, (∀ z ∈ Hom L L Δ, (y * z).trace = 0) → y = 0
def LamSurjectiveCondition : Prop := One fun {_ ι} _ _ _ L => ∀ χ N Δ, addSubmonoidInProof χ L → SubSubmoduleCondition L L → Proj (Hom L L ⊥) N →
  ∃ m ≤ 4 ^ (card ι * card ι), Proj (Hom L L Δ) (m * N)
def OneStabCondition : Prop := One fun {Γ ι} _ _ _ L => ∀ n H, Stab L n H → ∃ L₁ : EvenAevalIdentityValuationData Γ ι, ∃ T ∈ Hom L₁ L ⊤, ∃ T' ∈ Hom L L₁ ⊤,
  T' * T = (n : ℕ) • 1 ∧ T * T' = (n : ℕ) • 1 ∧ ∀ m : ι → ℤ, (fun i => (m i : ZMod n)) ∈ H ↔ ∃ q, m = T *ᵥ q
def hImageDisjoint : Prop := One fun L => ∀ Δ X, FullImpl L Δ X → StabTraceCondition L Δ X
def AddSubmonoidOneCondition : Prop := KeepKeepData fun L L' => ∀ χ X, addSubmonoidInProof χ L → addSubmonoidInProof χ L' → StabTraceCondition (L.mprInProof L') ⊤ X → MatrixZModCondition_4 L L' X
def MvPolynomialCardCondition_6 : Prop := One fun L => ∀ χ X, addSubmonoidInProof χ L → StabTraceCondition (L.mprInProof L) ⊤ X → IsPrimitiveRootCondition L X
def TorsionPointsIsOfFinAddOrder : Prop := One fun L => ∀ c X, L.j * L.j = -1 → StabTraceCondition (L.mprInProof (L.grpOver c)) ⊥ X → DimFinrankCondition L c X
def GeneralTypeIsAlgebraicCondition : Prop := One fun {Γ ι} _ _ _ L => ∀ X, (∀ L₁ : EvenAevalIdentityValuationData Γ ι, CardSubringZModCondition L₁ L → subsemiringDep L L₁ ⊤ X) → Sub L X
def OneSubCondition : Prop := One fun {_ ι} _ _ _ L => ∀ X, Sub (L.pow ι) X → ZXCondition L X

def MatrixPosDefCondition_10 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ), Q.PosDef → ∃ (γ : GL ι ℤ) (w : ι → ℝ),
  submoduleInProof_3 (1 / (card ι + 1).factorial) ((adjoinEqA ℝ γ.1)ᵀ * Q * adjoinEqA ℝ γ.1) w
def MatrixAddSubgroupCondition_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R N : ℕ) (c : ℝ) (Q : Matrix ι ι ℝ) (w : ι → ℝ)
  (U : AddSubgroup (Matrix ι ι ℤ)), ContainsSpecialLinearImpl R → card ι ≤ R → 0 < c → c⁻¹ ≤ R → submoduleInProof_3 c Q w → InrInlCondition_2 Q U → Proj U N →
    Small (finrankEqSubmodule 12 R N) (U : Set (Matrix ι ι ℤ))
def SubmoduleIsHomogeneousCondition : Prop := One fun {Γ ι} _ _ _ L => ∀ χ, addSubmonoidInProof χ L → ∃ (γ : GL ι ℤ) (L₁ : EvenAevalIdentityValuationData Γ ι) (E : _) (w : _),
  γ.1 ∈ Hom L₁ L ⊤ ∧ γ⁻¹.1 ∈ Hom L L₁ ⊤ ∧ IsAlgebraicInlIdentityCondition χ L₁ E ∧ submoduleInProof_3 (1 / (card ι + 1).factorial) (L₁.jᵀ * adjoinEqA ℝ E) w
def PlaceGenusCondition : Prop := KeepKeepData fun {_ ι κ} _ _ _ _ _ L L' => ∀ (R N : ℕ) (c : ℝ) χ E E' w w' Δ, ContainsSpecialLinearImpl R → card ι + card κ ≤ R →
  0 < c → c⁻¹ ≤ R → IsAlgebraicInlIdentityCondition χ L E → IsAlgebraicInlIdentityCondition χ L' E' → submoduleInProof_3 c (L.jᵀ * adjoinEqA ℝ E) w → submoduleInProof_3 c (L'.jᵀ * adjoinEqA ℝ E') w' →
    Proj (Hom (L.mprInProof L') (L.mprInProof L') Δ) N → Small (finrankEqSubmodule 12 R N) (Hom L L' Δ : Set (Matrix κ ι ℤ))
def SubfieldSubringCondition : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (R X : ℕ)
  (U : AddSubgroup (Matrix κ ι ℤ)), ContainsSpecialLinearImpl R → card ι + card κ ≤ R → Small X (U : Set (Matrix κ ι ℤ)) →
    (∃ a ∈ U, ∃ δ, IsHomogeneousEvalCondition_4 a δ) → ∃ a ∈ U, ∃ δ ≤ finrankEqSubmodule 1 R X, ∃ a' : Matrix ι κ ℤ, 0 < δ ∧ a' * a = δ • 1 ∧
      ∀ i j, |a i j| ≤ finrankEqSubmodule 1 R X ∧ |a' j i| ≤ finrankEqSubmodule 1 R X
def ContainsSpecialLinearCardCondition_2 : Prop := KeepKeepData fun {_ ι κ} _ _ _ _ _ L L' => ∀ R X χ Δ, ContainsSpecialLinearImpl R → card ι + card κ ≤ R → addSubmonoidInProof χ L → addSubmonoidInProof χ L' →
  FullImpl (L.mprInProof L') Δ X → subsemiringDep L L' Δ (finrankEqSubmodule 16 R X)
def SubsemiringDepCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R X : ℕ) (Q : Matrix ι ι ℝ) (O : Subring (Matrix ι ι ℤ)),
  ContainsSpecialLinearImpl R → card ι ≤ R → Q.PosDef → InrInlCondition_2 Q O.toAddSubgroup → Small X (O : Set (Matrix ι ι ℤ)) → Order (finrankEqSubmodule 2 R X) O
def BasisIntermediateFieldCondition : Prop := One fun {_ ι} _ _ _ L => ∀ R X χ Δ, ContainsSpecialLinearImpl R → card ι ≤ R → addSubmonoidInProof χ L → FullImpl L Δ X → ValuationLamCondition L Δ (finrankEqSubmodule 16 R X)
def BinaryPolynomialTopCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R X : ℕ), ContainsSpecialLinearImpl R → card ι ≤ R →
  {O : Subring (Matrix ι ι ℤ) | Small X (O : Set (Matrix ι ι ℤ)) ∧ IsSaturatedImpl O.toAddSubgroup}.encard ≤ finrankEqSubmodule 1 R X ∧
    {x : LieSubalgebra ℚ (Matrix ι ι ℚ) × Matrix ι ι ℤ | Datum X x}.encard ≤ finrankEqSubmodule 1 R X
def NumberFieldMulVecCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] g Λ (P : Matrix (Fin g) ι ℂ) j j₁ (γ : GL ι ℤ), IsPeriodBasis Λ P j →
  adjoinEqA ℝ γ.1 * j₁ = j * adjoinEqA ℝ γ.1 → IsPeriodBasis Λ (P * adjoinEqA ℂ γ.1) j₁
def PrimrecPrimrecRelCondition_2 : Prop := (∀ a b c R X Y, ContainsSpecialLinearImpl R → a < c → b < c → X ≤ finrankEqSubmodule b R Y → finrankEqSubmodule a R X ≤ finrankEqSubmodule c R Y) ∧
  (∀ a R X, ContainsSpecialLinearImpl R → X ≤ finrankEqSubmodule a R X ∧ finrankEqSubmodule a (SiegelOptimalBounds.E 1 R) X = finrankEqSubmodule (a + 1) R X ∧
    ∀ n ≤ R, 4 ^ (n * n) * X ≤ finrankEqSubmodule 1 R X ∧ X ^ n ≤ finrankEqSubmodule 1 R X ∧ (SiegelOptimalBounds.E 1 R * X * (SiegelOptimalBounds.E 1 R * X)) ^ 2 ≤ finrankEqSubmodule 2 R X) ∧
  ∀ g, ∃ R, Sc (32 * (g + 1) ^ 2) R ∧ ∀ d, 0 < d → finrankEqSubmodule 99 R d ≤ bound g d

def MatrixSubgroupCondition : Prop := ∀ h R (k : snocLast) (τ : Pt h), Sc h R → FiniteDimensional ℚ k → Over k τ →
  ∃ (γ : SiegelModularVarieties.submoduleAddSubmonoid h) (𝔥 : SiegelModularVarieties.Lie h), SiegelModularVarieties.MatrixIsSymmHermiteHermiteData (1 / SiegelModularVarieties.N.polynomialIdentity h) (SiegelModularVarieties.arithmeticActionImpl γ.1 τ) ∧ SiegelModularVarieties.MumfordTateBounds.SubDepLieCondition 𝔥 (SiegelModularVarieties.arithmeticActionImpl γ.1 τ) ∧
    ThetaFunctions.MatrixDerivationCondition (SiegelModularVarieties.MumfordTateBounds.mulEqDiagonal 𝔥) (finrankEqSubmodule 16 R (finrank ℚ k))
def MvPolynomialCardCondition : Prop := ∀ h R X (τ : Pt h) (U : Submodule ℚ (matrixSymplecticGroup h ℚ)), ContainsSpecialLinearImpl R → 4 * h ≤ R → τ ∈ pNeEval h →
  (∀ z ∈ U, SiegelModularVarieties.SubringIsHomogeneousOneData z ∧ ofRealIdentity τ * SiegelModularVarieties.toR z = SiegelModularVarieties.toR z * ofRealIdentity τ) → ThetaFunctions.MatrixDerivationCondition (U : Set (matrixSymplecticGroup h ℚ)) (X : ℕ) →
    ThetaFunctions.MatrixDerivationCondition {z | z ∈ U ∧ (ofRealIdentity τ * SiegelModularVarieties.toR z).trace = 0} (finrankEqSubmodule 5 R X)
def ContainsSpecialLinearMinpoly : Prop := ∀ h R X (τ : Pt h) 𝔥, ContainsSpecialLinearImpl R → 4 * h ≤ R → SiegelModularVarieties.MumfordTateBounds.SubDepLieCondition 𝔥 τ → ThetaFunctions.MatrixDerivationCondition (SiegelModularVarieties.MumfordTateBounds.mulEqDiagonal 𝔥) (X : ℕ) →
  ThetaFunctions.MatrixDerivationCondition (SiegelModularVarieties.MumfordTateBounds.mulEqDiagonal (SiegelModularVarieties.subDep τ)) (finrankEqSubmodule 9 R X)
def MatrixContainsSpecialLinearCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] h R X (τ : Pt h) (j : Matrix ι ι ℝ), ContainsSpecialLinearImpl R → 4 * h ≤ R →
  MatrixOverCondition j τ → τ ∈ pNeEval h → (∀ γ : SiegelModularVarieties.submoduleAddSubmonoid h, MatrixOverCondition j (SiegelModularVarieties.arithmeticActionImpl γ.1 τ)) ∧ (Core τ X → ∃ N ≤ finrankEqSubmodule 4 R X,
    Proj (Hom (.stabInProof_5 j) (.stabInProof_5 j) ⊥) N ∧
      Proj (Hom ((EvenAevalIdentityValuationData.stabInProof_5 j).mprInProof (.stabInProof_5 (-ofRealIdentity τ))) ((EvenAevalIdentityValuationData.stabInProof_5 j).mprInProof (.stabInProof_5 (-ofRealIdentity τ))) ⊥) N)
def MatrixCondition_40 : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (j : Matrix ι ι ℝ)
  (j' : Matrix κ κ ℝ) (a : Matrix κ ι ℤ) (a' : Matrix ι κ ℤ) (δ : ℕ), 0 < δ → a' * a = δ • 1 →
    adjoinEqA ℝ a * j = j' * adjoinEqA ℝ a → ∀ y, y ∈ lieHull j ↔ ∃ x ∈ lieHull j', y = adjoinEqA ℚ a' * x * adjoinEqA ℚ a
def MatrixCoreCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] h R X (τ : Pt h) (j : Matrix ι ι ℝ), Sc h R →
  MatrixOverCondition j τ → Core τ X → BinaryPolynomialSourceConditionSub j (finrankEqSubmodule 24 R X)

def SnocLastCondition : Prop := ∀ (k : snocLast) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : EvenAevalIdentityValuationData (subgroupRingAut k) ι)
  (L' : EvenAevalIdentityValuationData (subgroupRingAut k) κ), intermediateFieldMatrix k L → intermediateFieldMatrix k L' → intermediateFieldMatrix k (L.mprInProof L')
def GrpOverCondition_3 : Prop := ∀ (k : snocLast) (ι : Type) [Fintype ι] [DecidableEq ι] (L : EvenAevalIdentityValuationData (subgroupRingAut k) ι) c, StarRingEndContainsSpecialLinear c → intermediateFieldMatrix k L →
  intermediateFieldMatrix k (L.grpOver c)
def SnocLastCondition_2 : Prop := ∀ (k : snocLast) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : EvenAevalIdentityValuationData (subgroupRingAut k) ι),
  (∀ L' : EvenAevalIdentityValuationData (subgroupRingAut k) κ, CardSubringZModCondition L' L → intermediateFieldMatrix k L → intermediateFieldMatrix k L') ∧ (intermediateFieldMatrix k L → intermediateFieldMatrix k (L.pow κ))
def ElimInrGroundCondition : Prop := ∀ (k : snocLast) (ι : Type) [Fintype ι] [DecidableEq ι] (L : EvenAevalIdentityValuationData (subgroupRingAut k) ι), intermediateFieldMatrix k L →
  ∃ τ : Pt (4 * card ι), Over k τ ∧ MatrixOverCondition L.j τ
def ContainsSpecialLinearNcardCondition : Prop := ∀ k₁ k₂ : snocLast, FiniteDimensional ℚ k₁ → FiniteDimensional ℚ k₂ → ∃ k : snocLast, k₁ ≤ k ∧ k₂ ≤ k ∧
  FiniteDimensional ℚ k ∧ finrank ℚ k ≤ (finrank ℚ k₁ * finrank ℚ k₂) ^ 2 ∧ ∃ c : subgroupRingAut k →* subgroupRingAut k, StarRingEndContainsSpecialLinear c

def SubmoduleCondition_11 : Prop := KeepKeepData fun {Γ ι κ} _ _ _ _ _ L L' => ∀ (g R : ℕ) (k : snocLast) (r : subgroupRingAut k →* Γ) c χ, card ι ≤ 2 * g →
  card κ ≤ 2 * g → Sc (32 * (g + 1) ^ 2) R → FiniteDimensional ℚ k → StarRingEndContainsSpecialLinear c → ValuationCondition k r χ L → ValuationCondition k r χ L' →
    SubSubmoduleCondition L L' → SubSubmoduleCondition L' L → HeightOneSpectrumAsIdealCondition L L' r c (finrankEqSubmodule 60 R (finrank ℚ k))

end TorsionPoints

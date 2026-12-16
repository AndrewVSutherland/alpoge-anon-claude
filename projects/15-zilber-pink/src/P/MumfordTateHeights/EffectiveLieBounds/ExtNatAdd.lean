import P.MumfordTateHeights.ThetaValueBounds.Ext
import P.SiegelModularVarieties.ProductLieSubalgebras.NormalizerCondition

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix Complex SiegelModularVarieties
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl IsSymmSubCondition LieTCondition ArtinLSeriesCarrier NumberFieldSubCondition submoduleField subInProof_28)
open OptimalSubvarieties.ThetaValueBounds (SubmoduleMatrixCondition valuationLePow Ext PolynomialMonicCondition OnePointCenterInvariantCondition SubmoduleSubmonoidMatrixCondition NumberFieldFiniteDimensional MatrixSubmoduleMatrixCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def MvPolynomialIsHomogeneousCondition_2 {m n : Type} (D : ℕ) (α : Matrix m n ℚ) : Prop := 0 < D ∧ ∃ A : Matrix m n ℤ, A.map (Int.cast : ℤ → ℚ) = (D : ℚ) • α
def subringInProof_5 {m n : Type} (X : ℕ) (α : Matrix m n ℚ) : Prop := ∃ (D : ℕ) (A : Matrix m n ℤ), 0 < D ∧ D ≤ X ∧
  (∀ i j, |A i j| ≤ X) ∧ A.map (Int.cast : ℤ → ℚ) = (D : ℚ) • α
def ringHomEqSupport (r : ℕ) : Matrix (Fin (r + r)) (Fin r) ℤ := (1 : Matrix (Fin r) (Fin r) ℤ).submatrix (Fin.addCases id id) id
def morSubalgebraEndGt (T₀ : Pt (g₀ + r)) (T₁ : Pt (g₁ + r)) : Pt ((g₀ + g₁) + r) := pull ((ringHomEqSupport r).map Int.cast) (boundedDegreeMembership T₀ T₁)
def ih (r : ℕ) (f : Fin g₀ → Fin g) : Fin (g₀ + r) → Fin (g + r) :=
  Fin.addCases (fun i => Fin.castAdd r (f i)) (Fin.natAdd g)
def evalEqZero_2 (R : Type) [CommRing R] (f : Fin g₀ → Fin g) : Matrix (idealMvPowerSeries_2 g) (idealMvPowerSeries_2 g₀) R := (1 : matrixSymplecticGroup g R).submatrix id (Sum.map f f)
def up {R : Type} [CommRing R] (f : Fin g₀ → Fin g) (A : matrixSymplecticGroup g₀ R) : matrixSymplecticGroup g R := evalEqZero_2 R f * A * (evalEqZero_2 R f)ᵀ
def lieInProof_16 (f : Fin g₀ → Fin g) (𝔩 : Lie g₀) : Lie g := LieSubalgebra.lieSpan ℚ _ (up f '' (𝔩 : Set (matrixSymplecticGroup g₀ ℚ)))
def comapIffValuation_3 {R : Type} (w : OptimalSubvarieties.subringInProof_9 g r R) : idealMvPowerSeries_2 g × Fin r → R := fun p => w p.1 p.2
def SubalgebraEndMatrixCondition (τ : Pt g) (D : ℕ) (P : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) ℤ) : Prop := 0 < D ∧ P * P = (D : ℤ) • P ∧
  Pᵀ * valuationLePow (Fin r) (J (Fin g) ℤ) = valuationLePow (Fin r) (J (Fin g) ℤ) * P ∧ ThetaFunctions.isAlgebraicIff P ∈ ThetaFunctions.subalgebraEnd_2 (valuationLePow (Fin r) (ofRealIdentity τ))
def subgroupRingAut (D : ℕ) (P : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) ℤ) (w : OptimalSubvarieties.subringInProof_9 g r ℚ) : Prop := ThetaFunctions.isAlgebraicIff P *ᵥ comapIffValuation_3 w = (D : ℚ) • comapIffValuation_3 w
def polynomialInProof_3 (M : ℕ) (T : Pt (g + r)) (k : snocLast) : Prop := T ∈ detEqUniv g r ∧ FiniteDimensional ℚ k ∧ ThetaGaloisOrbits.mvPolynomialInProof_7 M ∈ k ∧ SubmoduleMatrixCondition k (co M T)
def ToSubmoduleLieCondition (Y : ℕ) (𝔨 : Lie g) (B : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)) (L : Sub r) : Prop :=
  ConstVarSaturationData 𝔨 B L ∧ SubmoduleSpanCondition 𝔨.toSubmodule Y ∧ SubmoduleSpanCondition B Y ∧ SubmoduleSpanCondition L Y
def RingExpCharProveClosedDistance (𝔨 : Lie g₁) (B : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g₁ r ℚ)) (L : Sub r) (T : Pt ((g₀ + g₁) + r)) : Prop :=
  OptimalSubvarieties.submoduleSubmodule (lieInProof_16 (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L)) T ⊆ OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.subDep T) T
def MorGtSubmoduleMatrixCondition (Y : ℕ) (T : Pt ((g₀ + g₁) + r)) : Prop := ∃ (α : matrixSymplecticGroup ((g₀ + g₁) + r) ℚ) (D : ℕ), ∃ T₀ ∈ detEqUniv g₀ r,
  ∃ T₁ ∈ detEqUniv g₁ r, ∃ 𝔨 B L, mapMatrixIdentity_2 α ∧ MvPolynomialIsHomogeneousCondition_2 D α ∧ D ≤ Y ∧ castToBlocks α T = morSubalgebraEndGt T₀ T₁ ∧ ToSubmoduleLieCondition Y 𝔨 B L ∧ SiegelModularVarieties.IntegralIdentityLogCondition 𝔨 (rankLeMinpoly T₁) ∧
    morGt T₁ ∈ submoduleMatrix_6 ℝ B ∧ RingExpCharProveClosedDistance 𝔨 B L (morSubalgebraEndGt T₀ T₁)

def MvPolynomialSubgroupCondition : Prop := ∀ g, ∃ c : ℕ, ∀ (X : ℕ) (ε : matrixSymplecticGroup g ℚ), subringInProof_5 X ε → ε * ε = ε → εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε →
  ∃ k ≤ g, ∃ α ∈ symplecticGroup (Fin g) ℚ, subringInProof_5 ((X + 2) ^ c) α ∧
    α * ε = diagonal (fun i : idealMvPowerSeries_2 g => if k ≤ ((Sum.elim id id i : Fin g) : ℕ) then 1 else 0) * α
def BaseVarSubringCondition : Prop := ∀ g r, ∃ c : ℕ, ∀ (α : matrixSymplecticGroup (g + r) ℚ) D, mapMatrixIdentity_2 α → MvPolynomialIsHomogeneousCondition_2 D α → ∃ γ, baseVarInProof γ ∧ subringInProof_5 ((D + 2) ^ c) (derivationInProof γ.1 * α)
def SubLieTConditionCondition_2 : Prop := ∀ g r, ∃ c : ℕ, ∀ (α α' : matrixSymplecticGroup (g + r) ℚ) (D : ℕ) (𝔲 : Sub r) (Y : ℝ) T T', mapMatrixIdentity_2 α → mapMatrixIdentity_2 α' → MvPolynomialIsHomogeneousCondition_2 D α →
  MvPolynomialIsHomogeneousCondition_2 D α' → IsSymmSubCondition 𝔲 → LieTCondition 𝔲 Y T T' → LieTCondition 𝔲 ((D + Y + 2) ^ c) (castToBlocks α T) (castToBlocks α' T')
def SubSubalgebraCondition_2 : Prop := ∀ r, ∃ c : ℕ, ∀ (L : Sub r) (Y : ℕ), IsSymmSubCondition L → SubmoduleSpanCondition L Y → ∃ (D : ℕ) (χ : Fin r → Fin r → subalgebraInProof_3 r ℤ), 0 < D ∧
  D ≤ (Y + 2) ^ c ∧ (∀ i j, (χ i j).IsSymm ∧ χ i j = χ j i ∧ (∀ a b, |χ i j a b| ≤ (Y + 2) ^ c) ∧
    ∀ S ∈ L, ((χ i j).map (Int.cast : ℤ → ℚ) * S).trace = 0) ∧ ∀ (K : Type) [Field K] [CharZero K] (s : subalgebraInProof_3 r K), s.IsSymm →
      (D : K) • s - (of fun i j => ((χ i j).map (Int.cast : ℤ → K) * s).trace) ∈ submoduleMatrix_6 K L
def MatrixContainsSpecialLinearCondition : Prop := ∀ g r, ∃ c : ℕ, ∀ τ ∈ pNeEval g, ∀ (B : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)) (Y : ℕ), SubmoduleSpanCondition B Y →
  (∀ w ∈ B, ofRealIdentity τ * matrixInProof_4 w ∈ submoduleMatrix_6 ℝ B) → ∃ D P, D ≤ (Y + 2) ^ c ∧ SubalgebraEndMatrixCondition τ D P ∧ ∀ w, w ∈ B ↔ subgroupRingAut D P w
def AddSubgroupRowCondition : Prop := ∀ g r, ∃ c : ℕ, ∀ τ ∈ pNeEval g, ∀ D (P : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) ℤ), SubalgebraEndMatrixCondition τ D P →
  ∃ (γ : submoduleAddSubmonoid g) (𝔨 : Lie g) (B : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)), SiegelModularVarieties.IntegralIdentityLogCondition 𝔨 (arithmeticActionImpl γ.1 τ) ∧ (∀ a ∈ 𝔨, ∀ w ∈ B, a * w ∈ B) ∧
    SubmoduleSpanCondition 𝔨.toSubmodule ((D + 2) ^ c) ∧ SubmoduleSpanCondition B ((D + 2) ^ c) ∧ ∀ w : OptimalSubvarieties.subringInProof_9 g r ℚ, derivationInProof γ.1 * w ∈ B ↔ subgroupRingAut D P w
def MatrixCondition_42 : Prop := ∀ g r σ (τ τ' : Pt g) u D (P : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) ℤ), SrcTgtCoreConditionToRData σ τ τ' u → SubalgebraEndMatrixCondition τ D P →
  ∃ P', SubalgebraEndMatrixCondition τ' D P' ∧ ∀ N : ℕ, 0 < N → GaloisOrbitLemmas.Dv N (valuationLePow (Fin r) (u N) * P - P' * valuationLePow (Fin r) (u N))
def BoxSubmoduleCondition : Prop := ∀ g r, ∃ c : ℕ, ∀ σ (T T' : Pt (g + r)) u (Y : ℕ) 𝔨 B L, SrcTgtPureClsData σ T T' u → ToSubmoduleLieCondition Y 𝔨 B L →
  OptimalSubvarieties.IntegralIdentityLogCondition (mk true 𝔨 B L) T → ∃ β D lieComap B', mapMatrixIdentity_2 β ∧ MvPolynomialIsHomogeneousCondition_2 D β ∧ D ≤ (Y + 2) ^ c ∧ ToSubmoduleLieCondition ((Y + 2) ^ c) lieComap B' L ∧
    OptimalSubvarieties.IntegralIdentityLogCondition (mk true lieComap B' L) (castToBlocks β T')
def UpdateFielCondition : Prop := ∀ g₀ g₁, ∀ τ₀ ∈ pNeEval g₀, ∀ τ₁ ∈ pNeEval g₁, ∀ y : idealMvPowerSeries_2 (g₀ + g₁) → ℝ,
  intermediateFieldInProof_9 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks τ₀ 0 0 τ₁)) y =
    intermediateFieldInProof_9 τ₀ (y ∘ Sum.map (Fin.castAdd g₁) (Fin.castAdd g₁)) * intermediateFieldInProof_9 τ₁ (y ∘ Sum.map (Fin.natAdd g₀) (Fin.natAdd g₀))
def LieFinrankCondition : Prop := ∀ g₀ g r (f : Fin g₀ → Fin g), Function.Injective f → Function.Injective (ih r f) ∧
  (∀ (R : Type) [CommRing R], (evalEqZero_2 R f)ᵀ * evalEqZero_2 R f = 1 ∧ J (Fin g) R * evalEqZero_2 R f = evalEqZero_2 R f * J (Fin g₀) R ∧
    ∀ j, evalEqZero_2 R (ih r f) *ᵥ low R g₀ j = low R g j) ∧
  (∀ (R : Type) [Field R] c a (v : OptimalSubvarieties.subringInProof_9 g₀ r R) S, up (ih r f) (analyticAtIdentity c a v S) = analyticAtIdentity c (up f a) (evalEqZero_2 R f * v) S) ∧
  ∀ 𝔩 : Lie g₀, (∀ A, A ∈ lieInProof_16 f 𝔩 ↔ ∃ A₀ ∈ 𝔩, A = up f A₀) ∧ ∀ Y, Y ∈ OptimalSubvarieties.integralBound (lieInProof_16 f 𝔩) ↔ ∃ Y₀ ∈ OptimalSubvarieties.integralBound 𝔩, Y = up f Y₀
def subringMvPowerSeries : Prop := ∀ g₀ g₁ r, (∀ T₀ ∈ detEqUniv g₀ r, ∀ T₁ ∈ detEqUniv g₁ r, morSubalgebraEndGt T₀ T₁ ∈ detEqUniv (g₀ + g₁) r ∧
    ofRealIdentity (rankLeMinpoly (morSubalgebraEndGt T₀ T₁)) = up (Fin.castAdd g₁) (ofRealIdentity (rankLeMinpoly T₀)) + up (Fin.natAdd g₀) (ofRealIdentity (rankLeMinpoly T₁)) ∧
    morGt (morSubalgebraEndGt T₀ T₁) = evalEqZero_2 ℝ (Fin.castAdd g₁) * morGt T₀ + evalEqZero_2 ℝ (Fin.natAdd g₀) * morGt T₁ ∧ ssImpl (morSubalgebraEndGt T₀ T₁) = ssImpl T₀ + ssImpl T₁ ∧
    grImpl (morSubalgebraEndGt T₀ T₁) = up (ih r (Fin.castAdd g₁)) (grImpl T₀) + up (ih r (Fin.natAdd g₀)) (grImpl T₁) - I • OptimalSubvarieties.toC (submatrixIdentity_2 (g₀ + g₁) r) ∧
    (∀ S : Pt r, S.IsSymm → morSubalgebraEndGt (T₀ + distBound_6 g₀ S) (T₁ + distBound_6 g₁ (-S)) = morSubalgebraEndGt T₀ T₁) ∧
    (∀ M o (c : toLexInProof (g₀ + g₁) M), co M (morSubalgebraEndGt T₀ T₁) (o, c) = co M T₀ (o, c ∘ Sum.map (Fin.castAdd g₁) (Fin.castAdd g₁)) *
      co M T₁ (o, c ∘ Sum.map (Fin.natAdd g₀) (Fin.natAdd g₀))) ∧
    ∀ β D, mapMatrixIdentity_2 β → MvPolynomialIsHomogeneousCondition_2 D β → ∃ β', mapMatrixIdentity_2 β' ∧ MvPolynomialIsHomogeneousCondition_2 D β' ∧ castToBlocks β' (morSubalgebraEndGt T₀ T₁) = morSubalgebraEndGt T₀ (castToBlocks β T₁)) ∧
  ∀ T ∈ detEqUniv (g₀ + g₁) r, ofRealIdentity (rankLeMinpoly T) * up (Fin.natAdd g₀) 1 = up (Fin.natAdd g₀) 1 * ofRealIdentity (rankLeMinpoly T) →
    ∃ T₀ ∈ detEqUniv g₀ r, ∃ T₁ ∈ detEqUniv g₁ r, T = morSubalgebraEndGt T₀ T₁
def SubmoduleSpanCondition_37 : Prop := ∀ g r (T : Pt (g + r)) 𝔨 B L, ConstVarSaturationData 𝔨 B L → OptimalSubvarieties.SubSubmoduleCondition (mk false 𝔨 B L) T →
  L ≤ Submodule.span ℚ {S | ∃ b ∈ B, ∃ b' ∈ B, S = bkImpl b b'} → (∀ b ∈ B, analyticAtIdentity 0 0 b 0 ∈ lieInProof_2 (subInProof_28 r) T) →
  SiegelModularVarieties.submoduleSubmodule 𝔨 (rankLeMinpoly T) ⊆ SiegelModularVarieties.submoduleSubmodule (SiegelModularVarieties.subDep (rankLeMinpoly T)) (rankLeMinpoly T) → OptimalSubvarieties.submoduleSubmodule (mk false 𝔨 B L) T ⊆ OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.subDep T) T
def modularFormCard : Prop := ∀ g r, ∃ c : ℕ, ∀ X : ℝ, ∀ T ∈ detEqUniv g r, ArtinLSeriesCarrier X T → ∃ (g₀ g₁ Y : ℕ) (h : g = g₀ + g₁), 0 < g₁ ∧
  (Y : ℝ) ≤ (X + 2) ^ c ∧ MorGtSubmoduleMatrixCondition Y (h ▸ T : Pt ((g₀ + g₁) + r))
def SubmoduleCondition_56 : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ r (T : Pt (g + r)) k σ, polynomialInProof_3 M T k → ThetaValueBounds.subgroupRingAut k σ → ∃ u, SrcTgtPureClsData σ T T u
def NumberFieldCondition_11 : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ r, ∃ c : ℕ, ∀ (T : Pt (g + r)) k α D, polynomialInProof_3 M T k → mapMatrixIdentity_2 α → MvPolynomialIsHomogeneousCondition_2 D α → ∃ k', k ≤ k' ∧
  Module.finrank ℚ k' ≤ Module.finrank ℚ k * (D + 2) ^ c ∧ polynomialInProof_3 M (castToBlocks α T) k' ∧
    sInfAlg (co M (castToBlocks α T)) ≤ (D + 2) ^ c * (sInfAlg (co M T) + 1)
def IsAlgClosedCharZeroCondition_8 : Prop := ∀ g₁, PrimesPminLogPminData fun M => ∀ g₀ r, ∃ c : ℕ, ∀ T₀ ∈ detEqUniv g₀ r, ∀ T₁ ∈ detEqUniv g₁ r, ∀ k (Y : ℕ) 𝔨 B L,
  polynomialInProof_3 M (morSubalgebraEndGt T₀ T₁) k → ToSubmoduleLieCondition Y 𝔨 B L → SiegelModularVarieties.IntegralIdentityLogCondition 𝔨 (rankLeMinpoly T₁) → morGt T₁ ∈ submoduleMatrix_6 ℝ B → ∃ (S : Pt r) (k' : snocLast), S.IsSymm ∧
    ssImpl T₁ - S ∈ submoduleMatrix_6 ℂ L ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (Y + 2) ^ c ∧ polynomialInProof_3 M (T₀ + distBound_6 g₀ S) k' ∧
    sInfAlg (co M (T₀ + distBound_6 g₀ S)) ≤ (Y + 2) ^ c * (sInfAlg (co M (morSubalgebraEndGt T₀ T₁)) + 1)
def SubLieTConditionCondition : Prop := ∀ g₀ g₁ r (T₀ imageInProof_22 : Pt (g₀ + r)) (T₁ T₁' : Pt (g₁ + r)) (N : ℕ) (Y : ℝ) 𝔨 B lieComap B' (L 𝔲 : Sub r),
  ToSubmoduleLieCondition N 𝔨 B L → ToSubmoduleLieCondition N lieComap B' L → OptimalSubvarieties.IntegralIdentityLogCondition (mk true 𝔨 B L) T₁ → OptimalSubvarieties.IntegralIdentityLogCondition (mk true lieComap B' L) T₁' → IsSymmSubCondition 𝔲 →
  RingExpCharProveClosedDistance 𝔨 B L (morSubalgebraEndGt T₀ T₁) → LieTCondition (𝔲 ⊔ L) Y imageInProof_22 T₀ → LieTCondition 𝔲 (N + Y) (morSubalgebraEndGt imageInProof_22 T₁') (morSubalgebraEndGt T₀ T₁)

def ExtMatrixConditionCondition_4 : Prop := Ext → BaseVarSubringCondition
def ExtMatrixConditionCondition_6 : Prop := Ext → LieCondition → BaseVarSubringCondition → SubLieTConditionCondition_2
def ExtMatrixConditionCondition_3 : Prop := Ext → SubSubalgebraCondition_2
def ExtMatrixConditionCondition_7 : Prop := Ext → MatrixContainsSpecialLinearCondition
def ExtMatrixConditionCondition : Prop := Ext → AddSubgroupRowCondition
def ExtMatrixConditionCondition_5 : Prop := Ext → MatrixCondition_42
def ExtMatrixConditionCondition_2 : Prop := Ext → SubSubalgebraCondition_2 → MatrixContainsSpecialLinearCondition → AddSubgroupRowCondition → MatrixCondition_42 → BoxSubmoduleCondition
def SubringContainsSpecialLinear_12 : Prop := Ext → LieFinrankCondition
def ExtSubmoduleConditionCondition : Prop := Ext → LieCondition → UpdateFielCondition → LieFinrankCondition → subringMvPowerSeries
def ExtSubmoduleConditionCondition_3 : Prop := Ext → SubmoduleSpanCondition_37
def ExtSubmoduleConditionCondition_2 : Prop := Ext → MvPolynomialSubgroupCondition → LieFinrankCondition → subringMvPowerSeries → SubmoduleSpanCondition_37 → modularFormCard
def SubmoduleSublatticeSubCondition : Prop := Ext → SubmoduleCondition_56
def ExtSubmoduleFieldCondition_4 : Prop := Ext → submoduleField → PolynomialMonicCondition → OnePointCenterInvariantCondition → SubmoduleSubmonoidMatrixCondition → SubmoduleCondition_56 → NumberFieldFiniteDimensional → NumberFieldCondition_11
def ExtSubmoduleFieldCondition : Prop := Ext → submoduleField → PolynomialMonicCondition → OnePointCenterInvariantCondition → MatrixContainsSpecialLinearCondition → SubmoduleSubmonoidMatrixCondition → SubmoduleCondition_56 → NumberFieldFiniteDimensional → MatrixSubmoduleMatrixCondition
def ExtSubmoduleFieldCondition_7 : Prop := Ext → submoduleField → PolynomialMonicCondition → SubSubalgebraCondition_2 → subringMvPowerSeries → MatrixSubmoduleMatrixCondition → IsAlgClosedCharZeroCondition_8
def ExtTUConditionCondition : Prop := Ext → LieSubmoduleSubmoduleCondition_4 → LieCondition → LieFinrankCondition → subringMvPowerSeries → SubLieTConditionCondition
def ExtTUConditionCondition_2 : Prop := Ext → TUCondition → submoduleField → SubLieTConditionCondition_2 → BoxSubmoduleCondition → subringMvPowerSeries → modularFormCard → NumberFieldCondition_11 → IsAlgClosedCharZeroCondition_8 → SubLieTConditionCondition → NumberFieldSubCondition
end OptimalSubvarieties.EffectiveLieBounds

import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PostCarrier
import P.SpecialClosureComplexity.HilbertFunctionBounds.TrueMinimal
import P.SpecialClosureComplexity.AdicGaloisRepresentations.DetBound

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisRepresentations
open Matrix NumberField Module
open L (MvPolynomialIsHomogeneousCondition)
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof MatrixTranslateIsSymmPhaseCases)
open E (snocLast PushLamCondition canonicalHeights_3 CoreConditionGeneralPosition EqvSymCondition)
open SpecialClosureComplexity hiding valuationSubringInProof GeneralPositionImpl InjInjectivePadicValNatData
open AdicIndexBounds (Val matrixInProof_25 valuationSubringInProof subringInProof_5 matrixInProof_9 MemLineSpanInclData)
open InvariantKernel (matrixInProof_8 PlaceValuationIdentityCondition)
open PureShimura.Top (CastAddCondition SubmoduleForAllDataCondition)
def AevalIdentityCondition_5 (mm : ℕ) {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (y : MatrixMvPolynomialCondition D.n ℝ) (U : CoeffConstantZeroCondition D.n) (t : MatrixMvPolynomialCondition D.n ℤ) {p : ℕ} (v : MatrixSubmoduleArithmeticAction p) (E : ℕ) (x : MatrixMvPolynomialCondition D.n ℝ) (w : ℕ → memPts D.n)
    (𝔱 : CoeffConstantZeroCondition D.n) (δ₀ : FlipCondition D.n ℚ) : Prop := 3 < p ∧ ∃ r₀ γ c e δ, C.SrcTgtCoreConditionToRData v.σ y y γ ∧ MulFinTwoEtaFinTwoTheory.SubmoduleParSubalgebraMatrixBindData C v r₀ y γ c E e x w 𝔱 δ₀ δ ∧
  PureShimuraBounds.EffectiveWitnesses.SubmoduleSubmoduleSubringCondition_2 mm p E (aevalIdentity_2 D U ⊔ algebraMapIdentity_3 D U t) t y x γ w 𝔱
def PrimeCoprimeCondition_7 (mm : ℕ) : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ 𝔱 x B a f d, D.IntegralIdentityLogCondition 𝔱 x → EvalPderivCondition D 𝔱 B a f d → 0 < mm → ∃ d', 0 < d' ∧ d' ≤ (B + 2) ^ c ∧
  ∀ (l : ℕ) [Fact l.Prime] (N : ℕ), ¬ l ∣ d' → 0 < N → N.Coprime l → ∃ (s : FlipCondition D.n ℚ) (q : ℕ) (A : FlipCondition D.n ℤ), D.Hom D s ∧
    (∀ b ∈ 𝔱, s *ᵥ b = b) ∧ q.Coprime (l * N) ∧ MvPolynomialIsHomogeneousCondition_2 q s ∧ (q : ℚ) • (s - 1) = (N : ℚ) • isAlgebraicIff A ∧
      s ∈ Algebra.adjoin ℚ {ad D.L ℚ (zeroLocusGt a)} ∧ subalgebraInProof_9 0 ⊤ (flipCondition l 𝔱) (canonicalHeights_3 (s ^ mm))
variable (S : EvenAevalIdentityValuationData)
namespace subgroupInProof_6.N
def SubAevalIdentityCondition {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (y : MatrixMvPolynomialCondition D.n ℝ) (U : CoeffConstantZeroCondition D.n) (t : MatrixMvPolynomialCondition D.n ℤ) {p : ℕ} (v : MatrixSubmoduleArithmeticAction p) (E : ℕ) (x : MatrixMvPolynomialCondition D.n ℝ) (w : ℕ → memPts D.n)
    (𝔱 : CoeffConstantZeroCondition D.n) (δ₀ : FlipCondition D.n ℚ) : Prop := 3 < p ∧ ∃ r₀ γ c e δ, C.SrcTgtCoreConditionToRData v.σ y y γ ∧ MulFinTwoEtaFinTwoTheory.SubmoduleParSubalgebraMatrixBindData C v r₀ y γ c E e x w 𝔱 δ₀ δ ∧
  PureShimuraBounds.ReplaceNormAddLeOfLeTheory.SubmoduleSubmoduleSubringCondition_3 p (aevalIdentity_2 D U ⊔ algebraMapIdentity_3 D U t) t y x w 𝔱
def MvPolynomialSubringCondition {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {k y} (R : PrimeMatrixLimTopData C k y) (U : CoeffConstantZeroCondition D.n) (t : MatrixMvPolynomialCondition D.n ℤ) (e : FlipCondition D.n ℂ) (K : snocLast) (N : ℕ) (s : matrixInProof_61 k) : Prop :=
  0 < N ∧ ∀ p (v : MatrixSubmoduleArithmeticAction p) (σ : matrixInProof_61 k) E x w 𝔱 δ₀, v.σ = σ → ¬ p ∣ N → R.addSubgroupLam N σ s → SubAevalIdentityCondition C y U t v E x w 𝔱 δ₀ → BaseBaseInjAckData D.L e (etaleLam e 𝔱) K
def ArtinLSeriesImpl : Prop := CharZeroCondition_5 S fun _ D _ k _ R U t _ => ∀ e (K : snocLast) (G₀ : Subgroup (matrixInProof_61 k)), MatrixOverCondition D U e → FiniteDimensional ℚ K → G₀.index ≠ 0 →
  ∃ N, ∃ s ∈ G₀, MvPolynomialSubringCondition R U t e K N s
def ArtinLSeriesCondition_6 : Prop := EqvSymCondition → SubalgebraPrimeCondition_2 S → AevalIdentitySubmoduleSubmodule → ArtinLSeriesImpl S
end subgroupInProof_6.N
def SubmoduleSubalgebraCondition_8 (mm : ℕ) : Prop := ∀ D U₀, SubmoduleForAllDataCondition D U₀ → PlaceValuationIdentityCondition D → ∃ c N₀ : ℕ, 0 < N₀ ∧ ∀ y ∈ submoduleInProof_2 U₀, ∀ k η U t (B : ℕ), (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η →
  subgroupInProof_4 D y U t B → let X : ℝ := finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : snocLast), 0 < r ∧ Real.log r ≤ X ^ c ∧ FiniteDimensional ℚ k₁ ∧ finrank ℚ ↥(k ⊔ k₁) ≤ c * finrank ℚ k ∧ ValuationSubringIdealCondition r (matrixInProof_61 k₁) ∧
    ∀ k' (R : PrimeMatrixLimTopData (S.C D) k' y) p (v : MatrixSubmoduleArithmeticAction p) (σ : matrixInProof_61 k') d, k₁ ≤ k' → ToMonoidHomUnderTheory.affineHeightIdeal v → v.σ = σ → ¬ p ∣ r → R.addSubgroupLam N₀ σ 1 → R.SmoothSmoothBijContDiffOnData σ p d →
      ∃ E x w 𝔱 δ₀, AevalIdentityCondition_5 mm (S.C D) y U t v E x w 𝔱 δ₀ ∧ (E : ℝ) ≤ (X + p) ^ c
def MeasurableSpaceMeasureCondition_7 (mm : ℕ) : Prop := CharZeroCondition_5 S fun c D C k y R U t B => ∀ p (v : MatrixSubmoduleArithmeticAction p) (σ : matrixInProof_61 k) E x w 𝔱 δ₀, v.σ = σ → AevalIdentityCondition_5 mm C y U t v E x w 𝔱 δ₀ →
  ∃ (d : ℕ) (𝓑 : Finset ℕ), 0 < d ∧ d ≤ (B + E + 2) ^ c ∧ 2 ^ 𝓑.card ≤ E ∧ ∀ (l : ℕ) [Fact l.Prime] W, ¬ l ∣ d * p → l ∉ 𝓑 →
    expAevalIdentity p w W → subalgebraInProof_9 c (flipCondition l (aevalIdentity_2 D U)) ((flipCondition l 𝔱).map W.mulVecLin) (R.ϱ l σ)
def NumberFieldMatrixCondition_59 (mm : ℕ) : Prop := ∀ f : ℕ, CharZeroCondition_5 S fun c D C k y R U t B => ∀ e (K : snocLast) [NumberField K] p (v : MatrixSubmoduleArithmeticAction p) (σ : matrixInProof_61 k) (E : ℕ) x w 𝔱 δ₀, MatrixOverCondition D U e →
  finrank ℚ K ≤ f → v.σ = σ → AevalIdentityCondition_5 mm C y U t v E x w 𝔱 δ₀ → BaseBaseInjAckData D.L e (etaleLam e 𝔱) K →
  ∃ N, subgroupInProof_6.N.MvPolynomialSubringCondition R U t e K N σ ∧ (N : ℝ) ≤ (B + Real.log (p + E) + Real.log |(discr K : ℝ)| + 2) ^ c
def MatrixEtaleLamCondition (mm : ℕ) : Prop := ∀ D' : Dt, CharZeroCondition_5 S fun c D C k y R U t _ => ∀ y' (R' : PrimeMatrixLimTopData (S.C D') k y') U' β e e' ψ (K : snocLast) p (v : MatrixSubmoduleArithmeticAction p) (σ : matrixInProof_61 k)
  (E d m : ℕ) x w 𝔱 δ₀, PushLamCondition D' U' y' → KeepKeepData ψ U U' β e e' → v.σ = σ → AevalIdentityCondition_5 mm C y U t v E x w 𝔱 δ₀ → BaseBaseInjAckData D.L e (etaleLam e 𝔱) K → R'.SmoothSmoothBijContDiffOnData σ p d →
  0 < m → (∀ (l : ℕ) [Fact l.Prime] (j : ℕ), ∀ a ∈ U, R'.ϱ l σ ^ (m * j) *ᵥ submoduleMatrixProjectiveVarieties (β *ᵥ a) = idealSpan_2 β *ᵥ R.ϱ l σ ^ (m * j) *ᵥ submoduleMatrixProjectiveVarieties a) →
  ∀ M, subringInProof p M → ∃ x' divisorsInProof_3 δ, minpoly ℚ δ = minpoly ℚ δ₀ ∧ DimFinrankCondition D y U t ((E + d) ^ c) x' divisorsInProof_3 δ ∧ SubalgebraEndIdemSupportIdentityData ψ p ((E + d) ^ c) δ ∧ MvPolynomialEvalCondition_6 D K e divisorsInProof_3 ∧
    MatrixTranslateIsSymmPhaseCases C v ((E + d) ^ c) M x' y ∧ MatrixTranslateIsSymmPhaseCases C v ((E + d) ^ c) M y x'
theorem AevalIdentityCondition_5.toLexIdentity {mm D C y U t p v E x w 𝔱 δ₀} (h : @AevalIdentityCondition_5 mm D C y U t p v E x w 𝔱 δ₀) : subgroupInProof_6.N.SubAevalIdentityCondition C y U t v E x w 𝔱 δ₀ :=
  let ⟨p3Impl, r₀, γ, c, e, δ, a, k, s⟩ := h; ⟨p3Impl, r₀, γ, c, e, δ, a, k, s.2⟩
end PureShimura.GaloisRepresentations
namespace PureShimuraBounds.ValInvImpTheory
open PureShimura GaloisRepresentations
open PureShimura.Top (SubmoduleForAllDataCondition)
open InvariantKernel (PlaceValuationIdentityCondition)
variable (S : EvenAevalIdentityValuationData) (D D' : Dt) (U₀ : CoeffConstantZeroCondition D.n) (m f R : ℕ)
def evalGtSel := evalGt_3 fun h : SubmoduleSubalgebraCondition_8 S m ∧ SubmoduleForAllDataCondition D U₀ ∧ PlaceValuationIdentityCondition D => h.1 D U₀ h.2.1 h.2.2
def selMinpolyIdentity_3 := valuationLePow fun h : PrimeCoprimeCondition_7 m => h D
def selMinpolyIdentity_4 := valuationLePow fun h : MeasurableSpaceMeasureCondition_7 S m => h D
def selMinpolyIdentity := valuationLePow fun h : NumberFieldMatrixCondition_59 S m => h f D
def selMinpolyIdentity_2 := valuationLePow fun h : MatrixEtaleLamCondition S m => h D' D
structure SelMinpolyIdentityPrimeTopData : Prop where
  selImpl : SubmoduleForAllDataCondition D U₀
  sz : TotalDegreeCondition D R
  minpolyIdentity : (S.C D).r 3 ≤ R ∧ IsAlgebraicSubringCondition R ((S.C D).ζ 3)
  hasDerivAtEqEta : ∃ c ≤ R, ∃ n ≤ R, evalGtSubgroupZMod S D c n
  prodEqZero : ∃ r₀ ≤ R, ∃ _ : Fact r₀.Prime, 2 < r₀ ∧ (∀ y ∈ D.X, y ∈ submoduleInProof_2 U₀ → MulFinTwoEtaFinTwoTheory.subringInProof_5 D r₀ y) ∧ EffectiveWitnesses.PostCarrier S D R r₀
def SubalgebraCanonicalHeightsCondition_2 : Prop := ∀ D U₀ R, SubmoduleSubmoduleCondition R → SelMinpolyIdentityPrimeTopData S D U₀ R → ∃ c ≤ A 300 R, IntermediateFieldAdjoinCondition_10 S D U₀ c
def SubalgebraCanonicalHeightsCondition : Prop := ∀ D D' U₀ factInProof_3 f R, SubmoduleSubmoduleCondition R → SelMinpolyIdentityPrimeTopData S D U₀ R → FactCondition D R → SelMinpolyIdentityPrimeTopData S D' factInProof_3 R → f ≤ R → ∃ c ≤ A 300 R, subalgebraInProof_45 S D D' U₀ factInProof_3 f c
def CanonicalHeightsSubgroupZMod_4 : Prop := F.CanonicalHeightsImpl → F.LieSubmoduleCondition → F.LieValuationPrimesCondition → F.SymplecticGroupSubDepCondition → PureShimura.SubmoduleIsHomogeneousCondition → PureShimura.LieDerivationCondition → AdelicGaloisAction.MatrixCondition_3 → ToMonoidHomUnderTheory.ValuationSubringComapCondition → SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldPrimeCondition → ReplaceNormAddLeOfLeTheory.ContainsSpecialLinearFactorial →
  ∀ S, SpecialClosureComplexity.Ext S → SpecialClosureComplexity.SubalgebraPrimeCondition_2 S → SpecialClosureComplexity.AevalIdentitySubmoduleSubmodule → SubalgebraCanonicalHeightsCondition_2 S ∧ SubalgebraCanonicalHeightsCondition S
end PureShimuraBounds.ValInvImpTheory

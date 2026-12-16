import P.SpecialClosureComplexity.Eigenspaces.GeneralPosition
import P.SpecialClosureComplexity.AdicRootDecompositions.RelativeInequalityAt
import P.SiegelModularVarieties.ThetaCharacteristicMaps.CanonicalHeights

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
variable (S : EvenAevalIdentityValuationData)

abbrev valuationSubringArithmeticAction := RingAut ℂ
abbrev matrixInProof_61 (k : snocLast) : Subgroup valuationSubringArithmeticAction := fixingSubgroup valuationSubringArithmeticAction (k : Set ℂ)
def IndexMatrixCondition_2 (N : Subgroup valuationSubringArithmeticAction) : Prop := ∃ k : snocLast, FiniteDimensional ℚ k ∧ matrixInProof_61 k ≤ N
def ValuationSubringIdealCondition (r : ℕ) (N : Subgroup valuationSubringArithmeticAction) : Prop := ∀ (q : ℕ) (O : ValuationSubring ℂ) σ, q.Prime → ¬ q ∣ r → O.valuation (q : ℂ) < 1 →
  SiegelModularVarieties.GaloisOrbitLemmas.IsAlgebraicValuationCondition O σ → σ ∈ N
def SubmoduleFiniteDimensionalCondition : Prop := ∃ c : ℕ, ∀ (N : Subgroup valuationSubringArithmeticAction) (τ : valuationSubringArithmeticAction) (r : ℕ) (𝓑 : Finset ℕ), IndexMatrixCondition_2 N → (∀ σ ∈ N, τ * σ * τ⁻¹ ∈ N) → 0 < r → ValuationSubringIdealCondition r N →
  ∃ (p : ℕ) (v : MatrixSubmoduleArithmeticAction p), ToMonoidHomUnderTheory.affineHeightIdeal v ∧ ¬ p ∣ r ∧ p ∉ 𝓑 ∧ τ⁻¹ * v.σ ∈ N ∧ (p : ℝ) ≤ (N.index + Real.log r + 𝓑.card + 2) ^ c
def NumberFieldMatrixCondition : Prop := ∀ (k : snocLast) [NumberField k], (matrixInProof_61 k).index = finrank ℚ k ∧ ValuationSubringIdealCondition (discr k).natAbs (matrixInProof_61 k)
def PrimeNumberFieldCondition : Prop := ∀ (l : ℕ) [Fact l.Prime] (w : MatrixSubmoduleArithmeticAction l) (F : snocLast) [NumberField F], ∃ v : valuationSubringInProof l, (∃ τ, v.commuteInProof τ ∧ AdicIndexBounds.ValuationAlgebraMapCondition F τ w.σ) ∧
  (w.σ ∈ matrixInProof_61 F → ¬ (l : ℤ) ∣ discr F → (∀ z ∈ F, z ∈ v.κ.range) ∧ ∀ (m : ℕ) (u : ℂ), ∀ ζ ∈ F, 0 < m → u ^ m = l → ζ ^ m = 1 →
    ∃ τ, v.commuteInProof τ ∧ τ u = ζ * u)
def FiniteDimensionalFinrankCondition_2 : Prop := ∀ (p : ℕ) (z : ℂ), p.Prime → IsAlgebraic ℚ z → (∀ (l : ℕ) [Fact l.Prime] (v : valuationSubringInProof l), l ≠ p → v.ν z ≤ 1) →
  ∃ j : ℕ, IsIntegral ℤ ((p : ℂ) ^ j * z)
def CharZeroModelCondition_2 {n : ℕ} (g : FlipCondition n ℂ) : Prop := ∀ z ∈ Subgroup.closure {u : ℂˣ | u.1 ∈ spectrum ℂ g}, IsOfFinOrder z → z = 1
def NumberFieldMvPolynomialCondition_2 : Prop := ∀ n, (∀ (l : ℕ) [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (g : FlipCondition n ℚ_[l]), MvPolynomialCardCondition_2 (‖(l : ℚ_[l])‖ ^ 2) (g - 1) → CharZeroModelCondition_2 (g.map i)) ∧
  (∀ (l : ℕ) [Fact l.Prime] (v : valuationSubringInProof l) (g : FlipCondition n ℂ), matrixInProof_25 v.toVal (v.ν l ^ 2) (g - 1) → CharZeroModelCondition_2 g) ∧
  ∀ (g : FlipCondition n ℂ) (m : ℕ), IsUnit g → CharZeroModelCondition_2 g → 0 < m → g ∈ Algebra.adjoin ℂ {g ^ m}
def PrimeMatrixCondition_6 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (l : ℕ) [Fact l.Prime] (d s : ℕ), ∃ c : ℕ, ∀ (G : Type) [Group G]
  (ϱ : G →* Matrix κ κ ℚ_[l]) (i : ℚ_[l] →+* ℂ) (Q : Fin s → MvPolynomial (κ × κ) ℂ) (G₂ : Subgroup G) (g₀ : G),
  (∀ g a b, ‖(ϱ g - 1) a b‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) → G₂.Normal → G₂.index ≠ 0 →
  (∀ j, (Q j).totalDegree ≤ d ∧ ∃ g, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) (Q j) ≠ 0) →
  ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (ε : ℝ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧ 0 < ε ∧
    (∀ g ∈ G₂, (∀ a b, ‖(ϱ g - 1) a b‖ < ε) → g ∈ N) ∧ ∀ g ∈ N, ∀ j, MvPolynomial.eval (fun a => i (ϱ (g₀ * g₁ * g) a.1 a.2)) (Q j) ≠ 0

structure PrimeMatrixLimTopData {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (k : snocLast) (y : MatrixMvPolynomialCondition D.n ℝ) where
  ϱ : ∀ (l : ℕ) [Fact l.Prime], matrixInProof_61 k →* FlipCondition D.n ℚ_[l]
  ex : ∀ σ : matrixInProof_61 k, ∃ u, C.SrcTgtCoreConditionToRData σ.1 y y u
  lim : ∀ (σ : matrixInProof_61 k) u, C.SrcTgtCoreConditionToRData σ.1 y y u → ∀ (l : ℕ) [Fact l.Prime], adjugateMatrix D.L (ϱ l σ) ∧ ∀ N : ℕ, 0 < N →
    MvPolynomialCardCondition_2 ‖(N : ℚ_[l])‖ (ϱ l σ - canonicalHeights_3 (isAlgebraicIff (u N)))
  idealMembership_2 : ∀ N : ℕ, 0 < N → ∃ k' : snocLast, FiniteDimensional ℚ k' ∧ ∀ σ ∈ matrixInProof_61 k', ∃ u, C.SrcTgtCoreConditionToRData σ y y u ∧ expSym N (u N) 1
def SubalgebraPrimeCondition_3 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) k y, C.subalgebraInProof k y → Nonempty (PrimeMatrixLimTopData C k y)
def normedFieldEqNorm {n l : ℕ} [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (ε : FlipCondition n ℂ) (g : FlipCondition n ℚ_[l]) : ℕ := mvPolynomialXCharpoly (ε * g.map i + (1 - ε))
def vanishingIdealIff (D : Dt) (s : FlipCondition D.n ℂ) : Subalgebra ℂ (FlipCondition D.n ℂ) := Algebra.adjoin ℂ (insert s (matrixInProof_8 '' W.TrdegOverCondition_2 D))
def subringPadicAlgCl (D : Dt) (V : CoeffConstantZeroCondition D.n) (a : MatrixMvPolynomialCondition D.n ℂ) : Prop := a ∈ inlEqMvPolynomial D.L (integralBound V) ∧ (minpoly ℂ (ad D.L ℂ a)).Separable ∧
  ∀ b ∈ integralBound V, ad D.L ℂ a *ᵥ b = 0 → ad D.L ℂ b ∈ vanishingIdealIff D (ad D.L ℂ a)
def MatrixPrimeCondition_3 {n : ℕ} (v : Val ℂ) (d : ℕ) (𝒜 : Subalgebra ℂ (FlipCondition n ℂ)) : Prop := ∀ π ∈ 𝒜, π * π = π → matrixInProof_25 v 1 ((d : ℂ) • π)
section
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {k : snocLast} {y : MatrixMvPolynomialCondition D.n ℝ} (R : PrimeMatrixLimTopData C k y)
def PrimeMatrixLimTopData.addSubgroupLam (N : ℕ) (σ τ : matrixInProof_61 k) : Prop := ∀ (l : ℕ) [Fact l.Prime], MvPolynomialCardCondition_2 ‖(N : ℚ_[l])‖ (R.ϱ l σ - R.ϱ l τ)
def PrimeMatrixLimTopData.Top (i : ℚ_[3] →+* ℂ) (σ : matrixInProof_61 k) : Prop := R.addSubgroupLam 9 σ 1 ∧ ∀ ε, SubgroupCondition D ε → ∀ τ, R.addSubgroupLam 9 τ 1 → normedFieldEqNorm i ε (R.ϱ 3 τ) ≤ normedFieldEqNorm i ε (R.ϱ 3 σ)
def PrimeMatrixLimTopData.SmoothSmoothBijContDiffOnData (σ : matrixInProof_61 k) (p d : ℕ) : Prop := 0 < d ∧ ∀ (l : ℕ) [Fact l.Prime] (v : valuationSubringInProof l) a, l ≠ p → submoduleInProof_23 D.L (R.ϱ l σ) a →
  MatrixPrimeCondition_3 v.toVal d (vanishingIdealIff D (ad D.L ℂ (v.κ ∘ a))) ∧ ∀ U, PushLamCondition D U y → subringPadicAlgCl D (aevalIdentity_2 D U) (v.κ ∘ a)
end
def MatrixSubalgebraCondition : Prop := ∀ D D', CastAddCondition D → CastAddCondition D' → ∃ c : ℕ, ∀ y y' k η (R : PrimeMatrixLimTopData (S.C D) k y) (R' : PrimeMatrixLimTopData (S.C D') k y') i (N r : ℕ) (s : matrixInProof_61 k),
  (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η → (S.C D').subalgebraInProof k y' → (S.C D').DerivationMvPolynomialCondition k y' η → 0 < N → 0 < r → ValuationSubringIdealCondition r (matrixInProof_61 k) →
  R.addSubgroupLam 9 s 1 → R'.addSubgroupLam 9 s 1 → ∃ (p : ℕ) (v : MatrixSubmoduleArithmeticAction p) (σ : matrixInProof_61 k), ToMonoidHomUnderTheory.affineHeightIdeal v ∧ v.σ = σ ∧ ¬ p ∣ r ∧ R.Top i σ ∧ R'.Top i σ ∧
    R.addSubgroupLam N σ s ∧ R'.addSubgroupLam N σ s ∧ (p : ℝ) ≤ (finrank ℚ k + η + N + Real.log r + 2) ^ c

def expAevalIdentity {n l : ℕ} [Fact l.Prime] (p : ℕ) (w : ℕ → memPts n) (W : FlipCondition n ℚ_[l]) : Prop := ∀ M, subringInProof p M → MvPolynomialCardCondition_2 ‖(M : ℚ_[l])‖ (W - canonicalHeights_3 (isAlgebraicIff (w M).1))
def MatrixPrimeCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) k y (R : PrimeMatrixLimTopData C k y) (σ : matrixInProof_61 k) p (v : MatrixSubmoduleArithmeticAction p) r₀ γ c E e x w 𝔱 δ₀ δ, 3 < p →
  C.SrcTgtCoreConditionToRData σ.1 y y γ → MulFinTwoEtaFinTwoTheory.SubmoduleParSubalgebraMatrixBindData C v r₀ y γ c E e x w 𝔱 δ₀ δ → ∀ (l : ℕ) [Fact l.Prime], l ≠ p → ∃ W, expAevalIdentity p w W ∧ adjugateMatrix D.L W ∧ ProjectiveVarietiesCondition_3 D W ∧
    W * canonicalHeights_3 δ ^ e = R.ϱ l σ ^ (c * e) * W ∧ ∀ a ∈ 𝔱, R.ϱ l σ *ᵥ W *ᵥ submoduleMatrixProjectiveVarieties a = W *ᵥ submoduleMatrixProjectiveVarieties a
def MatrixIsIntegralCondition : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ x ∈ D.X, ∀ (η : FlipCondition D.n ℚ) (N N' q : ℕ), MvPolynomialIsHomogeneousCondition D.L η → matrixInProof_4 η * ad D.L ℝ x = ad D.L ℝ x * matrixInProof_4 η →
  (∀ ω ∈ W.TrdegOverCondition_2 D, η * ω = ω * η) → MvPolynomialIsHomogeneousCondition_2 (N * q) η → 0 < N' → IsIntegral ℤ ((N' : ℚ) • η) → (minpoly ℚ η).Separable ∧ ∃ d, 0 < d ∧ d ≤ (N + N' + 2) ^ c ∧
    ∀ v : Val ℂ, v.ν q = 1 → MatrixPrimeCondition_3 v d (vanishingIdealIff D (matrixInProof_8 η))
def CenLieCondition : Prop := ∀ D : Dt, (∀ 𝔱 δ, D.cenImpl 𝔱 = 𝔱 → Lie.IsUnitCondition D.L δ → (∀ a ∈ 𝔱, δ *ᵥ a = a) → ∀ ω ∈ W.TrdegOverCondition_2 D, δ * ω = ω * δ) ∧
  ∃ s : Finset (FlipCondition D.n ℂ), (∀ ε, ε ∈ s ↔ SubgroupCondition D ε) ∧ ∑ ε ∈ s, ε = 1 ∧ Submodule.span ℂ s = Submodule.span ℂ (matrixInProof_8 '' W.TrdegOverCondition_2 D) ∧
    ∀ ε ∈ s, (∀ i j, IsAlgebraic ℚ (ε i j)) ∧ ∀ ε' ∈ s, ε ≠ ε' → ε * ε' = 0
def CharZeroIsAlgClosedCondition_35 : Prop := ∀ n (L : LieLattice n) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (T : adjoinFiniteDimensional n K), (pts L).Nonempty →
  (∀ s ∈ T, ∀ s' ∈ T, ad L K s *ᵥ s' = 0) → inlEqMvPolynomial L T ≤ T → Nonempty (MemLineSpanInclData L T)
def ValuationPrimesAevalIdentity_2 : Prop := ∀ (D : Dt) U y a, D.valuationPrimes (aevalIdentity_2 D U) y → a ∈ inlEqMvPolynomial D.L (integralBound (aevalIdentity_2 D U)) → (minpoly ℂ (ad D.L ℂ a)).Separable →
  (∀ ε, SubgroupCondition D ε → ∀ b ∈ integralBound (aevalIdentity_2 D U), mvPolynomialXCharpoly (ε * ad D.L ℂ (a + b)) ≤ mvPolynomialXCharpoly (ε * ad D.L ℂ a)) → subringPadicAlgCl D (aevalIdentity_2 D U) a
def ValuationConditionLieCondition : Prop := ∀ (D : Dt) U y, D.valuationPrimes U y → D.valuationPrimes (aevalIdentity_2 D U) y ∧ D.cenImpl (aevalIdentity_2 D U) = D.cenImpl U ∧ ∀ e, MatrixOverCondition D U e → subringInProof_5 D.L e ∧
  (∀ i j, IsAlgebraic ℚ (e i j)) ∧ (∀ a ∈ inlEqMvPolynomial D.L (integralBound (aevalIdentity_2 D U)), ad D.L ℂ a * e = e * ad D.L ℂ a) ∧
  (∀ ω ∈ W.TrdegOverCondition_2 D, ∃ z : ℂ, e * matrixInProof_8 ω = z • e) ∧ (integralBound U).map e.mulVecLin = LinearMap.range e.mulVecLin ∧
  ∀ γ ∈ D.subMembership 3, (∀ a ∈ aevalIdentity_2 D U, isAlgebraicIff γ.1 *ᵥ a ∈ aevalIdentity_2 D U) → matrixInProof_8 (isAlgebraicIff γ.1) * e = e * matrixInProof_8 (isAlgebraicIff γ.1)
def SubmoduleSubalgebraCondition_5 : Prop := ∀ D U₀, SubmoduleForAllDataCondition D U₀ → ∀ y ∈ submoduleInProof_2 U₀, ∀ k η (R : PrimeMatrixLimTopData (S.C D) k y) i σ, (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η → R.Top i σ →
  ∀ (l : ℕ) [Fact l.Prime] (v : valuationSubringInProof l) ε τ, SubgroupCondition D ε → R.addSubgroupLam (l ^ 2) τ 1 → normedFieldEqNorm v.κ ε (R.ϱ l τ) ≤ normedFieldEqNorm i ε (R.ϱ 3 σ)
def IsAlgebraicSubmoduleCondition : Prop := ∀ D U₀, SubmoduleForAllDataCondition D U₀ → ∃ (c N₀ : ℕ) (ζ : ℂ), 0 < N₀ ∧ IsAlgebraic ℚ ζ ∧ ∀ y ∈ submoduleInProof_2 U₀, ∀ k η (R : PrimeMatrixLimTopData (S.C D) k y),
  (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η → ζ ∈ k → ∃ r : ℕ, 0 < r ∧ Real.log r ≤ (finrank ℚ k + η + 2) ^ c ∧
    ∀ p (v : MatrixSubmoduleArithmeticAction p) (σ : matrixInProof_61 k) i, ToMonoidHomUnderTheory.affineHeightIdeal v → v.σ = σ → ¬ p ∣ r → R.addSubgroupLam N₀ σ 1 → R.Top i σ → ∃ d ≤ p ^ c, R.SmoothSmoothBijContDiffOnData σ p d
def ValuationPrimesAevalIdentity : Prop := ∀ (D : Dt) U y a, D.valuationPrimes (aevalIdentity_2 D U) y → CoreConditionGeneralPosition D (aevalIdentity_2 D U) → subringPadicAlgCl D (aevalIdentity_2 D U) a →
  let 𝔰 := integralBound (aevalIdentity_2 D U) ⊓ LinearMap.ker (ad D.L ℂ a).mulVecLin
  (∀ b, ad D.L ℂ a *ᵥ b = 0 → ∀ s ∈ 𝔰, ad D.L ℂ s *ᵥ b = 0) ∧ ∀ b, (∀ s ∈ 𝔰, ad D.L ℂ s *ᵥ b = 0) → b ∈ 𝔰 ⊔ integralBound (D.cenImpl (aevalIdentity_2 D U))
def MatrixContainsSpecialLinearCondition : Prop := ∀ D : Dt, ∃ c : ℕ, 0 < c ∧ ∀ U y a (v : Val ℂ) (d N : ℕ) P, D.valuationPrimes (aevalIdentity_2 D U) y → CoreConditionGeneralPosition D (aevalIdentity_2 D U) → subringPadicAlgCl D (aevalIdentity_2 D U) a →
  MatrixPrimeCondition_3 v d (vanishingIdealIff D (ad D.L ℂ a)) → D.AddSubmonoidFormIsHomogeneousData (aevalIdentity_2 D U) N P → matrixInProof_25 v (v.ν N) (((c * d ^ 2 : ℕ) : ℂ) • P.map (Int.cast : ℤ → ℂ))

def PrimeCanonicalHeightsCondition : Prop := ∀ (D : Dt) (l : ℕ) [Fact l.Prime] (g : FlipCondition D.n ℚ_[l]) γ (t : MatrixMvPolynomialCondition D.n ℤ), (∀ j : ℕ, MvPolynomialCardCondition_2 (‖(l : ℚ_[l])‖ ^ j) (g - canonicalHeights_3 (isAlgebraicIff (γ (l ^ j))))) →
  (∀ a b, g *ᵥ a = a → g *ᵥ b = b → ad D.L ℚ_[l] (submoduleMatrixProjectiveVarieties (zeroLocusGt t)) *ᵥ a = 0 → ad D.L ℚ_[l] (submoduleMatrixProjectiveVarieties (zeroLocusGt t)) *ᵥ b = 0 → ad D.L ℚ_[l] a *ᵥ b = 0) →
  MulFinTwoEtaFinTwoTheory.CoeffEvalCondition l γ t
def SubfieldSubringCondition : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ y U t B, subgroupInProof_4 D y U t B → CoreConditionGeneralPosition D (aevalIdentity_2 D U) → PadicFrobenius.GeneralPositionImpl D (aevalIdentity_2 D U ⊔ algebraMapIdentity_3 D U t) t y ∧
  (∃ N ≤ (B + 2) ^ c, D.MatrixSubmoduleCondition (aevalIdentity_2 D U ⊔ algebraMapIdentity_3 D U t) N) ∧ D.aevalEqPolynomial (aevalIdentity_2 D U ⊔ algebraMapIdentity_3 D U t) = aevalIdentity_2 D U ∧
  ∀ x, D.IntegralIdentityLogCondition (aevalIdentity_2 D U ⊔ algebraMapIdentity_3 D U t) x → x ∈ D.submoduleSubmodule (aevalIdentity_2 D U) y
def SubAevalIdentityCondition {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (y : MatrixMvPolynomialCondition D.n ℝ) (U : CoeffConstantZeroCondition D.n) (t : MatrixMvPolynomialCondition D.n ℤ) {p : ℕ} (v : MatrixSubmoduleArithmeticAction p) (E : ℕ) (x : MatrixMvPolynomialCondition D.n ℝ) (w : ℕ → memPts D.n)
    (𝔱 : CoeffConstantZeroCondition D.n) (δ₀ : FlipCondition D.n ℚ) : Prop := 3 < p ∧ ∃ r₀ γ c e δ, C.SrcTgtCoreConditionToRData v.σ y y γ ∧ MulFinTwoEtaFinTwoTheory.SubmoduleParSubalgebraMatrixBindData C v r₀ y γ c E e x w 𝔱 δ₀ δ ∧
  SubgroupZModCondition.Sub p E (aevalIdentity_2 D U ⊔ algebraMapIdentity_3 D U t) t y x γ w 𝔱
def SubsemiringDepSubmoduleCondition : Prop := ∀ D U₀, SubmoduleForAllDataCondition D U₀ → PlaceValuationIdentityCondition D → ∃ c N₀ : ℕ, 0 < N₀ ∧ ∀ y ∈ submoduleInProof_2 U₀, ∀ k η U t (B : ℕ), (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η →
  subgroupInProof_4 D y U t B → let X : ℝ := finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : snocLast), 0 < r ∧ Real.log r ≤ X ^ c ∧ FiniteDimensional ℚ k₁ ∧ finrank ℚ ↥(k ⊔ k₁) ≤ c * finrank ℚ k ∧ ValuationSubringIdealCondition r (matrixInProof_61 k₁) ∧
    ∀ k' (R : PrimeMatrixLimTopData (S.C D) k' y) p (v : MatrixSubmoduleArithmeticAction p) (σ : matrixInProof_61 k') d, k₁ ≤ k' → ToMonoidHomUnderTheory.affineHeightIdeal v → v.σ = σ → ¬ p ∣ r → R.addSubgroupLam N₀ σ 1 → R.SmoothSmoothBijContDiffOnData σ p d →
      ∃ E x w 𝔱 δ₀, SubAevalIdentityCondition (S.C D) y U t v E x w 𝔱 δ₀ ∧ (E : ℝ) ≤ (X + p) ^ c
def ValuationSubringIsHomogeneous : Prop := ∀ n n' (L : LieLattice n) (L' : LieLattice n') T (_ : MemLineSpanInclData L T) (e : FlipCondition n ℂ) e' ψ δ (𝒜 : Subalgebra ℂ (FlipCondition n' ℂ)),
  (isKillingDistinct L ℂ).det ≠ 0 → matrixInProof_9 L L' e e' ψ → (∀ s ∈ T, ad L ℂ s * e = e * ad L ℂ s ∧ δ *ᵥ s = s ∧ ad L' ℂ (ψ *ᵥ s) ∈ 𝒜) → MvPolynomialIsHomogeneousCondition L δ →
  ∀ π ∈ Algebra.adjoin ℂ {δ}, π * π = π → ∃ π' ∈ 𝒜, π' * π' = π' ∧ ψ * π = π' * ψ

section
variable {n : ℕ} (L : LieLattice n) (e : FlipCondition n ℂ)
def IsUnitSubmonoidCondition (g : FlipCondition n ℂ) : Prop := IsUnit g ∧ g * e = e * g ∧ ∀ x, g * ad L ℂ (e *ᵥ x) * e = ad L ℂ (g *ᵥ e *ᵥ x) * g * e
def submonoidInProof_4 : Submonoid (FlipCondition n ℂ) := .closure {g | IsUnitSubmonoidCondition L e g ∧ CharZeroModelCondition_2 g}
variable (𝔰 topInProof_69 : adjoinFiniteDimensional n ℂ)
def TwoNegPosLieSubalgebraData : Prop := (∀ b, b ∈ 𝔰 ↔ e *ᵥ b = b ∧ ∀ s ∈ 𝔰, ad L ℂ s *ᵥ b = 0) ∧ ∀ s ∈ 𝔰, (minpoly ℂ (ad L ℂ s * e)).Separable
def sNeMass : Set (MatrixMvPolynomialCondition n ℂ) := {ν ∈ 𝔰 | ∀ z ∈ spectrum ℂ (ad L ℂ ν * e), ∃ q : ℚ, z = q}
def rangeFilter : Set (FlipCondition n ℂ) := {g ∈ submonoidInProof_4 L e | 𝔰.map g.mulVecLin = 𝔰}
def MulVecLinMatrixCondition (τ : valuationSubringArithmeticAction) (ω g : FlipCondition n ℂ) : Prop := 𝔰.map g.mulVecLin = topInProof_69 ∧ ∀ ν ∈ sNeMass L e 𝔰, τ ∘ (g *ᵥ ν) = g *ᵥ ω *ᵥ ν
def BaseBaseInjAckData (K : snocLast) : Prop := ∀ ω ∈ rangeFilter L e 𝔰, ∃ τ ∈ matrixInProof_61 K, MulVecLinMatrixCondition L e 𝔰 𝔰 τ ω 1
end
def HomogeneousIntermediateField (P : ℕ → ∀ {n : ℕ}, LieLattice n → FlipCondition n ℂ → adjoinFiniteDimensional n ℂ → Prop) : Prop := ∀ n, ∃ c, ∀ (L : LieLattice n) e 𝔰, (isKillingDistinct L ℂ).det ≠ 0 → subringInProof_5 L e →
  TwoNegPosLieSubalgebraData L e 𝔰 → P c L e 𝔰
def ArithmeticBoundConditionCondition : Prop := HomogeneousIntermediateField fun c _ L e 𝔰 => (∃ s : Finset _, s.card ≤ c ∧ ↑s ⊆ rangeFilter L e 𝔰 ∧ ∀ ω ∈ rangeFilter L e 𝔰, ∃ ω' ∈ s, ∀ b ∈ 𝔰, ω *ᵥ b = ω' *ᵥ b) ∧
  (∀ ν ∈ 𝔰, ν ≠ 0 → 𝔰 ≤ Submodule.span ℂ ((· *ᵥ ν) '' rangeFilter L e 𝔰)) ∧ 𝔰 ≤ Submodule.span ℂ (sNeMass L e 𝔰)
def RangeFilterMatrixCondition : Prop := HomogeneousIntermediateField fun _ _ L e 𝔰 => ∀ topInProof_69 K a a', IsUnitSubmonoidCondition L e a → IsUnitSubmonoidCondition L e a' →
  (∀ ω ∈ rangeFilter L e 𝔰, ∃ τ ∈ matrixInProof_61 K, ∃ g ∈ submonoidInProof_4 L e, MulVecLinMatrixCondition L e 𝔰 topInProof_69 τ ω (a' * g * a)) → BaseBaseInjAckData L e topInProof_69 K
def submoduleInProof_47 : Prop := HomogeneousIntermediateField fun _ _ L e 𝔰 => ∀ ω ∈ rangeFilter L e 𝔰, ∃ (m : ℕ) (ζ : ℂ) (h : _), 0 < m ∧ ζ ^ m = 1 ∧ e *ᵥ h = h ∧ (∀ b, e *ᵥ b ∈ rangeIdentity_2 L h) ∧
  ∀ g : FlipCondition _ ℂ, (∀ k, ∀ b ∈ wt L h k, e *ᵥ b = b → g *ᵥ b = ζ ^ k • b) → ∀ b ∈ 𝔰, g *ᵥ b = ω *ᵥ b
def RangeFilterFiniteDimensional : Prop := HomogeneousIntermediateField fun _ n L e 𝔰 => ∀ ω ∈ rangeFilter L e 𝔰, ∀ (K : snocLast) (r : ℕ), FiniteDimensional ℚ K → 0 < r → (∀ i j, e i j ∈ K) →
  (∀ ν ∈ sNeMass L e 𝔰, ∀ i, ν i ∈ K) → ∃ (l : ℕ) (_ : Fact l.Prime) (v : valuationSubringInProof l) (τ : valuationSubringArithmeticAction) (a : MatrixMvPolynomialCondition n ℚ_[l]) (topInProof_69 : _), ¬ l ∣ r ∧
    (∀ z ∈ K, z ∈ v.κ.range) ∧ v.commuteInProof τ ∧ v.κ ∘ a ∈ topInProof_69 ∧ (∀ b, e *ᵥ b = b → ad L ℂ (v.κ ∘ a) *ᵥ b = 0 → b ∈ topInProof_69) ∧
    ∃ g ∈ submonoidInProof_4 L e, MulVecLinMatrixCondition L e 𝔰 topInProof_69 τ ω g

section
variable {n l : ℕ} [Fact l.Prime] (L : LieLattice n)
def kroneckerMapEqTrace (a : MatrixMvPolynomialCondition n ℚ_[l]) : adjoinFiniteDimensional n ℚ_[l] := LinearMap.ker (ad L ℚ_[l] a).mulVecLin
def ValuationSubringRelativeInequality (V : adjoinFiniteDimensional n ℚ_[l]) (v : FlipCondition n ℚ_[l]) : Prop := MvPolynomialIsHomogeneousCondition L v ∧ MvPolynomialCardCondition_2 (‖(l : ℚ_[l])‖ ^ 2) (v - 1) ∧
  v - 1 ∈ NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V)
def ComapIdentitySubmoduleCondition_2 (a : MatrixMvPolynomialCondition n ℚ_[l]) : Prop := ‖a‖ ≤ 1 ∧ (∀ b ∈ kroneckerMapEqTrace L a, ad L ℚ_[l] b ∈ Algebra.adjoin ℚ_[l] {ad L ℚ_[l] a}) ∧ ∃ f : Polynomial ℤ,
  f.Monic ∧ Polynomial.aeval (ad L ℚ_[l] a) f = 0 ∧ (f.map (Int.castRingHom (ZMod l))).Separable
def diagonalFMembership (π : FlipCondition n ℚ_[l]) (V : adjoinFiniteDimensional n ℚ_[l]) : Prop := MvPolynomialCardCondition_2 1 π ∧ π * π = π ∧ πᵀ * isKillingDistinct L ℚ_[l] = isKillingDistinct L ℚ_[l] * π ∧
  LinearMap.range π.mulVecLin = V ∧ Lie.Sub L V
def subalgebraInProof_9 (c : ℕ) (V T : adjoinFiniteDimensional n ℚ_[l]) (g : FlipCondition n ℚ_[l]) : Prop := ∀ x ∈ V, ∃ x₀ ∈ V ⊓ T, ‖x - x₀‖ ≤ (l : ℝ) ^ c * ‖g *ᵥ x - x‖
def flipCondition (l : ℕ) [Fact l.Prime] (U : CoeffConstantZeroCondition n) : adjoinFiniteDimensional n ℚ_[l] := Submodule.span ℚ_[l] (submoduleMatrixProjectiveVarieties '' (U : Set (MatrixMvPolynomialCondition n ℚ)))
end
def CharPPerfectFieldCondition (P : ∀ {n : ℕ} (_ : LieLattice n) (l : ℕ) [Fact l.Prime], Prop) : Prop := ∀ n (L : LieLattice n) (l : ℕ) [Fact l.Prime],
  (pts L).Nonempty → P L l
def LieSubCondition_2 : Prop := CharPPerfectFieldCondition fun L l _ => ∀ (V : adjoinFiniteDimensional _ ℚ_[l]) (b : ℝ), ∀ a ∈ V, ∀ a' ∈ V, Lie.Sub L V → 1 ≤ b → ‖a‖ ≤ 1 →
  (∀ x ∈ V ⊓ kroneckerMapEqTrace L a, V ⊓ kroneckerMapEqTrace L a ≤ kroneckerMapEqTrace L x) →
  (∀ x ∈ V, ∃ z ∈ V, ‖z‖ ≤ b * ‖x‖ ∧ x - ad L ℚ_[l] a *ᵥ z ∈ kroneckerMapEqTrace L a) → b ^ 4 * ‖a' - a‖ ≤ ‖(l : ℚ_[l])‖ ^ 3 →
  ∃ v, ValuationSubringRelativeInequality L V v ∧ (V ⊓ kroneckerMapEqTrace L a).map v.mulVecLin = V ⊓ kroneckerMapEqTrace L a'
def SubmoduleCardCondition_2 : Prop := CharPPerfectFieldCondition fun L l _ => ∀ (G : Type) [Group G] (ϱ : G →* FlipCondition _ ℚ_[l]) (G₀ : Subgroup G), (∀ g, adjugateMatrix L (ϱ g)) → G₀.index ≠ 0 →
  ∀ x ∈ Submodule.span ℚ_[l] {a | ∃ g, submoduleInProof_23 L (ϱ g) a}, ∀ ε > 0, ∃ g₀ ∈ G₀, ∃ δ > 0, ∀ g, adjugateMatrix L g → MvPolynomialCardCondition_2 δ (g - ϱ g₀) →
    ∃ (a : _) (c : ℚ_[l]), submoduleInProof_23 L g (c • a) ∧ c ≠ 0 ∧ ‖a - x‖ < ε
def DiagonalFMembershipSubalgebra : Prop := CharPPerfectFieldCondition fun L l _ => ∀ (a : MatrixMvPolynomialCondition _ ℚ_[l]) π V T' g g' (c : ℕ), ComapIdentitySubmoduleCondition_2 L a → diagonalFMembership L π V → a ∈ inlEqMvPolynomial L V → subalgebraInProof_9 c V (kroneckerMapEqTrace L a) g →
  MvPolynomialCardCondition_2 (‖(l : ℚ_[l])‖ ^ (c + 3)) (g - g') → T' ≤ V → (∀ x ∈ T', g' *ᵥ x = x ∧ T' ≤ kroneckerMapEqTrace L x) →
  finrank ℚ_[l] ↥(V ⊓ kroneckerMapEqTrace L a) ≤ finrank ℚ_[l] T' → ∃ v, ValuationSubringRelativeInequality L V v ∧ (V ⊓ kroneckerMapEqTrace L a).map v.mulVecLin = T'
def DetDiagonalFMembershipCondition_2 : Prop := CharPPerfectFieldCondition fun {n} L l _ => n < l → ‖(isKillingDistinct L ℚ_[l]).det‖ = 1 → ∀ π (V : adjoinFiniteDimensional _ ℚ_[l]), diagonalFMembership L π V → (∃ x ∈ V, ¬ V ≤ kroneckerMapEqTrace L x) →
  ∃ x ∈ V, ∃ z ∈ V, ad L ℚ_[l] x *ᵥ z ≠ 0 ∧ IsNilpotent (ad L ℚ_[l] (ad L ℚ_[l] x *ᵥ z))
def DetDiagonalFMembershipCondition : Prop := CharPPerfectFieldCondition fun {n} L l _ => 2 * n < l → ‖(isKillingDistinct L ℚ_[l]).det‖ = 1 → ∀ (a : MatrixMvPolynomialCondition _ ℚ_[l]) π V g s, ComapIdentitySubmoduleCondition_2 L a → diagonalFMembership L π V →
  a ∈ inlEqMvPolynomial L V → adjugateMatrix L g → adjugateMatrix L s → (∀ x ∈ kroneckerMapEqTrace L a, g *ᵥ x = x ∧ s *ᵥ x = x) → subalgebraInProof_9 0 ⊤ (kroneckerMapEqTrace L a) s → ¬ subalgebraInProof_9 (2 * n) V (kroneckerMapEqTrace L a) g →
  ∃ Z ∈ V, IsNilpotent (ad L ℚ_[l] Z) ∧ let u := IsNilpotent.exp (ad L ℚ_[l] Z)
    MvPolynomialCardCondition_2 (l ^ n) u ∧ MvPolynomialCardCondition_2 (l ^ n) u⁻¹ ∧ MvPolynomialCardCondition_2 1 (u⁻¹ * g * u) ∧ ¬ MvPolynomialCardCondition_2 1 (u⁻¹ * s * u)

structure EvalPderivCondition (D : Dt) (𝔱 : CoeffConstantZeroCondition D.n) (B : ℕ) (a : MatrixMvPolynomialCondition D.n ℤ) (f : Polynomial ℤ) (d : ℕ) : Prop where
  ker : ∀ b, (b ∈ 𝔱 ↔ ad D.L ℚ (zeroLocusGt a) *ᵥ b = 0) ∧ (b ∈ 𝔱 → ad D.L ℚ b ∈ Algebra.adjoin ℚ {ad D.L ℚ (zeroLocusGt a)})
  mNePolynomial : f.Monic ∧ f.natDegree ≤ D.n + 1 ∧ f.eval 0 = 0 ∧ Polynomial.aeval (ad D.L ℤ a) f = 0 ∧ ∀ z ∈ f.rootSet ℂ, ‖z‖ ≤ B
  valuationBound_5 : 0 < d ∧ d ≤ B ∧ (d : Polynomial ℤ) ∈ Ideal.span {f, f.derivative}
def subalgebraExpSym : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ 𝔱 x δ N, D.IntegralIdentityLogCondition 𝔱 x → D.cenImpl 𝔱 = 𝔱 → D.Hom D δ → MvPolynomialIsHomogeneousCondition_2 N δ → (∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a) →
  ∃ a f d, EvalPderivCondition D 𝔱 ((N + 2) ^ c) a f d
def DifferentiableDimCondition : Prop := ∀ (D : Dt) 𝔱 B a f d divisorsInProof_3 B' a' f' d', EvalPderivCondition D 𝔱 B a f d → EvalPderivCondition D divisorsInProof_3 B' a' f' d' → finrank ℚ 𝔱 = finrank ℚ divisorsInProof_3
def etaleLam {n : ℕ} (e : FlipCondition n ℂ) (𝔱 : CoeffConstantZeroCondition n) : adjoinFiniteDimensional n ℂ := (integralBound 𝔱).map e.mulVecLin
def MvPolynomialSubgroupCondition : Prop := ∀ (D : Dt) U y e 𝔱 B a f d, D.valuationPrimes U y → MatrixOverCondition D U e → EvalPderivCondition D 𝔱 B a f d → 𝔱 ≤ aevalIdentity_2 D U ⊔ D.cenImpl U →
  Nonempty (MemLineSpanInclData D.L (integralBound 𝔱)) ∧ TwoNegPosLieSubalgebraData D.L e (etaleLam e 𝔱) ∧ etaleLam e 𝔱 ≤ integralBound 𝔱 ∧ etaleLam e 𝔱 = etaleLam e (𝔱 ⊓ aevalIdentity_2 D U) ∧
    let F := IntermediateField.adjoin ℚ (f.rootSet ℂ); (∀ i j, e i j ∈ F) ∧ ∀ ν ∈ sNeMass D.L e (etaleLam e 𝔱), ∀ i, ν i ∈ F
def logBound_19 : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ 𝔱 x B a f d, D.IntegralIdentityLogCondition 𝔱 x → EvalPderivCondition D 𝔱 B a f d → ∃ d', 0 < d' ∧ d' ≤ (B + 2) ^ c ∧
  ∀ (l : ℕ) [Fact l.Prime] (N : ℕ), ¬ l ∣ d' → 0 < N → N.Coprime l → ∃ (s : FlipCondition D.n ℚ) (q : ℕ) (A : FlipCondition D.n ℤ), D.Hom D s ∧
    (∀ b ∈ 𝔱, s *ᵥ b = b) ∧ q.Coprime (l * N) ∧ MvPolynomialIsHomogeneousCondition_2 q s ∧ (q : ℚ) • (s - 1) = (N : ℚ) • isAlgebraicIff A ∧ subalgebraInProof_9 0 ⊤ (flipCondition l 𝔱) (canonicalHeights_3 s)
def CharZeroCondition_5 (Q : ℕ → ∀ {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {k y}, PrimeMatrixLimTopData C k y → CoeffConstantZeroCondition D.n → MatrixMvPolynomialCondition D.n ℤ → ℕ → Prop) : Prop := ∀ D : Dt, ∃ c : ℕ,
  ∀ k y (R : PrimeMatrixLimTopData (S.C D) k y) U t B, (S.C D).subalgebraInProof k y → subgroupInProof_4 D y U t B → Q c R U t B
def NumberFieldSubmoduleCondition : Prop := CharZeroCondition_5 S fun c D C k y R U t B => ∀ p (v : MatrixSubmoduleArithmeticAction p) (σ : matrixInProof_61 k) E x w 𝔱 δ₀, v.σ = σ → SubAevalIdentityCondition C y U t v E x w 𝔱 δ₀ →
  ∃ (d : ℕ) (𝓑 : Finset ℕ), 0 < d ∧ d ≤ (B + E + 2) ^ c ∧ 2 ^ 𝓑.card ≤ E ∧ ∀ (l : ℕ) [Fact l.Prime] W, ¬ l ∣ d * p → l ∉ 𝓑 →
    expAevalIdentity p w W → subalgebraInProof_9 c (flipCondition l (aevalIdentity_2 D U)) ((flipCondition l 𝔱).map W.mulVecLin) (R.ϱ l σ)
def MvPolynomialSubringCondition {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {k y} (R : PrimeMatrixLimTopData C k y) (U : CoeffConstantZeroCondition D.n) (t : MatrixMvPolynomialCondition D.n ℤ) (e : FlipCondition D.n ℂ) (K : snocLast) (N : ℕ) (s : matrixInProof_61 k) : Prop :=
  0 < N ∧ ∀ p (v : MatrixSubmoduleArithmeticAction p) (σ : matrixInProof_61 k) E x w 𝔱 δ₀, v.σ = σ → ¬ p ∣ N → R.addSubgroupLam N σ s → SubAevalIdentityCondition C y U t v E x w 𝔱 δ₀ → BaseBaseInjAckData D.L e (etaleLam e 𝔱) K
def ArtinLSeriesImpl : Prop := CharZeroCondition_5 S fun _ D _ k _ R U t _ => ∀ e (K : snocLast) (G₀ : Subgroup (matrixInProof_61 k)), MatrixOverCondition D U e → FiniteDimensional ℚ K → G₀.index ≠ 0 →
  ∃ N, ∃ s ∈ G₀, MvPolynomialSubringCondition R U t e K N s
def IntermediateFieldIsAlgClosed : Prop := ∀ f : ℕ, CharZeroCondition_5 S fun c D C k y R U t B => ∀ e (K : snocLast) [NumberField K] p (v : MatrixSubmoduleArithmeticAction p) (σ : matrixInProof_61 k) (E : ℕ) x w 𝔱 δ₀, MatrixOverCondition D U e →
  finrank ℚ K ≤ f → v.σ = σ → SubAevalIdentityCondition C y U t v E x w 𝔱 δ₀ → BaseBaseInjAckData D.L e (etaleLam e 𝔱) K →
  ∃ N, MvPolynomialSubringCondition R U t e K N σ ∧ (N : ℝ) ≤ (B + Real.log (p + E) + Real.log |(discr K : ℝ)| + 2) ^ c
def ForAllDataOverCondition : Prop := ∀ D' : Dt, CharZeroCondition_5 S fun c D C k y R U t _ => ∀ y' (R' : PrimeMatrixLimTopData (S.C D') k y') U' β e e' ψ (K : snocLast) p (v : MatrixSubmoduleArithmeticAction p) (σ : matrixInProof_61 k)
  (E d m : ℕ) x w 𝔱 δ₀, PushLamCondition D' U' y' → KeepKeepData ψ U U' β e e' → v.σ = σ → SubAevalIdentityCondition C y U t v E x w 𝔱 δ₀ → BaseBaseInjAckData D.L e (etaleLam e 𝔱) K → R'.SmoothSmoothBijContDiffOnData σ p d →
  0 < m → (∀ (l : ℕ) [Fact l.Prime] (j : ℕ), ∀ a ∈ U, R'.ϱ l σ ^ (m * j) *ᵥ submoduleMatrixProjectiveVarieties (β *ᵥ a) = idealSpan_2 β *ᵥ R.ϱ l σ ^ (m * j) *ᵥ submoduleMatrixProjectiveVarieties a) →
  ∀ M, subringInProof p M → ∃ x' divisorsInProof_3 δ, minpoly ℚ δ = minpoly ℚ δ₀ ∧ DimFinrankCondition D y U t ((E + d) ^ c) x' divisorsInProof_3 δ ∧ SubalgebraEndIdemSupportIdentityData ψ p ((E + d) ^ c) δ ∧ MvPolynomialEvalCondition_6 D K e divisorsInProof_3 ∧
    MatrixTranslateIsSymmPhaseCases C v ((E + d) ^ c) M x' y ∧ MatrixTranslateIsSymmPhaseCases C v ((E + d) ^ c) M y x'

def ExtArtinLSeriesCondition : Prop := Ext S → MatrixSubalgebraCondition S
def ExtArtinLSeriesCondition_2 : Prop := Ext S → SubalgebraPrimeCondition_2 S → IsAlgebraicSubmoduleCondition S
def CasesZeroCondition : Prop := Ext S → AevalIdentitySubmoduleSubmodule → SubsemiringDepSubmoduleCondition S
def IsProbabilityMeasureCondition : Prop := PrimeValuationPrimesCondition → AevalIdentitySubmoduleSubmodule → NumberFieldSubmoduleCondition S
def ArtinLSeriesCondition_6 : Prop := EqvSymCondition → SubalgebraPrimeCondition_2 S → AevalIdentitySubmoduleSubmodule → ArtinLSeriesImpl S
def ArtinLSeriesCondition_8 : Prop := EqvSymCondition → AevalIdentitySubmoduleSubmodule → NumberFieldSubmoduleCondition S → IntermediateFieldIsAlgClosed S
def ArtinLSeriesCondition_10 : Prop := MulFinTwoEtaFinTwoTheory.TopPrimeCondition_2 S → AevalIdentitySubmoduleSubmodule → ForAllDataOverCondition S
def CoefficientNormFamCondition_2 : Prop := AevalIdentitySubmoduleSubmodule → MatrixSubalgebraCondition S → IsAlgebraicSubmoduleCondition S → R1Impl S
def ExtSubalgebraCondition_3 : Prop := MatrixSubalgebraCondition S → IsAlgebraicSubmoduleCondition S → SubsemiringDepSubmoduleCondition S → ArtinLSeriesImpl S → IntermediateFieldIsAlgClosed S → ForAllDataOverCondition S → MatrixSubmoduleCondition_7 S
theorem algebraicIndependentAlgebraic (a : ExtArtinLSeriesCondition S) (b : ExtArtinLSeriesCondition_2 S) (c : CasesZeroCondition S) (d : IsProbabilityMeasureCondition S) (e : ArtinLSeriesCondition_6 S) (f : ArtinLSeriesCondition_8 S) (g : ArtinLSeriesCondition_10 S) (h : CoefficientNormFamCondition_2 S)
    (i : ExtSubalgebraCondition_3 S) (x : Ext S) (r : SubalgebraPrimeCondition_2 S) (t : AevalIdentitySubmoduleSubmodule) : R1Impl S ∧ MatrixSubmoduleCondition_7 S :=
  ⟨h t (a x) (b x r), i (a x) (b x r) (c x t) (e x.ar.2.1 r t) (f x.ar.2.1 t (d x.ar.2.2.2.2.2.2.2 t)) (g x.prodEqZero.2.2.2.2.1 t)⟩
end PureShimura.GaloisRepresentations

import P.MumfordTateHeights.EffectiveLieBounds.ConstLeAddRight
import P.MumfordTateHeights.EffectiveLieBounds.ExtNatAdd
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.EffectiveLieBounds
open SiegelModularVarieties
def TwoFamGenSymData (g M : ℕ) : Prop := ∃ c 𝒯, OptimalSubvarieties.ValuationCondition g M c 𝒯
def submoduleInProof_154 : Prop := ∀ g R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → ∃ c : ℝ, c⁻¹ ≤ SiegelOptimalBounds.E 1 R₀ ∧ 0 < c ∧
  ∀ τ ∈ pNeEval g, ∃ γ : submoduleAddSubmonoid g, MatrixIsSymmHermiteHermiteData c (arithmeticActionImpl γ.1 τ)
end OptimalSubvarieties.EffectiveLieBounds
section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
def EffectiveLieBounds.ContainsSpecialLinearCardCondition_31 : Prop := ∀ (κ : Type) [Fintype κ], ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → Fintype.card κ ≤ R₀ → ∃ e : ℕ, e ≤ SiegelOptimalBounds.E 1 R₀ ∧
  ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
end OptimalSubvarieties
end
section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex NumberField
open ThetaFunctions (eeImpl subringIdentity detIdentity toSubmoduleInProof finrankIdentity subringInProof_7 intermediateFieldInProof OpensDifferentiableAtToMulData SubringCondition_5 mulMemOfReal submoduleInProof_80 Dual)
def LinearOrderedCommGroupWithZeroLam : Prop := ∃ e : ℕ, e ≤ 6 ∧ ∀ (𝔸 Λ Γ : Type) [AddCommGroup 𝔸] [AddCommGroup Λ] [LinearOrderedCommGroupWithZero Γ]
  (j : Λ →+ 𝔸) (H : ℤ) (K lam : Γ) (φ ψ : 𝔸 → Γ), submoduleInProof_25 j H K lam φ ψ → (∀ a, ψ a ≠ 0) →
  (∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ (K * lam) ^ e * (ψ P * ψ Q) ^ 2 ∧
    (ψ P * ψ Q) ^ 2 ≤ (K * lam) ^ e * (ψ (P + Q) * ψ (P - Q))) ∧
  (∀ P x (n : ℕ), 0 < n → n • x ∈ j.range → ψ (P + x) ≤ (K * lam) ^ e * ψ P) ∧
  (∀ P (n : ℕ), ψ P ^ n ^ 2 ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ (n • P) ∧
    ψ (n • P) ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ P ^ n ^ 2) ∧
  ∀ (r : ℕ) (p : Fin r → 𝔸) (B : Γ) (m : Fin r → ℤ) (n : ℕ), 1 ≤ B → (∀ i, ψ (p i) ≤ B ∧ 1 ≤ B * ψ (p i)) →
    (∀ i i', i ≠ i' → ψ (p i + p i') ≤ B ∧ 1 ≤ B * ψ (p i + p i')) → ∑ i, |m i| ≤ n →
      ψ (∑ i, m i • p i) ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) ∧ 1 ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) * ψ (∑ i, m i • p i)
end OptimalSubvarieties.ThetaGaloisOrbits
end
section
namespace OptimalSubvarieties.ThetaValueBounds
open Matrix Complex NumberField SiegelModularVarieties
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl isAlgClosedIsLocalRing closedBallMembership IsSymmSubCondition SubringNumberFieldCondition_2 SubFinrankCondition submoduleField FlipClosedCondition submoduleMatrix MvPolynomialCardCondition)
open SiegelModularVarieties.MumfordTateBounds (subalgebraInProof DerivationMvPolynomialCondition PlaceSubmoduleCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
def ContainsSpecialLinearSpanBound_2 : Prop := ∀ g, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → ∃ e : ℕ, e ≤ SiegelOptimalBounds.E 1 R₀ ∧
  ∀ r M, 4 ∣ M → 0 < M → ∀ T ∈ detEqUniv g r, ∀ c₀, spanBound M (rankLeMinpoly T) c₀ ≠ 0 →
  ∀ (N n : ℕ) (x : idealMvPowerSeries_2 g → ℤ) (m : Fin r → ℤ), 0 < N → ∑ j, |m j| ≤ n → Le (e * (n ^ 2 + 1))
    ![polynomialMvPolynomial_3 T (ThetaFunctions.finrankIdentity N x) m / spanBound M (rankLeMinpoly T) c₀] ((fun p : Fin 2 × _ => ![1, 1 / 2] p.1 * rtImpl (co M T) p.2) ^ (e * (n ^ 2 + 1)))
def ContainsSpecialLinearNumberField_8 : Prop := ∀ g r M, 0 < M → ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 1 R₀ ∧
  ∀ (T : Pt (g + r)) (k : snocLast) [NumberField k] (N : ℕ) (𝓜 : Finset (Fin r → ℤ)),
  0 < N → (∀ σ, subgroupRingAut k σ → ∃ u, SrcTgtPureClsData σ T T u) → ∃ k' : snocLast, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ex (1 / (2 * N ^ 2 : ℕ)) ∈ k' ∧
    ∀ c₀ x, ∀ m ∈ 𝓜, polynomialMvPolynomial_3 T (ThetaFunctions.finrankIdentity N x) m / spanBound M (rankLeMinpoly T) c₀ ∈ k'
def ElimCardContainsSpecialLinear : Prop := ∀ g, ∀ M, EffectiveLieBounds.TwoFamGenSymData g M → ∀ r, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 3 R₀ ∧
  ∀ (T : Pt (g + r)) k (X : ℝ) (Y q : ℕ) v₀ U, FiniteDimensionalMvPolynomial M T k X →
  0 < q → q ≤ Y → SubmoduleSpanCondition U Y → (∀ w ∈ U, ofRealIdentity (rankLeMinpoly T) * matrixInProof_4 w ∈ submoduleMatrix_6 ℝ U) → morGt T + matrixInProof_4 (algebraMapIdentity_5 q v₀) ∈ submoduleMatrix_6 ℝ U → ∃ n : ℕ, 0 < n ∧ n ≤ (Y + 2) ^ c ∧
  ∀ χ : subalgebraInProof_3 r ℤ, NegZeroBoxCondition χ U → (∀ i j, |χ i j| ≤ Y) → let β := ex (n * (χ.map Int.cast * intermediateFieldBound T (algebraMapIdentity_5 q v₀)).trace)
  ∃ k' : snocLast, FiniteDimensional ℚ k' ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (Y + 2) ^ c ∧ β ∈ k' ∧
    sInfAlg ![1, β] ≤ (Y + 2) ^ c * (sInfAlg (rtImpl (co M T)) + 1)
end OptimalSubvarieties.ThetaValueBounds
end
section
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix Complex SiegelModularVarieties
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl IsSymmSubCondition LieTCondition ArtinLSeriesCarrier NumberFieldSubCondition submoduleField subInProof_28)
open OptimalSubvarieties.ThetaValueBounds (SubmoduleMatrixCondition valuationLePow Ext PolynomialMonicCondition OnePointCenterInvariantCondition SubmoduleSubmonoidMatrixCondition NumberFieldFiniteDimensional MatrixSubmoduleMatrixCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
def ContainsSpecialLinearSubring_2 : Prop := ∀ g, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 1 R₀ ∧
  ∀ (X : ℕ) (ε : matrixSymplecticGroup g ℚ), subringInProof_5 X ε → ε * ε = ε → εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε →
  ∃ k ≤ g, ∃ α ∈ symplecticGroup (Fin g) ℚ, subringInProof_5 ((X + 2) ^ c) α ∧
    α * ε = diagonal (fun i : idealMvPowerSeries_2 g => if k ≤ ((Sum.elim id id i : Fin g) : ℕ) then 1 else 0) * α
def ContainsSpecialLinearBaseVar : Prop := ∀ g r, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 5 R₀ ∧
  ∀ (α : matrixSymplecticGroup (g + r) ℚ) D, mapMatrixIdentity_2 α → MvPolynomialIsHomogeneousCondition_2 D α → ∃ γ, baseVarInProof γ ∧ subringInProof_5 ((D + 2) ^ c) (derivationInProof γ.1 * α)
def ContainsSpecialLinearSubCondition_6 : Prop := ∀ g r, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 7 R₀ ∧
  ∀ (α α' : matrixSymplecticGroup (g + r) ℚ) (D : ℕ) (𝔲 : Sub r) (Y : ℝ) T T', mapMatrixIdentity_2 α → mapMatrixIdentity_2 α' → MvPolynomialIsHomogeneousCondition_2 D α →
  MvPolynomialIsHomogeneousCondition_2 D α' → IsSymmSubCondition 𝔲 → LieTCondition 𝔲 Y T T' → LieTCondition 𝔲 ((D + Y + 2) ^ c) (castToBlocks α T) (castToBlocks α' T')
def ContainsSpecialLinearSubCondition_3 : Prop := ∀ r, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 4 R₀ ∧
  ∀ (L : Sub r) (Y : ℕ), IsSymmSubCondition L → SubmoduleSpanCondition L Y → ∃ (D : ℕ) (χ : Fin r → Fin r → subalgebraInProof_3 r ℤ), 0 < D ∧
  D ≤ (Y + 2) ^ c ∧ (∀ i j, (χ i j).IsSymm ∧ χ i j = χ j i ∧ (∀ a b, |χ i j a b| ≤ (Y + 2) ^ c) ∧
    ∀ S ∈ L, ((χ i j).map (Int.cast : ℤ → ℚ) * S).trace = 0) ∧ ∀ (K : Type) [Field K] [CharZero K] (s : subalgebraInProof_3 r K), s.IsSymm →
      (D : K) • s - (of fun i j => ((χ i j).map (Int.cast : ℤ → K) * s).trace) ∈ submoduleMatrix_6 K L
def ContainsSpecialLinearSubmodule_6 : Prop := ∀ g r, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 1 R₀ ∧
  ∀ τ ∈ pNeEval g, ∀ (B : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)) (Y : ℕ), SubmoduleSpanCondition B Y →
  (∀ w ∈ B, ofRealIdentity τ * matrixInProof_4 w ∈ submoduleMatrix_6 ℝ B) → ∃ D P, D ≤ (Y + 2) ^ c ∧ SubalgebraEndMatrixCondition τ D P ∧ ∀ w, w ∈ B ↔ subgroupRingAut D P w
def ContainsSpecialLinearMatrixCondition_2 : Prop := ∀ g r, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 11 R₀ ∧
  ∀ τ ∈ pNeEval g, ∀ D (P : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) ℤ), SubalgebraEndMatrixCondition τ D P →
  ∃ (γ : submoduleAddSubmonoid g) (𝔨 : Lie g) (B : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)), SiegelModularVarieties.IntegralIdentityLogCondition 𝔨 (arithmeticActionImpl γ.1 τ) ∧ (∀ a ∈ 𝔨, ∀ w ∈ B, a * w ∈ B) ∧
    SubmoduleSpanCondition 𝔨.toSubmodule ((D + 2) ^ c) ∧ SubmoduleSpanCondition B ((D + 2) ^ c) ∧ ∀ w : OptimalSubvarieties.subringInProof_9 g r ℚ, derivationInProof γ.1 * w ∈ B ↔ subgroupRingAut D P w
def ContainsSpecialLinearCondition_18 : Prop := ∀ g r, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 12 R₀ ∧
  ∀ σ (T T' : Pt (g + r)) u (Y : ℕ) 𝔨 B L, SrcTgtPureClsData σ T T' u → ToSubmoduleLieCondition Y 𝔨 B L →
  OptimalSubvarieties.IntegralIdentityLogCondition (mk true 𝔨 B L) T → ∃ β D lieComap B', mapMatrixIdentity_2 β ∧ MvPolynomialIsHomogeneousCondition_2 D β ∧ D ≤ (Y + 2) ^ c ∧ ToSubmoduleLieCondition ((Y + 2) ^ c) lieComap B' L ∧
    OptimalSubvarieties.IntegralIdentityLogCondition (mk true lieComap B' L) (castToBlocks β T')
def ContainsSpecialLinearElimCard_3 : Prop := ∀ g r, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 2 R₀ ∧
  ∀ X : ℝ, ∀ T ∈ detEqUniv g r, ArtinLSeriesCarrier X T → ∃ (g₀ g₁ Y : ℕ) (h : g = g₀ + g₁), 0 < g₁ ∧
  (Y : ℝ) ≤ (X + 2) ^ c ∧ MorGtSubmoduleMatrixCondition Y (h ▸ T : Pt ((g₀ + g₁) + r))
def ElimCardPolynomialCondition : Prop := ∀ g, ∀ M, EffectiveLieBounds.TwoFamGenSymData g M → ∀ r (T : Pt (g + r)) k σ, polynomialInProof_3 M T k → ThetaValueBounds.subgroupRingAut k σ → ∃ u, SrcTgtPureClsData σ T T u
def ElimCardContainsSpecialLinear_3 : Prop := ∀ g, ∀ M, EffectiveLieBounds.TwoFamGenSymData g M → ∀ r, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 3 R₀ ∧
  ∀ (T : Pt (g + r)) k α D, polynomialInProof_3 M T k → mapMatrixIdentity_2 α → MvPolynomialIsHomogeneousCondition_2 D α → ∃ k', k ≤ k' ∧
  Module.finrank ℚ k' ≤ Module.finrank ℚ k * (D + 2) ^ c ∧ polynomialInProof_3 M (castToBlocks α T) k' ∧
    sInfAlg (co M (castToBlocks α T)) ≤ (D + 2) ^ c * (sInfAlg (co M T) + 1)
def ElimCardContainsSpecialLinear_4 : Prop := ∀ g₁, ∀ M, EffectiveLieBounds.TwoFamGenSymData g₁ M → ∀ g₀ r, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g₀ ≤ R₀ → g₁ ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 5 R₀ ∧
  ∀ T₀ ∈ detEqUniv g₀ r, ∀ T₁ ∈ detEqUniv g₁ r, ∀ k (Y : ℕ) 𝔨 B L,
  polynomialInProof_3 M (morSubalgebraEndGt T₀ T₁) k → ToSubmoduleLieCondition Y 𝔨 B L → SiegelModularVarieties.IntegralIdentityLogCondition 𝔨 (rankLeMinpoly T₁) → morGt T₁ ∈ submoduleMatrix_6 ℝ B → ∃ (S : Pt r) (k' : snocLast), S.IsSymm ∧
    ssImpl T₁ - S ∈ submoduleMatrix_6 ℂ L ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (Y + 2) ^ c ∧ polynomialInProof_3 M (T₀ + distBound_6 g₀ S) k' ∧
    sInfAlg (co M (T₀ + distBound_6 g₀ S)) ≤ (Y + 2) ^ c * (sInfAlg (co M (morSubalgebraEndGt T₀ T₁)) + 1)
end OptimalSubvarieties.EffectiveLieBounds
end
section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex SiegelModularVarieties NumberField Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl HsImpl submoduleInProof_10)
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 mvPolynomialPolynomial_3 relIndexIdentity matrixInProof_49 CardSubalgebraCondition Dv Bd CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialInProof_26 padicIntDistinct CardInrIdentityCondition AnalyticOnNhdSubfieldCondition mvPolynomialEqLam ExpElimCondition ArithmeticSubmoduleMatrixCondition finrankBound natDegreeNeEval_2 FamImpl SubGenBotBotMemCases SubringValuationCondition AnalyticOnNhdPolynomialCondition TendstoComapCondition ValuationLamCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}
def ElimCardContainsSpecialLinear_2 : Prop := ∀ g, ∀ M, (∀ a ≤ g, EffectiveLieBounds.TwoFamGenSymData a M) → ∀ r, ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 14 R₀ ∧
  ∀ (X : ℝ) (T : Pt (g + r)) (k : snocLast) [NumberField k] y, 2 ≤ X →
  MvPolynomialAevalCondition M T k y → ArtinLSeriesCarrier X T → ∃ g₀ < g, ∃ (T₀ : Pt (g₀ + r)) (subInProof_23 : Sub r) (k₀ : snocLast) (_ : NumberField k₀) (y₀ : _ → k₀), k ≤ k₀ ∧
    (Module.finrank ℚ k₀ : ℝ) ≤ X ^ c * Module.finrank ℚ k ∧ MvPolynomialAevalCondition M T₀ k₀ y₀ ∧ ht y₀ ≤ X ^ c * (ht y + 1) ∧ IsSymmSubCondition subInProof_23 ∧
    ∀ (σ : ℂ ≃+* ℂ) T' imageInProof_22 𝔲 (Y : ℝ), IsSymmSubCondition 𝔲 → σ (ThetaGaloisOrbits.mvPolynomialInProof_7 M) = ThetaGaloisOrbits.mvPolynomialInProof_7 M → F.ClosedConditionDimCondition_2 (detEqUniv g r) (OptimalSubvarieties.co M) σ T T' →
      F.ClosedConditionDimCondition_2 (detEqUniv g₀ r) (OptimalSubvarieties.co M) σ T₀ imageInProof_22 → LieTCondition (𝔲 ⊔ subInProof_23) Y imageInProof_22 T₀ → LieTCondition 𝔲 ((X + Y) ^ c) T' T
end OptimalSubvarieties.ThetaGaloisOrbits
end

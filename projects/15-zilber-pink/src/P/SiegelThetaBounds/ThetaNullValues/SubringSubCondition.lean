import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm
import P.SiegelModularVarieties.ThetaCharacteristicMaps.CanonicalHeights
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl)
open SiegelModularVarieties.MumfordTateBounds (snocLast subalgebraInProof DerivationMvPolynomialCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def SubringContainsSpecialLinear_5 : Prop := ∀ g M m n, subringInProof g M → ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → SiegelOptimalBounds.ValuationConditionSubringCondition_3 g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 20 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : CardZModCondition g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N (𝔥 : Lie g) N₀ v (K : ℕ),
  CardSubMembershipCondition I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → LieValuationPrimesCondition_3 𝔥 τ → AddSubmonoidFormIsHomogeneousData 𝔥 N₀ v → N₀ ≤ 2 ^ X →
  MatrixDerivationCondition τ (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (mulIdentity : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < mulIdentity ∧ mulIdentity ≤ 2 ^ (X + K) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ mulIdentity → X ^ c < l →
    ∃ (G : GeneralPositionImpl g L) (evalEqZero_5 : subringInProof_12 T →+* ℂ) (O : ValuationSubring L), CardSubMembershipCondition I c₀ t τ τ' S X Z T ξ evalEqZero_5 N ∧
      G.SubringLamCondition I c₀ l ξ ∧ G.MatrixGeneralPositionCondition c₀ l (val evalEqZero_5) τ τ' ∧ SubmoduleLiftCondition T (G.K T ξ) (T 0 * MvPolynomial.aeval T J) ∧
      IntegralClosureBounds.Over (mvPolynomialInProof_8 T) (MvPolynomial.X 0) O ∧
      (t.isLeft → ∀ σ : L ≃ₐ[submoduleMatrix_5 T] L, O.valuation (σ (ξ I.z)) < 1 → SubmonoidSubmoduleCondition (ξ I.ζ) G.U G.U' (natDegreeNeEval_2 O σ)) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[submoduleMatrix_5 T] L), B.card * K ≤ c * Module.finrank (submoduleMatrix_5 T) (G.K T ξ) ∧ IsSaturatedImpl O B ∧
        ∀ σ : L ≃ₐ[submoduleMatrix_5 T] L, O.valuation (σ (ξ I.z)) < 1 →
          ThetaSymplecticWitness l v v' (ξ I.ζ) (ξ I.z) G.U G.U' (natDegreeNeEval_2 O σ) t → finrankBound (G.K T ξ) σ ∈ B
def SubringContainsSpecialLinear_9 : Prop := ∀ g M m, subringInProof g M → ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → SiegelOptimalBounds.ValuationConditionSubringCondition_3 g M R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 30 R₀ ∧
  ∀ (I : CardZModCondition g M m) (c₀ : toLexInProof g M) (t : PrimrecPrimrecRelCondition g M) (τ τ' : Pt g)
  (k : snocLast) [NumberField k] (y : Fin m → k) (𝔥 : Lie g) (N P : ℕ) (v : DerivationConstLinOrdCases g ℤ) (v' : ℕ → DerivationConstLinOrdCases g ℤ) (𝒬 : Finset ℕ),
  PairThetaRatioTuple I c₀ τ τ' (fun i => y i) → Is I P y t → y I.z ≠ 0 → LieValuationPrimesCondition_3 𝔥 τ → AddSubmonoidFormIsHomogeneousData 𝔥 N v → 2 ≤ P →
  Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
    w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → P < l →
      l ≠ p → subalgebraInProof_6 l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (detNeAlgebraMap l c₀ τ) (detNeAlgebraMap l c₀ τ') O t) →
  MatrixDerivationCondition τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / P + P ^ c
def SubringSubCondition_5 : Prop := ∀ g M, subringInProof g M → ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → SiegelOptimalBounds.ValuationConditionSubringCondition_3 g M R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 34 R₀ ∧
  ∀ (τ : Pt g) (k : snocLast) [NumberField k] (c₀ : toLexInProof g M) (y : toLexInProof g M → k)
  (𝔥 : Lie g) (N A P : ℕ) (𝒬 : Finset ℕ), subalgebraInProof M k τ → spanBound M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = matrixIdentity_3 M c₀ τ c) →
  LieValuationPrimesCondition_3 𝔥 τ → MatrixSubmoduleCondition (𝔥 : Set (matrixSymplecticGroup g ℚ)) N → 2 ≤ P → 0 < A → A ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ¬ p ∣ M ∧ ∃ O σ, O.valuation (p : ℂ) < 1 ∧ IsAlgebraicValuationCondition O σ ∧ ∃ c, σ (y c) ≠ y c) →
  MatrixDerivationCondition τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight y / A + P ^ c

end SiegelModularVarieties.GaloisOrbitLemmas

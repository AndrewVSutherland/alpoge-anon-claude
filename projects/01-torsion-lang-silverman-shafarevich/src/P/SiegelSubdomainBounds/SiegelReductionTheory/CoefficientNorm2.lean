import P.SiegelModularVarieties.LieNormalizers.Base

noncomputable section
namespace SiegelModularVarieties
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def toC (A : matrixSymplecticGroup g ℝ) : matrixSymplecticGroup g ℂ := A.map ofReal
def integralBound (𝔩 : Lie g) : Submodule ℂ (matrixSymplecticGroup g ℂ) := Submodule.span ℂ ((fun A => toC (toR A)) '' (𝔩 : Set (matrixSymplecticGroup g ℚ)))
def matrixInProof_17 (τ : Pt g) : matrixSymplecticGroup g ℝ := -(J (Fin g) ℝ * ofRealIdentity τ)
def grpOver (τ : Pt g) : Pt g := τ.map (starRingEnd ℂ)
def co (τ₀ τ : Pt g) : Pt g := (τ - grpOver τ₀)⁻¹ - (τ₀ - grpOver τ₀)⁻¹
def grpOverComplexOrder (τ₀ s : Pt g) : Pt g := grpOver τ₀ + ((τ₀ - grpOver τ₀)⁻¹ + s)⁻¹
def xiImpl (τ₀ s : Pt g) : matrixSymplecticGroup g ℂ := matrixInProof_37 (grpOver τ₀) * s * matrixInProof_36 (grpOver τ₀)
def complexOrderIsSymm (τ₀ s : Pt g) : matrixSymplecticGroup g ℝ := (xiImpl τ₀ s).map fun z => 2 * z.re
open scoped ComplexOrder in
def metricStrictBound (τ₀ : Pt g) : Set (Pt g) := {s | s.IsSymm ∧
  ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s).PosDef}
def slice (𝔩 : Lie g) (τ₀ : Pt g) : Submodule ℂ (Pt g) := Submodule.span ℂ {s | s.IsSymm ∧ xiImpl τ₀ s ∈ integralBound 𝔩}
def AddSubmonoidFormIsHomogeneousData (𝔩 : Lie g) (N : ℕ) (v : DerivationConstLinOrdCases g ℤ) : Prop := 0 < N ∧
  ∀ A : matrixSymplecticGroup g ℤ, derivationInProof (eNNRealIdentity v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • derivationInProof A - derivationInProof (eNNRealIdentity v A)) * Y).trace = 0
def numberFieldHeight (α : matrixSymplecticGroup g ℚ) (𝔩 lieInProof_138 : Lie g) : Prop := ∀ A, A ∈ 𝔩 ↔ α * A * α⁻¹ ∈ lieInProof_138
def aevalEqZero_2 (S : Matrix (Fin g) (Fin g) ℝ) : matrixSymplecticGroup g ℝ := fromBlocks 0 S 0 0

def coefficientNormImpl : Prop := ∀ g, (∀ τ ∈ pNeEval g, ofRealIdentity τ * ofRealIdentity τ = -1 ∧ SubringIsHomogeneousOneData (ofRealIdentity τ) ∧ (matrixInProof_17 τ).PosDef ∧ (matrixInProof_17 τ).det = 1 ∧
  ∀ A, OfRealFromRowsCondition τ A ↔ A = ofRealIdentity τ) ∧ Set.InjOn ofRealIdentity (pNeEval g) ∧ ContinuousOn ofRealIdentity (pNeEval g) ∧ (pNeEval g).Nonempty
def TendstoFilterCondition : Prop := ∀ g, (∀ (γ : matrixSymplecticGroup g ℤ) τ, arithmeticActionImpl γ τ = castToBlocks (derivationInProof γ) τ) ∧
  (∀ γ : submoduleAddSubmonoid g, derivationInProof γ.1 ∈ symplecticGroup (Fin g) ℚ ∧ ∀ τ ∈ pNeEval g, (den γ.1 τ).det ≠ 0 ∧
    ∀ δ : submoduleAddSubmonoid g, den (δ * γ).1 τ = den δ.1 (arithmeticActionImpl γ.1 τ) * den γ.1 τ) ∧
  (∀ τ : Pt g, castToBlocks 1 τ = τ ∧ castToBlocks (-1) τ = τ) ∧
  ∀ α ∈ symplecticGroup (Fin g) ℚ, ContinuousOn (castToBlocks α) (pNeEval g) ∧ ∀ τ ∈ pNeEval g, castToBlocks α τ ∈ pNeEval g ∧
    ofRealIdentity (castToBlocks α τ) = toR α * ofRealIdentity τ * (toR α)⁻¹ ∧
    ∀ β ∈ symplecticGroup (Fin g) ℚ, castToBlocks (β * α) τ = castToBlocks β (castToBlocks α τ)
def SubmoduleFinrankCondition : Prop := ∀ g, (∀ U : Submodule ℚ (matrixSymplecticGroup g ℚ), Module.finrank ℝ (submoduleInProof_81 (U : Set (matrixSymplecticGroup g ℚ))) = Module.finrank ℚ U ∧
    ∃ T : Finset (matrixSymplecticGroup g ℚ), ∀ A, A ∈ U ↔ ∀ B ∈ T, (B * A).trace = 0) ∧
  (∀ (T : Set (matrixSymplecticGroup g ℚ)) (Y : matrixSymplecticGroup g ℝ), Y ∈ submoduleInProof_81 {A | ∀ B ∈ T, (B * A).trace = 0} ↔
    ∀ B ∈ T, (toR B * Y).trace = 0) ∧
  ∀ (𝔩 : Lie g), (∀ Y Z : matrixSymplecticGroup g ℝ, toC Y + I • toC Z ∈ integralBound 𝔩 ↔ Y ∈ submoduleInProof_2 𝔩 ∧ Z ∈ submoduleInProof_2 𝔩) ∧
    (∀ A, toR A ∈ submoduleInProof_2 𝔩 ↔ A ∈ 𝔩) ∧ (∀ Y ∈ submoduleInProof_2 𝔩, ∀ Z ∈ submoduleInProof_2 𝔩, Y * Z - Z * Y ∈ submoduleInProof_2 𝔩) ∧
    submoduleInProof_2 𝔩 ≤ (submoduleInProof_2 𝔩).topologicalClosure ∧ (submoduleInProof_2 𝔩 : Set (matrixSymplecticGroup g ℝ)) ⊆ closure (toR '' (𝔩 : Set (matrixSymplecticGroup g ℚ)))
def ModelSequenceOfBlowupsCondition : Prop := ∀ g, (∀ 𝒮 : Set (Lie g), submoduleInProof_2 (sInf 𝒮) = ⨅ 𝔥 ∈ 𝒮, submoduleInProof_2 𝔥) ∧
  (∃ 𝔰 : Lie g, (∀ A, A ∈ 𝔰 ↔ SubringIsHomogeneousOneData A) ∧ ∀ Y, Y ∈ submoduleInProof_2 𝔰 ↔ SubringIsHomogeneousOneData Y) ∧
  (∀ (𝔩 : Lie g) Y, Y ∈ submoduleInProof_2 𝔩.normalizer ↔ ∀ A ∈ 𝔩, Y * toR A - toR A * Y ∈ submoduleInProof_2 𝔩) ∧
  (∀ T : Set (matrixSymplecticGroup g ℚ), ∃ 𝔷 : Lie g, (∀ A, A ∈ 𝔷 ↔ ∀ B ∈ T, A * B = B * A) ∧
    ∀ Y, Y ∈ submoduleInProof_2 𝔷 ↔ ∀ B ∈ T, Y * toR B = toR B * Y) ∧
  ∀ τ ∈ pNeEval g, IntegralIdentityLogCondition (subDep τ) τ ∧ ∀ 𝔥, ofRealIdentity τ ∈ submoduleInProof_2 𝔥 → subDep τ ≤ 𝔥
def LieSubmoduleCondition : Prop := ∀ g (𝔩 : Lie g) τ, SubSubmoduleCondition 𝔩 τ → (∀ Y ∈ submoduleInProof_2 𝔩, ofRealIdentity τ * Y * ofRealIdentity τ ∈ submoduleInProof_2 𝔩) ∧
  (∀ Y ∈ submoduleInProof_2 𝔩, (∀ Z ∈ submoduleInProof_2 𝔩, (Y * Z).trace = 0) → Y = 0) ∧ (∃ N, MatrixSubmoduleCondition (𝔩 : Set (matrixSymplecticGroup g ℚ)) N) ∧
  (∀ N, MatrixSubmoduleCondition (𝔩 : Set (matrixSymplecticGroup g ℚ)) N ↔ ∃ v, AddSubmonoidFormIsHomogeneousData 𝔩 N v) ∧
  (∃ A ∈ submoduleInProof_2 𝔩, ∀ Y ∈ submoduleInProof_2 𝔩, (ofRealIdentity τ - A) * Y = Y * (ofRealIdentity τ - A) ∧ ((ofRealIdentity τ - A) * Y).trace = 0) ∧
  ∀ N v, AddSubmonoidFormIsHomogeneousData 𝔩 N v → let e := eNNRealIdentity (v.map (Int.cast : ℤ → ℝ))
    (∀ Y, e Y ∈ submoduleInProof_2 𝔩) ∧ (∀ Y ∈ submoduleInProof_2 𝔩, e Y = (N : ℝ) • Y) ∧ (∀ Y Z, (e Y * Z).trace = (Y * e Z).trace) ∧
    ∀ Y, e (ofRealIdentity τ * Y - Y * ofRealIdentity τ) = ofRealIdentity τ * e Y - e Y * ofRealIdentity τ
def GrpOverDetCondition : Prop := ∀ g, ∀ τ₀ ∈ pNeEval g, (∀ τ ∈ pNeEval g, co τ₀ τ ∈ metricStrictBound τ₀ ∧ grpOverComplexOrder τ₀ (co τ₀ τ) = τ) ∧
  (∀ s ∈ metricStrictBound τ₀, grpOverComplexOrder τ₀ s ∈ pNeEval g ∧ co τ₀ (grpOverComplexOrder τ₀ s) = s ∧ ((τ₀ - grpOver τ₀)⁻¹ + s).det ≠ 0) ∧
  co τ₀ τ₀ = 0 ∧ Convex ℝ (metricStrictBound τ₀) ∧ (∃ O, IsOpen O ∧ metricStrictBound τ₀ = O ∩ {s | s.IsSymm}) ∧
  ContinuousOn (co τ₀) (pNeEval g) ∧ ContinuousOn (grpOverComplexOrder τ₀) (metricStrictBound τ₀)
def IsSymmMatrixCondition : Prop := ∀ g, ∀ τ₀ ∈ pNeEval g, (∀ s : Pt g, s.IsSymm → SubringIsHomogeneousOneData (complexOrderIsSymm τ₀ s) ∧ complexOrderIsSymm τ₀ s ∈ normLeSingle τ₀) ∧
  (∀ Y ∈ normLeSingle τ₀, SubringIsHomogeneousOneData Y → ∃! s : Pt g, s.IsSymm ∧ complexOrderIsSymm τ₀ s = Y) ∧
  (∀ s ∈ metricStrictBound τ₀, ofRealIdentity (grpOverComplexOrder τ₀ s) * (1 + complexOrderIsSymm τ₀ s) = (1 + complexOrderIsSymm τ₀ s) * ofRealIdentity τ₀ ∧
    (matrixInProof_17 τ₀ * (1 - complexOrderIsSymm τ₀ s * complexOrderIsSymm τ₀ s)).PosDef) ∧
  ∀ 𝔩 : Lie g, SubSubmoduleCondition 𝔩 τ₀ → (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ complexOrderIsSymm τ₀ s ∈ submoduleInProof_2 𝔩) ∧
    (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ xiImpl τ₀ s ∈ integralBound 𝔩) ∧
    Module.finrank ℂ (slice 𝔩 τ₀) = minpolyIdentity 𝔩 τ₀ ∧ Module.finrank ℝ ↥(submoduleInProof_2 𝔩 ⊓ normLeSingle τ₀) = 2 * minpolyIdentity 𝔩 τ₀
def MatrixPosDefCondition_11 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (Q Y : Matrix κ κ ℝ), Q.PosDef → (Q * Y).IsSymm →
  (Q * (1 - Y * Y)).PosDef → ∃ q : Polynomial ℝ,
    Y = ((2 : ℝ) • Y * (1 - Y * Y)⁻¹) * Polynomial.aeval ((2 : ℝ) • Y * (1 - Y * Y)⁻¹) q
def LieSubmoduleSubmoduleCondition_5 : Prop := ∀ g (𝔩 : Lie g) τ₀, SubSubmoduleCondition 𝔩 τ₀ → ∀ τ ∈ pNeEval g, τ ∈ submoduleSubmodule 𝔩 τ₀ ↔ co τ₀ τ ∈ slice 𝔩 τ₀
def LieSubmoduleSubmoduleCondition : Prop := ∀ g (𝔩 : Lie g) τ₀, SubSubmoduleCondition 𝔩 τ₀ → τ₀ ∈ submoduleSubmodule 𝔩 τ₀ ∧
  (∀ τ ∈ submoduleSubmodule 𝔩 τ₀, SubSubmoduleCondition 𝔩 τ ∧ submoduleSubmodule 𝔩 τ = submoduleSubmodule 𝔩 τ₀ ∧ minpolyIdentity 𝔩 τ = minpolyIdentity 𝔩 τ₀) ∧
  (∀ τ ∈ pNeEval g, τ ∈ closure (submoduleSubmodule 𝔩 τ₀) → τ ∈ submoduleSubmodule 𝔩 τ₀) ∧
  (∀ lieInProof_138, SubSubmoduleCondition lieInProof_138 τ₀ → (submoduleSubmodule 𝔩 τ₀ ⊆ submoduleSubmodule lieInProof_138 τ₀ ↔ submoduleInProof_2 𝔩 ⊓ normLeSingle τ₀ ≤ submoduleInProof_2 lieInProof_138) ∧
    (submoduleSubmodule 𝔩 τ₀ ⊆ submoduleSubmodule lieInProof_138 τ₀ → minpolyIdentity 𝔩 τ₀ ≤ minpolyIdentity lieInProof_138 τ₀ ∧ (minpolyIdentity lieInProof_138 τ₀ ≤ minpolyIdentity 𝔩 τ₀ → submoduleSubmodule 𝔩 τ₀ = submoduleSubmodule lieInProof_138 τ₀))) ∧
  ∀ (O : Set (Pt g)) (𝒳 : Set (Set (Pt g))), IsOpen O → τ₀ ∈ O → 𝒳.Finite →
    (∀ X ∈ 𝒳, ∃ lieInProof_138 τ', SubSubmoduleCondition lieInProof_138 τ' ∧ X = submoduleSubmodule lieInProof_138 τ') → O ∩ submoduleSubmodule 𝔩 τ₀ ⊆ ⋃₀ 𝒳 → ∃ X ∈ 𝒳, submoduleSubmodule 𝔩 τ₀ ⊆ X
def LieValuationPrimesCondition : Prop := ∀ g (𝔩 : Lie g) τ, (SubSubmoduleCondition 𝔩 τ → ∃ hPowBoundOneBound ≤ 𝔩, valuationPrimes hPowBoundOneBound τ ∧ submoduleSubmodule hPowBoundOneBound τ = submoduleSubmodule 𝔩 τ ∧ 𝔩 ≤ hPowBoundOneBound.normalizer) ∧
  (valuationPrimes 𝔩 τ → (∀ τ₁ ∈ submoduleSubmodule 𝔩 τ, valuationPrimes 𝔩 τ₁) ∧
    (∀ A ∈ 𝔩, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔩, ∃ B ∈ 𝔩, C = A * B - B * A}) ∧
    ∀ lieInProof_138 τ', SubSubmoduleCondition lieInProof_138 τ' → submoduleSubmodule 𝔩 τ ⊆ submoduleSubmodule lieInProof_138 τ' → 𝔩 ≤ lieInProof_138)
def LieSubmoduleSubmoduleCondition_3 : Prop := ∀ g (τ : Pt g), (∀ 𝔥 : Lie g, τ ∈ existsSurjectiveMapRingHom 𝔥 → ∃ lieInProof_140, IntegralIdentityLogCondition lieInProof_140 τ ∧ existsSurjectiveMapRingHom lieInProof_140 = existsSurjectiveMapRingHom 𝔥) ∧
  (∀ 𝔥 : Lie g, IntegralIdentityLogCondition 𝔥 τ → SubSubmoduleCondition 𝔥 τ ∧ existsSurjectiveMapRingHom 𝔥 = submoduleSubmodule 𝔥 τ ∧ (∀ τ', τ' ∈ existsSurjectiveMapRingHom 𝔥 ↔ SubSubmoduleCondition 𝔥 τ') ∧
    (∀ τ', τ' ∈ existsSurjectiveMapRingHom 𝔥 ↔ IntegralIdentityLogCondition 𝔥 τ') ∧ sd τ ≤ minpolyIdentity 𝔥 τ ∧ (minpolyIdentity 𝔥 τ ≤ sd τ → slice 𝔥 τ = slice (subDep τ) τ)) ∧
  (∀ 𝔩 : Lie g, SubSubmoduleCondition 𝔩 τ → ∃ 𝔥, IntegralIdentityLogCondition 𝔥 τ ∧ submoduleSubmodule 𝔩 τ ⊆ existsSurjectiveMapRingHom 𝔥 ∧ subDep τ ≤ 𝔥 ∧
    minpolyIdentity 𝔥 τ + Module.finrank ℂ ↥(slice 𝔩 τ ⊓ slice (subDep τ) τ) = sd τ + minpolyIdentity 𝔩 τ) ∧
  (τ ∈ pNeEval g → SubSubmoduleCondition ⊥ τ ∧ submoduleSubmodule ⊥ τ = {τ} ∧ ∃ 𝔰, IntegralIdentityLogCondition 𝔰 τ ∧ existsSurjectiveMapRingHom 𝔰 = pNeEval g ∧ minpolyIdentity 𝔰 τ = g * (g + 1) / 2)
def SymplecticGroupSubDepCondition : Prop := ∀ g, ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ 𝔩, ∃ lieInProof_138, numberFieldHeight α 𝔩 lieInProof_138) ∧
  (∀ τ ∈ pNeEval g, numberFieldHeight α (subDep τ) (subDep (castToBlocks α τ)) ∧ sd (castToBlocks α τ) = sd τ ∧ (FiniteDimensionalStarCondition τ → FiniteDimensionalStarCondition (castToBlocks α τ))) ∧
  ∀ 𝔩 lieInProof_138, numberFieldHeight α 𝔩 lieInProof_138 → Module.finrank ℚ lieInProof_138 = Module.finrank ℚ 𝔩 ∧
    (∀ γ : submoduleAddSubmonoid g, α = derivationInProof γ.1 → ∀ N, MatrixSubmoduleCondition (𝔩 : Set (matrixSymplecticGroup g ℚ)) N → MatrixSubmoduleCondition (lieInProof_138 : Set (matrixSymplecticGroup g ℚ)) N) ∧
    ∀ τ ∈ pNeEval g, (SubSubmoduleCondition 𝔩 τ → SubSubmoduleCondition lieInProof_138 (castToBlocks α τ)) ∧ (valuationPrimes 𝔩 τ → valuationPrimes lieInProof_138 (castToBlocks α τ)) ∧
      (IntegralIdentityLogCondition 𝔩 τ → IntegralIdentityLogCondition lieInProof_138 (castToBlocks α τ)) ∧ castToBlocks α '' submoduleSubmodule 𝔩 τ = submoduleSubmodule lieInProof_138 (castToBlocks α τ) ∧ minpolyIdentity lieInProof_138 (castToBlocks α τ) = minpolyIdentity 𝔩 τ
def LieCastCondition_2 : Prop := ∀ g (𝔩 : Lie g) N v τ₀, SubSubmoduleCondition 𝔩 τ₀ → AddSubmonoidFormIsHomogeneousData 𝔩 N v → ∀ τ ∈ pNeEval g,
  (DifferentiableOnIccCondition (v.map (Int.cast : ℤ → ℂ)) τ ↔ SubSubmoduleCondition 𝔩 τ)
def LieMatrixCondition : Prop := ∀ g (𝔩 : Lie g) τ (S : Matrix (Fin g) (Fin g) ℝ), SubSubmoduleCondition 𝔩 τ → aevalEqZero_2 S ∈ submoduleInProof_2 𝔩 →
  ∀ z : ℂ, τ + z • S.map ofReal ∈ pNeEval g → τ + z • S.map ofReal ∈ submoduleSubmodule 𝔩 τ
def LieClosureCondition : Prop := ∀ g (𝔥 : Lie g) τ, IntegralIdentityLogCondition 𝔥 τ → τ ∈ closure {x ∈ existsSurjectiveMapRingHom 𝔥 | FiniteDimensionalStarCondition x}
def CountableCondition : Prop := ∀ g, {τ : Pt g | FiniteDimensionalStarCondition τ}.Countable ∧ ∀ τ : Pt g, FiniteDimensionalStarCondition τ → sd τ = 0

end SiegelModularVarieties

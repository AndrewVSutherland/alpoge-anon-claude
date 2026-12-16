import P.MixedShimuraVarieties.MixedShimuraData.ArithX

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open Matrix Complex PureShimura Filter Topology SubmoduleFinAttributeCandData
open SiegelModularVarieties (Pt IdealIndRenameBindData)
open SiegelModularVarieties.F (isHomogeneousIdentity)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {n : ℕ} (D : Datum n) (μ₀ : MatrixMvPolynomialCondition n ℂ)
structure FrameAnalyticOnDetBijOnData (k : ℕ) (χ : MatrixMvPolynomialCondition n ℚ) (f : FrameMatrix D μ₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ μ, IsFrame D μ₀ μ B}
  wt : ∀ μ B, IsFrame D μ₀ μ B → ∀ g : FlipCondition (complexDimension D μ₀) ℂ, g.det ≠ 0 → f (Matrix.of B * g) * g.det ^ k = f B
  index : ∀ s ∈ grImpl D.L D.w ℂ 2, ∀ μ B, IsFrame D μ₀ μ B →
    f ((1 + ad D.L ℂ s)ᵀ * Matrix.of B) = OptimalSubvarieties.eeImpl (ofRealIdentity_3 ℂ χ ⬝ᵥ s) * f B
  matrixEqFinitePlace : ∀ μ B, IsFrame D μ₀ μ B → ∃ (C : ℝ) (N : ℕ), ∀ a, ArithmeticActionCondition_2 D μ₀ a →
    ‖f ((a.map ofReal)ᵀ * Matrix.of B)‖ ≤ C * (1 + ∑ i, ∑ j, |a i j|) ^ N
def castGtDet : Set (MatrixMvPolynomialCondition n ℂ → ℂ) := {F | ∃ (k : ℕ) (s : Finset (MatrixMvPolynomialCondition n ℚ)) (f : MatrixMvPolynomialCondition n ℚ → FrameMatrix D μ₀ → ℂ),
  (∀ χ ∈ s, FrameAnalyticOnDetBijOnData D μ₀ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
    ∀ μ B, IsFrame D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}
def e2 (ξ : MatrixMvPolynomialCondition n ℂ) : FlipCondition n ℂ := 1 + ad D.L ℂ ξ + (2 : ℂ)⁻¹ • ad D.L ℂ ξ ^ 2
def Datum.numberFieldEqOne : Datum n := { D with u := ⊥, low := fun x h => by simp [show x = 0 by simpa using h, grImpl] }
structure RankMatrixCondition {g : ℕ} (r : ℕ) (B : SubmoduleFinAttributeCandData g) (𝔲 : OptimalSubvarieties.Sub r) where
  ρ : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] SiegelModularVarieties.matrixSymplecticGroup (g + r) ℚ
  α : Matrix (Fin B.D.n) (Fin n) ℚ
  σ : MatrixMvPolynomialCondition n ℂ → B.P r
  subIsSymm : OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition 𝔲 ∧ ∀ A, A ∈ OptimalSubvarieties.detNeAlgebraMap g 𝔲 ↔ ∃ x ∈ D.u, A = ρ x
  colIdentity : ∀ x, OptimalSubvarieties.LowLieCondition (ρ x) ∧ α * ad D.L ℚ x = ad B.D.L ℚ (α *ᵥ x) * α ∧ ∀ y, ρ (ad D.L ℚ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x
  inj : α.rank = B.D.n ∧ (∀ x, ρ x = 0 → α *ᵥ x = 0 → x = 0) ∧ ρ D.w = -OptimalSubvarieties.submatrixIdentity_2 g r ∧
    ∀ x ∈ grImpl D.L D.w ℚ 0, α *ᵥ x = 0 → ∀ y ∈ grImpl D.L D.w ℚ 0, ad D.L ℚ x *ᵥ y = 0
  pt : ∀ μ (x : B.P r), (μ ∈ hermitianDomain D μ₀ ∧ x = σ μ) ↔ (x ∈ B.X r ∧ comapIdentity x.2 = I • (α.map (Rat.cast : ℚ → ℂ) *ᵥ μ) ∧
    OptimalSubvarieties.grImpl x.1 = (2 * I) • ∑ i, μ i • OptimalSubvarieties.toC (ρ (Pi.single i 1)))
  col : Set.BijOn (fun (v : Fin r → MatrixMvPolynomialCondition n ℚ) i => ∑ j, ρ (v j) (OptimalSubvarieties.e3Impl g r (.inl i)) (OptimalSubvarieties.e3Impl g r (.inr (.inr j))))
    {v | ∀ j, v j ∈ grImpl D.L D.w ℚ 1} Set.univ
  weierstrassPIdentity : ∀ s ∈ grImpl D.L D.w ℚ 2, (∀ i j, (2 * ρ s i j).den = 1) → ∀ i, (s i).den = 1
variable {D μ₀} {g r : ℕ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} (e : RankMatrixCondition D μ₀ r B 𝔲)
def RankMatrixCondition.lieSubalgebraLieSpan (U : CoeffConstantZeroCondition n) : B.L r := (LieSubalgebra.lieSpan ℚ _ (e.ρ '' U),
  Submodule.span ℚ {z | ∃ x ∈ U, ∃ a, B.ρ a = OptimalSubvarieties.coeffMembership (e.ρ x) ∧ z = AdelicGaloisAction.degreeOfEqMinpoly B.e a (e.α *ᵥ x)})
def RankMatrixCondition.SubgroupSubMembershipCondition (M : ℕ) (Γ : Subgroup (memPts n)) : Prop := DimCondition D μ₀ Γ ∧
  (∀ γ ∈ Γ, ∃ β ∈ OptimalSubvarieties.subgroupInProof_5 g r M, ∃ δ ∈ B.D.subMembership M, e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α ∧
    ∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * SiegelModularVarieties.derivationInProof β.1 = SiegelModularVarieties.derivationInProof β.1 * e.ρ x) ∧
  ∀ μ ∈ hermitianDomain D μ₀, ∀ μ' ∈ hermitianDomain D μ₀, (e.σ μ' ∈ fixedFieldMemIcc M {e.σ μ} ↔ Eqv D.numberFieldEqOne Γ μ μ') ∧
    (e.σ μ' ∈ fixedFieldMemIcc M (submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲, ⊥) (e.σ μ)) ↔ Eqv D Γ μ μ')
end
def ValuationSubringIsTranscendenc (Q : ∀ (n : ℕ), Datum n → MatrixMvPolynomialCondition n ℂ → Prop) : Prop := ∀ n D μ₀, μ₀ ∈ pts D → Q n D μ₀
def MvPolynomialSubringCondition_3 (Q : ∀ (n : ℕ) (D : Datum n) (μ₀ : MatrixMvPolynomialCondition n ℂ) (g r : ℕ) (B : SubmoduleFinAttributeCandData g) (𝔲 : OptimalSubvarieties.Sub r), RankMatrixCondition D μ₀ r B 𝔲 → Prop) : Prop :=
  ValuationSubringIsTranscendenc fun n D μ₀ => ∀ g r B 𝔲 e, Q n D μ₀ g r B 𝔲 e
def IsTranscendenceBasisSubringCondition (Q : ∀ (n : ℕ) (D : Datum n) (_ : MatrixMvPolynomialCondition n ℂ) (κ : Type) [Fintype κ], (MatrixMvPolynomialCondition n ℂ → κ → ℂ) → Subgroup (memPts n) → Prop) : Prop :=
  SubringBaseCondition_4 fun _ r M 𝔲 B κ _ θ => ∀ n D μ₀ (e : RankMatrixCondition D μ₀ r B 𝔲) Γ, μ₀ ∈ pts D → e.SubgroupSubMembershipCondition M Γ → Q n D μ₀ κ (fun μ => θ (e.σ μ)) Γ
def SubmoduleAnalyticOnNhdCondition : Prop := ∀ n (D : Datum n) J₀, SubRelCondition D J₀ → ∃ (D' : Dt) (α : Matrix (Fin D'.n) (Fin n) ℚ), α.rank = D'.n ∧
  (∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) ∧ (∀ x ∈ grImpl D.L D.w ℚ 0, α *ᵥ x = 0 ↔ ∀ y ∈ grImpl D.L D.w ℚ 0, ad D.L ℚ x *ᵥ y = 0) ∧
  D'.y₀ = matrixInProof_4 α *ᵥ J₀ ∧ Set.BijOn (matrixInProof_4 α).mulVec (connectedComponentIn {J | SubRelCondition D J} J₀) D'.X ∧
  ∀ J ∈ connectedComponentIn {J | SubRelCondition D J} J₀, ∀ z ∈ grImpl D.L D.w ℚ 0, α *ᵥ z = 0 → isAdicCompleteIdeal z ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ (J - J₀) = 0
def MinpolyIdentityFinrankCondition : Prop := ValuationSubringIsTranscendenc fun _ D μ₀ => ∃ g r, ∃ (B : SubmoduleFinAttributeCandData g), ∃ 𝔲, Nonempty (RankMatrixCondition D μ₀ r B 𝔲)
def IsAlgClosedDenCondition : Prop := MvPolynomialSubringCondition_3 fun _ D μ₀ g _ _ 𝔲 e => minpolyIdentity (e.lieSubalgebraLieSpan ⊤) (e.σ μ₀) = complexDimension D μ₀ ∧ Module.finrank ℚ 𝔲 = Module.finrank ℚ D.u ∧
  (∀ U : CoeffConstantZeroCondition _, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → ∀ μ ∈ existsSurjectiveMapRingHom D μ₀ U, IntegralIdentityLogCondition (e.lieSubalgebraLieSpan U) (e.σ μ) ∧
    (D.u ≤ U → OptimalSubvarieties.detNeAlgebraMap g 𝔲 ≤ (e.lieSubalgebraLieSpan U).1) ∧ submoduleSubmodule (e.lieSubalgebraLieSpan U) (e.σ μ) = e.σ '' existsSurjectiveMapRingHom D μ₀ U) ∧
  ∀ l, ∀ μ ∈ hermitianDomain D μ₀, IntegralIdentityLogCondition l (e.σ μ) → OptimalSubvarieties.detNeAlgebraMap g 𝔲 ≤ l.1 → ∃ U : CoeffConstantZeroCondition _, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U ∧
    existsSurjectiveMapRingHom D μ₀ U = {μ' ∈ hermitianDomain D μ₀ | e.σ μ' ∈ submoduleSubmodule l (e.σ μ)}
def RangeAdjoinCondition : Prop := ValuationSubringIsTranscendenc fun n D μ₀ => ∃ (B₀ A : Matrix (Fin n) (Fin (complexDimension D μ₀)) ℂ) (Ω : Set (MatrixMvPolynomialCondition (complexDimension D μ₀) ℂ)) (Φ : MatrixMvPolynomialCondition (complexDimension D μ₀) ℂ → MatrixMvPolynomialCondition n ℂ),
  IsOpen Ω ∧ Convex ℝ Ω ∧ Set.BijOn Φ Ω (hermitianDomain D μ₀) ∧ AnalyticOnNhd ℝ Φ Ω ∧ Φ 0 = μ₀ ∧ ad D.L ℂ μ₀ * A = -A ∧ Aᵀ * B₀ = 1 ∧
  (∀ w ∈ Ω, IsFrame D μ₀ (Φ w) ((e2 D (-(A *ᵥ w)))ᵀ * B₀ :)) ∧ ∀ μ μ' F, IsFrame D μ₀ μ F → IsFrame D μ₀ μ' F → μ = μ'
def SubfieldCountableCondition : Prop := ValuationSubringIsTranscendenc fun n D μ₀ => (∀ a b, ArithmeticActionCondition_2 D μ₀ a → ArithmeticActionCondition_2 D μ₀ b → ArithmeticActionCondition_2 D μ₀ (a * b) ∧ ArithmeticActionCondition_2 D μ₀ a⁻¹) ∧
  (∀ μ ∈ hermitianDomain D μ₀, (∀ s ∈ grImpl D.L D.w ℂ 2, (1 + ad D.L ℂ s) *ᵥ μ ∈ hermitianDomain D μ₀) ∧
    (∃ a s, ArithmeticActionCondition_2 D μ₀ a ∧ s ∈ grImpl D.L D.w ℂ 2 ∧ μ = (a.map ofReal * (1 + ad D.L ℂ s)) *ᵥ μ₀) ∧
    ∃ (C : ℝ) (N : ℕ), ∀ a, ArithmeticActionCondition_2 D μ₀ a → ∀ i j, |a i j| + |a⁻¹ i j| ≤ C * (1 + ‖a.map ofReal *ᵥ μ‖) ^ N) ∧
  ∀ Γ Γ', DimCondition D μ₀ Γ → DimCondition D μ₀ Γ' → ∃ Λ ≤ Γ ⊓ Γ', DimCondition D μ₀ Λ ∧
    ∀ γ : memPts n, ArithmeticActionCondition_2 D μ₀ (γ.1.map Int.cast) → ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ
def ClosedFormsCondition : Prop := ValuationSubringIsTranscendenc fun _ D μ₀ => ∀ Γ, DimCondition D μ₀ Γ →
  (∀ W, SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (forms D μ₀ Γ) W ↔ SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (castGtDet D μ₀) W ∧ OptimalSubvarieties.isGaloisLeFinrank (Eqv D Γ) W = W) ∧
  ∀ μ ∈ hermitianDomain D μ₀, ∀ T ⊆ hermitianDomain D μ₀, T.Finite → μ ∉ OptimalSubvarieties.isGaloisLeFinrank (Eqv D Γ) T → ∃ F ∈ forms D μ₀ Γ, F μ ≠ 0 ∧ ∀ t ∈ T, F t = 0
def AddSubgroupMatrixCondition : Prop := MvPolynomialSubringCondition_3 fun _ _ _ _ _ _ _ e => SiegelModularVarieties.PrimesPminLogPminData fun M => ∃ Γ, e.SubgroupSubMembershipCondition M Γ
def AddSubgroupMatrixCondition_3 : Prop := IsTranscendenceBasisSubringCondition fun _ D μ₀ _ _ Θ _ => ∀ W, SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (isHomogeneousIdentity Θ) W → SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (castGtDet D μ₀) W
def AddSubgroupMatrixCondition_2 : Prop := ∀ (G : MonodromyFramework.MatrixMvPolynomialMatrixZeroLocus) (m : Type) [Fintype m] (U : MonodromyFramework.IooCarrierCondition G m) P (Λ : Subgroup (MonodromyFramework.submoduleAddSubmonoid G)) (φ : MonodromyFramework.submoduleInProof_9 G → ℂ), MonodromyFramework.IsPrimeMvPolynomialCondition_2 U P →
  IsPreconnected U.Ω → Λ ≤ U.Γ → (Λ.subgroupOf U.Γ).FiniteIndex → AnalyticOnNhd ℂ φ U.Ω →
  (∀ γ ∈ Λ, ∀ v ∈ U.Ω, φ (MonodromyFramework.submoduleInProof_13 γ v) = φ v) → MonodromyFramework.lamInProof U φ →
    ∃ U' : MonodromyFramework.IooCarrierCondition G (Option m), U'.Γ = Λ ∧ U'.Ω = U.Ω ∧ (U'.x = fun v o => o.elim (φ v) (U.x v)) ∧ ∃ P', MonodromyFramework.IsPrimeMvPolynomialCondition_2 U' P'
def InfinitePlaceClosedCondition : Prop := IsTranscendenceBasisSubringCondition fun _ D μ₀ _ _ Θ Γ => ∀ W, SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (forms D μ₀ Γ) W → SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (isHomogeneousIdentity Θ) W
def ClosedConditionFormsCondition : Prop := ValuationSubringIsTranscendenc fun _ D μ₀ => ∀ Γ S, DimCondition D μ₀ Γ → Special D μ₀ Γ S → SiegelModularVarieties.F.Subvariety (hermitianDomain D μ₀) (forms D μ₀ Γ) S
def SubmoduleMatrixBinaryPolynomial : Prop := SubringBaseCondition → BaseVarSubMembershipCondition → LieMinpolyIdentityCondition → InfinitePlaceSubmoduleCondition → MinpolyIdentityFinrankCondition → IsAlgClosedDenCondition → SubfieldCountableCondition → ClosedFormsCondition → AddSubgroupMatrixCondition → AddSubgroupMatrixCondition_3 → InfinitePlaceClosedCondition → ClosedConditionFormsCondition → (∀ S, IsAlgebraicSpecCondition S) → BallConditionCondition
end MixedShimura

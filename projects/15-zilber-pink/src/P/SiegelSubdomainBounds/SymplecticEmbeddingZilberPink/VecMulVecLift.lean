import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.IsForm
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.Quantitative
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.DifferentiableOnVanishingIdeal

set_option autoImplicit false
noncomputable section
namespace SubdomainZilberPink.artinLSeries
open Matrix Complex SiegelModularVarieties
open SubdomainZilberPink.ColIdentityBallData (singleIdentity_8 coneImpl valuationStrictBound RelEvalCondition OfRealSingleIdentityCondition ArithmeticActionOrderOfCondition ZilberPinkHolds)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {m g : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ}

abbrev subalgebraInProof_3 (m : ℕ) (R : Type) := Matrix (Fin m) (Fin m) R
structure CardSubMembershipCondition (Q : subalgebraInProof_3 m ℤ) (g : ℕ) where
  c : Fin m → matrixSymplecticGroup g ℚ
  sp : ∀ i, SubringIsHomogeneousOneData (c i)
  cl : ∀ i j, c i * c j + c j * c i = (-2 * Q i j : ℚ) • 1
  pos : 0 < g
  sig : ArithmeticActionOrderOfCondition Q
section
variable (R : Type) [Field R] (K : CardSubMembershipCondition Q g)
def atTopElim (Q : subalgebraInProof_3 m ℤ) : subalgebraInProof_3 m R := Q.map (Int.cast : ℤ → R)
def LinearCombinationCastCondition {R : Type} [Field R] (Q : subalgebraInProof_3 m ℤ) (A : subalgebraInProof_3 m R) : Prop := Aᵀ * atTopElim R Q + atTopElim R Q * A = 0
def CardSubMembershipCondition.comapIffValuation : (Fin m → R) →ₗ[R] matrixSymplecticGroup g R := Fintype.linearCombination R fun i => (K.c i).map (Rat.cast : ℚ → R)
def CardSubMembershipCondition.matrixZMod (A : subalgebraInProof_3 m R) : matrixSymplecticGroup g R := (-4 : R)⁻¹ • ∑ j, K.comapIffValuation R ((A * (atTopElim R Q)⁻¹)ᵀ j) * K.comapIffValuation R (Pi.single j 1)
def CardSubMembershipCondition.prodMemF : Lie g := LieSubalgebra.lieSpan ℚ _ {Y | ∃ A, LinearCombinationCastCondition Q A ∧ Y = K.matrixZMod ℚ A}
def CardSubMembershipCondition.padicAlgCl_2 (z : Fin m → ℂ) : matrixSymplecticGroup g ℝ :=
  (-2 / (singleIdentity_8 Q z (star z)).re) • (K.comapIffValuation ℝ (fun i => (z i).re) * K.comapIffValuation ℝ fun i => (z i).im)
def CardSubMembershipCondition.lo (z : Fin m → ℂ) : Pt g := (K.comapIffValuation ℂ z).toBlocks₂₁
def CardSubMembershipCondition.flipCondition (z : Fin m → ℂ) : Pt g := (K.comapIffValuation ℂ z).toBlocks₁₁ * (K.lo z)⁻¹
def CardSubMembershipCondition.ElimInrCondition_2 : Set (Fin m → ℂ) := {z ∈ coneImpl Q | ∃ τ ∈ pNeEval g, ofRealIdentity τ = K.padicAlgCl_2 z}
def CardSubMembershipCondition.Lift (x : matrixSymplecticGroup g ℚ) (h : subalgebraInProof_3 m ℤ) (ε : ℚ) : Prop :=
  ∀ v, x * K.comapIffValuation ℚ v = ε • K.comapIffValuation ℚ (atTopElim ℚ h *ᵥ v) * x
def CardSubMembershipCondition.mvPowerSeries_2 (σ : Pt g → Fin m → ℂ) : Prop := (∀ i, SubdomainZilberPink.OpensDifferentiableAtToMulData (pNeEval g) fun τ => σ τ i) ∧
  ∀ z ∈ K.ElimInrCondition_2, ∃ t : ℂ, t ≠ 0 ∧ σ (K.flipCondition z) = t • z
def CardSubMembershipCondition.aaImpl (σ : Pt g → Fin m → ℂ) (G : Subgroup (GL (Fin m) ℤ)) (γ : G) (τ : Pt g) : Pt g := K.flipCondition (valuationStrictBound γ.1 (σ τ))
def CardSubMembershipCondition.jjImpl (σ : Pt g → Fin m → ℂ) (G : Subgroup (GL (Fin m) ℤ)) (γ : G) (τ : Pt g) : ℂ :=
  (K.lo (valuationStrictBound γ.1 (σ τ))).det / (K.lo (σ τ)).det
end

def CharZeroFamCondition : Prop := ∀ m g (Q : subalgebraInProof_3 m ℤ) (K : CardSubMembershipCondition Q g), Q.IsSymm ∧ Q.det ≠ 0 ∧ (∀ (R : Type) [Field R] [CharZero R],
    Function.Injective (K.comapIffValuation R) ∧ (∀ v, SubringIsHomogeneousOneData (K.comapIffValuation R v) ∧ ∀ w,
      K.comapIffValuation R v * K.comapIffValuation R w + K.comapIffValuation R w * K.comapIffValuation R v = (-2 * v ⬝ᵥ atTopElim R Q *ᵥ w) • 1 ∧
      (K.comapIffValuation R v * K.comapIffValuation R w).trace = -2 * g * v ⬝ᵥ atTopElim R Q *ᵥ w ∧ LinearCombinationCastCondition Q ((vecMulVec v w - vecMulVec w v) * atTopElim R Q) ∧
      K.comapIffValuation R v * K.comapIffValuation R w - K.comapIffValuation R w * K.comapIffValuation R v = (-4 : R) • K.matrixZMod R ((vecMulVec v w - vecMulVec w v) * atTopElim R Q)) ∧
    IsLinearMap R (K.matrixZMod R) ∧ ∀ A, LinearCombinationCastCondition Q A → SubringIsHomogeneousOneData (K.matrixZMod R A) ∧
      (∀ v, K.matrixZMod R A * K.comapIffValuation R v - K.comapIffValuation R v * K.matrixZMod R A = K.comapIffValuation R (A *ᵥ v)) ∧
      K.matrixZMod R A ∈ Submodule.span R {Y | ∃ v w, Y = K.comapIffValuation R v * K.comapIffValuation R w - K.comapIffValuation R w * K.comapIffValuation R v} ∧
      ∀ B, LinearCombinationCastCondition Q B → LinearCombinationCastCondition Q (A * B - B * A) ∧
        K.matrixZMod R (A * B - B * A) = K.matrixZMod R A * K.matrixZMod R B - K.matrixZMod R B * K.matrixZMod R A) ∧
  (∀ Y, Y ∈ K.prodMemF ↔ ∃ A, LinearCombinationCastCondition Q A ∧ Y = K.matrixZMod ℚ A) ∧ (∀ Y, Y ∈ submoduleInProof_2 K.prodMemF ↔ ∃ A, LinearCombinationCastCondition Q A ∧ Y = K.matrixZMod ℝ A) ∧
  ∀ (𝔨 : LieSubalgebra ℚ (subalgebraInProof_3 m ℚ)) (𝔩 : Lie g), (∀ A, LinearCombinationCastCondition Q A → (A ∈ 𝔨 ↔ K.matrixZMod ℚ A ∈ 𝔩)) → ∀ A : subalgebraInProof_3 m ℝ, LinearCombinationCastCondition Q A →
    (A ∈ Submodule.span ℝ ((fun A : subalgebraInProof_3 m ℚ => A.map (Rat.cast : ℚ → ℝ)) '' (𝔨 : Set (subalgebraInProof_3 m ℚ))) ↔ K.matrixZMod ℝ A ∈ submoduleInProof_2 𝔩)
def CardValuationCondition : Prop := ∀ n (Q : subalgebraInProof_3 (n + 2) ℤ), ArithmeticActionOrderOfCondition Q → ∀ z₀ ∈ coneImpl Q, ∃ (g : ℕ) (K : CardSubMembershipCondition Q g),
  ∃ z₁ ∈ connectedComponentIn (coneImpl Q) z₀, ∃ τ ∈ pNeEval g, ofRealIdentity τ = K.padicAlgCl_2 z₁ ∧ minpolyIdentity K.prodMemF τ = n
def AnalyticOnNhdMapsToCondition : Prop := ∀ m g (Q : subalgebraInProof_3 m ℤ) (K : CardSubMembershipCondition Q g),
  (∀ z ∈ coneImpl Q, K.padicAlgCl_2 z * K.padicAlgCl_2 z = -1 ∧ SubringIsHomogeneousOneData (K.padicAlgCl_2 z) ∧ (∀ t : ℂ, t ≠ 0 → t • z ∈ coneImpl Q ∧ K.padicAlgCl_2 (t • z) = K.padicAlgCl_2 z) ∧
    ∃ A, LinearCombinationCastCondition Q A ∧ K.padicAlgCl_2 z = (2 : ℝ) • K.matrixZMod ℝ A ∧ (∀ B, OfRealSingleIdentityCondition Q z B ↔ B = A) ∧
      ∀ v, K.padicAlgCl_2 z * K.comapIffValuation ℝ v * K.padicAlgCl_2 z = -K.comapIffValuation ℝ (v + (2 : ℝ) • A *ᵥ A *ᵥ v)) ∧
  (∀ z ∈ K.ElimInrCondition_2, K.flipCondition z ∈ pNeEval g ∧ ofRealIdentity (K.flipCondition z) = K.padicAlgCl_2 z ∧ (K.lo z).det ≠ 0 ∧
    2 ^ g * (‖(K.lo z).det‖ * ((K.flipCondition z).map im).det) ^ 2 = (-(singleIdentity_8 Q z (star z)).re) ^ g ∧
    ∀ (δ : submoduleAddSubmonoid g) (h : GL (Fin m) ℤ), K.Lift (derivationInProof δ.1) h.1 1 → valuationStrictBound h z ∈ K.ElimInrCondition_2 ∧ K.flipCondition (valuationStrictBound h z) = arithmeticActionImpl δ.1 (K.flipCondition z) ∧
      (K.lo (valuationStrictBound h z)).det = (den δ.1 (K.flipCondition z)).det ^ 2 * (K.lo z).det) ∧ ∃ σ, K.mvPowerSeries_2 σ
def ValAlgCondition : Prop := ∀ m g (Q : subalgebraInProof_3 m ℤ) (K : CardSubMembershipCondition Q g), ∃ C : ℝ, ∀ z ∈ coneImpl Q, singleIdentity_8 Q z (star z) = -1 →
  1 + ((K.padicAlgCl_2 z)ᵀ * K.padicAlgCl_2 z).trace ≤ C * ‖z‖ ^ 4 ∧ ‖z‖ ^ 2 ≤ C * (1 + ((K.padicAlgCl_2 z)ᵀ * K.padicAlgCl_2 z).trace)
def SubalgebraConnectedComponentIn : Prop := ∀ m g (Q : subalgebraInProof_3 m ℤ) (K : CardSubMembershipCondition Q g), K.flipCondition '' K.ElimInrCondition_2 = existsSurjectiveMapRingHom K.prodMemF ∧
  ∀ z ∈ K.ElimInrCondition_2, connectedComponentIn (coneImpl Q) z = K.ElimInrCondition_2
def InlPolynomialCondition : Prop := ∀ m g (Q : subalgebraInProof_3 m ℤ) (K : CardSubMembershipCondition Q g) (h : GL (Fin m) ℤ), h.1ᵀ * Q * h.1 = Q →
  ∃ (x : matrixSymplecticGroup g ℚ) (ε ν : ℚ), ν ≠ 0 ∧ xᵀ * J (Fin g) ℚ * x = ν • J (Fin g) ℚ ∧ (ε = 1 ∨ ε = -1) ∧ K.Lift x h.1 ε ∧
    (∀ z, K.padicAlgCl_2 (valuationStrictBound h z) = toR x * K.padicAlgCl_2 z * (toR x)⁻¹) ∧ ∃ φ : K.prodMemF ≃ₗ⁅ℚ⁆ K.prodMemF, ∀ A, (φ A).1 = x * A.1 * x⁻¹
def LieFinrankCondition : Prop := ∀ m g (Q : subalgebraInProof_3 m ℤ) (K : CardSubMembershipCondition Q g), K.ElimInrCondition_2.Nonempty → ∃ F : Finset (GL (Fin m) ℤ), ∀ h, RelEvalCondition Q K.ElimInrCondition_2 h →
  ∃ h' ∈ F, RelEvalCondition Q K.ElimInrCondition_2 h' ∧ ∃ δ : submoduleAddSubmonoid g, K.Lift (derivationInProof δ.1) (h * h'⁻¹).1 1
def SubmoduleNontrivialCondition : Prop := ∀ m g (Q : subalgebraInProof_3 m ℤ) (K : CardSubMembershipCondition Q g) (N : ℕ), 0 < N → ∀ z ∈ K.ElimInrCondition_2, ∃ N' : ℕ, 0 < N' ∧ ∀ δ : submoduleAddSubmonoid g,
  CoreCondition N' δ.1 1 → arithmeticActionImpl δ.1 (K.flipCondition z) ∈ K.flipCondition '' K.ElimInrCondition_2 → ∃ h : GL (Fin m) ℤ, RelEvalCondition Q K.ElimInrCondition_2 h ∧
    (∀ i j, (N : ℤ) ∣ (h.1 - 1) i j) ∧ K.Lift (derivationInProof δ.1) h.1 1
def SubringCharZeroCondition_4 : Prop := ∀ m g (Q : subalgebraInProof_3 m ℤ) (K : CardSubMembershipCondition Q g) G, ColIdentityBallData.ToBlocksCondition Q K.ElimInrCondition_2 G → ∀ z ∈ K.ElimInrCondition_2,
  ∃ (G₀ : Subgroup G) (N : ℕ), G₀.Normal ∧ G₀.FiniteIndex ∧ 0 < N ∧ (∀ γ ∈ G₀, ∃ δ : submoduleAddSubmonoid g, K.Lift (derivationInProof δ.1) γ.1.1 1) ∧
    ∀ δ : submoduleAddSubmonoid g, CoreCondition N δ.1 1 → arithmeticActionImpl δ.1 (K.flipCondition z) ∈ K.flipCondition '' K.ElimInrCondition_2 → ∃ γ ∈ G₀, K.Lift (derivationInProof δ.1) γ.1.1 1
def SubmoduleFilterCondition : Prop := ∀ m g (Q : subalgebraInProof_3 m ℤ) (K : CardSubMembershipCondition Q g) G σ, ColIdentityBallData.ToBlocksCondition Q K.ElimInrCondition_2 G → K.ElimInrCondition_2.Nonempty → K.mvPowerSeries_2 σ →
  BaseRedAlgebraMapOnFunData K.prodMemF (K.aaImpl σ G) (K.jjImpl σ G) 2
def CharZeroIsAlgClosedCondition_3 : Prop := ∀ m g (Q : subalgebraInProof_3 m ℤ) (K : CardSubMembershipCondition Q g) (G : Subgroup (GL (Fin m) ℤ)) σ (Λ : Subgroup G) (n : ℕ), (∀ γ ∈ G, RelEvalCondition Q K.ElimInrCondition_2 γ) → K.mvPowerSeries_2 σ →
  ZilberPinkHolds (existsSurjectiveMapRingHom K.prodMemF) (SubdomainZilberPink.formsImpl K.prodMemF (K.aaImpl σ G) (K.jjImpl σ G) 2 Λ) (SubdomainZilberPink.ArithmeticActionCondition K.prodMemF (K.aaImpl σ G) Λ)
    (fun τ τ' => ∃ γ ∈ Λ, τ' = K.aaImpl σ G γ τ) n →
  ZilberPinkHolds K.ElimInrCondition_2 (ColIdentityBallData.formsImpl Q K.ElimInrCondition_2 (Λ.map G.subtype)) (ColIdentityBallData.ArithmeticActionCondition Q K.ElimInrCondition_2 (Λ.map G.subtype)) (ColIdentityBallData.Eqv (Λ.map G.subtype)) n
def ValuationSubringMvPolynomial_6 : Prop := ∀ (A B : Type) (X : Set A) (Y : Set B) (φ : A → B) 𝓕 𝓖 (S : Set A → Prop) (T : Set B → Prop)
  (R : A → A → Prop) (R' : B → B → Prop) (n : ℕ), φ '' X = Y →
  (∀ f ∈ 𝓕, ∃ f' ∈ 𝓖, ∀ p ∈ X, f p = 0 ↔ f' (φ p) = 0) → (∀ f' ∈ 𝓖, ∃ f ∈ 𝓕, ∀ p ∈ X, f p = 0 ↔ f' (φ p) = 0) →
  (∀ W, S W ↔ ∃ W', T W' ∧ W = X ∩ φ ⁻¹' W') → (∀ p ∈ X, ∀ q, R p q ↔ q ∈ X ∧ R' (φ p) (φ q)) →
  ZilberPinkHolds Y 𝓖 T R' n → ZilberPinkHolds X 𝓕 S R n

end SubdomainZilberPink.artinLSeries

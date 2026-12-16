import P.MixedShimuraVarieties.JacobiForms.IsSymmDifferentiableOn

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.JacobiForms
open Matrix Complex SiegelModularVarieties MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {n : ℕ}

def comapIffValuation {R ι : Type} [Zero R] (n : ℕ) (v : ι → R) : Matrix ι (Fin (n + 1)) R := Matrix.of fun i => Fin.cons (v i) 0
def logLeNatAbs (y : Fin n → ℂ) : Pt (n + 1) := diagonal (Fin.cons 0 fun j => log (y j) / (Real.pi * I))
def mvPolynomialPolynomial_3 (p : aevalIdentityFromCols g n) : Pt (g + (n + 1)) :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks p.1 (comapIffValuation n p.2.1) (comapIffValuation n p.2.1)ᵀ (logLeNatAbs p.2.2))
def subInProof_14 (n : ℕ) : Sub (n + 1) := Submodule.span ℚ {single 0 0 1}
def existsMvPolynomialIdeal (𝔥 : Lie g) (B : Submodule ℚ (idealMvPowerSeries_2 g → ℚ)) (v₀ : idealMvPowerSeries_2 g → ℚ) (L : Submodule ℚ (Fin n → ℚ)) (w₀ : Fin n → ℚ) :
    Set (aevalIdentityFromCols g n) := {p | p.1 ∈ existsSurjectiveMapRingHom 𝔥 ∧
      (∃ v ∈ submoduleInProof_88 ℝ (B : Set (idealMvPowerSeries_2 g → ℚ)), p.2.1 = mapsToIdentity p.1 fun i => (v₀ i : ℝ) + v i) ∧
      ∃ w ∈ submoduleInProof_88 ℂ (L : Set (Fin n → ℚ)), p.2.2 = fun j => eeImpl ((w₀ j : ℂ) + w j)}
def ValuationConditionAevalIdentity : Prop := ∀ g n M c 𝒯, ValuationCondition g M c 𝒯 → ∀ D : distLeAdd g (n + 1) M (subInProof_14 n),
  (∀ S', (S' ⊆ up (detEqUniv g (n + 1)) D.θ mvPolynomialPolynomial_3 (aevalIdentity_23 g n) ∧ D.subMembershipSubalgebra S') ↔ ∃ 𝔥 B v₀ L w₀, (existsSurjectiveMapRingHom 𝔥).Nonempty ∧
    (∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B) ∧ S' = up (detEqUniv g (n + 1)) D.θ mvPolynomialPolynomial_3 (existsMvPolynomialIdeal 𝔥 B v₀ L w₀)) ∧
  ∃ 𝔥 T, IntegralIdentityLogCondition 𝔥 T ∧ detNeAlgebraMap g (subInProof_14 n) ≤ 𝔥 ∧ up (detEqUniv g (n + 1)) D.θ mvPolynomialPolynomial_3 (aevalIdentity_23 g n) = fixedFieldMemIcc (subgroupInProof_5 g (n + 1) M) (submoduleSubmodule 𝔥 T) ∧
    minpolyIdentity 𝔥 T = g * (g + 1) / 2 + g + n + 1
def inrFIff (τ : Pt g) (v : idealMvPowerSeries_2 g → ℝ) : ℂ := (fun j => (v (.inr j) : ℂ)) ⬝ᵥ mapsToIdentity τ v
def fIff (m : ℕ) (f : Pt g → (Fin g → ℂ) → ℂ) (τ : Pt g) (v : idealMvPowerSeries_2 g → ℝ) : ℂ := f τ (mapsToIdentity τ v) * eeImpl (-(m * inrFIff τ v))
def ArithmeticActionToRCondition (Γ : Subgroup (submoduleAddSubmonoid g)) (k m : ℕ) (u : Pt g → (idealMvPowerSeries_2 g → ℝ) → ℂ) : Prop :=
  (∀ γ ∈ Γ, ∀ τ ∈ pNeEval g, ∀ v, u (arithmeticActionImpl γ.1 τ) (toR (derivationInProof γ.1) *ᵥ v) = (den γ.1 τ).det ^ k * u τ v) ∧
  (∀ τ ∈ pNeEval g, ∀ v, ∀ l : idealMvPowerSeries_2 g → ℤ, u τ (v + fun i => (l i : ℝ)) =
    eeImpl (m * ((fun i => (l i : ℝ)) ⬝ᵥ J (Fin g) ℝ *ᵥ v : ℝ)) * u τ v) ∧
  ∀ (γ : submoduleAddSubmonoid g) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ pNeEval g,
    (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ∀ v, ‖u (arithmeticActionImpl γ.1 τ) v‖ ≤ C * ‖(den γ.1 τ).det‖ ^ k
def SurjectiveDenSubgroupCondition : Prop := ∀ g, (∀ τ ∈ pNeEval g, Function.Surjective (mapsToIdentity τ) ∧ ∀ (γ : submoduleAddSubmonoid g) v,
    denSubgroup γ.1 τ (mapsToIdentity τ v) = mapsToIdentity (arithmeticActionImpl γ.1 τ) (toR (derivationInProof γ.1) *ᵥ v)) ∧
  ∀ (Γ : Subgroup (submoduleAddSubmonoid g)) k m f, SubgroupDifferentiableOnMatrixFrom Γ k m f ↔
    DifferentiableOn ℂ (fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => f (Matrix.of p.1) p.2)
      {p | Matrix.of p.1 ∈ pNeEval g} ∧ ArithmeticActionToRCondition Γ k m (fIff m f)

theorem mulEqSingle {R ι : Type} [CommRing R] [Fintype ι] (p q : ι → R) :
    (comapIffValuation n q)ᵀ * comapIffValuation n p = (q ⬝ᵥ p) • single 0 0 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [comapIffValuation, Matrix.mul_apply, dotProduct, Matrix.single_apply, (Fin.succ_ne_zero _).symm]
theorem mulIdentity_174 {R ι κ : Type} [CommRing R] [Fintype ι] (A : Matrix κ ι R) (p : ι → R) : A * comapIffValuation n p = comapIffValuation n (A *ᵥ p) := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [comapIffValuation, Matrix.mul_apply, Matrix.mulVec, dotProduct]
theorem addIdentity_178 {R ι : Type} [AddZeroClass R] (p q : ι → R) : comapIffValuation n (p + q) = comapIffValuation n p + comapIffValuation n q := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [comapIffValuation]
theorem inrFIffSingleGt {R S ι : Type} [Zero R] [Zero S] (f : R → S) (h : f 0 = 0) (p : ι → R) :
    (comapIffValuation n p).map f = comapIffValuation n fun i => f (p i) := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [comapIffValuation, h]
theorem inrFIffIdentity (τ : Pt g) (v : idealMvPowerSeries_2 g → ℝ) (y : Fin n → ℂ) :
    mvPolynomialPolynomial_3 (τ, mapsToIdentity τ v, y) = mvPolynomialEqAeval τ (comapIffValuation n v) (logLeNatAbs y + inrFIff τ v • single 0 0 1) := by
  have a : matrixInProof_36 τ * matrixInProof_12 (comapIffValuation n v) = comapIffValuation n (mapsToIdentity τ v) := by rw [matrixInProof_12, inrFIffSingleGt _ ofReal_zero, mulIdentity_174]; rfl
  have b : matrixInProof_12 (comapIffValuation n v).toRows₂ = comapIffValuation n fun j => (v (.inr j) : ℂ) := inrFIffSingleGt _ ofReal_zero fun j => v (.inr j)
  rw [mvPolynomialEqAeval, a, b, mulEqSingle, mulEqSingle, dotProduct_comm (mapsToIdentity τ v), mvPolynomialPolynomial_3, inrFIff]
  congr 2
  module

end OptimalSubvarieties.JacobiForms

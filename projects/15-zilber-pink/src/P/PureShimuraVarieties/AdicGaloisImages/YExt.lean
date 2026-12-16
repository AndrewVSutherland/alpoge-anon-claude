import P.PureShimuraVarieties.LieLattices.LieLattice
import P.SiegelModularVarieties.NoetherianClosedSets.BinaryPolynomial

set_option autoImplicit false
noncomputable section
namespace PureShimura
open Matrix Complex MvPolynomial
open SiegelModularVarieties (IdealIndRenameBindData PrimesPminLogPminData MvPolynomialMetricCondition existsNeZeroInjective ex)

abbrev MatrixMvPolynomialCondition (n : ℕ) (R : Type) := Fin n → R
abbrev FlipCondition (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
abbrev CoeffConstantZeroCondition (n : ℕ) := Submodule ℚ (MatrixMvPolynomialCondition n ℚ)
abbrev memPts (n : ℕ) := GL (Fin n) ℤ
structure Dt where
  n : ℕ
  L : LieLattice n
  y₀ : MatrixMvPolynomialCondition n ℝ
  mem : y₀ ∈ pts L
section
variable {n n' : ℕ}
def isAdicCompleteIdeal (x : MatrixMvPolynomialCondition n ℚ) : MatrixMvPolynomialCondition n ℝ := fun i => x i
def zeroLocusGt (x : MatrixMvPolynomialCondition n ℤ) : MatrixMvPolynomialCondition n ℚ := fun i => x i
def comapIdentity (y : MatrixMvPolynomialCondition n ℝ) : MatrixMvPolynomialCondition n ℂ := fun i => y i
def submoduleInProof_2 (U : CoeffConstantZeroCondition n) : Submodule ℝ (MatrixMvPolynomialCondition n ℝ) := Submodule.span ℝ (isAdicCompleteIdeal '' (U : Set (MatrixMvPolynomialCondition n ℚ)))
def expSym (N : ℕ) (A B : Matrix (Fin n') (Fin n) ℤ) : Prop := ∀ i j, (N : ℤ) ∣ (A - B) i j
def fixedFieldMemIcc (Γ : Subgroup (memPts n)) (S : Set (MatrixMvPolynomialCondition n ℝ)) : Set (MatrixMvPolynomialCondition n ℝ) := {y | ∃ γ ∈ Γ, ∃ y' ∈ S, y = arithmeticAction γ y'}
def SrcSubMembershipConstSrcData (u₁ : ℕ → FlipCondition n ℤ) (lamSubmodule : ℕ → FlipCondition n' ℤ) (α β : Matrix (Fin n') (Fin n) ℚ) : Prop :=
  ∃ (d : ℕ) (A B : Matrix (Fin n') (Fin n) ℤ), 0 < d ∧ A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α ∧
    B.map (Int.cast : ℤ → ℚ) = (d : ℚ) • β ∧ ∀ N, 0 < N → expSym N (lamSubmodule N * A) (B * u₁ N)
def SupportMonomialCondition (u : ℕ → FlipCondition n ℤ) (U U' : CoeffConstantZeroCondition n) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ a, zeroLocusGt a ∈ U → ∃ b, zeroLocusGt b ∈ U' ∧ ∀ i, (N : ℤ) ∣ (u N *ᵥ a - b) i
end

namespace Dt
variable (D : Dt)
abbrev X : Set (MatrixMvPolynomialCondition D.n ℝ) := hermitianDomain D.L D.y₀
def Sub (U : CoeffConstantZeroCondition D.n) : Prop := ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ U
def SubSubmoduleCondition (U : CoeffConstantZeroCondition D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := y ∈ D.X ∧ D.Sub U ∧ ∀ x ∈ U, ad D.L ℝ y *ᵥ isAdicCompleteIdeal x ∈ submoduleInProof_2 U
def IntegralIdentityLogCondition (U : CoeffConstantZeroCondition D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := y ∈ D.X ∧ D.Sub U ∧ y ∈ submoduleInProof_2 U
def submoduleSubmodule (U : CoeffConstantZeroCondition D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : Set (MatrixMvPolynomialCondition D.n ℝ) := {y' ∈ D.X | y' - y ∈ submoduleInProof_2 U}
def pp (y : MatrixMvPolynomialCondition D.n ℝ) : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ) := LinearMap.range (ad D.L ℝ y).mulVecLin
def minpolyIdentity (U : CoeffConstantZeroCondition D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : ℕ := Module.finrank ℝ ↥(submoduleInProof_2 U ⊓ D.pp y) / 2
def valuationPrimes (U : CoeffConstantZeroCondition D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := D.SubSubmoduleCondition U y ∧ ∀ U', D.Sub U' → submoduleInProof_2 U ⊓ D.pp y ≤ submoduleInProof_2 U' → U ≤ U'
def subDep (y : MatrixMvPolynomialCondition D.n ℝ) : CoeffConstantZeroCondition D.n := sInf {U | D.Sub U ∧ y ∈ submoduleInProof_2 U}
def sd (y : MatrixMvPolynomialCondition D.n ℝ) : ℕ := D.minpolyIdentity (D.subDep y) y
def MatrixSubmoduleCondition (U : CoeffConstantZeroCondition D.n) (N : ℕ) : Prop := 0 < N ∧ ∀ a, ∃ b, zeroLocusGt b ∈ U ∧
  ∀ x ∈ U, ((N : ℚ) • zeroLocusGt a - zeroLocusGt b) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x = 0
def subMembership (M : ℕ) : Subgroup (memPts D.n) := Subgroup.closure {γ | ArithmeticActionCondition_2 D.L D.y₀ γ ∧ expSym M γ.1 1}
def summableGtExp (y : MatrixMvPolynomialCondition D.n ℝ) : FlipCondition D.n ℝ := -(isKillingDistinct D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2))
def ofRealIdentity_2 (y : MatrixMvPolynomialCondition D.n ℝ) : FlipCondition D.n ℂ := ad D.L ℂ (comapIdentity y)
def pm (y : MatrixMvPolynomialCondition D.n ℝ) : FlipCondition D.n ℂ := (2 : ℂ)⁻¹ • (I • D.ofRealIdentity_2 y - D.ofRealIdentity_2 y ^ 2)
def natDegreeNeEval_2 (y : MatrixMvPolynomialCondition D.n ℝ) : FlipCondition D.n ℂ := -((2 : ℂ)⁻¹ • (I • D.ofRealIdentity_2 y + D.ofRealIdentity_2 y ^ 2))
def co (y₁ y : MatrixMvPolynomialCondition D.n ℝ) : MatrixMvPolynomialCondition D.n ℂ :=
  I • ((D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁))⁻¹ *ᵥ (D.pm y *ᵥ comapIdentity y₁))
def e2 (Z : MatrixMvPolynomialCondition D.n ℂ) : FlipCondition D.n ℂ := 1 + ad D.L ℂ Z + (2 : ℂ)⁻¹ • ad D.L ℂ Z ^ 2
def subringInProof_7 (Z : MatrixMvPolynomialCondition D.n ℂ) (x y : MatrixMvPolynomialCondition D.n ℝ) : Prop :=
  y ∈ D.X ∧ D.natDegreeNeEval_2 y *ᵥ (comapIdentity y - D.e2 Z *ᵥ comapIdentity x) = comapIdentity y - D.e2 Z *ᵥ comapIdentity x
def OpensDifferentiableAtToMulData (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) : Prop :=
  ∃ φ : MatrixMvPolynomialCondition D.n ℂ → ℂ, DifferentiableOn ℂ φ (D.co D.y₀ '' D.X) ∧ ∀ y ∈ D.X, f y = φ (D.co D.y₀ y)
def MetricBallCondition (y : ℂ → MatrixMvPolynomialCondition D.n ℝ) : Prop := SiegelModularVarieties.OpensDifferentiableAtToMulData (fun t => D.co D.y₀ (y t)) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ D.X) ∧
  ∃ t ∈ Metric.ball (0 : ℂ) 1, y t ≠ y 0
def DifferentiableOnIccCondition (v : FlipCondition D.n ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := D.pm y * v * (1 - D.pm y) = 0 ∧ (1 - D.natDegreeNeEval_2 y) * v * D.natDegreeNeEval_2 y = 0
def castGtDet : Set (MatrixMvPolynomialCondition D.n ℝ → ℂ) := {f | D.OpensDifferentiableAtToMulData f ∧ ∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k}
def castGt (g : FlipCondition D.n ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : ℂ := (D.natDegreeNeEval_2 D.y₀ * g * D.e2 (D.co D.y₀ y) * D.natDegreeNeEval_2 D.y₀ + (1 - D.natDegreeNeEval_2 D.y₀)).det
def subringInProof_4 (M k : ℕ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) : Prop := f ∈ D.castGtDet ∧
  ∀ γ ∈ D.subMembership M, ∀ y ∈ D.X, f (arithmeticAction γ y) = D.castGt (γ.1.map (Int.cast : ℤ → ℂ)) y ^ k * f y
def Hom (D' : Dt) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop :=
  (∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) ∧ ∀ y ∈ D.X, α.map (Rat.cast : ℚ → ℝ) *ᵥ y ∈ D'.X
def subsemiringDep (D' : Dt) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := α.rank = D.n ∧ D.n = D'.n ∧ D.Hom D' α

structure IsCompactIndLinearIndependentYData where
  m : ℕ
  N : Fin m → MatrixMvPolynomialCondition D.n ℤ
  K : Set (MatrixMvPolynomialCondition D.n ℝ)
  existsValuationSubringAlgebraMap : IsCompact K ∧ K ⊆ D.X
  ind : LinearIndependent ℤ N
  mvPolynomialNeAeval : ∀ i j k, ad D.L ℤ (N i) *ᵥ N j = 0 ∧ ad D.L ℤ (N i) * ad D.L ℤ (N j) * ad D.L ℤ (N k) = 0
  pos : ∀ z : Fin m → ℂ, (∀ j, 0 ≤ (z j).im) → ∀ x ∈ D.X, ∃ y, D.subringInProof_7 (∑ j, z j • fun i => (N j i : ℂ)) x y
  valuationLePow : ∃ B : ℝ, ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) → ∀ x ∈ K, ∀ y,
    D.subringInProof_7 (∑ j, (I * t j) • fun i => (N j i : ℂ)) x y → ‖y + ∑ j, (t j / 2) • fun i => (N j i : ℝ)‖ ≤ B
variable {D}
def IsCompactIndLinearIndependentYData.subringExt (c : D.IsCompactIndLinearIndependentYData) (z : Fin c.m → ℂ) : MatrixMvPolynomialCondition D.n ℂ := ∑ j, z j • fun i => (c.N j i : ℂ)
def IsCompactIndLinearIndependentYData.set (c : D.IsCompactIndLinearIndependentYData) : Set (MatrixMvPolynomialCondition D.n ℝ) :=
  {y | ∃ t : Fin c.m → ℝ, (∀ j, 0 ≤ t j) ∧ ∃ x ∈ c.K, D.subringInProof_7 (c.subringExt fun j => I * t j) x y}
def IsCompactIndLinearIndependentYData.Ext (c : D.IsCompactIndLinearIndependentYData) (M : ℕ) {κ : Type} [Fintype κ] (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ))
    (Θ : (Fin c.m → ℂ) × MatrixMvPolynomialCondition D.n ℂ → κ → ℂ) : Prop :=
  AnalyticOnNhd ℂ Θ (Metric.closedBall 0 1 ×ˢ (D.co D.y₀ '' c.K)) ∧
    (∀ p ∈ Metric.closedBall (0 : Fin c.m → ℂ) 1 ×ˢ (D.co D.y₀ '' c.K), ∀ T ∈ 𝒯, (∃ j, p.1 j = 0) → ∏ i ∈ T, Θ p i = 0) ∧
    ∃ η : ℝ, 0 < η ∧ ∀ x₀ ∈ c.K, ∀ᶠ x in nhdsWithin x₀ D.X, ∀ z y, (∀ j, -η < (z j).im) → D.subringInProof_7 (c.subringExt z) x y →
      IdealIndRenameBindData (Θ (fun j => ex (z j / (2 * M)), D.co D.y₀ x)) (θ y)
variable (D)
structure Base (M : ℕ) {κ : Type} [Fintype κ] (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ)) : Prop where
  differentiableAtGtTop : ∀ i, (fun y => θ y i) ∈ D.castGtDet
  full : ∃ k, 0 < k ∧ ∀ j f, D.subringInProof_4 M (k * j) f ↔
    ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P
  model : SiegelModularVarieties.F.ModelInProof D.X θ 𝒯
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, IdealIndRenameBindData (θ y) (θ y') ↔ ∃ γ ∈ D.subMembership M, y' = arithmeticAction γ y
  imm : ∀ y, D.MetricBallCondition y → ∀ s : ℂ, (∀ i, deriv (fun t => θ (y t) i) 0 = s * θ (y 0) i) →
    ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0
  ext : ∀ c : D.IsCompactIndLinearIndependentYData, ∃ Θ, c.Ext M θ 𝒯 Θ
  low : ∃ 𝒞 : Set D.IsCompactIndLinearIndependentYData, 𝒞.Finite ∧ (∀ y ∈ D.X, ∃ γ ∈ D.subMembership M, ∃ c ∈ 𝒞, arithmeticAction γ y ∈ c.set) ∧
    ∀ c ∈ 𝒞, ∃ Θ, c.Ext M θ 𝒯 Θ ∧ ∀ p ∈ Metric.closedBall 0 1 ×ˢ (D.co D.y₀ '' c.K), Θ p ≠ 0
abbrev intermediateFieldMatrix := (ℂ ≃+* ℂ) → MatrixMvPolynomialCondition D.n ℝ → MatrixMvPolynomialCondition D.n ℝ → (ℕ → FlipCondition D.n ℤ) → Prop
structure BaseBaseIsAlgebraicYData where
  r : ℕ → ℕ
  θ : ∀ M, MatrixMvPolynomialCondition D.n ℝ → Fin (r M) → ℂ
  𝒯 : ∀ M, Finset (Finset (Fin (r M)))
  ζ : ℕ → ℂ
  SrcTgtCoreConditionToRData : D.intermediateFieldMatrix
  base : ∀ M, 0 < M → 3 ∣ M → D.Base M (θ M) (𝒯 M) ∧ IsAlgebraic ℚ (ζ M)
  wf : ∀ σ y y' u, SrcTgtCoreConditionToRData σ y y' u → y ∈ D.X ∧ y' ∈ D.X ∧ expSym 3 (u 3) 1 ∧
    (∀ N N', 0 < N' → N ∣ N' → expSym N (u N) (u N')) ∧ ∀ N : ℕ, 0 < N → ∀ a,
      expSym N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
        ((∀ x ∈ D.X, ad D.L ℝ x *ᵥ isAdicCompleteIdeal (zeroLocusGt a) = 0) → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i)
  ex : ∀ M σ, 0 < M → 3 ∣ M → σ (ζ M) = ζ M → (∀ y ∈ D.X, ∃ y' u, SrcTgtCoreConditionToRData σ y y' u ∧ expSym M (u M) 1) ∧
    ∀ y y' u, SrcTgtCoreConditionToRData σ y y' u → expSym M (u M) 1 → SiegelModularVarieties.F.ClosedConditionDimCondition_2 D.X (θ M) σ y y'
  one : ∀ y ∈ D.X, ∀ y' u, SrcTgtCoreConditionToRData (RingEquiv.refl ℂ) y y' u ↔
    ∃ γ ∈ D.subMembership 3, y' = arithmeticAction γ y ∧ ∀ N, 0 < N → expSym N (u N) γ.1
  inv : ∀ σ y y' u, SrcTgtCoreConditionToRData σ y y' u → ∃ u', SrcTgtCoreConditionToRData σ.symm y' y u' ∧ ∀ N, 0 < N → expSym N (u' N * u N) 1
  mul : ∀ σ σ' y y' y'' u u', SrcTgtCoreConditionToRData σ y y' u → SrcTgtCoreConditionToRData σ' y' y'' u' → SrcTgtCoreConditionToRData (σ.trans σ') y y'' fun N => u' N * u N
  lin : ∀ M σ y y' u, 0 < M → 3 ∣ M → SrcTgtCoreConditionToRData σ y y' u → ∃ A : Matrix (Fin (r M)) (Fin (r M)) ℂ, A.det ≠ 0 ∧
    ∀ x ∈ D.X, (∃ x' v, SrcTgtCoreConditionToRData σ x x' v ∧ expSym M (v M) (u M)) ∧
      ∀ x' v, SrcTgtCoreConditionToRData σ x x' v → expSym M (v M) (u M) → IdealIndRenameBindData (fun i => σ (θ M x i)) (A *ᵥ θ M x')
end Dt

structure EvenAevalIdentityValuationData where
  C : ∀ D : Dt, D.BaseBaseIsAlgebraicYData

end PureShimura

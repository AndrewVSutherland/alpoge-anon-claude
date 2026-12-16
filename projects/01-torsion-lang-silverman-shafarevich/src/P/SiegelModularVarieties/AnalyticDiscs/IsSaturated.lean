import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.IsRiemannForm
import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm
import P.SiegelModularVarieties.AnalyticDiscs.ContainsSpecialLinearCardCondition
import P.SiegelModularVarieties.AnalyticDiscs.ContainsSpecialLinearLieCondition

set_option autoImplicit false
noncomputable section
namespace TorsionPoints
open Matrix
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity SrcTgtCoreConditionToRData submoduleInProof_3)
open SiegelModularVarieties.MumfordTateBounds (snocLast)
open SiegelOptimalBounds (ContainsSpecialLinearImpl)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def subringZMod : Subring (∀ N : ℕ+, ZMod N) := ⨅ (N : ℕ+) (N' : ℕ+) (h : (N : ℕ) ∣ N'),
  RingHom.eqLocus ((ZMod.castHom h (ZMod N)).comp (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N'))
    (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N)
def finrankEqSubmodule (k R X : ℕ) : ℕ := (X + 2) ^ SiegelOptimalBounds.E k R

section
variable {ι κ : Type}
abbrev adjoinEqA (R : Type) [Ring R] (a : Matrix κ ι ℤ) : Matrix κ ι R := a.map (Int.cast : ℤ → R)
def fractionRingAlgebraMap (n : ℕ+) (u : Matrix κ ι subringZMod) : Matrix κ ι (ZMod n) := u.map fun x => x.1 n
variable {R : Type} [Ring R]
theorem addIdentity_158 (a b : Matrix κ ι ℤ) : adjoinEqA R (a + b) = adjoinEqA R a + adjoinEqA R b := by ext; simp
theorem mulIdentityMatrixEq_2 (a : Matrix κ ι ℤ) : adjoinEqA R (-a) = -adjoinEqA R a := by ext; simp
theorem mulIdentity_14 {μ : Type} [Fintype ι] (a : Matrix κ ι ℤ) (b : Matrix ι μ ℤ) : adjoinEqA R (a * b) = adjoinEqA R a * adjoinEqA R b := by
  ext; simp [mul_apply]
end

structure EvenAevalIdentityValuationData (Γ ι : Type) [Group Γ] [Fintype ι] [DecidableEq ι] where
  j : Matrix ι ι ℝ
  ρ : Γ →* Matrix ι ι subringZMod

variable {Γ Γ' ι κ : Type} [Group Γ] [Group Γ'] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (L : EvenAevalIdentityValuationData Γ ι) (L' : EvenAevalIdentityValuationData Γ κ)

def EvenAevalIdentityValuationData.mprInProof : EvenAevalIdentityValuationData Γ (ι ⊕ κ) := ⟨fromBlocks L.j 0 0 L'.j, ⟨⟨fun s => fromBlocks (L.ρ s) 0 0 (L'.ρ s), by
  simp only [map_one, fromBlocks_one]⟩, fun s t => by simp [fromBlocks_multiply]⟩⟩
def EvenAevalIdentityValuationData.pow (μ : Type) [Fintype μ] [DecidableEq μ] : EvenAevalIdentityValuationData Γ (ι × μ) := ⟨blockDiagonal fun _ => L.j,
  ⟨⟨fun s => blockDiagonal fun _ => L.ρ s, by simp only [map_one]; exact blockDiagonal_one⟩, fun s t => by
    simp only [map_mul]; exact blockDiagonal_mul _ _⟩⟩
def EvenAevalIdentityValuationData.comapSubmodule (r : Γ' →* Γ) : EvenAevalIdentityValuationData Γ' ι := ⟨L.j, L.ρ.comp r⟩
def EvenAevalIdentityValuationData.grpOver (c : Γ →* Γ) : EvenAevalIdentityValuationData Γ ι := ⟨-L.j, L.ρ.comp c⟩
def EvenAevalIdentityValuationData.stabInProof_5 (j : Matrix ι ι ℝ) : EvenAevalIdentityValuationData Unit ι := ⟨j, 1⟩

def Hom (Δ : Subgroup Γ) : AddSubgroup (Matrix κ ι ℤ) where
  carrier := {a | adjoinEqA ℝ a * L.j = L'.j * adjoinEqA ℝ a ∧ ∀ s ∈ Δ, adjoinEqA subringZMod a * L.ρ s = L'.ρ s * adjoinEqA subringZMod a}
  zero_mem' := by simp [adjoinEqA]
  add_mem' h k := ⟨by rw [addIdentity_158, Matrix.add_mul, Matrix.mul_add, h.1, k.1], fun s m => by
    rw [addIdentity_158, Matrix.add_mul, Matrix.mul_add, h.2 s m, k.2 s m]⟩
  neg_mem' h := ⟨by rw [mulIdentityMatrixEq_2, Matrix.neg_mul, Matrix.mul_neg, h.1], fun s m => by
    rw [mulIdentityMatrixEq_2, Matrix.neg_mul, Matrix.mul_neg, h.2 s m]⟩

def IsHomogeneousEvalCondition_4 (a : Matrix κ ι ℤ) (δ : ℕ) : Prop := 0 < δ ∧ ∃ a' : Matrix ι κ ℤ, a' * a = δ • 1
def CardSubringZModCondition : Prop := Fintype.card ι = Fintype.card κ ∧ ∃ T ∈ Hom L L' ⊤, ∃ δ, IsHomogeneousEvalCondition_4 T δ
def IsAlgebraicInlIdentityCondition (χ : Γ → subringZMod) (L : EvenAevalIdentityValuationData Γ ι) (E : Matrix ι ι ℤ) : Prop :=
  L.j * L.j = -1 ∧ IsRiemannForm L.j E ∧ ∀ s, (L.ρ s)ᵀ * adjoinEqA subringZMod E * L.ρ s = χ s • adjoinEqA subringZMod E
def addSubmonoidInProof (χ : Γ → subringZMod) (L : EvenAevalIdentityValuationData Γ ι) : Prop := ∃ E, IsAlgebraicInlIdentityCondition χ L E
def SubSubmoduleCondition : Prop := ∀ s, ∀ a ∈ Hom L L' ⊥, ∃ a' ∈ Hom L L' ⊥, L'.ρ s * adjoinEqA subringZMod a = adjoinEqA subringZMod a' * L.ρ s
def Proj (U : AddSubgroup (Matrix ι ι ℤ)) (N : ℕ) : Prop := 0 < N ∧ ∀ x, ∃ y ∈ U, ∀ z ∈ U, ((N • x - y) * z).trace = 0
def FullImpl (Δ : Subgroup Γ) (X : ℕ) : Prop := ∀ L₁ : EvenAevalIdentityValuationData Γ ι, CardSubringZModCondition L₁ L → ∃ N ≤ X, Proj (Hom L₁ L₁ Δ) N
def InrInlCondition_2 (Q : Matrix ι ι ℝ) (U : AddSubgroup (Matrix ι ι ℤ)) : Prop :=
  ∀ a ∈ U, ∃ (m : ℕ) (b : _), 0 < m ∧ b ∈ U ∧ Q * adjoinEqA ℝ b = m • ((adjoinEqA ℝ a)ᵀ * Q)
def IsSaturatedImpl (U : AddSubgroup (Matrix κ ι ℤ)) : Prop := ∀ (m : ℕ) a, 0 < m → m • a ∈ U → a ∈ U
def Stab (n : ℕ+) (H : AddSubgroup (ι → ZMod n)) : Prop := ∀ s, ∀ p ∈ H, fractionRingAlgebraMap n (L.ρ s) *ᵥ p ∈ H
def intermediateFieldAlgebraicClosure (n : ℕ+) (H : AddSubgroup (ι → ZMod n)) (x : Matrix ι ι ℤ) : Prop := ∀ m : ι → ℤ,
  (fun i => (m i : ZMod n)) ∈ H → ∃ m' : ι → ℤ, (fun i => (m' i : ZMod n)) ∈ H ∧ x *ᵥ m = (n : ℕ) • m'
def StabTraceCondition (Δ : Subgroup Γ) (X : ℕ) : Prop := ∀ n H, Stab L n H → ∃ N, 0 < N ∧ N ≤ X ∧ ∀ x, intermediateFieldAlgebraicClosure n H x →
  ∃ y ∈ Hom L L Δ, intermediateFieldAlgebraicClosure n H y ∧ ∀ z ∈ Hom L L Δ, ((N • x - y) * z).trace = 0

def ValuationLamCondition (Δ : Subgroup Γ) (X : ℕ) : Prop := ∃ (γ : GL ι ℤ) (R : Subring (Matrix ι ι ℤ)), Order X R ∧ IsSaturatedImpl R.toAddSubgroup ∧
  ∀ a, a ∈ R ↔ γ.1 * a * γ⁻¹.1 ∈ Hom L L Δ
def BinaryPolynomialSourceConditionSub (j : Matrix ι ι ℝ) (X : ℕ) : Prop := ∃ (γ : GL ι ℤ) (j₁ : Matrix ι ι ℝ) (E : Matrix ι ι ℤ),
  adjoinEqA ℝ γ.1 * j₁ = j * adjoinEqA ℝ γ.1 ∧ IsRiemannForm j₁ E ∧ Datum X (lieHull j₁, E)
def subsemiringDep (Δ : Subgroup Γ) (X : ℕ) : Prop := (∃ a ∈ Hom L L' Δ, ∃ δ, IsHomogeneousEvalCondition_4 a δ) → ∃ a ∈ Hom L L' Δ, ∃ δ ≤ X, IsHomogeneousEvalCondition_4 a δ
def MatrixZModCondition_4 (X : ℕ) : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ (n : ℕ+) (φ : Matrix κ ι (ZMod n)),
  (∀ s, φ * fractionRingAlgebraMap n (L.ρ s) = fractionRingAlgebraMap n (L'.ρ s) * φ) → ∃ a ∈ Hom L L' ⊤, adjoinEqA (ZMod n) a = N • φ
def Sub (X : ℕ) : Prop := ∀ n H, Stab L n H → ∃ N, ∃ u ∈ Hom L L ⊤, 0 < N ∧ N ≤ X ∧ (∀ p, adjoinEqA (ZMod n) u *ᵥ p ∈ H) ∧
  ∀ p ∈ H, ∃ q, adjoinEqA (ZMod n) u *ᵥ q = N • p
def IsPrimitiveRootCondition (X : ℕ) : Prop := ∀ n H, Stab L n H → (n : ℕ).Prime → X < n → ∃ u ∈ Hom L L ⊤,
  (∀ p, adjoinEqA (ZMod n) u *ᵥ p ∈ H) ∧ ∀ p ∈ H, adjoinEqA (ZMod n) u *ᵥ p = p
def ZXCondition (X : ℕ) : Prop := ∀ n : ℕ+, ∃ N, 0 < N ∧ N ≤ X ∧ ∀ φ : Matrix ι ι (ZMod n),
  (∀ u ∈ Hom L L ⊤, φ * adjoinEqA (ZMod n) u = adjoinEqA (ZMod n) u * φ) → ∃ l : List Γ, N • φ = (l.map fun s => fractionRingAlgebraMap n (L.ρ s)).sum
def DimFinrankCondition (c : Γ →* Γ) (X : ℕ) : Prop := ∀ n : ℕ+, ∃ N, 0 < N ∧ N ≤ X ∧ ∀ p : ι → ZMod n,
  (∀ s, fractionRingAlgebraMap n (L.ρ (c s)) *ᵥ p = fractionRingAlgebraMap n (L.ρ s) *ᵥ p) → N • p = 0

def subgroupRingAut (k : snocLast) : Subgroup (RingAut ℂ) := fixingSubgroup (RingAut ℂ) (k : Set ℂ)
def ZModMatrixCondition_3 {h : ℕ} (σ : ℂ ≃+* ℂ) (τ : Pt h) (u : matrixSymplecticGroup h subringZMod) : Prop :=
  ∃ u', SrcTgtCoreConditionToRData σ τ τ u' ∧ ∀ N : ℕ+, fractionRingAlgebraMap N u = adjoinEqA (ZMod N) (u' N)
def intermediateFieldMatrix (k : snocLast) (L : EvenAevalIdentityValuationData (subgroupRingAut k) ι) : Prop := ∃ (h : ℕ) (τ : Pt h) (E : Matrix ι ι ℚ) (φ : Fin 8 → Matrix ι (idealMvPowerSeries_2 h) ℤ),
  h = 4 * Fintype.card ι ∧ τ ∈ pNeEval h ∧ Eᵀ = -E ∧ ∑ i, (adjoinEqA ℚ (φ i))ᵀ * E * adjoinEqA ℚ (φ i) = J (Fin h) ℚ ∧
    (∀ i, adjoinEqA ℝ (φ i) * -ofRealIdentity τ = L.j * adjoinEqA ℝ (φ i)) ∧
    ∀ σ : subgroupRingAut k, ∃ u, ZModMatrixCondition_3 σ.1 τ u ∧ ∀ i, adjoinEqA subringZMod (φ i) * u = L.ρ σ * adjoinEqA subringZMod (φ i)
def MatrixOverCondition {h : ℕ} (j : Matrix ι ι ℝ) (τ : Pt h) : Prop := ∃ (a : Matrix (idealMvPowerSeries_2 h) ι ℤ) (b : Matrix ι (idealMvPowerSeries_2 h) ℤ),
  b * a = 1 ∧ adjoinEqA ℝ a * j = -ofRealIdentity τ * adjoinEqA ℝ a ∧ adjoinEqA ℝ b * -ofRealIdentity τ = j * adjoinEqA ℝ b
def Over {h : ℕ} (k : snocLast) (τ : Pt h) : Prop := τ ∈ pNeEval h ∧
  ∀ σ, SiegelModularVarieties.MumfordTateBounds.submoduleMatrix_2 k σ → ∃ (τ' : Pt h) (u : _) (γ : SiegelModularVarieties.submoduleAddSubmonoid h), SrcTgtCoreConditionToRData σ τ τ' u ∧ SiegelModularVarieties.arithmeticActionImpl γ.1 τ' = τ
def Core {h : ℕ} (τ : Pt h) (X : ℕ) : Prop := SiegelModularVarieties.MatrixIsSymmHermiteHermiteData (1 / SiegelModularVarieties.N.polynomialIdentity h) τ ∧ ThetaFunctions.MatrixDerivationCondition (SiegelModularVarieties.MumfordTateBounds.mulEqDiagonal (SiegelModularVarieties.subDep τ)) X
def StarRingEndContainsSpecialLinear {k : snocLast} (c : subgroupRingAut k →* subgroupRingAut k) : Prop := ∀ σ z, (c σ).1 z = starRingEnd ℂ (σ.1 (starRingEnd ℂ z))
def Sc (h R : ℕ) : Prop := ContainsSpecialLinearImpl R ∧ ∀ h' ≤ h, SiegelOptimalBounds.zilberPinkHeightsIdentity (SiegelOptimalBounds.subMembership h') ≤ R ∧ SiegelModularVarieties.N.polynomialIdentity h' ≤ R ∧ 4 * h' ≤ R

structure ValuationCondition (k : snocLast) (r : subgroupRingAut k →* Γ) (χ : Γ → subringZMod) (L : EvenAevalIdentityValuationData Γ ι) : Prop where
  mNePolynomial : addSubmonoidInProof χ L
  inlEqMvPolynomial : SubSubmoduleCondition L L
  dimEqDim : intermediateFieldMatrix k (L.comapSubmodule r)
structure HeightOneSpectrumAsIdealCondition {k : snocLast} (r : subgroupRingAut k →* Γ) (c : subgroupRingAut k →* subgroupRingAut k) (X : ℕ) : Prop where
  ord : ∀ Δ, ValuationLamCondition L Δ X
  torsionPoints : BinaryPolynomialSourceConditionSub L.j X
  iso : ∀ Δ, subsemiringDep L L' Δ X
  canonicalHeights_22 : MatrixZModCondition_4 L L' X
  sub : Sub L X
  adjoinMembership_2 : IsPrimitiveRootCondition L X
  evalDistinct : ZXCondition L X
  tor : DimFinrankCondition (L.comapSubmodule r) c X

def One (P : ∀ {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι], EvenAevalIdentityValuationData Γ ι → Prop) : Prop :=
  ∀ (Γ ι : Type) [Group Γ] [Fintype ι] [DecidableEq ι] (L : EvenAevalIdentityValuationData Γ ι), P L
def KeepKeepData (P : ∀ {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ],
    EvenAevalIdentityValuationData Γ ι → EvenAevalIdentityValuationData Γ κ → Prop) : Prop :=
  ∀ (Γ ι κ : Type) [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : EvenAevalIdentityValuationData Γ ι) (L' : EvenAevalIdentityValuationData Γ κ), P L L'

end TorsionPoints

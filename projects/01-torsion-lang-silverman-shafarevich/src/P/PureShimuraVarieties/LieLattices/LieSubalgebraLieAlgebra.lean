import P.PureShimuraVarieties.LieLattices.UY
import P.PureShimuraVarieties.LieLattices.SubgroupFormsCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.Lie
open Matrix Complex
variable {n : ℕ} (L : LieLattice n)

def colIdentity (R : Type) [CommRing R] (x y : Fin n → R) : Fin n → R := ad L R x *ᵥ y
def Sub {R : Type} [Field R] (U : Submodule R (Fin n → R)) : Prop := ∀ x ∈ U, ∀ y ∈ U, colIdentity L R x y ∈ U
def IsUnitCondition {R : Type} [CommRing R] (g : Matrix (Fin n) (Fin n) R) : Prop := IsUnit g ∧ ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g

def matrixInProof_17 (J : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := -(isKillingDistinct L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))
def pp (J : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (mulVecLin (1 + ad L ℝ J ^ 2))
def tailGt (J : Fin n → ℝ) : Set (Fin n → ℝ) := {b ∈ pp L J | (matrixInProof_17 L J * (1 - ad L ℝ b ^ 2)).PosDef}
def polynomialInProof_2 (J b : Fin n → ℝ) : Fin n → ℝ := ((1 - ad L ℝ b)⁻¹ * (1 + ad L ℝ b)) *ᵥ J
def xiImpl (J b : Fin n → ℝ) : Fin n → ℂ := comapIdentity b + I • comapIdentity (colIdentity L ℝ J b)
def expBound_7 (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := 1 + ad L ℂ x + (2 : ℂ)⁻¹ • ad L ℂ x ^ 2
structure subringInProof_4 (J b : Fin n → ℝ) {s : ℕ} (t : Fin s → ℝ) (c : Fin s → Fin n → ℝ) : Prop where
  sum : b = ∑ a, t a • c a
  pos : ∀ a, 0 < t a ∧ c a ≠ 0 ∧ c a ∈ pp L J ∧ ad L ℝ (c a) ^ 3 *ᵥ J = ad L ℝ (c a) *ᵥ J
  killingFormEqZero : ∀ a a', a ≠ a' → colIdentity L ℝ (c a) (c a') = 0 ∧ colIdentity L ℝ (c a) (colIdentity L ℝ (c a') J) = 0
  subalgebraGt : ∀ ε : Fin s → ℤˣ, let A := ad L ℝ (∑ a, ε a • c a); A * (A ^ 2 - 1) * ((4 : ℝ) • A ^ 2 - 1) = 0
def MatrixIsHomogeneousCondition : Prop := ∀ n (L : LieLattice n), ∀ J ∈ pts L, ∀ b ∈ pp L J, ∃ (s : ℕ) (t : Fin s → ℝ) (c : Fin s → Fin n → ℝ),
  subringInProof_4 L J b t c ∧ (b ∈ tailGt L J ↔ ∀ a, t a < 1) ∧ ∀ U, Sub L U → (∀ x ∈ U, colIdentity L ℝ J x ∈ U) → b ∈ U → ∀ a, c a ∈ U
def PtsBijOnCondition : Prop := ∀ n (L : LieLattice n), ∀ J ∈ pts L, Set.BijOn (polynomialInProof_2 L J) (tailGt L J) (hermitianDomain L J) ∧ Convex ℝ (tailGt L J) ∧
  Bornology.IsBounded (tailGt L J) ∧ IsClosed (hermitianDomain L J) ∧ Module.finrank ℝ (pp L J) = 2 * complexDimension L J ∧
  (∀ J' ∈ hermitianDomain L J, ∃ Y ∈ pp L J, IsUnitCondition L (NormedSpace.exp (ad L ℝ Y)) ∧ J' = NormedSpace.exp (ad L ℝ Y) *ᵥ J) ∧
  ∀ b ∈ tailGt L J, IsUnitCondition L (expBound_7 L (xiImpl L J b)) ∧ (∀ B, IsFrame L J J B → IsFrame L J (polynomialInProof_2 L J b) (expBound_7 L (xiImpl L J b) * of B)) ∧
    ∀ U, Sub L U → (∀ x ∈ U, colIdentity L ℝ J x ∈ U) → (polynomialInProof_2 L J b - J ∈ U ↔ b ∈ U)
def TailGtPolynomialCondition : Prop := ∀ D : Dt, ∀ y ∈ D.X, hermitianDomain D.L y = D.X ∧ pp D.L y = D.pp y ∧ ∀ b ∈ tailGt D.L y,
  D.co y (polynomialInProof_2 D.L y b) = xiImpl D.L y b ∧ D.subringInProof_7 (xiImpl D.L y b) y (polynomialInProof_2 D.L y b)
def PtsTailGtCondition : Prop := ∀ n (L : LieLattice n), ∀ J ∈ pts L, ∀ b ∈ tailGt L J, ∀ s (t : Fin s → ℝ) c, subringInProof_4 L J b t c → ∀ B, IsFrame L J J B →
  ((expBound_7 L (xiImpl L J b) * of B)ᴴ * isKillingDistinct L ℂ * (expBound_7 L (xiImpl L J b) * of B)).det =
    (∏ a, (1 - t a ^ 2) ^ (c a ⬝ᵥ isKillingDistinct L ℝ *ᵥ c a) : ℝ) * ((of B)ᴴ * isKillingDistinct L ℂ * of B).det
def SubringContainsSpecialLinear_3 : Prop := ∀ n (L : LieLattice n) (K : Type) [Field K] [CharZero K], (pts L).Nonempty → ∀ U : Submodule K (Fin n → K),
  Sub L U → U ≠ ⊥ → (∀ x ∈ U, IsNilpotent (ad L K x)) → ∃ h : Fin n → K,
    let W := fun k : ℤ => Module.End.eigenspace (mulVecLin (ad L K h)) k
    ⨆ k, W k = ⊤ ∧ U ≤ ⨆ k > 0, W k ∧
      ∀ g, IsUnitCondition L g → U.map (mulVecLin g) = U → (⨆ k > 0, W k).map (mulVecLin g) = ⨆ k > 0, W k

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
inductive SingleLieSubalgebraCases (ϖ : ι → ℤ) : (ι → ℤ) → Prop
  | z : SingleLieSubalgebraCases ϖ 0
  | s (m : ι → ℤ) (i : ι) : SingleLieSubalgebraCases ϖ m → SingleLieSubalgebraCases ϖ (m + Pi.single i ((ϖ - m ᵥ* A) i))
def SubmonoidMatrixSubmoduleIdealData (v : ι → ℤ) : Prop := ∃ i m, SingleLieSubalgebraCases A (A i) m ∧ v = Pi.single i 1 - m
def TwoNegCondition_2 (μ : ι → ℤ) : Prop := ∀ v, SubmonoidMatrixSubmoduleIdealData A v → |v ⬝ᵥ μ| ≤ 1
def TwoNegCondition_3 (ϖ : ι → ℤ) : Prop := ϖ ≠ 0 ∧ TwoNegCondition_2 Aᵀ ϖ
def TwoNegCondition (μ μ' : ι → ℤ) : Prop := ∃ m, SingleLieSubalgebraCases Aᵀ μ m ∧ μ' = μ - A *ᵥ m
def KeepKeepData (ϖ μ : ι → ℤ) : Prop := ∀ m m', SingleLieSubalgebraCases A ϖ m → SingleLieSubalgebraCases A ϖ m' → (m - m') ⬝ᵥ μ ≤ 1
structure TwoNegPosLieSubalgebraData : Prop where
  two : ∀ i, A i i = 2
  neg : ∀ i j, i ≠ j → A i j ≤ 0
  pos : ∃ d : ι → ℤ, (∀ i, 0 < d i) ∧ (A * diagonal d).PosDef
  con : ∀ S : Set ι, S.Nonempty → (∀ i ∈ S, ∀ j, A i j ≠ 0 → j ∈ S) → S = Set.univ
def Is {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) : Prop := ∃ e : ι ≃ Fin r, reindex e e A = B
def Ab (𝓜 : Set (ι → ℤ)) : Prop := ∃ ϖ, TwoNegCondition_3 A ϖ ∧ ∀ μ ∈ 𝓜, KeepKeepData A ϖ μ
end
open CartanMatrix in
def MatrixCartanMatrixCondition : Prop := ∀ r (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ), TwoNegPosLieSubalgebraData M → Is M (A (r + 1)) ∨ Is M (B (r + 1)) ∨ Is M (C (r + 1)) ∨
  (3 ≤ r ∧ Is M (D (r + 1))) ∨ Is M E₆ ∨ Is M E₇ ∨ Is M E₈ ∨ Is M F₄ ∨ Is M G₂
open CartanMatrix in
def MatrixCondition_9 : Prop := ∀ r (M : Matrix (Fin r) (Fin r) ℤ) (𝓜 : Set (Fin r → ℤ)), TwoNegPosLieSubalgebraData M → (∀ μ ∈ 𝓜, TwoNegCondition_2 M μ) → (∃ μ ∈ 𝓜, μ ≠ 0) →
  Ab M 𝓜 ∨ Is M E₆ ∨ Is M E₇ ∨ (4 ≤ r ∧ Is M (D r))

def FiniteDimensionalStarCondition (E : IntermediateField ℚ ℂ) : Prop := FiniteDimensional ℚ E ∧ (∃ a ∈ E, a.im ≠ 0) ∧
  ∀ σ : ℂ ≃+* ℂ, ∀ a ∈ E, σ a ∈ E ∧ σ (star a) = star (σ a)
structure IntermediateFieldMatrixSubmoduleData (J : Fin n → ℝ) (E : IntermediateField ℚ ℂ) {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (U : Submodule ℚ (Fin n → ℚ)) where
  e : Fin r → Fin n → ℂ
  f : Fin r → Fin n → ℂ
  c : Fin r → ℂ
  μ : (ℂ ≃+* ℂ) → Fin r → ℤ
  aevalIff_3 : TwoNegPosLieSubalgebraData A ∧ 0 < r
  mem : ∀ i, e i ≠ 0 ∧ (∀ k, e i k ∈ E ∧ f i k ∈ E) ∧ star (e i) = c i • f i
  rel : ∀ i j, colIdentity L ℂ (colIdentity L ℂ (e j) (f j)) (e i) = A i j • e i ∧ (i ≠ j → colIdentity L ℂ (e i) (f j) = 0)
  torsionPoints : ∀ (σ : ℂ ≃+* ℂ) i, colIdentity L ℂ (comapIdentity J) (σ ∘ e i) = (I * μ σ i) • σ ∘ e i
  tor : ∀ (σ : ℂ ≃+* ℂ) i j, colIdentity L ℂ (σ ∘ colIdentity L ℂ (e i) (f i)) (colIdentity L ℂ (e j) (f j)) = 0
  gen : IsLeast {W : Submodule ℂ (Fin n → ℂ) | Sub L W ∧ ∀ (σ : ℂ ≃+* ℂ) i, σ ∘ e i ∈ W}
    (Submodule.span ℂ ((fun (x : Fin n → ℚ) k => (x k : ℂ)) '' U))
  colLeSpan : ∀ W : Submodule ℂ (Fin n → ℂ), Sub L W → (∀ i, e i ∈ W ∧ f i ∈ W) → ∀ (σ : ℂ ≃+* ℂ) i j,
    colIdentity L ℂ (σ ∘ e i) (e j) ∈ W
variable {L}
def IntermediateFieldMatrixSubmoduleData.FullImpl {J E r U} {A : Matrix (Fin r) (Fin r) ℤ} (P : IntermediateFieldMatrixSubmoduleData L J E A U) : Prop := ∀ σ : ℂ ≃+* ℂ,
  (∀ a ∈ E, star a = a → σ a = a) ∨ ∀ i j, colIdentity L ℂ (σ ∘ P.e i) (P.e j) = 0 ∧ colIdentity L ℂ (σ ∘ P.e i) (P.f j) = 0
variable (L)
def SubmoduleColIdentityCondition : Prop := 0 < n ∧ ∀ U : Submodule ℚ (Fin n → ℚ), (∀ x, ∀ y ∈ U, colIdentity L ℚ x y ∈ U) → U = ⊥ ∨ U = ⊤
def RankMatrixCondition {m : ℕ} (L' : LieLattice m) (φ : Matrix (Fin n) (Fin m) ℤ) : Prop :=
  φ.rank = m ∧ ∀ x, φ * ad L' ℤ x = ad L ℤ (φ *ᵥ x) * φ
def matrixInProof_65 {a b : Type} (φ : Matrix a b ℤ) : Matrix a b ℝ := φ.map Int.cast
def PtsCondition : Prop := ∀ n (L : LieLattice n), ∀ J ∈ pts L, SubmoduleColIdentityCondition L → ∃ J' ∈ hermitianDomain L J, ∃ E r A, FiniteDimensionalStarCondition E ∧
  ∃ P : IntermediateFieldMatrixSubmoduleData L J' E (r := r) A ⊤, ∀ σ, TwoNegCondition_2 A (P.μ σ)
def PtsMatrixCondition : Prop := ∀ m (L' : LieLattice m), ∀ J' ∈ pts L', ∀ E' r A (P' : IntermediateFieldMatrixSubmoduleData L' J' E' (r := r) A ⊤) E, FiniteDimensionalStarCondition E' → FiniteDimensionalStarCondition E → E' ≤ E →
  ∃ (n : ℕ) (L : LieLattice n) (φ : Matrix (Fin n) (Fin m) ℤ), RankMatrixCondition L L' φ ∧ matrixInProof_65 φ *ᵥ J' ∈ pts L ∧
    ∃ P : IntermediateFieldMatrixSubmoduleData L (matrixInProof_65 φ *ᵥ J') E A ⊤, P.FullImpl ∧ P.μ = P'.μ
def IsAlgClosedCharZeroCondition_3 : Prop := ∀ n (L : LieLattice n), ∀ J ∈ pts L, ∀ E r A (P : IntermediateFieldMatrixSubmoduleData L J E (r := r) A ⊤), FiniteDimensionalStarCondition E → P.FullImpl →
  ∀ μ : (ℂ ≃+* ℂ) → Fin r → ℤ, (∀ σ, TwoNegCondition A (P.μ σ) (μ σ)) → (∀ σ σ', (∀ a ∈ E, σ' a = star (σ a)) → μ σ' = -μ σ) →
    ∃ J' ∈ hermitianDomain L J, ∃ P' : IntermediateFieldMatrixSubmoduleData L J' E A ⊤, P'.FullImpl ∧ P'.μ = μ
def SubringCharZeroCondition : Prop := ∀ n (L : LieLattice n), ∀ J ∈ pts L, ∀ E r A (P : IntermediateFieldMatrixSubmoduleData L J E (r := r) A ⊤), FiniteDimensionalStarCondition E →
  ((J = 0 ∨ Ab A (Set.range P.μ)) ↔ ∃ g m, Nonempty (SymplecticEmbeddingZilberPink.UniformlyEncardCondition L J g m))
structure IntermediateFieldSubmoduleMatrixData (J : Fin n → ℝ) (E : IntermediateField ℚ ℂ) (U : Submodule ℚ (Fin n → ℚ)) : Prop where
  fullEqSingle : ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : IntermediateFieldMatrixSubmoduleData L J E A U), 3 ≤ r ∧ P.FullImpl ∧ Ab A (Set.range P.μ) ∧
    ∃ σ v w, SubmonoidMatrixSubmoduleIdealData A v ∧ SubmonoidMatrixSubmoduleIdealData A w ∧ v ⬝ᵥ P.μ σ = 1 ∧ w ⬝ᵥ P.μ σ = 1 ∧ v ≠ w ∧ ¬ SubmonoidMatrixSubmoduleIdealData A (v - w)
  inv : ∃ t : Matrix (Fin n) (Fin n) ℚ, IsUnitCondition L t ∧ t * t = 1 ∧ (∀ x ∈ U, t *ᵥ x = x) ∧ ∀ x ∈ hermitianDomain L J,
    t.map (Rat.cast : ℚ → ℝ) *ᵥ x = x ↔ x - J ∈ Submodule.span ℝ ((fun (y : Fin n → ℚ) k => (y k : ℝ)) '' U)
def PtsFullCondition : Prop := ∀ n (L : LieLattice n), ∀ J ∈ pts L, ∀ E r A (P : IntermediateFieldMatrixSubmoduleData L J E (r := r) A ⊤), FiniteDimensionalStarCondition E → P.FullImpl → J ≠ 0 →
  ¬ Ab A (Set.range P.μ) → ∃ J' ∈ hermitianDomain L J, ∃ U₁ U₂, IntermediateFieldSubmoduleMatrixData L J' E U₁ ∧ IntermediateFieldSubmoduleMatrixData L J' E U₂ ∧ ∃ y, colIdentity L ℝ y J' = 0 ∧
    let S := fun U : Submodule ℚ (Fin n → ℚ) => Submodule.span ℝ ((fun (x : Fin n → ℚ) k => (x k : ℝ)) '' U)
    pp L J' ≤ S U₁ ⊔ (S U₂).map (mulVecLin (NormedSpace.exp (ad L ℝ y)))
def PtsMatrixCondition_3 : Prop := ∀ n (L : LieLattice n), ∀ J ∈ pts L, ∀ E r A U (P : IntermediateFieldMatrixSubmoduleData L J E (r := r) A U), FiniteDimensionalStarCondition E →
  ∃ (m : ℕ) (L' : LieLattice m) (φ : Matrix (Fin n) (Fin m) ℤ), ∃ J' ∈ pts L', RankMatrixCondition L L' φ ∧ ad L ℝ (J - matrixInProof_65 φ *ᵥ J') * matrixInProof_65 φ = 0 ∧
    (∀ x, zeroLocusGt x ∈ U ↔ ∃ y, x = φ *ᵥ y) ∧ (fun y => J + matrixInProof_65 φ *ᵥ (y - J')) '' hermitianDomain L' J' = {x ∈ hermitianDomain L J | x - J ∈ submoduleInProof_2 U} ∧
    (∃ q : ℚ, 0 < q ∧ (matrixInProof_65 φ)ᵀ * isKillingDistinct L ℝ * matrixInProof_65 φ = q • isKillingDistinct L' ℝ) ∧ ∃ P' : IntermediateFieldMatrixSubmoduleData L' J' E A ⊤, P'.μ = P.μ ∧ (P.FullImpl → P'.FullImpl)

section
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {H : LieSubalgebra ℂ 𝔤} {r : ℕ} (b : LieAlgebra.Basis (Fin r) H)
def aevalEqU (x : 𝔤) : Submodule ℂ 𝔤 := ⨆ k : ℤ, Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) k
def rangeBound (𝔥 : LieSubalgebra ℂ 𝔤) : Set (Fin r → ℤ) := {μ | TwoNegCondition_2 b.A μ ∧ ∃ x ∈ 𝔥 ⊓ H, ∀ i, ⁅x, b.e i⁆ = μ i • b.e i}
def KillingFormToSubmoduleCondition (H 𝔥 : LieSubalgebra ℂ 𝔤) : Prop := (∀ x ∈ 𝔥, (∀ y ∈ 𝔥, killingForm ℂ 𝔤 x y = 0) → x = 0) ∧
  (∀ x ∈ 𝔥, (∀ y ∈ 𝔥 ⊓ H, ⁅x, y⁆ = 0) → x ∈ H) ∧ (𝔥 ⊓ H).toSubmodule ≤ Submodule.span ℂ {x ∈ 𝔥 ⊓ H | aevalEqU x = ⊤}
end
def LieRingLieAlgebraCondition (P : ∀ {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {H : LieSubalgebra ℂ 𝔤} {r : ℕ}, LieAlgebra.Basis (Fin r) H → Prop) :
    Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsSimple ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) r
  (b : LieAlgebra.Basis (Fin r) H), P b
def RangeBoundLieSubalgebraCondition : Prop := LieRingLieAlgebraCondition fun {𝔤 _ _ H _} b => ∀ 𝔥, KillingFormToSubmoduleCondition H 𝔥 → 𝔥 ≠ ⊤ → (∃ μ ∈ rangeBound b 𝔥, μ ≠ 0) → ¬ Ab b.A (rangeBound b 𝔥) →
  ∃ x ∈ 𝔥 ⊓ H, aevalEqU x ≠ ⊤ ∧ ∃ 𝔰 : LieSubalgebra ℂ 𝔤, 𝔰 ≠ ⊥ ∧ LieAlgebra.IsKilling ℂ 𝔰 ∧ 𝔥 ≤ 𝔰.normalizer ∧ 𝔰.toSubmodule ≤ aevalEqU x
def CharZeroCardCondition : Prop := LieRingLieAlgebraCondition fun {𝔤 _ _ _ r} b => ∀ ϖ, TwoNegCondition_3 b.A ϖ → ∃ (s : Finset (Fin r → ℤ)) (ρ : 𝔤 →ₗ[ℂ] Matrix s s ℂ),
  (∀ m, m ∈ s ↔ SingleLieSubalgebraCases b.A ϖ m) ∧ (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧ ∀ i,
    ρ (b.e i) = (of fun m m' : s => if m'.1 = m.1 + Pi.single i 1 then 1 else 0) ∧ ρ (b.f i) = (ρ (b.e i))ᵀ

def ArithmeticCondition : Prop := ∃ S : Set (Fin n), (∀ i ∈ S, (L.c i).IsDiag) ∧ ∀ j, j ∈ S ↔ ∀ i ∈ S, L.c i j j = 0
def IsDomainHenselianLocalRingCondition : Prop := ∀ n, ∃ (c : ℕ) (𝒮 : Set (LieLattice n)), 𝒮.Finite ∧ (∀ L₀ ∈ 𝒮, ArithmeticCondition L₀) ∧
  ∀ (R : Type) [CommRing R] [IsDomain R] [HenselianLocalRing R] [IsAlgClosed (IsLocalRing.ResidueField R)],
    IsUnit (c.factorial : R) → ∀ C : Fin n → Matrix (Fin n) (Fin n) R, (∀ i j k, C i k j = -C j k i) →
      (∀ i j, C i * C j - C j * C i = ∑ k, C i k j • C k) → IsUnit (of fun i j => (C i * C j).trace).det →
        ∃ L₀ ∈ 𝒮, ∃ P : Matrix (Fin n) (Fin n) R, IsUnit P ∧ ∀ x, P * ad L₀ R x = (∑ k, (P *ᵥ x) k • C k) * P

end PureShimura.Lie

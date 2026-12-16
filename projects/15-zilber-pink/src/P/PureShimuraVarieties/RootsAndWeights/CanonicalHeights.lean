import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimura.MinusculeWeights
open Matrix Finset
abbrev submoduleZMod_13 (r : ℕ) := Fin r → ℤ
abbrev PrimrecConstCondition (ι : Type) := Matrix ι ι ℂ

section
variable {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (𝓜 : Set (submoduleZMod_13 r)) (ϖ : submoduleZMod_13 r)
def SubmoduleMatrixCondition (I : Finset (Fin r)) (v : submoduleZMod_13 r) : Prop := v ⬝ᵥ A *ᵥ v = 2 ∧ ∀ i ∉ I, v i = 0
def primrecSucc (I : Finset (Fin r)) (v : submoduleZMod_13 r) : ℤ := ∑ i ∈ Iᶜ, v i
def MaskCondition (I : Finset (Fin r)) : Prop := 2 ≤ #I ∧ ∀ S ⊆ I, S.Nonempty → (∀ i ∈ S, ∀ j ∈ I, A i j ≠ 0 → j ∈ S) → S = I
def wt (m : submoduleZMod_13 r) : submoduleZMod_13 r := ϖ - m ᵥ* A
structure MvPolynomialTotalDegreeCondition (I : Finset (Fin r)) (I' : Fin 2 → Finset (Fin r)) (β : Finset (submoduleZMod_13 r)) : Prop where
  sub : ∀ i, I' i ⊆ I ∧ MaskCondition A (I' i)
  aevalIdentity_12 : ∀ b ∈ β, SubmoduleMatrixCondition A I b ∧ (∀ μ ∈ 𝓜, b ⬝ᵥ μ = 0) ∧ (∀ i, Odd (primrecSucc (I' i) b)) ∧ ∀ b' ∈ β, b ≠ b' → b ⬝ᵥ A *ᵥ b' = 0
  subMembership : ∀ i v, ∀ μ ∈ 𝓜, SubmoduleMatrixCondition A I v → v ⬝ᵥ μ ≠ 0 → Even (primrecSucc (I' i) v) → SubmoduleMatrixCondition A (I' i) v
  tr : ∀ v, ∀ μ ∈ 𝓜, SubmoduleMatrixCondition A I v → v ⬝ᵥ μ ≠ 0 → (∀ b ∈ β, v ⬝ᵥ A *ᵥ b = 0) → ∃ i, Even (primrecSucc (I' i) v)
  nd : ∀ i, ∃ μ ∈ 𝓜, (∃ j ∈ I' i, μ j ≠ 0) ∧ ∀ u u', u = 0 ∨ SubmoduleMatrixCondition A I u → u' = 0 ∨ SubmoduleMatrixCondition A I u' →
    (∀ j ∈ I' i, (A *ᵥ u) j = (A *ᵥ u') j) → u ⬝ᵥ μ = u' ⬝ᵥ μ
structure submoduleInProof_90 (s : Finset (submoduleZMod_13 r)) (col : Finset (Fin r)) : Prop where
  sym : Aᵀ = A
  two : ∀ i, A i i = 2
  neg : ∀ i j, i ≠ j → A i j ≤ 0
  pos : ∀ v : submoduleZMod_13 r, v ≠ 0 → 0 < v ⬝ᵥ A *ᵥ v
  con : MaskCondition A univ
  z : 0 ∈ s ∧ ϖ ≠ 0
  ratFuncEqTop : ∀ m ∈ s, ∀ i, m + Pi.single i (wt A ϖ m i) ∈ s
  valuationLePow : ∀ m ∈ s, ∀ i, |wt A ϖ m i| ≤ 1
  totalDegreeIffEval : ∀ m ∈ s, m ≠ 0 → ∃ i, wt A ϖ m i = -1
  col : ∀ i j, i ≠ j → A i j ≠ 0 → (i ∈ col ↔ j ∉ col)
def Std {n : ℕ} (g : Fin n → Fin r) (k : Fin (n + 1)) (m : submoduleZMod_13 r) : Prop :=
  ∀ i, wt A ϖ m (g i) = (if i.castSucc = k then 1 else 0) - if i.succ = k then 1 else 0
structure HasDerivAtCondition (s : Finset (submoduleZMod_13 r)) (I' : Finset (Fin r)) (π : ℤ) {n : ℕ} (g : Fin n → Fin r) : Prop where
  aevalIff_3 : A.submatrix g g = CartanMatrix.A n ∧ 2 ≤ n ∧ ∀ i, g i ∈ I'
  ex : ∃ m ∈ s, Even (primrecSucc I' m + π) ∧ Std A ϖ g 0 m
  sep : ∀ m ∈ s, ∀ m' ∈ s, (∀ j ∈ I', wt A ϖ m j = wt A ϖ m' j) → Even (primrecSucc I' m + primrecSucc I' m')
  iso : ∀ μ ∈ 𝓜, ∀ m ∈ s, ∀ m' ∈ s, Even (primrecSucc I' m + π) → Even (primrecSucc I' m' + π) → Std A ϖ g 0 m → Std A ϖ g 0 m' →
    m ⬝ᵥ μ = m' ⬝ᵥ μ
structure matrixInProof_55 (s : Finset (submoduleZMod_13 r)) (col : Finset (Fin r)) (I' : Fin 2 → Finset (Fin r)) (β : Finset (submoduleZMod_13 r)) (π : Fin 2 → ℤ) :
    Prop where
  ws : submoduleInProof_90 A ϖ s col
  addBound_2 : MvPolynomialTotalDegreeCondition A 𝓜 univ I' β
  mu : ∀ μ ∈ 𝓜, (∀ v, SubmoduleMatrixCondition A univ v → |v ⬝ᵥ μ| ≤ 1) ∧ ∃ n, ∀ i, ∀ m ∈ s, Even (primrecSucc (I' i) m + π i) → m ⬝ᵥ μ = n ∨ m ⬝ᵥ μ = n + 1
  cd : #{m ∈ s | Even (primrecSucc (I' 0) m + π 0)} = #{m ∈ s | Even (primrecSucc (I' 1) m + π 1)}
  pr : ∃ o N, 0 < N ∧ ∀ i, o ∈ I' i ∧ #{m ∈ s | Even (primrecSucc (I' i) m + π i) ∧ wt A ϖ m o = 1} = N
  cr : (I' 0 = I' 1 ∧ π 0 = π 1 ∧ 2 * #{m ∈ s | Even (primrecSucc (I' 0) m + π 0)} ≠ #s) ∨ ∀ m ∈ s, ∀ m' ∈ s,
    (∀ b ∈ β, b ⬝ᵥ wt A ϖ m = 0 ∧ b ⬝ᵥ wt A ϖ m' = 0) → (∀ i, Even (primrecSucc (I' i) m + primrecSucc (I' i) m')) → m = m'
  withLpEqStar : ∀ i, ∃ (n : ℕ) (g : Fin n → Fin r) (β' : Finset (submoduleZMod_13 r)), MvPolynomialTotalDegreeCondition A 𝓜 (I' i) (fun _ => univ.image g) β' ∧
    HasDerivAtCondition A 𝓜 ϖ s (I' i) (π i) g
def MatrixInProof : Prop := ∃ ϖ s col I' β π, matrixInProof_55 A 𝓜 ϖ s col I' β π

variable (s : Finset (submoduleZMod_13 r)) (col : Finset (Fin r))
def mvPolynomialPolynomial_3 (v m : submoduleZMod_13 r) : ℂ := (-1) ^ ∑ i ∈ col, v i * (wt A ϖ m i - 1)
def submoduleZMod_4 (v : submoduleZMod_13 r) : PrimrecConstCondition s := of fun p q => if q.1 = p.1 + v then mvPolynomialPolynomial_3 A ϖ col v p else 0
def ofRealIdentity_4 (I : Finset (Fin r)) : Submodule ℂ (PrimrecConstCondition s) :=
  Submodule.span ℂ (submoduleZMod_4 A ϖ s col '' {v | SubmoduleMatrixCondition A I v} ∪ (fun i => diagonal fun p : s => (wt A ϖ p i : ℂ)) '' I)
def mvPolynomialInProof_6 (I : Finset (Fin r)) (π : ℤ) : Finset s := {p | Even (primrecSucc I p.1 + π)}
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (E : IntermediateField ℚ ℂ) (h : ι → ℂ) {T : Type} (ν : T → ι → ℤ)
  (𝔪 submoduleInProof_681 : Submodule ℂ (PrimrecConstCondition ι))
def DiagonalMvPolynomialCondition {a b : Type} (X : Matrix a b ℂ) : Prop := ∀ p q, X p q ∈ E
def ringHomEqSupport (ν : ι → ℤ) : PrimrecConstCondition ι := diagonal fun p => (ν p : ℂ)
def inlGtInr (U : Finset ι) : PrimrecConstCondition ι := diagonal fun p => if p ∈ U then 1 else 0
def fderivEqAdd (U : Finset ι) : PrimrecConstCondition ι := diagonal fun p => if p ∈ U then -1 else 1
def mvPolynomialInProof_2 (X : PrimrecConstCondition ι) (W : Submodule ℂ (PrimrecConstCondition ι)) : Prop := ∀ Z ∈ W, X * Z - Z * X ∈ W
def PpImpl (ν : ι → ℤ) (X : PrimrecConstCondition ι) : Prop := ∀ p q, X p q ≠ 0 → (ν q - ν p) ^ 2 = 1
def subgroupEquiv_3 (C : PrimrecConstCondition ι) : Prop := ∀ X ∈ 𝔪, C * X = X * C
structure subringInProof_5 : Prop where
  lie : ∀ X ∈ 𝔪, mvPolynomialInProof_2 X 𝔪
  ne : ∃ X ∈ 𝔪, ¬ subgroupEquiv_3 𝔪 X
  min : ∀ W ≤ 𝔪, (∀ X ∈ 𝔪, mvPolynomialInProof_2 X W) → W = ⊥ ∨ W = 𝔪
structure SingleSubmoduleCondition (K K' : PrimrecConstCondition ι) : Prop where
  inv : K * K' = 1 ∧ DiagonalMvPolynomialCondition E K ∧ DiagonalMvPolynomialCondition E K' ∧ Kᴴ * diagonal h * K = diagonal h
  mvPolynomialNeAeval : ∀ σ, K * ringHomEqSupport (ν σ) = ringHomEqSupport (ν σ) * K
  inlEqMvPolynomial : ∀ X ∈ 𝔪, K * X * K' ∈ 𝔪 ∧ K' * X * K ∈ 𝔪
structure subringInProof (U : Finset ι) : Prop where
  toPArithmeticAction : SingleSubmoduleCondition E h ν 𝔪 (fderivEqAdd U) (fderivEqAdd U)
  smImpl : subringInProof_5 submoduleInProof_681 ∧ submoduleInProof_681 ≤ 𝔪 ∧ subgroupEquiv_3 submoduleInProof_681 (inlGtInr U)
  subMembership : ∀ σ, ∀ X ∈ 𝔪, PpImpl (ν σ) X → inlGtInr U * X = X * inlGtInr U → X ∈ submoduleInProof_681
  nd : ∃ σ, ∀ W ≤ 𝔪, (∀ X ∈ submoduleInProof_681, PpImpl (ν σ) X → mvPolynomialInProof_2 X W) → mvPolynomialInProof_2 (ringHomEqSupport (ν σ)) W
  gen : ∃ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℤ) (e : Fin k → PrimrecConstCondition ι) (c : Fin k → ℂ) (μ : T → Fin k → ℤ), 2 ≤ k ∧ Bᵀ = B ∧
    B.PosDef ∧ (∀ S : Set (Fin k), S.Nonempty → (∀ i ∈ S, ∀ j, B i j ≠ 0 → j ∈ S) → S = Set.univ) ∧ (∃ σ, μ σ ≠ 0) ∧
    (∀ i, B i i = 2 ∧ e i ≠ 0 ∧ DiagonalMvPolynomialCondition E (e i) ∧ (e i)ᴴ * diagonal h + c i • (diagonal h * (e i)ᵀ) = 0 ∧
      (∀ σ, e i * ringHomEqSupport (ν σ) - ringHomEqSupport (ν σ) * e i = μ σ i • e i) ∧ ∀ j, (i ≠ j → B i j ≤ 0 ∧ e i * (e j)ᵀ = (e j)ᵀ * e i) ∧
        (e j * (e j)ᵀ - (e j)ᵀ * e j) * e i - e i * (e j * (e j)ᵀ - (e j)ᵀ * e j) = B i j • e i) ∧
    IsLeast {W : Submodule ℂ (PrimrecConstCondition ι) | (∀ X ∈ W, mvPolynomialInProof_2 X W) ∧ ∀ i, e i ∈ W ∧ (e i)ᵀ ∈ W} submoduleInProof_681
def artinLSeriesFilter (U : Fin 2 → Finset ι) (K K' : PrimrecConstCondition ι) : Prop := ∀ σ, ∀ X ∈ 𝔪, PpImpl (ν σ) X → fderivEqAdd (U 0) * X = -(X * fderivEqAdd (U 0)) →
  fderivEqAdd (U 1) * (K' * X * K) = -(K' * X * K * fderivEqAdd (U 1)) → X = 0
def addSubgroupInProof_2 (U : Fin 2 → Finset ι) (K' : PrimrecConstCondition ι) : Prop := #(U 0) = #(U 1) ∧ ∀ V : Fin 2 → Finset ι,
  (∀ i, V i = U i ∨ (V i = (U i)ᶜ ∧ #(V i) = #(U i))) → #(U 0) ≤ (inlGtInr (V 1) * K' * inlGtInr (V 0)).rank + 1
structure subfieldInProof_2 (submoduleInProof_686 : Submodule ℂ (PrimrecConstCondition ι)) (U U' : Finset ι) : Prop where
  sub : U' ⊆ U ∧ subgroupEquiv_3 submoduleInProof_686 (inlGtInr U') ∧ (∀ C, subgroupEquiv_3 submoduleInProof_681 C → C * inlGtInr U' = inlGtInr U' * C) ∧ ∀ X ∈ submoduleInProof_686, X * inlGtInr U' = 0 → X = 0
  iso : ∀ σ C, subgroupEquiv_3 submoduleInProof_686 C → inlGtInr U' * C * inlGtInr U' * ringHomEqSupport (ν σ) = ringHomEqSupport (ν σ) * (inlGtInr U' * C * inlGtInr U')
  ext : ∃ Ψ : Matrix ι ι (MvPolynomial (ι × ι) ℤ), let G := fun g : PrimrecConstCondition ι => Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)
    G 1 = 1 ∧ ∀ g : PrimrecConstCondition ι, g * (1 - inlGtInr U') = 1 - inlGtInr U' → (∀ C, subgroupEquiv_3 submoduleInProof_686 C → inlGtInr U' * C * inlGtInr U' * g = g * (inlGtInr U' * C * inlGtInr U')) →
      g.det = 1 → (∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) → G g * inlGtInr U' = g * inlGtInr U' ∧
        (∀ C, subgroupEquiv_3 submoduleInProof_686 C → C * G g = G g * C) ∧ (∀ W : Submodule ℂ (PrimrecConstCondition ι), (∀ X ∈ submoduleInProof_686, mvPolynomialInProof_2 X W) → ∃ G', G' * G g = 1 ∧
          ∀ X ∈ W, G g * X * G' ∈ W) ∧ ∀ g', g'ᵀ * diagonal h * g = diagonal h → (G g')ᵀ * diagonal h * G g = diagonal h
end

def IsTranscendenceBasisSubringCondition (P : ∀ {r : ℕ} (_ : Matrix (Fin r) (Fin r) ℤ) (_ : Set (submoduleZMod_13 r)) (_ : submoduleZMod_13 r) (s : Finset (submoduleZMod_13 r)),
    IntermediateField ℚ ℂ → (s → ℂ) → ((ℂ ≃+* ℂ) → s → ℤ) → (Finset (Fin r) → Submodule ℂ (PrimrecConstCondition s)) → Prop) : Prop :=
  ∀ r A ϖ s col (E : IntermediateField ℚ ℂ) (η : Fin r → ℝ) (μ : (ℂ ≃+* ℂ) → submoduleZMod_13 r), submoduleInProof_90 A ϖ s col →
    (∀ i, (η i : ℂ) ∈ E ∧ 0 < η i * (-1) ^ μ (.refl ℂ) i) → (∀ σ v, SubmoduleMatrixCondition A univ v → |v ⬝ᵥ μ σ| ≤ 1) →
    P A (Set.range μ) ϖ s E (fun p => ∏ i, (η i : ℂ) ^ p.1 i) (fun σ p => p.1 ⬝ᵥ μ σ) (ofRealIdentity_4 A ϖ s col)
def CanonicalHeightsImpl : Prop := IsTranscendenceBasisSubringCondition fun A 𝓜 ϖ s E h ν 𝔪 => subringInProof_5 (𝔪 univ) ∧ (∀ C, subgroupEquiv_3 (𝔪 univ) C → ∃ c : ℂ, C = c • 1) ∧
  (∀ (U : Finset s) C, (∀ X ∈ 𝔪 univ, X * inlGtInr U = inlGtInr U * X → C * X = X * C) → C * inlGtInr U = inlGtInr U * C) ∧ ∀ I I' β, MvPolynomialTotalDegreeCondition A 𝓜 I I' β →
    ∀ i π, subringInProof E h ν (𝔪 I) (𝔪 (I' i)) (mvPolynomialInProof_6 s (I' i) π) ∧ ∀ o ∈ I' i, ∀ X ∈ 𝔪 (I' i),
      (X * X * inlGtInr (mvPolynomialInProof_6 s (I' i) π)).trace * #{m ∈ s | wt A ϖ m o = 1} =
        (X * X).trace * #{m ∈ s | Even (primrecSucc (I' i) m + π) ∧ wt A ϖ m o = 1}
def SubgroupEquivMvPolynomialCondition : Prop := IsTranscendenceBasisSubringCondition fun A 𝓜 ϖ s E h ν 𝔪 => ∀ I I' β π, MvPolynomialTotalDegreeCondition A 𝓜 I I' β → ∃ K K', (∀ I₁, I ⊆ I₁ → SingleSubmoduleCondition E h ν (𝔪 I₁) K K') ∧
  (∀ C, subgroupEquiv_3 (𝔪 I) C → C * K = K * C) ∧ artinLSeriesFilter ν (𝔪 I) (fun i => mvPolynomialInProof_6 s (I' i) (π i)) K K' ∧
  ∀ col, matrixInProof_55 A 𝓜 ϖ s col I' β π → addSubgroupInProof_2 (fun i => mvPolynomialInProof_6 s (I' i) (π i)) K'
def RangeAlgebraMapCondition : Prop := IsTranscendenceBasisSubringCondition fun A 𝓜 ϖ s _ h ν 𝔪 => ∀ I' π n (g : Fin n → _), HasDerivAtCondition A 𝓜 ϖ s I' π g → MaskCondition A (univ.image g) →
  ∃ U', subfieldInProof_2 h ν (𝔪 I') (𝔪 (univ.image g)) (mvPolynomialInProof_6 s I' π) U'

end PureShimura.MinusculeWeights

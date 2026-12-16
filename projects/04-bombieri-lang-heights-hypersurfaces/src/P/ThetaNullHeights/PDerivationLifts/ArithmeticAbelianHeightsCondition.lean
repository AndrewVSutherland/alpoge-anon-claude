module
public import P.ThetaNullHeights.PDerivationLifts.MatrixConditionCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

open MvPolynomial

def BaseRedAlgebraMapOnFunData.FuncFormFormsOnFunData.IsAlgClosedPrimeCondition {g n n' : ℕ} {ι B S R K J L : Type} [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] {𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K}
    (μ : 𝒟.FuncFormFormsOnFunData J L) (r : ℕ) : Prop :=
  ∀ (z : Fin (r + 1) → 𝒟.specialisesLeLogHeight n) (γ : Fin (r + 1) → L),
    (Matrix.of fun i j => μ.form (γ i) (𝒟.formsInProof (z j))).det = 0

def MatrixSubmatrixCondition : Prop :=
  ∀ (A κ η : Type) [CommRing A] [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (j : η ↪ κ) (M : Matrix κ κ A),
    (∀ ρ : η → κ, (M.submatrix ρ j).det = 0) → M.det = 0

def SubmoduleSpanCondition_44 : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L A : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K)
    (μ : 𝒟.FuncFormFormsOnFunData J L) (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L)
    (u u' : Fin g → L → A), μ.IsAlgClosedPrimeCondition r →
    (∀ a, u a - u' a ∈ Submodule.span A (Set.range fun z => μ.finrankEqLogHeight y (𝒟.formsInProof z))) →
      μ.matrixInProof_156 y β γ u = μ.matrixInProof_156 y β γ u'

def ArithmeticAbelianHeightsCondition_357 : Prop := MatrixSubmatrixCondition → SubmoduleSpanCondition_44

def IsDomainRankCondition : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L : Type) [CommRing B] [CommRing S] [CommRing R] [IsDomain R]
    [CommRing K] [Algebra B S] [Algebra R K] (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) (μ : 𝒟.FuncFormFormsOnFunData J L),
    Module.rank R (𝒟.specialisesLeLogHeight n) ≤ r + 1 → μ.IsAlgClosedPrimeCondition r

def PrimeCharPCondition_17 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K B' S' R' K' J L σ : Type) [CommRing B]
    [CommRing S] [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S']
    [CommRing R'] [CommRing K'] [Algebra B' S'] [Algebra R' K'] [CharP R p]
    [CharP R' p] [CharP K' p] [Fintype σ] [DecidableEq σ] (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K)
    (onBaseInProof : BaseRedAlgebraMapOnFunData g n n' ι B' S' R' K') (φ : 𝒟.OnFunMatrixMatrixOnFunData onBaseInProof) (μ : 𝒟.FuncFormFormsOnFunData J L)
    (μ' : onBaseInProof.FuncFormFormsOnFunData J L) (u v : R') (f : σ → B) (W : B) (F : PartDerivationExpandOnFunData ℤ f W) (δ : B → R)
    (frameDim : Fin g → 𝒟.formsImpl) (ϖ : σ → Fin g → 𝒟.formsImpl) (δ' : B → R') (formsInProof_11 : Fin g → onBaseInProof.formsImpl)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), μ'.IsAlgClosedPrimeCondition r →
    μ.OnFunFuncCondition μ' φ u v → MapAddDepMapMulLeftEqAddData p 𝒟.base 1 δ → 𝒟.BasePartCondition p F δ frameDim ϖ →
    MapAddDepMapMulLeftEqAddData p (φ.mvPolynomialInProof_36.comp 𝒟.base) 1 δ' → φ.AlgebraMapRedCondition p 1 δ' formsInProof_11 →
      eval₂ φ.mvPolynomialInProof_36 (fun i => δ' (f i)) (μ.polynomial β γ frameDim ϖ) =
        u ^ r * v ^ (g + r) * φ.matrix.det ^ p * φ.mvPolynomialInProof_36 (𝒟.base W) ^ (p * g) *
          μ'.matrixInProof_156 (RingHom.id R') β γ fun a => μ'.finrankEqLogHeight (RingHom.id R') (formsInProof_11 a)

def MatrixConditionCondition_11 : Prop := PrimeCharPCondition_49 → MatrixCondition_5 → MatrixMatrixCondition_11 → SubmoduleSpanCondition_44 → PrimeCharPCondition_17

def PrimeCharPCondition_88 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K J L σ A : Type) [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CharP R p] [CharP K p]
    [Fintype σ] [DecidableEq σ] [CommRing A] (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) (μ : 𝒟.FuncFormFormsOnFunData J L)
    (f f' : σ → B) (W W' : B) (F : PartDerivationExpandOnFunData ℤ f W) (F' : PartDerivationExpandOnFunData ℤ f' W') (δ : B → R)
    (frameDim formsInProof_12 : Fin g → 𝒟.formsImpl) (ϖ formsInProof_11 : σ → Fin g → 𝒟.formsImpl) (y : R →+* A) (η : B → A)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), μ.IsAlgClosedPrimeCondition r →
    MapAddDepMapMulLeftEqAddData p 𝒟.base 1 δ → 𝒟.BasePartCondition p F δ frameDim ϖ → 𝒟.BasePartCondition p F' δ formsInProof_12 formsInProof_11 →
    MapAddDepMapMulLeftEqAddData p (y.comp 𝒟.base) 1 η →
      y (𝒟.base W') ^ (p * g) * eval₂ y (fun i => η (f i)) (μ.polynomial β γ frameDim ϖ) =
        y (𝒟.base W) ^ (p * g) * eval₂ y (fun i => η (f' i)) (μ.polynomial β γ formsInProof_12 formsInProof_11)

def MatrixConditionCondition_24 : Prop :=
  PrimeCharPCondition_49 → MatrixCondition_5 → MatrixMatrixCondition_11 → SubmoduleSpanCondition_44 → PrimeCharPCondition_88

def InfiniteMvPolynomialCondition_6 : Prop :=
  ∀ (k G σ : Type) [Field k] [Infinite k] [CommRing G] [Algebra k G] (P Q : MvPolynomial σ G),
    (∀ t : σ → k, eval (fun i => algebraMap k G (t i)) P = eval (fun i => algebraMap k G (t i)) Q)
      → P = Q

def InfiniteMvPolynomialCondition_4 : Prop :=
  ∀ (k T σ : Type) [Field k] [Infinite k] [CommRing T] [Algebra k T] (P : MvPolynomial σ T)
    (a : σ → T), (∀ z : k, aeval (fun i => X i + C (z • a i)) P = P) →
      ∀ (S : Type) [CommRing S] (x : T →+* S) (t : σ → S) (z : S),
        eval₂ x (fun i => t i + z * x (a i)) P = eval₂ x t P

def ArithmeticAbelianHeightsCondition_69 : Prop := InfiniteMvPolynomialCondition_6 → InfiniteMvPolynomialCondition_4

end Arithmetic.AbelianHeights.PDerivationLifts

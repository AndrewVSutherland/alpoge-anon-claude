module
public import P.ThetaNullHeights.PDerivationLifts.PrimeCharPCondition
public import P.ThetaNullHeights.SiegelMatrices.ComapSubmodule

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

def CharZeroGermCondition_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) (ε : R)
    (δ : B → R), MapAddDepMapMulLeftEqAddData p 𝒟.base ε δ → ∀ c, ∃ δ' : S → K, MapAddDepMapMulLeftEqAddData p 𝒟.red (algebraMap R K ε) δ' ∧
      (∀ b, δ' (algebraMap B S b) = algebraMap R K (δ b)) ∧
      ∀ v ∈ 𝒟.liftedAlgebraHsurj c, δ' v ∈ 𝒟.chartImpl c

def ArithmeticCondition_128 : Prop := PrimeCharPCondition_72 → CharZeroGermCondition_3

def PrimeCharPCondition_155 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K A : Type) [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] [CharP A p]
    (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) (π : S →+* A) (h : S → A), MapAddDepMapMulLeftEqAddData p π 0 h →
    (∀ b, h (algebraMap B S b) = 0) → ∃ γ : Fin g → A,
      (∀ v, h v = ∑ a, π (𝒟.derivationInProof_7 a v) ^ p * γ a) ∧
      ∀ a (m : ℕ) (u v : Fin m → S),
        (∀ b, ∑ i, u i * 𝒟.derivationInProof_7 b (v i) = if a = b then 1 else 0) →
          γ a = ∑ i, π (u i) ^ p * h (v i)

def ArithmeticAbelianHeightsCondition_257 : Prop := PrimeCharPCondition_132 → PrimeCharPCondition_155

def PrimeCharPCondition_153 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) (ε : R)
    (δ : B → R), MapAddDepMapMulLeftEqAddData p 𝒟.base ε δ → ∃ δ' : S → K, 𝒟.RedAlgebraMapMapAlgebraMapOnFunData p ε δ δ'

def ArithmeticAbelianHeightsCondition_255 : Prop := CharZeroGermCondition_3 → PrimeCharPCondition_155 → PrimeCharPCondition_153

def PrimeCharPCondition_188 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) (ε : R)
    (δ : B → R) (δ' : S → K), 𝒟.RedAlgebraMapMapAlgebraMapOnFunData p ε δ δ' → ∃ ϖ : Fin g → 𝒟.formsImpl, 𝒟.AlgebraMapRedCondition p ε δ ϖ

def ArithmeticAbelianHeightsCondition_261 : Prop := PrimeDerivationCondition → PrimeCharPCondition_155 → PrimeCharPCondition_188

def MatrixCondition_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K B' S' R' K' I : Type) [CommRing B]
    [CommRing S] [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S']
    [CommRing R'] [CommRing K'] [Algebra B' S'] [Algebra R' K'] [CharP K' p] [Fintype I]
    (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) (onBaseInProof : BaseRedAlgebraMapOnFunData g n n' ι B' S' R' K') (φ : 𝒟.OnFunMatrixMatrixOnFunData onBaseInProof)
    (ε : I → R) (δ : I → B → R) (ϖ : I → Fin g → 𝒟.formsImpl) (ε' : R') (δ' : B → R')
    (formsInProof_11 : Fin g → onBaseInProof.formsImpl) (t : I → R') (w : R'),
    (∀ i, 𝒟.AlgebraMapRedCondition p (ε i) (δ i) (ϖ i)) → φ.AlgebraMapRedCondition p ε' δ' formsInProof_11 →
    w * ε' = ∑ i, t i * φ.mvPolynomialInProof_36 (ε i) →
    (∀ b, w * δ' b = ∑ i, t i * φ.mvPolynomialInProof_36 (δ i b)) →
      ∀ a, ∃ z : onBaseInProof.specialisesLeLogHeight n, w • ∑ c, φ.matrix c a ^ p • formsInProof_11 c =
        ∑ i, t i • φ.push (ϖ i a) + onBaseInProof.formsInProof z

def LamCondition_3 : Prop := PrimeCharPCondition_155 → MatrixCondition_5

def DerivationChartCondition : Prop :=
  ∀ (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R] [CommRing K]
    [Algebra B S] [Algebra R K] (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) (E : Derivation R K K) (c : ι),
    (∀ z ∈ 𝒟.chartImpl c, E z ∈ 𝒟.chartImpl c) →
      ∃ l : Fin g → K, (∀ a, l a ∈ 𝒟.chartImpl c) ∧ ∀ z, E z = ∑ a, l a * 𝒟.field a z

def PrimeCharPCondition_186 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K),
    ∃ Ψ : Fin g → 𝒟.formsImpl →ₗ[R] 𝒟.chartImpl 𝒟.origin, (∀ b z, Ψ b (𝒟.formsInProof z) = 0) ∧
      ∀ ε δ ϖ, 𝒟.AlgebraMapRedCondition p ε δ ϖ → ∀ a b,
        Ψ b (ϖ a) = algebraMap R _ (if a = b then ε else 0)

def ArithmeticAbelianHeightsCondition_222 : Prop := PrimeCharPCondition_137 → PrimeCharPCondition_118 → DerivationChartCondition → PrimeCharPCondition_186

def MatrixMatrixCondition_11 : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L A : Type) [CommRing B] [CommRing S] [CommRing R] [CommRing K]
    [Algebra B S] [Algebra R K] [CommRing A] (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) (μ : 𝒟.FuncFormFormsOnFunData J L)
    (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L) (u : Fin g → L → A)
    (N : Matrix (Fin g) (Fin g) A),
    μ.matrixInProof_156 y β γ (fun a => ∑ c, N c a • u c) = N.det * μ.matrixInProof_156 y β γ u

def IsDomainRankCondition_2 : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L A : Type) [CommRing B] [CommRing S] [CommRing R] [IsDomain R]
    [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K)
    (μ : 𝒟.FuncFormFormsOnFunData J L) (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L)
    (u u' : Fin g → L → A), Module.rank R (𝒟.specialisesLeLogHeight n) ≤ r + 1 →
    (∀ a, u a - u' a ∈ Submodule.span A (Set.range fun z => μ.finrankEqLogHeight y (𝒟.formsInProof z))) →
      μ.matrixInProof_156 y β γ u = μ.matrixInProof_156 y β γ u'

def ArithmeticAbelianHeightsCondition_449 : Prop := IsDomainMatrixCondition → IsDomainRankCondition_2

def PrimeCharPCondition_169 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K J L σ A : Type) [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] [Fintype L] [Fintype σ]
    [Field A] (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) (μ : 𝒟.FuncFormFormsOnFunData J L) (ε : R) (δ₀ : B → R)
    (δ : σ → B → R) (frameDim : Fin g → 𝒟.formsImpl) (ϖ : σ → Fin g → 𝒟.formsImpl) (y : R →+* A) (t : σ → A)
    (e : 𝒟.chartImpl 𝒟.origin →+* A) (β : Fin r → J), μ.ArithmeticCondition → 𝒟.AlgebraMapRedCondition p ε δ₀ frameDim →
    (∀ s, 𝒟.AlgebraMapRedCondition p 0 (δ s) (ϖ s)) → y ε ≠ 0 → (∀ a, e (algebraMap R _ a) = y a) →
    LinearIndependent A (fun b => μ.finrankEqLogHeight y (𝒟.formsInProof (μ.func (β b)))) →
      ∃ γ, MvPolynomial.eval₂ y t (μ.polynomial β γ frameDim ϖ) ≠ 0

def ArithmeticAbelianHeightsCondition_301 : Prop := PrimeCharPCondition_186 → LinearIndependentMatrixCondition_2 → PrimeCharPCondition_169

def PrimeCharPCondition_49 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (B R σ : Type) [CommRing B] [CommRing R] [CharP R p] [Fintype σ]
    [DecidableEq σ] (f : σ → B) (W : B) (F : PartDerivationExpandOnFunData ℤ f W) (π : B →+* R) (δ : B → R),
    MapAddDepMapMulLeftEqAddData p π 1 δ →
      MapAddDepMapMulLeftEqAddData p π (π W ^ p) (F.partInProof_2 p π δ) ∧ (∀ i, MapAddDepMapMulLeftEqAddData p π 0 (F.partInProof p π i)) ∧
      (∀ j, F.partInProof_2 p π δ (f j) = 0) ∧
      (∀ i j, F.partInProof p π i (f j) = if i = j then π W ^ p else 0) ∧
      ∀ (A : Type) [CommRing A] [CharP A p] (x : R →+* A) (ε : A) (δ' : B → A),
        MapAddDepMapMulLeftEqAddData p (x.comp π) ε δ' → ∀ b, x (π W) ^ p * δ' b =
          ε * x (F.partInProof_2 p π δ b) + ∑ i, δ' (f i) * x (F.partInProof p π i b)

def ArithmeticAbelianHeightsCondition_415 : Prop := PrimeCharPCondition_132 → PrimeCharPCondition_49

def PrimeCharPCondition_195 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K)
    (Γ : 𝒟.DegreeAlgebraMapMemAlgebraMapOnFun) (φ : 𝒟.OnFunMatrixMatrixOnFunData 𝒟) (t : Rˣ) (z : R) (δ : B → R) (ϖ : Fin g → 𝒟.formsImpl),
    (∀ d, ∀ v ∈ Γ.degree d, φ.onFun (𝒟.red v) = ((t ^ d : Rˣ) : R) • 𝒟.red v) →
    𝒟.AlgebraMapRedCondition p 1 δ ϖ → ∃ δ' : B → R, MapAddDepMapMulLeftEqAddData p (φ.mvPolynomialInProof_36.comp 𝒟.base) 1 δ' ∧
      (∀ b ∈ Γ.integerInProof_6 1, δ' b = (t : R) ^ p * δ b + z * 𝒟.base b ^ p) ∧ φ.AlgebraMapRedCondition p 1 δ' ϖ

def ArithmeticAbelianHeightsCondition_297 : Prop := AdjoinRootCarrier → PrimeDerivationCondition → PrimeCharPCondition_195

def IdealSpanCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K B' S' R' K' J L σ : Type) [CommRing B]
    [CommRing S] [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S']
    [CommRing R'] [IsDomain R'] [CommRing K'] [Algebra B' S'] [Algebra R' K'] [CharP R p]
    [CharP R' p] [CharP K' p] [Fintype σ] [DecidableEq σ] (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K)
    (onBaseInProof : BaseRedAlgebraMapOnFunData g n n' ι B' S' R' K') (φ : 𝒟.OnFunMatrixMatrixOnFunData onBaseInProof) (μ : 𝒟.FuncFormFormsOnFunData J L)
    (μ' : onBaseInProof.FuncFormFormsOnFunData J L) (u v : R') (f : σ → B) (W : B) (F : PartDerivationExpandOnFunData ℤ f W) (δ : B → R)
    (frameDim : Fin g → 𝒟.formsImpl) (ϖ : σ → Fin g → 𝒟.formsImpl) (δ' : B → R') (formsInProof_11 : Fin g → onBaseInProof.formsImpl)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), Module.rank R' (onBaseInProof.specialisesLeLogHeight n) ≤ r + 1 →
    μ.OnFunFuncCondition μ' φ u v → MapAddDepMapMulLeftEqAddData p 𝒟.base 1 δ → 𝒟.BasePartCondition p F δ frameDim ϖ →
    MapAddDepMapMulLeftEqAddData p (φ.mvPolynomialInProof_36.comp 𝒟.base) 1 δ' → φ.AlgebraMapRedCondition p 1 δ' formsInProof_11 →
      MvPolynomial.eval₂ φ.mvPolynomialInProof_36 (fun i => δ' (f i)) (μ.polynomial β γ frameDim ϖ) =
        u ^ r * v ^ (g + r) * φ.matrix.det ^ p * φ.mvPolynomialInProof_36 (𝒟.base W) ^ (p * g) *
          μ'.matrixInProof_156 (RingHom.id R') β γ fun a => μ'.finrankEqLogHeight (RingHom.id R') (formsInProof_11 a)

def MatrixConditionCondition_30 : Prop := PrimeCharPCondition_49 → MatrixCondition_5 → MatrixMatrixCondition_11 → IsDomainRankCondition_2 → IdealSpanCondition

def PrimeIsDomainCondition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K J L σ A : Type) [CommRing B] [CommRing S]
    [CommRing R] [IsDomain R] [CommRing K] [Algebra B S] [Algebra R K] [CharP R p] [CharP K p]
    [Fintype σ] [DecidableEq σ] [CommRing A] (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) (μ : 𝒟.FuncFormFormsOnFunData J L)
    (f f' : σ → B) (W W' : B) (F : PartDerivationExpandOnFunData ℤ f W) (F' : PartDerivationExpandOnFunData ℤ f' W') (δ : B → R)
    (frameDim formsInProof_12 : Fin g → 𝒟.formsImpl) (ϖ formsInProof_11 : σ → Fin g → 𝒟.formsImpl) (y : R →+* A) (η : B → A)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), Module.rank R (𝒟.specialisesLeLogHeight n) ≤ r + 1 →
    MapAddDepMapMulLeftEqAddData p 𝒟.base 1 δ → 𝒟.BasePartCondition p F δ frameDim ϖ → 𝒟.BasePartCondition p F' δ formsInProof_12 formsInProof_11 →
    MapAddDepMapMulLeftEqAddData p (y.comp 𝒟.base) 1 η →
      y (𝒟.base W') ^ (p * g) * MvPolynomial.eval₂ y (fun i => η (f i)) (μ.polynomial β γ frameDim ϖ) =
        y (𝒟.base W) ^ (p * g) *
          MvPolynomial.eval₂ y (fun i => η (f' i)) (μ.polynomial β γ formsInProof_12 formsInProof_11)

def MatrixConditionCondition_31 : Prop := PrimeCharPCondition_49 → MatrixCondition_5 → MatrixMatrixCondition_11 → IsDomainRankCondition_2 → PrimeIsDomainCondition_2

end Arithmetic.AbelianHeights.PDerivationLifts

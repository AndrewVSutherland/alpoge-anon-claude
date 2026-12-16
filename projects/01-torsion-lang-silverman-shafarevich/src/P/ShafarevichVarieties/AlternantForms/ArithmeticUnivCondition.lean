import P.ShafarevichVarieties.JacobianCriterion.EtaleCoordinates3

noncomputable section

open MvPolynomial Topology SmoothHypersurfaces MeasureTheory
open Filter hiding map
open scoped InnerProductSpace

namespace ProjectiveVarieties

structure DepTauCardDepData where
  (N n d N' d' r q e : ℕ)
  l : Fin q → Fin r → Fin N
  S : Fin q → Fin r → Fin n → Fin N

structure GenData (σ : DepTauCardDepData) (A : Type) [CommRing A] where
  h : Fin σ.q → AddSubmonoidSubmoduleCarrier σ.N' A
  u : Fin σ.q → AddSubmonoidSubmoduleCarrier σ.N' A
  ψ : Fin σ.q → Fin σ.r → Fin σ.N → AddSubmonoidSubmoduleCarrier σ.N' A

variable {σ : DepTauCardDepData} {A J J' : Type} [CommRing A] {p : ℕ}

def GenData.toAffinePoint {B : Type} [CommRing B] (φ : A →+* B) (P : GenData σ A) : GenData σ B :=
  ⟨fun β => map φ (P.h β), fun β => map φ (P.u β), fun β i j => map φ (P.ψ β i j)⟩

def GenData.mvPolynomialEqAeval (P : GenData σ A) {k : Type} [Field k] (φ : A →+* k) (β : Fin σ.q) (x : Fin σ.N' → k) (i : Fin σ.r) :
    Fin σ.N → k := fun j => eval₂ φ x (P.ψ β i j) / eval₂ φ x (P.h β)

def GenData.natDegreeIdentity (P : GenData σ A) {k : Type} [Field k] (φ : A →+* k) (β : Fin σ.q) (x : Fin σ.N' → k)
    (w : Fin σ.r × Fin σ.n → Fin σ.N' → k) : k := eval₂ φ x (P.u β) / eval₂ φ x (P.h β) *
  (Matrix.of fun a b : Fin σ.r × Fin σ.n => ∑ m, eval₂ φ x (P.h β * pderiv m (P.ψ β b.1 (σ.S β b.1 b.2)) -
    P.ψ β b.1 (σ.S β b.1 b.2) * pderiv m (P.h β)) / eval₂ φ x (P.h β) ^ 2 * w a m).det

structure IsHomogeneousPtsSubringGenData (G : J → AddSubmonoidSubmoduleCarrier σ.N A) (G' : J' → AddSubmonoidSubmoduleCarrier σ.N' A) (P : GenData σ A) : Prop where
  hom : ∀ β, (P.h β).IsHomogeneous σ.e ∧ (P.u β).IsHomogeneous σ.e ∧
    ∀ i, P.ψ β i (σ.l β i) = P.h β ∧ ∀ j, (P.ψ β i j).IsHomogeneous σ.e
  pts : ∀ (k : Type) [Field k] (φ : A →+* k) x, subringInProof_3 (gen G') φ x → (∃ β, eval₂ φ x (P.h β) ≠ 0) ∧
    ∀ β, eval₂ φ x (P.h β) ≠ 0 → (∀ i, subringInProof_3 (gen G) φ (P.mvPolynomialEqAeval φ β x i)) ∧ ∀ β', eval₂ φ x (P.h β') ≠ 0 →
      (∀ i, ∃ t : k, P.mvPolynomialEqAeval φ β' x i = t • P.mvPolynomialEqAeval φ β x i) ∧
        ∀ w, (∀ a, w a ∈ tangent (gen G') φ x) → P.natDegreeIdentity φ β' x w = P.natDegreeIdentity φ β x w

structure ChartMvPolynomialChartAtSourceData (U : Set (Fin p → ℂ)) (G : (Fin p → ℂ) → J → addSubmonoidInProof σ.N) (G' : (Fin p → ℂ) → J' → addSubmonoidInProof σ.N')
    (P : (Fin p → ℂ) → GenData σ ℂ) : Prop where
  base : AddSubmonoidIsOpenIsOpenAnalyticOn σ.n σ.d 0 0 U G
  top : AddSubmonoidIsOpenIsOpenAnalyticOn (σ.r * σ.n) σ.d' 0 0 U G'
  holo : ∀ β, AnalyticOnNhdCoeffCondition U (fun y => (P y).h β) ∧ AnalyticOnNhdCoeffCondition U (fun y => (P y).u β) ∧ ∀ i j, AnalyticOnNhdCoeffCondition U fun y => (P y).ψ β i j
  patch : ∀ y ∈ U, IsHomogeneousPtsSubringGenData (G y) (G' y) (P y)

abbrev AddSubmonoidMultilinearMapCarrier (σ : DepTauCardDepData) (J' : Type) : Type :=
  (J' → addSubmonoidInProof σ.N') → GenData σ ℂ → ∀ j : ℕ, MultilinearMap ℂ (fun _ : Fin j => J' → addSubmonoidInProof σ.N') ProjectiveVarietiesCarrier

def valuationBound_10 (ϑ : AddSubmonoidMultilinearMapCarrier σ J') (G' : (Fin p → ℂ) → J' → addSubmonoidInProof σ.N') (P : (Fin p → ℂ) → GenData σ ℂ) (y : Fin p → ℂ) {j : ℕ}
    (v : Fin j → Fin p → ℂ) : ProjectiveVarietiesCarrier := ϑ (G' y) (P y) j fun i => elimGt σ.d' G' y (v i)

def SubmonoidCondition_4 (J J' : Type) (Q : ∀ (p : ℕ) (_ : Set (Fin p → ℂ)) (_ : (Fin p → ℂ) → J → addSubmonoidInProof σ.N)
    (_ : (Fin p → ℂ) → J' → addSubmonoidInProof σ.N') (_ : (Fin p → ℂ) → GenData σ ℂ), Prop) : Prop :=
  ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G G' P, ChartMvPolynomialChartAtSourceData U G G' P → Q p U G G' P

structure AddSubmonoidNilValuationBoundGenData (J : Type) (u u' : ℕ) (θ : AddSubmonoidIsFormCondition σ.N' J') (ϑ : AddSubmonoidMultilinearMapCarrier σ J') (ν : (J' → addSubmonoidInProof σ.N') → GenData σ ℂ → ℝ) : Prop where
  nil : SubmonoidCondition_4 J J' fun _ U _ G' P => ∀ y ∈ U, ∀ v : Fin (σ.r * σ.n + 1) → _, valuationBound_10 ϑ G' P y v = 0
  const : SubmonoidCondition_4 J J' fun _ U _ G' P => ∀ y ∈ U, ∀ᶠ y' in 𝓝 y, ν (G' y') (P y') = ν (G' y) (P y)
  step : SubmonoidCondition_4 J J' fun _ U _ G' P => ∀ y ∈ U, ∀ (j : ℕ) (v₀) (v : Fin j → _),
    ‖valuationBound_10 ϑ G' P y (Fin.cons v₀ v : Fin (j + 1) → _)‖ ≤ ν (G' y) (P y) * ‖polynomialMvPolynomial σ.d' θ G' y v₀‖ * ‖valuationBound_10 ϑ G' P y v‖
  differentiableAtGtTop : SubmonoidCondition_4 J J' fun p U _ G' P => ∀ y ∈ U, ∃ (m : ℕ) (T : (Fin p → ℂ) → (Fin m → ℂ) →ₗ[ℂ] ProjectiveVarietiesCarrier),
    (∀ a b, ContinuousAt (fun y' => ⟪T y' a, T y' b⟫_ℂ) y) ∧ Function.Injective (T y) ∧ ∀ (j : ℕ) (v : Fin j → _),
      ∃ η : (Fin p → ℂ) → Fin m → ℂ, AnalyticAt ℂ η y ∧ ∀ᶠ y' in 𝓝 y, valuationBound_10 ϑ G' P y' v = T y' (η y')
  last : SubmonoidCondition_4 J J' fun p U _ G' P => ∀ y ∈ U, ∀ (j m : ℕ) (v : Fin m → Fin j → Fin p → ℂ),
    (∀ a v₀, valuationBound_10 ϑ G' P y (Fin.cons v₀ (v a) : Fin (j + 1) → _) = 0) → 0 < matrixGram (fun a => valuationBound_10 ϑ G' P y (v a)) → ∀ w,
      AnalyticAtExpCondition (fun t => matrixGram fun a => valuationBound_10 ϑ G' P (y + t • w) (v a)) 0 0
  first : SubmonoidCondition_4 J J' fun _ U _ G' P => ∀ y ∈ U, valuationBound_10 ϑ G' P y ![] ≠ 0 → ∀ w,
    AnalyticAtExpCondition (fun t => ‖valuationBound_10 ϑ G' P (y + t • w) ![]‖ ^ 2) 0 (-(‖valuationBound_10 ϑ G' P y ![w]‖ ^ 2 / ‖valuationBound_10 ϑ G' P y ![]‖ ^ 2))
  ne : SubmonoidCondition_4 J J' fun _ U _ G' P => ∀ y ∈ U, valuationBound_10 ϑ G' P y ![] = 0 → ∀ x ∈ coneImpl (G' y), ∀ β w,
    (∀ a, w a ∈ tangent (gen (G' y)) (RingHom.id ℂ) x) → (P y).natDegreeIdentity (RingHom.id ℂ) β x w = 0
  link : ∃ B : ℝ, SubmonoidCondition_4 J J' fun p U G G' P => ∀ (G₁ : (Fin p → ℂ) → J → addSubmonoidInProof σ.N)
    (g : (Fin p → ℂ) → Matrix (Fin σ.N) (Fin σ.N) ℂ), AddSubmonoidIsOpenIsOpenAnalyticOn σ.n σ.d 0 0 U G₁ →
    (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ coneImpl (G₁ y) ↔ (g y).mulVec x ∈ coneImpl (G y)) →
    ∀ y ∈ U, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ) (R ρ : ℝ), 1 ≤ R → 0 ≤ ρ →
      (∀ m α, ‖(G₁ y m).coeff α‖ ≤ R ∧ ∀ i, ‖(elimGt σ.d G₁ y (v i) m).coeff α‖ ≤ 1) →
      (∀ x ∈ coneImpl (G₁ y), ‖x‖ = 1 → ∃ (ι : Fin (σ.N - (σ.n + 1)) → J) (κ : Fin (σ.N - (σ.n + 1)) → Fin σ.N),
        ρ ≤ ‖eval x (adjugateEqPerm (G₁ y) ι κ)‖) →
      ‖valuationBound_10 ϑ G' P y v‖ * ρ ^ (u' * j) ≤ (B * R ^ u) ^ j * ‖valuationBound_10 ϑ G' P y ![]‖
  sup : SubmonoidCondition_4 J J' fun _ U G G' P => ∀ y ∈ U, ∀ s : ℝ, (∀ x ∈ coneImpl (G' y), ∀ β, eval x ((P y).h β) ≠ 0 →
      ∀ w : Fin σ.r → Fin (σ.n + 1) → Fin σ.N → ℂ,
        (∀ i, (∀ a, w i a ∈ tangent (gen (G y)) (RingHom.id ℂ) ((P y).mvPolynomialEqAeval (RingHom.id ℂ) β x i)) ∧
          ∀ S : Fin (σ.n + 1) → Fin σ.N,
            ‖(Matrix.of fun a b => w i a (S b)).det‖ ≤ ‖(P y).mvPolynomialEqAeval (RingHom.id ℂ) β x i‖ ^ (σ.n + 1)) →
        ‖eval x ((P y).u β) / eval x ((P y).h β) *
          ∏ i, (Matrix.of fun a b => w i a ((Fin.cons (σ.l β i) (σ.S β i) : Fin (σ.n + 1) → _) b)).det‖ ≤ s) →
    ‖valuationBound_10 ϑ G' P y ![]‖ ^ 2 ≤ ν (G' y) (P y) * s ^ 2
  mass : SubmonoidCondition_4 J J' fun p U _ G' P => Nonempty (Fin σ.q) →
    ∃ (D : ℕ → Set ((Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ)))
      (x : ℕ → (Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ) → Fin σ.N' → ℂ) (β : ℕ → Fin σ.q),
      (∀ i, MeasurableSet (D i) ∧ ∀ z ∈ D i, z.1 ∈ U ∧ AnalyticAt ℂ (x i) z ∧ eval (x i z) ((P z.1).h (β i)) ≠ 0 ∧
        (∀ᶠ z' in 𝓝 z, x i z' ∈ coneImpl (G' z'.1)) ∧
        ∀ i', ∀ z' ∈ D i', ∀ t : ℂ, z'.1 = z.1 → x i' z' = t • x i z → i' = i ∧ z' = z) ∧
      ∀ y ∈ U, ENNReal.ofReal (‖valuationBound_10 ϑ G' P y ![]‖ ^ 2) ≤ ∑' i, ∫⁻ z in {z | (y, z) ∈ D i},
        ‖(P y).natDegreeIdentity (RingHom.id ℂ) (β i) (x i (y, z)) fun a => fderiv ℂ (x i) (y, z) (0, Pi.single a 1)‖ₑ ^ 2

def ArithmeticUnivCondition : Prop := ∀ N n d : ℕ, ∃ u u' : ℕ, ∀ (σ : DepTauCardDepData) (J J' : Type) [Fintype J] [Fintype J'], σ.N = N → σ.n = n →
  σ.d = d → ∃ (c : ℝ) (θ : AddSubmonoidIsFormCondition σ.N' J') (ϑ : AddSubmonoidMultilinearMapCarrier σ J') (ν : (J' → addSubmonoidInProof σ.N') → GenData σ ℂ → ℝ),
    PosContContinuousOnAnalyticOnNhdData (σ.r * σ.n) σ.d' 0 0 c θ ∧ AddSubmonoidNilValuationBoundGenData J u u' θ ϑ ν

end ProjectiveVarieties

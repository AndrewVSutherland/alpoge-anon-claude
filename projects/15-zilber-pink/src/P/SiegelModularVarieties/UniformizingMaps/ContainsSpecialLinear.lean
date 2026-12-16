import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.IsWeightedHomogeneousCondition
import P.SiegelModularVarieties.LieNormalizers.TU
import P.SiegelModularVarieties.EtaleCoordinates.Hscalar
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {G g r : ℕ} {m : Type} [Fintype m]
def AnalyticOnNhdMapsToCondition_4 (U : IooCarrierCondition G m) (β : ℂ → submoduleInProof_9 G) : Prop := AnalyticOnNhd ℂ β HsInProof ∧ Set.MapsTo β HsInProof U.Ω ∧
  ∃ C : ℝ, ∀ u ∈ HsInProof, ‖U.x (β u)‖ ≤ C * Real.exp (C * u.im)
def lamInProof (U : IooCarrierCondition G m) (φ : submoduleInProof_9 G → ℂ) : Prop := ∀ β, AnalyticOnNhdMapsToCondition_4 U β → ExpCondition_11 fun u => φ (β u)
def IsPrimeMvPolynomialCondition_2 (U : IooCarrierCondition G m) (P : Ideal (MvPolynomial m ℂ)) : Prop := P.IsPrime ∧ MvPolynomial.zeroLocus ℂ P = U.x '' U.Ω
def SubmoduleLiftCondition (U : IooCarrierCondition G m) : Prop := ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → ∃ γ ∈ U.Γ, v' = submoduleInProof_13 γ v
structure SubmoduleCompletionMeasureCondition (U : IooCarrierCondition (g + r) m) : Prop where
  baseVarInProof_4 : ∀ γ ∈ U.Γ, baseVarInProof γ ∧ (CoreCondition 4 (coeffMembership γ.1) 1 ∨ CoreCondition 4 (coeffMembership γ.1) (-1))
  mem : ∀ v ∈ U.Ω, sym v ∈ detEqUniv g r
  matrixEqFinitePlace : ∃ C : ℝ, ∀ v ∈ U.Ω, ∀ i j, |(ssImpl (sym v) i j).im| ≤ C * Real.log (2 + ‖U.x v‖)
  sep : SubmoduleLiftCondition U
  conn : IsPreconnected U.Ω
structure FullImpl (U : IooCarrierCondition G m) {v1 : submoduleInProof_9 G} (C : submonoidMatrix U v1) : Prop where
  all : C.W = U.Ω ∧ C.μ = 1
  sign : ∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, C.subgroupInProof_15 (submoduleInProof_13 γ v) = ε • (castMatrix ℂ γ * C.subgroupInProof_15 v)
  powDvdIdeal : ∀ i j, lamInProof U fun v => C.subgroupInProof_15 v i j
  isTranscendenceBasisEqTrdeg : ∀ k i j, ∃ n, ∀ v ∈ U.Ω, C.B k v i j = U.x v n
def submoduleZModIdentity (g r : ℕ) : Set (submoduleInProof_9 (g + r)) := {v | sym v ∈ detEqUniv g r}
def SymExpCondition (v : submoduleInProof_9 (g + r)) (X : ℝ) : Prop := SiegelModularVarieties.SequenceOfBlowupsCondition.TotalDegreeCondition (isTranscendenceBasisEqTrdeg (rankLeMinpoly (sym v))) X ∧ (∀ p, ‖v p‖ ≤ X) ∧
  ∀ i j, Real.exp |(ssImpl (sym v) i j).im| ≤ X
def AnalyticOnNhdCondition_2 (F : submoduleInProof_9 (g + r) → ℂ) : Prop := AnalyticOnNhd ℂ F (submoduleZModIdentity g r) ∧
  ∃ (C : ℝ) (n : ℕ), ∀ v ∈ submoduleZModIdentity g r, ∀ X : ℝ, 1 ≤ X → SymExpCondition v X → ‖F v‖ ≤ C * X ^ n
def elimCard_4 {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (𝒰 : Finset κ) : Set A := {T ∈ X | ∏ k ∈ 𝒰, θ T k ≠ 0}
def elimCard_2 {A κ : Type} (θ : A → κ → ℂ) (c₀ : κ) (𝒰 : Finset κ) (T : A) (j : Option κ) : ℂ :=
  j.elim (θ T c₀ ^ 𝒰.card / ∏ k ∈ 𝒰, θ T k) (F.totalDegreeEqAeval θ c₀ T)
def ContainsSpecialLinearImpl {M : ℕ} (𝒯 : Finset (Finset (toLexInProof g M))) (𝒰 : Finset (elimAddCases g r M)) : Prop :=
  (∃ T ∈ 𝒯, ∀ c ∈ T, (none, c) ∈ 𝒰) ∧ ∀ o, ∃ c, (o, c) ∈ 𝒰
def SubgroupSymCondition {M : ℕ} (U : IooCarrierCondition (g + r) (Option (elimAddCases g r M))) (c₀ : elimAddCases g r M) (𝒰 : Finset (elimAddCases g r M)) : Prop :=
  U.Γ = subgroupInProof_5 g r M ∧ U.Ω = sym ⁻¹' elimCard_4 (detEqUniv g r) (co M) 𝒰 ∧ U.x = fun v => elimCard_2 (co M) c₀ 𝒰 (sym v)
structure MatrixIsOpenConvexIsConnectedData (g r M L : ℕ) (c₀ : elimAddCases g r M) where
  n : ℕ
  U : IooCarrierCondition (g + r) (Fin n)
  v1 : submoduleInProof_9 (g + r)
  C : submonoidMatrix U v1
  P : Ideal (MvPolynomial (Fin n) ℂ)
  ι : elimAddCases g r M → Fin n
  mu : SubmoduleCompletionMeasureCondition U
  full : FullImpl U C
  evalIdentity_18 : IsPrimeMvPolynomialCondition_2 U P
  gam : U.Γ = subgroupInProof_5 g r L
  rat : ∀ v ∈ U.Ω, co M (sym v) c₀ ≠ 0 ∧ ∀ k, U.x v (ι k) = F.totalDegreeEqAeval (co M) c₀ (sym v) k
  cf : ∀ p, ∃ k, C.f p = ι k
end

def PolynomialDifferentiableCondition : Prop := ∀ (G : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : IooCarrierCondition G m) (Q : MvPolynomialTotalDegreeCondition_2 d (m ⊕ e))
  (S : Set (inrIdentitySubmodule G d e)) β, (∀ p ∈ S, SubMatrixRelEqCases U Q p.1 p.2) → Lift Q.h S β →
    AnalyticOnNhdMapsToCondition_4 U (fun u => (β u).2.1) ∧ ∀ j, ExpCondition_11 fun u => (β u).2.2 j
def IsOpenConvexCondition_2 : Prop := ∀ (κ : Type) [Fintype κ] (D : Set (κ → ℂ)) (f : (κ → ℂ) → ℂ), IsOpen D → Convex ℝ D →
  AnalyticOnNhd ℂ f D → IsPreconnected {v ∈ D | f v ≠ 0}
def MvPolynomialElimCardCondition : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (𝒰 : Finset κ), ∀ c₀ ∈ 𝒰,
  (∀ f : MvPolynomial (Option κ) ℂ, ∃ Φ ∈ F.isHomogeneousIdentity θ, ∀ T ∈ X,
    (Φ T ≠ 0 ↔ T ∈ elimCard_4 X θ 𝒰 ∧ MvPolynomial.eval (elimCard_2 θ c₀ 𝒰 T) f ≠ 0)) ∧
  ((∀ x : κ → ℂ, ∏ k ∈ 𝒰, x k ≠ 0 → (∀ k (P : MvPolynomial κ ℂ), P.IsHomogeneous k →
      (∀ T ∈ X, MvPolynomial.eval (θ T) P = 0) → MvPolynomial.eval x P = 0) → ∃ T ∈ X, IdealIndRenameBindData (θ T) x) →
    ∀ W, F.Subvariety X (F.isHomogeneousIdentity θ) W → (W ∩ elimCard_4 X θ 𝒰).Nonempty → ∃ P : Ideal (MvPolynomial (Option κ) ℂ), P.IsPrime ∧
      MvPolynomial.zeroLocus ℂ P ⊆ elimCard_2 θ c₀ 𝒰 '' elimCard_4 X θ 𝒰 ∧
      ∀ T ∈ elimCard_4 X θ 𝒰, (elimCard_2 θ c₀ 𝒰 T ∈ MvPolynomial.zeroLocus ℂ P ↔ T ∈ W))
def OfAddZModCondition : Prop := ∀ g r : ℕ, IsOpen (submoduleZModIdentity g r) ∧ Convex ℝ (submoduleZModIdentity g r) ∧ ∃ 𝓗 : Subalgebra ℂ (submoduleInProof_9 (g + r) → ℂ),
  (∀ F, F ∈ 𝓗 ↔ AnalyticOnNhdCondition_2 F) ∧ (∀ p, (fun v => v p) ∈ 𝓗) ∧ (∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗) ∧
    (∀ M k, (fun v => co M (sym v) k) ∈ 𝓗) ∧ ∀ F : submoduleInProof_9 g → ℂ, AnalyticOnNhdSubmoduleCondition F → (fun v => F (isTranscendenceBasisEqTrdeg (rankLeMinpoly (sym v)))) ∈ 𝓗
def IdealConditionValuationCondition : Prop := IdealCondition → OptimalSubvarieties.B1Impl → OfAddZModCondition
def ValuationConditionSymCondition : Prop := ∀ g r M c 𝒯, ValuationCondition g M c 𝒯 → (∀ c₀, ∀ v ∈ submoduleZModIdentity g r, co M (sym v) c₀ ≠ 0 → ∃ f : matrixInProof_34 (g + r) → elimAddCases g r M,
    Function.Injective (fderiv ℂ (fun y p => F.totalDegreeEqAeval (co M) c₀ (sym y) (f p)) v)) ∧
  ∀ 𝒰, ContainsSpecialLinearImpl 𝒯 𝒰 → ∀ c₀ ∈ 𝒰, ∃ U : IooCarrierCondition (g + r) (Option (elimAddCases g r M)), SubgroupSymCondition U c₀ 𝒰 ∧ SubmoduleCompletionMeasureCondition U ∧ (U.Ω.Nonempty → ∃ P, IsPrimeMvPolynomialCondition_2 U P)
def SubmoduleSpanBoundCondition_2 : Prop := TendstoFilterCondition → CharZeroSymplecticGroupCondition → MorGtIsSymmCondition → DetMatrixCondition → LieIntegralBoundCondition → SubmoduleSubalgebraSubringCondition → MBImpl → IsDomainHenselianLocalRingCondition → IsOpenConvexCondition_2 → MvPolynomialElimCardCondition → OfAddZModCondition → ValuationConditionSymCondition
def SubmoduleSpanBoundCondition : Prop := ∀ g M 𝒯, MatrixZModCondition g M 𝒯 → ∃ (C : ℝ) (n : ℕ), ∀ v ∈ submoduleInProof_11 g, ∀ X : ℝ, 1 ≤ X → SiegelModularVarieties.SequenceOfBlowupsCondition.TotalDegreeCondition v X →
  ‖spanBound M (sym v)‖⁻¹ ≤ C * X ^ n
def SubmoduleMatrixExpCondition : Prop := SiegelModularVarieties.submoduleMatrix_4 → NumberFieldIsCMCondition → SubmoduleSubalgebraSubringCondition → SubmoduleSpanBoundCondition
def FiniteDimensionalNumberField : Prop := ∀ (g r : ℕ) (m : Type) [Fintype m] (U : IooCarrierCondition (g + r) m), SubmoduleCompletionMeasureCondition U → ∀ β, AnalyticOnNhdMapsToCondition_4 U β →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → SymExpCondition (β u) (C * Real.exp (C * u.im))
def MatrixIsPreconnectedCondition_3 : Prop := MorGtIsSymmCondition → AnalyticOnNhdMapsToCondition_2 → FiniteDimensionalNumberField
def MatrixIsPreconnectedCondition_2 : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : IooCarrierCondition G m) P (f : matrixInProof_34 G → m), IsPrimeMvPolynomialCondition_2 U P → IsPreconnected U.Ω →
  (∀ j, PolynomialMvPolynomialCondition_2 U.Ω (fun v p => U.x v (f p)) fun v => U.x v j) ∧
  ∀ v1 ∈ U.Ω, Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1) → ∀ φ, AnalyticOnNhd ℂ φ U.Ω →
    (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (submoduleInProof_13 γ v) = φ v) → lamInProof U φ → PolynomialMvPolynomialCondition_2 U.Ω (fun v p => U.x v (f p)) φ
def ElimConditionHcoordEachCondition_2 : Prop := ElimCondition_3 → PolynomialMvPolynomialCondition_4 → AnalyticAtInjectiveCondition → SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialAlgebraicNumbers → hcoordEach → NumberFieldLamCondition → hscalarImpl → PolynomialDifferentiableCondition → MvPolynomialSubgroupCondition_29 → MatrixIsPreconnectedCondition_2
def ValuationConditionContainsSpecial : Prop := ∀ g r M c 𝒯, ValuationCondition g M c 𝒯 → ∀ 𝒰, ContainsSpecialLinearImpl 𝒯 𝒰 → ∀ c₀ ∈ 𝒰, ∀ U : IooCarrierCondition (g + r) (Option (elimAddCases g r M)),
  SubgroupSymCondition U c₀ 𝒰 → SubmoduleCompletionMeasureCondition U → ∃ 𝓜 : Subalgebra ℂ (submoduleInProof_9 (g + r) → ℂ), (∀ F, AnalyticOnNhdCondition_2 F → F ∈ 𝓜) ∧
    (∀ k ∈ 𝒰, (fun v => (co M (sym v) k)⁻¹) ∈ 𝓜) ∧ (∀ φ ∈ 𝓜, lamInProof U φ ∧ IsPreconnected {v ∈ U.Ω | φ v ≠ 0}) ∧
    ∀ P (f : matrixInProof_34 (g + r) → elimAddCases g r M), IsPrimeMvPolynomialCondition_2 U P → (∃ v1 ∈ U.Ω, Function.Injective
      (fderiv ℂ (fun y p => U.x y (some (f p))) v1)) → MatrixSubalgebraSubmoduleSymData U (fun p => some (f p)) 𝓜
def SubmoduleInrSubmoduleCondition_2 : Prop := OptimalSubvarieties.B1Impl → IsOpenConvexCondition_2 → OfAddZModCondition → SubmoduleSpanBoundCondition → FiniteDimensionalNumberField → MatrixIsPreconnectedCondition_2 → ValuationConditionContainsSpecial
def SubmoduleInrSubmoduleCondition : Prop := ∀ g M, 0 < M → 2 ∣ M → (∀ v ∈ submoduleInProof_11 g, ∃ y : Fin g → toLexInProof g M,
    (of fun j a => inrSubmodule (sym v) (fun i => ((y a i : ℕ) : ℂ) / M) j).det ≠ 0) ∧
  ∀ (γ : submoduleAddSubmonoid g) (ε : ℤ), ε = 1 ∨ ε = -1 → CoreCondition (2 * M ^ 2) γ.1 (ε • 1) → ∀ v ∈ submoduleInProof_11 g, ∀ c₀ c : toLexInProof g M,
    spanBound M (sym v) c₀ • inrSubmodule (sym (submoduleInProof_13 γ v)) (fun i => ((c i : ℕ) : ℂ) / M) =
      (ε * spanBound M (sym (submoduleInProof_13 γ v)) c₀) • (den γ.1 (sym v) *ᵥ inrSubmodule (sym v) fun i => ((c i : ℕ) : ℂ) / M)
def SubmoduleAddCasesCondition : Prop := IdealMvPolynomialCondition_3 → IntermediateFieldAnalyticAtCondition → IntermediateFieldInrSubmodule → CoreConditionIntermediateField → SubmoduleInrSubmoduleCondition
def addCasesSym {g r : ℕ} (M : ℕ) (c₀ : toLexInProof g M) (y : Fin g → toLexInProof g M) (c : Fin r → toLexInProof g M) (v : submoduleInProof_9 (g + r)) : Pt (g + r) :=
  of fun a => Fin.addCases
    (fun b => Fin.addCases (fun j => inrSubmodule (rankLeMinpoly (sym v)) (fun i => ((y b i : ℕ) : ℂ) / M) j / spanBound M (rankLeMinpoly (sym v)) c₀)
      (fun _ => 0) a)
    fun i => fderiv ℂ (fun x => F.totalDegreeEqAeval (co M) (none, c₀) (sym x) (some ⟨(i, i), le_rfl⟩, c i)) v
      (isTranscendenceBasisEqTrdeg (single a (Fin.natAdd g i) 1 + single (Fin.natAdd g i) a 1))
def ValuationConditionSubgroupCondition : Prop := ∀ g r M L c 𝒯, ValuationCondition g L c 𝒯 → 0 < M → 2 ∣ M → M ^ 2 ∣ L → ∀ c₀ y (k : Fin r → toLexInProof g M),
  (∀ γ ∈ subgroupInProof_5 g r L, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ submoduleZModIdentity g r, spanBound M (rankLeMinpoly (sym v)) c₀ ≠ 0 →
    addCasesSym M c₀ y k (submoduleInProof_13 γ v) = ε • (den γ.1 (sym v) * addCasesSym M c₀ y k v)) ∧
  (∀ v ∈ submoduleZModIdentity g r, spanBound M (rankLeMinpoly (sym v)) c₀ ≠ 0 → (∀ i, co M (sym v) (some ⟨(i, i), le_rfl⟩, k i) ≠ 0) →
    (of fun j a => inrSubmodule (rankLeMinpoly (sym v)) (fun i => ((y a i : ℕ) : ℂ) / M) j).det ≠ 0 → (addCasesSym M c₀ y k v).det ≠ 0) ∧
  ∃ n, 0 < n ∧ ∀ γ ∈ subgroupInProof_5 g r L, ∀ v ∈ submoduleZModIdentity g r,
    spanBound M (rankLeMinpoly (sym (submoduleInProof_13 γ v))) c₀ ^ (2 * n) = (den γ.1 (sym v)).det ^ n * spanBound M (rankLeMinpoly (sym v)) c₀ ^ (2 * n)
def MatrixSubmoduleCondition_14 : Prop := TendstoFilterCondition → CharZeroSymplecticGroupCondition → MorGtIsSymmCondition → SubmoduleSubalgebraSubringCondition → SubmoduleDenCondition_3 → OptimalSubvarieties.B1Impl → MBImpl → OfAddZModCondition → SubmoduleInrSubmoduleCondition → ValuationConditionSubgroupCondition
def MatrixSubmoduleCondition_10 : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : IooCarrierCondition G m) (f : matrixInProof_34 G → m) 𝓜, MatrixSubalgebraSubmoduleSymData U f 𝓜 →
  ∀ (W : submoduleInProof_9 G → Pt G) (ι : submoduleInProof_9 G → ℂ) (n : ℕ), 0 < n → (∀ i j, (fun v => W v i j) ∈ 𝓜) → ι ∈ 𝓜 →
    (∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω,
      W (submoduleInProof_13 γ v) = ε • (den γ.1 (sym v) * W v) ∧ ι (submoduleInProof_13 γ v) * (den γ.1 (sym v)).det ^ n = ι v) →
    ∃ δ ∈ 𝓜, (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, δ (submoduleInProof_13 γ v) = δ v) ∧ (∀ v ∈ U.Ω, (W v).det ≠ 0 → ι v ≠ 0 →
      Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v) → δ v ≠ 0) ∧
      ∀ v1 ∈ U.Ω, δ v1 ≠ 0 → ∃ C : submonoidMatrix U v1, C.f = f ∧ C.μ = 1 ∧ C.W = {v ∈ U.Ω | δ v ≠ 0} ∧
        (∀ i j, (fun v => C.subgroupInProof_15 v i j) ∈ 𝓜) ∧ ∀ γ ∈ U.Γ, (∀ v ∈ C.W, ∀ k, C.B k (submoduleInProof_13 γ v) = C.B k v) ∧
          ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, C.subgroupInProof_15 (submoduleInProof_13 γ v) = ε • (castMatrix ℂ γ * C.subgroupInProof_15 v)
def InlInrSubmoduleCondition_2 : Prop := SubmoduleSubalgebraSubringCondition → SubmoduleDenCondition_3 → inlInr_2 → MatrixSubmoduleCondition_10
def SubmoduleAnalyticOnNhdCondition_2 : Prop := ∀ (G : ℕ) (m κ : Type) [Fintype m] [Fintype κ] (U : IooCarrierCondition G m) (δ : submoduleInProof_9 G → ℂ) (ψ : submoduleInProof_9 G → κ → ℂ),
  AnalyticOnNhd ℂ δ U.Ω → AnalyticOnNhd ℂ ψ {v ∈ U.Ω | δ v ≠ 0} →
    (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, δ v ≠ 0 → δ (submoduleInProof_13 γ v) = δ v ∧ ψ (submoduleInProof_13 γ v) = ψ v) →
    ∃ U' : IooCarrierCondition G (m ⊕ Option κ), U'.Γ = U.Γ ∧ U'.Ω = {v ∈ U.Ω | δ v ≠ 0} ∧
      U'.x = fun v => Sum.elim (U.x v) fun o => o.elim (δ v)⁻¹ (ψ v)
def IsOpenDifferentiableOnCondition_2 : Prop := ∀ (κ : Type) [Fintype κ] (f : (κ → ℂ) → ℂ) (D : Set (κ → ℂ)), IsOpen D → DifferentiableOn ℂ f D →
  AnalyticOnNhd ℂ f D
def SubmonoidMatrixSubmoduleCondition : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : IooCarrierCondition G m) v1 (C : submonoidMatrix U v1) (δ : submoduleInProof_9 G → ℂ),
  AnalyticOnNhd ℂ δ U.Ω → C.W = {v ∈ U.Ω | δ v ≠ 0} → PolynomialMvPolynomialCondition_2 C.W (fun v p => U.x v (C.f p)) δ →
    (∀ γ ∈ U.Γ, ∀ v ∈ C.W, δ (submoduleInProof_13 γ v) = δ v ∧ ∀ k, C.B k (submoduleInProof_13 γ v) = C.B k v) →
    ∃ (n : ℕ) (U' : IooCarrierCondition G (Fin n)) (C' : submonoidMatrix U' v1) (ι : m → Fin n), U'.Γ = U.Γ ∧ U'.Ω = C.W ∧ C'.W = C.W ∧
      C'.μ = C.μ ∧ C'.subgroupInProof_15 = C.subgroupInProof_15 ∧ C'.f = ι ∘ C.f ∧ (∀ v j, U'.x v (ι j) = U.x v j) ∧
      ∀ k i j, ∃ l, ∀ v, C'.B k v i j = U'.x v l
def InlInrMatrixCondition : Prop := inlInr_2 → SubmoduleAnalyticOnNhdCondition_2 → SubmonoidMatrixSubmoduleCondition
def MatrixIsPreconnectedCondition : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : IooCarrierCondition G m) (f : matrixInProof_34 G → m), IsPreconnected U.Ω →
  (∃ v1 ∈ U.Ω, Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1)) →
    (∀ j, PolynomialMvPolynomialCondition_2 U.Ω (fun v p => U.x v (f p)) fun v => U.x v j) → ∃ P, IsPrimeMvPolynomialCondition_2 U P
def SymCondition_8 : Prop := IdealMvPolynomialCondition_4 → AnalyticAtInjectiveCondition → NumberFieldLamCondition → MatrixIsPreconnectedCondition
def SymCondition : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ r (c₀ : elimAddCases g r M), ∃ L, 0 < L ∧ M ∣ L ∧ ∃ 𝒞 : Set (MatrixIsOpenConvexIsConnectedData g r M L c₀), 𝒞.Finite ∧
  ∀ v ∈ submoduleZModIdentity g r, co M (sym v) c₀ ≠ 0 → ∃ X ∈ 𝒞, v ∈ X.U.Ω
def SymConditionCondition_2 : Prop := SubMembershipValuationCondition → OptimalSubvarieties.B1Impl → MBImpl → SubmoduleSymCondition → OfAddZModCondition → ValuationConditionSymCondition → ValuationConditionContainsSpecial → SubmoduleInrSubmoduleCondition → ValuationConditionSubgroupCondition → MatrixSubmoduleCondition_10 → SubmonoidMatrixSubmoduleCondition → MatrixIsPreconnectedCondition → SymCondition

end OptimalSubvarieties.UniformizingMaps

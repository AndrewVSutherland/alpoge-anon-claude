import P.TranscendenceValuations.ErgodicHeights.KernelIsSFiniteKernel

set_option autoImplicit false
noncomputable section
namespace ErgodicHeights
open MeasureTheory Filter Topology Metric Set

abbrev E (k : ℕ) := Fin k → ℂ
def B (N : ℕ) : Set (E N) := ball 0 1
def OpensDifferentiableAtToMulData {k N : ℕ} (O : Set (E k)) (ψ : E k → E N) : Prop := IsOpen O ∧ AnalyticOnNhd ℂ ψ O ∧ MapsTo ψ O (B N)
def RankMatrixCondition {k n : ℕ} (O : Set (E k)) (ψ : E k → E n) : Prop :=
  IsOpen O ∧ AnalyticOnNhd ℂ ψ O ∧ InjOn ψ O ∧ ∀ t ∈ O, Function.Injective (fderiv ℂ ψ t)

structure subringInProof_7 (N : ℕ) where
  T : ∀ {k : ℕ}, Set (E k) → (E k → E N) → Measure (E k)
  loc : ∀ {k} (O O' : Set (E k)) ψ ψ', OpensDifferentiableAtToMulData O ψ → IsOpen O' → O' ⊆ O → EqOn ψ ψ' O' → T O' ψ' = (T O ψ).restrict O'
  pull : ∀ {k} (O O' : Set (E k)) ψ γ, OpensDifferentiableAtToMulData O ψ → RankMatrixCondition O' γ → MapsTo γ O' O →
    ∀ A ⊆ O', MeasurableSet A → T O' (ψ ∘ γ) A = T O ψ (γ '' A)
  up : ∀ {k} (O K : Set (E k)), IsCompact K → K ⊆ O → ∃ C : NNReal, ∀ ψ, OpensDifferentiableAtToMulData O ψ → T O ψ K ≤ C
  cont : ∀ {k} (O : Set (E k)) (ψ : ℕ → E k → E N) ψ', (∀ l, OpensDifferentiableAtToMulData O (ψ l)) → OpensDifferentiableAtToMulData O ψ' → TendstoLocallyUniformlyOn ψ ψ' atTop O →
    ∀ χ : E k → ℝ, Continuous χ → HasCompactSupport χ → tsupport χ ⊆ O → Tendsto (fun l => ∫ t, χ t ∂T O (ψ l)) atTop (𝓝 (∫ t, χ t ∂T O ψ'))
  null : ∀ {k} (O : Set (E k)) ψ (h : E k → ℂ), OpensDifferentiableAtToMulData O ψ → IsPreconnected O → AnalyticOnNhd ℂ h O → (∃ t ∈ O, h t ≠ 0) → T O ψ {t | h t = 0} = 0

structure Box (N s κ : ℕ) where
  I : Type
  [spanBoundSubmodule : Countable I]
  β : I → E N → E N
  n : I → ℕ
  d : NNReal
  C : ℝ
  V : Set (E N)
  X : subringInProof_7 N
  M : subringInProof_7 N
  q : E N → E s
  l : E s → E κ
  hIsOpenSubsetBall : IsOpen V ∧ V ⊆ ball 0 (1 / 8)
  emb : ∀ i, RankMatrixCondition (B N) (β i) ∧ MapsTo (β i) (B N) (ball 0 (1 / 4)) ∧ MapsTo (β i) V V ∧ LipschitzOnWith (1 / 2) (β i) (B N)
  anti : ∀ i, ∀ x ∈ B N, ∀ v, ‖v‖ ≤ Real.exp (C * n i) * ‖fderiv ℂ (β i) x v‖
  disjointSpan : Pairwise fun i j => Disjoint (β i '' V) (β j '' V)
  hd : 1 < d ∧ ∀ i, 0 < n i
  sum : HasSum (fun i => ((d : ℝ) ^ (N * n i))⁻¹) 1 ∧ Summable fun i => n i * ((d : ℝ) ^ (N * n i))⁻¹
  scale : ∀ i k (O : Set (E k)) ψ, OpensDifferentiableAtToMulData O ψ →
    X.T O ψ = (d ^ (k * n i)) • X.T O (β i ∘ ψ) ∧ M.T O ψ = (d ^ (k * n i)) • M.T O (β i ∘ ψ)
  pos : X.T V id V ≠ 0
  sub : AnalyticOnNhd ℂ q (B N) ∧ AnalyticOnNhd ℂ l (q '' B N) ∧
    ∀ x ∈ B N, Function.Surjective (fderiv ℂ q x) ∧ Function.Surjective (fderiv ℂ (l ∘ q) x)
  analyticOnNhdEqOn : ∀ i, ∃ γ : E s → E s, AnalyticOnNhd ℂ γ (q '' B N) ∧ EqOn (q ∘ β i) (γ ∘ q) (B N)
  Mq : ∀ k (O : Set (E k)) ψ ψ', OpensDifferentiableAtToMulData O ψ → OpensDifferentiableAtToMulData O ψ' → EqOn (q ∘ ψ) (q ∘ ψ') O → M.T O ψ = M.T O ψ'
  existsDifferentiableOnMetric : ∃ e : Fin κ → ℂ, (∀ j, 1 < ‖e j‖) ∧ ∀ i, ∃ (c : E κ) (a : Fin κ → Fin κ → ℂ), (∀ j k, a j k ≠ 0 → ‖e k‖ < ‖e j‖) ∧
    ∀ x ∈ B N, ∀ j, l (q x) j = e j ^ n i * l (q (β i x)) j + ∑ k, a j k * l (q (β i x)) k + c j

variable {N s κ : ℕ}
def Box.μ (X : Box N s κ) : Measure (E N) := (X.X.T X.V id X.V)⁻¹ • X.X.T X.V id
def AevalNormCondition {k : ℕ} (b : ℕ) (h : E k → ℂ) (t : E k) : Prop := h =O[𝓝 t] fun u => ‖u - t‖ ^ (b + 1)
abbrev matrixInProof_7 (N b : ℕ) := Fin N → Fin (b + 1)
def mNePolynomial {b : ℕ} (c : matrixInProof_7 N b → ℂ) (z : E N) : ℂ := ∑ m, c m * ∏ i, z i ^ (m i : ℕ)
def submoduleInProof_25 (X : Box N s κ) (r' j : ℕ) (O : Set (E (r' + j))) (ψ : E (r' + j) → E N) : Prop :=
  (∀ᵐ t ∂X.X.T O ψ, j ≤ Module.finrank ℂ (LinearMap.range (fderiv ℂ (X.q ∘ ψ) t).toLinearMap)) ∧
  (∃ L : Submodule ℂ (E κ), Module.finrank ℂ L + s ≤ κ + j ∧ ∀ t ∈ O, ∀ t' ∈ O, X.l (X.q (ψ t)) - X.l (X.q (ψ t')) ∈ L) ∧
  ∀ (O₁ : Set (E r')) (O₂ : Set (E j)) (γ : E (r' + j) → E (r' + j)) (a₀ : E r'), IsOpen O₁ → IsOpen O₂ → a₀ ∈ O₁ →
    RankMatrixCondition (image2 Fin.append O₁ O₂) γ → MapsTo γ (image2 Fin.append O₁ O₂) O →
    (∀ a ∈ O₁, ∀ t ∈ O₂, X.q (ψ (γ (Fin.append a t))) = X.q (ψ (γ (Fin.append a₀ t)))) →
    ∀ S, MeasurableSet S → (X.X.T (image2 Fin.append O₁ O₂) (ψ ∘ γ) S = 0 ↔
      ∀ᵐ t ∂X.M.T O₂ (fun t => ψ (γ (Fin.append a₀ t))), X.X.T O₁ (fun a => ψ (γ (Fin.append a t))) {a | Fin.append a t ∈ S} = 0)

structure PolynomialMvPolynomialCondition (X : Box N s κ) (r : ℕ) (submoduleInProof_7 : (E r → E N) → Prop) where
  Y : Type
  [divisorsImageInr : MeasurableSpace Y]
  [sY : StandardBorelSpace Y]
  P : Measure Y
  [pPImpl : IsProbabilityMeasure P]
  T : Y ≃ᵐ Y
  inv : MeasurePreserving T P P
  a : Y → X.I
  x : Y → E N
  J : ∀ b, Y → Submodule ℂ (matrixInProof_7 N b → ℂ)
  measurableGtENNReal : (∀ i, MeasurableSet {y | a y = i}) ∧ Measurable x ∧ ∀ b c, Measurable fun y => infDist c (J b y : Set (matrixInProof_7 N b → ℂ))
  law : P.map x = X.μ
  step : ∀ᵐ y ∂P, x y = X.β (a y) (x (T y)) ∧ ∀ b c c', AevalNormCondition b (mNePolynomial c ∘ X.β (a y) - mNePolynomial c') (x (T y)) → (c ∈ J b y ↔ c' ∈ J b (T y))
  logBound_192 : ∀ η > (0 : ENNReal), ∃ (ν : Measure ℝ) (ψ : ℝ → E r → E N) (π : ℝ × E r → Y) (K : ProbabilityTheory.Kernel ℝ (E r)),
    IsFiniteMeasure ν ∧ ProbabilityTheory.IsFiniteKernel K ∧ Measurable (Function.uncurry ψ) ∧ Measurable π ∧
    (ν.compProd K).map π ≤ P ∧ 1 ≤ ν.compProd K univ + η ∧
    ∀ g, submoduleInProof_7 (ψ g) ∧ RankMatrixCondition (B r) (ψ g) ∧ MapsTo (ψ g) (B r) (B N) ∧
      (∃ O ⊆ B r, IsOpen O ∧ MapsTo (ψ g) O X.V ∧ K g = X.X.T O (ψ g)) ∧ ∀ᵐ t ∂K g,
      x (π (g, t)) = ψ g t ∧ (∀ b c, c ∈ J b (π (g, t)) ↔ AevalNormCondition b (mNePolynomial c ∘ ψ g) t) ∧
      ∀ᵐ t' ∂K g, ∀ k, a (T.symm^[k + 1] (π (g, t))) = a (T.symm^[k + 1] (π (g, t')))

end ErgodicHeights


namespace ErgodicHeights
open MeasureTheory ProbabilityTheory Filter Topology Metric Set G
open scoped Matrix.Norms.Elementwise
attribute [instance] Box.spanBoundSubmodule PolynomialMvPolynomialCondition.divisorsImageInr PolynomialMvPolynomialCondition.sY PolynomialMvPolynomialCondition.pPImpl

structure submoduleInProof_3 (N : ℕ) where
  lam : Fin N → ℝ
  b : ℕ
  top : ℝ
  pos : ∀ i, 0 < lam i ∧ lam i ≤ top ∧ top < (b + 1) * lam i
variable {N R s κ : ℕ} (Λ : submoduleInProof_3 N)
def submoduleInProof_3.wt (m : matrixInProof_7 N (Λ.b + 1)) : ℝ := ∑ i, (m i : ℕ) * Λ.lam i
def submoduleInProof_3.ι : Type := {i : matrixInProof_7 N (Λ.b + 1) × Bool // Λ.wt i.1 ≤ Λ.top ∧ (i.1 = 0 → i.2 = true)}
instance : Fintype Λ.ι := by classical exact inferInstanceAs (Fintype (Subtype _))
instance : DecidableEq Λ.ι := Classical.decEq _
def submoduleInProof_3.valuationInProof_2 (i : Λ.ι) : ℝ := Λ.wt i.1.1
def submoduleInProof_3.aevalIdentity_18 (z : E N) (i : Λ.ι) : ℝ := (if i.1.2 then Complex.re else Complex.im) (∏ j, z j ^ (i.1.1 j : ℕ))
def submoduleInProof_3.arithmeticActionImpl (g : matrixSymplecticGroup Λ.ι) (z : E N) (j : Fin N) : ℂ :=
  ∑ i : Λ.ι, if i.1.1 = Pi.single j 1 then (if i.1.2 then 1 else Complex.I) * (g.mulVec (Λ.aevalIdentity_18 z) i : ℝ) else 0
def submoduleInProof_3.subgroupEquiv (g : matrixSymplecticGroup Λ.ι) : Prop := IsUnit g ∧ (∀ i j, g i j ≠ 0 → Λ.valuationInProof_2 j ≤ Λ.valuationInProof_2 i) ∧ Differentiable ℂ (Λ.arithmeticActionImpl g) ∧ ∀ z, g.mulVec (Λ.aevalIdentity_18 z) = Λ.aevalIdentity_18 (Λ.arithmeticActionImpl g z)
def submoduleInProof_3.SubmoduleIndepCondition (φ : E N → E N) : Prop := AnalyticAt ℂ φ 0 ∧ ∀ z, Tendsto (fun t => Λ.arithmeticActionImpl (linearEquivDilatransvection Λ.valuationInProof_2 t) (φ (Λ.arithmeticActionImpl (linearEquivDilatransvection Λ.valuationInProof_2 (-t)) z))) atTop (𝓝 z)
def submoduleInProof_3.ringHomBound (Λ : submoduleInProof_3 (R + s)) : submoduleInProof_3 R := ⟨fun i => Λ.lam (Fin.castAdd s i), Λ.b, Λ.top, fun _ => Λ.pos _⟩
instance (X : Box N s κ) : MeasurableSpace X.I := ⊤
def Box.p (X : Box N s κ) : Measure X.I := Measure.sum fun i => ((X.d ^ (N * X.n i))⁻¹ : NNReal) • Measure.dirac i
def Box.τ (X : Box N s κ) : Measure (ℕ → X.I) := Measure.infinitePi fun _ => X.p

structure PosSubmoduleEquivTendstoLocallyData (X : Box (R + s) s κ) where
  Λ : submoduleInProof_3 (R + s)
  z : (ℕ → X.I) × E (R + s) → E (R + s) → E (R + s)
  A : E (R + s) → matrixSymplecticGroup Λ.ι
  F : E (R + s) → E (R + s)
  a : E (R + s) → X.I
  measurableGtENNReal : Measurable (Function.uncurry z) ∧ Measurable F ∧ Measurable a ∧ Measurable A ∧ ∀ i, ∀ x ∈ X.V, F (X.β i x) = x ∧ a (X.β i x) = i
  castNonnegDivNonneg : CharZeroCondition (X.τ.prod X.μ) (fun y => (logGtRec (a y.2) y.1, F y.2)) Λ.valuationInProof_2 fun y => A y.2
  emb : ∀ᵐ y ∂X.τ.prod X.μ, RankMatrixCondition (B _) (z y) ∧ z y y.2 = 0 ∧
    (∃ ζ : E s → E s, AnalyticOnNhd ℂ ζ (X.q '' B _) ∧ ∀ u ∈ B _, ∀ j, z y u (Fin.natAdd R j) = ζ (X.q u) j) ∧
    (∀ i, Λ.subgroupEquiv (A (X.β i y.2)) ∧ EqOn (z (logGtRec i y.1, y.2)) (Λ.arithmeticActionImpl (A (X.β i y.2)) ∘ z (y.1, X.β i y.2) ∘ X.β i) (B _)) ∧
    (∀ᵐ x ∂X.μ, ∃ g, Λ.subgroupEquiv g ∧ EqOn (z (y.1, x)) (Λ.arithmeticActionImpl g ∘ z y) (B _)) ∧
    ∀ᵐ α ∂X.τ, ∃ γ, Λ.SubmoduleIndepCondition γ ∧ z y =ᶠ[𝓝 y.2] γ ∘ z (α, y.2)
  two : ∃ G : Set ((ℕ → X.I) × E (R + s)), (∀ᵐ y ∂X.τ.prod X.μ, y ∈ G) ∧ ∀ y ∈ G, ∀ y' ∈ G,
    (y.1 = y'.1 → ∃ g, Λ.subgroupEquiv g ∧ EqOn (z y') (Λ.arithmeticActionImpl g ∘ z y) (B _)) ∧ (y.2 = y'.2 → ∃ γ, Λ.SubmoduleIndepCondition γ ∧ z y =ᶠ[𝓝 y.2] γ ∘ z y')
def modularFormCard : Prop := ∀ (R s κ : ℕ) (X : Box (R + s) s κ), Nonempty (PosSubmoduleEquivTendstoLocallyData X)

def LeadInlCarrier {X : Box N s κ} {r : ℕ} {submoduleInProof_7} (S : PolynomialMvPolynomialCondition X r submoduleInProof_7) : Prop :=
  (∀ i (c : ℕ → (b : ℕ) × (matrixInProof_7 N b → ℂ)) (D : Set (E N × (ℕ → ℝ))), MeasurableSet D →
    S.P {y | S.a (S.T.symm y) = i ∧ (S.x y, fun k => infDist (c k).2 (S.J (c k).1 y : Set _)) ∈ D} =
      X.p {i} * S.P {y | (S.x y, fun k => infDist (c k).2 (S.J (c k).1 y : Set _)) ∈ D}) ∧
  ∃ (z : E N → E N) (D k : ℕ), r + k = N ∧ RankMatrixCondition (B N) z ∧ ∀ᵐ y ∂S.P, ∃ (c : Fin k → matrixInProof_7 N D → ℂ) (ψ : E r → E N),
    Function.Surjective (fderiv ℂ (fun u i => mNePolynomial (c i) (z u)) (S.x y)) ∧ AnalyticAt ℂ ψ 0 ∧ ψ 0 = S.x y ∧ Function.Injective (fderiv ℂ ψ 0) ∧
    (∀ᶠ t in 𝓝 0, ∀ i, mNePolynomial (c i) (z (ψ t)) = 0) ∧ ∀ b c', c' ∈ S.J b y ↔ AevalNormCondition b (mNePolynomial c' ∘ ψ) 0
def ProdSubmoduleCondition {X : Box (R + s) s κ} (Z : PosSubmoduleEquivTendstoLocallyData X) : Prop := ∀ᵐ y ∂X.τ.prod X.μ, let Λ := Z.Λ.ringHomBound
  ∃ (k g : Submodule ℝ (matrixSymplecticGroup Λ.ι)) (G₁ : Submonoid (matrixSymplecticGroup Λ.ι)), AlgImpl Λ.valuationInProof_2 k ∧ (∀ u ∈ mulMembership k, Λ.subgroupEquiv u) ∧ (∃ v ∈ k, Λ.arithmeticActionImpl v 0 ≠ 0) ∧
    (∀ a ∈ G₁, Λ.subgroupEquiv a ∧ matrixInProof_16 Λ.valuationInProof_2 a ∧ a⁻¹ ∈ G₁ ∧ cjImpl a k = k ∧ cjImpl a g = g) ∧ Matrix.diagonal Λ.valuationInProof_2 ∉ g ∧
    (∀ v ∈ g, (∀ t : ℝ, NormedSpace.exp (t • v) ∈ G₁) ∧ ∀ v' ∈ g, v * v' - v' * v ∈ g) ∧
    (∀ (c : ℝ → matrixSymplecticGroup Λ.ι) v, HasDerivAt c v 0 → c 0 = 1 → (∀ᶠ t in 𝓝 0, c t ∈ G₁) → v ∈ g) ∧
    ∀ᵐ α ∂X.τ, ∃ γ, Λ.SubmoduleIndepCondition γ ∧
      (∀ᶠ u in 𝓝 y.2, X.q u = X.q y.2 → γ (fun i => Z.z (α, y.2) u (Fin.castAdd s i)) = fun i => Z.z y u (Fin.castAdd s i)) ∧
      ∀ᶠ u in 𝓝[mulMembership k] 1, ∃ u' ∈ mulMembership k, ∃ a ∈ G₁, Λ.SubmoduleIndepCondition (Λ.arithmeticActionImpl (u' * a)⁻¹ ∘ γ ∘ Λ.arithmeticActionImpl u)
def natDegreeEqEval (z : E (R + s)) : E s := fun j => z (Fin.natAdd R j)
structure SrcSubMembershipConstSrcData {X : Box (R + s) s κ} {r : ℕ} {submoduleInProof_7} (S : PolynomialMvPolynomialCondition X r submoduleInProof_7) (Z : PosSubmoduleEquivTendstoLocallyData X) where
  L : IntermediateFieldSubmoduleMatrixData Z.Λ.valuationInProof_2
  ok : L.InjOnSubmoduleCondition
  e : L.I ≃ X.I
  al : L.Ξ → ℕ → X.I
  cod : (ℕ → L.I) → E (R + s)
  c : (ℕ → X.I) → E (R + s) → E (R + s)
  b : L.Pt → matrixSymplecticGroup Z.Λ.ι
  a : L.Ξ → matrixSymplecticGroup Z.Λ.ι
  f : L.Ξ → (Fin r ↪ Fin (R + s))
  grImpl : L.Ξ → E r → E (R + s)
  pr : S.Y → L.Pt
  ρ : Measure ((ℕ → L.I) × ℝ)
  Θ : (ℕ → X.I) × (ℕ → L.I) × ℝ → L.Pt
  mp : L.p.map e = X.p ∧ MeasurePreserving al L.τ X.τ ∧ MeasurePreserving cod L.μ X.μ ∧ MeasurePreserving pr S.P L.P ∧
    IsProbabilityMeasure ρ ∧ MeasurePreserving Θ (X.τ.prod ρ) L.P
  measurableGtENNReal : Measurable (Function.uncurry c) ∧ Measurable b ∧ Measurable a ∧ ∀ φ, MeasurableSet {ξ | f ξ = φ}
  code : (∀ x, cod x ∈ closure X.V ∧ cod x = X.β (e (x 0)) (cod fun k => x (k + 1))) ∧ (∀ z, al (L.S z) = logGtRec (e z.2) (al z.1)) ∧
    (∀ ξ t, grImpl ξ t = Z.Λ.arithmeticActionImpl (a ξ) (Function.extend (f ξ) t 0)) ∧ (∀ y, matrixInProof_16 Z.Λ.valuationInProof_2 (b y)) ∧ (∀ z, al (Θ z).1 = z.1 ∧ (Θ z).2 = z.2.1) ∧
    ∀ ξ finiteIndexInProof x, al ξ = al finiteIndexInProof → L.s (ξ, x) = L.s (finiteIndexInProof, x) ∧ b (ξ, x) = b (finiteIndexInProof, x)
  fr : ∀ᵐ y ∂L.P, Z.Λ.subgroupEquiv (L.s y) ∧ Z.Λ.subgroupEquiv (b y) ∧ Z.Λ.subgroupEquiv (L.u (y.1, y.2 0)) ∧ Z.Λ.subgroupEquiv (a y.1) ∧ matrixInProof_16 Z.Λ.valuationInProof_2 (a y.1) ∧
    EqOn (c (al y.1)) (Z.Λ.arithmeticActionImpl (L.s y * b y) ∘ Z.z (al y.1, cod y.2)) (B _) ∧ (∀ g ∈ [L.s y, b y, L.a y], ∀ z z', natDegreeEqEval z = natDegreeEqEval z' ↔ natDegreeEqEval (Z.Λ.arithmeticActionImpl g z) = natDegreeEqEval (Z.Λ.arithmeticActionImpl g z')) ∧
    (b (L.T y))⁻¹ * L.a y * b y = Z.A (cod y.2) ∧ range (grImpl (L.T y).1) = Z.Λ.arithmeticActionImpl (L.a y) '' range (grImpl y.1)
  inj : ∃ G, (∀ᵐ ξ ∂L.τ, ξ ∈ G) ∧ InjOn (fun ξ => (al ξ, range (grImpl ξ))) G
  supportMemIdeal : ∀ᵐ y ∂S.P, pr (S.T y) = L.T (pr y) ∧ cod (pr y).2 = S.x y ∧ (∀ k, al (pr y).1 k = S.a (S.T.symm^[k + 1] y)) ∧
    ∃ ψ : E r → E (R + s), AnalyticAt ℂ ψ 0 ∧ ψ 0 = S.x y ∧ c (al (pr y).1) ∘ ψ =ᶠ[𝓝 0] Z.Λ.arithmeticActionImpl (L.s (pr y)) ∘ grImpl (pr y).1 ∧
      ∀ k c', c' ∈ S.J k y ↔ AevalNormCondition k (mNePolynomial c' ∘ ψ) 0
  fn : ∀ v, L.ComplIsComplStepRevData v → ∃ v' : L.Ξ → Submodule ℝ (matrixSymplecticGroup Z.Λ.ι), MeasurableInfDistCondition v' ∧ ∀ᵐ y ∂L.P, v y = v' y.1
  all : ∀ v, L.ComplIsComplStepRevData v → ∀ᵐ z ∂(X.τ.prod X.τ).prod ρ, cjImpl (b (Θ (z.1.1, z.2)))⁻¹ (v (Θ (z.1.1, z.2))) = cjImpl (b (Θ (z.1.2, z.2)))⁻¹ (v (Θ (z.1.2, z.2))) ∧
    Z.Λ.arithmeticActionImpl (b (Θ (z.1.1, z.2)))⁻¹ '' range (grImpl (Θ (z.1.1, z.2)).1) = Z.Λ.arithmeticActionImpl (b (Θ (z.1.2, z.2)))⁻¹ '' range (grImpl (Θ (z.1.2, z.2)).1)
  shift : ∃ F : (ℕ → L.I) × ℝ → (ℕ → L.I) × ℝ, MeasurePreserving (fun z => (logGtRec (e (z.2.1 0)) z.1, F z.2)) (X.τ.prod ρ) (X.τ.prod ρ) ∧
    ∀ᵐ z ∂X.τ.prod ρ, L.T (Θ z) = Θ (logGtRec (e (z.2.1 0)) z.1, F z.2)
section
variable {r' j : ℕ} {X : Box (R + s) s κ} {submoduleInProof_7 : (E (r' + j) → E (R + s)) → Prop} {S : PolynomialMvPolynomialCondition X (r' + j) submoduleInProof_7} {Z : PosSubmoduleEquivTendstoLocallyData X} (Y : SrcSubMembershipConstSrcData S Z)
def SrcSubMembershipConstSrcData.mvPolynomialEqAdjoin (ξ : Y.L.Ξ) (g : matrixSymplecticGroup Z.Λ.ι) : Set (E (r' + j)) := (Z.Λ.arithmeticActionImpl g ∘ Y.grImpl ξ) ⁻¹' (Y.c (Y.al ξ) '' B _)
def SrcSubMembershipConstSrcData.subMemSubmodule (ξ : Y.L.Ξ) (g : matrixSymplecticGroup Z.Λ.ι) : E (r' + j) → E (R + s) := Function.invFunOn (Y.c (Y.al ξ)) (B _) ∘ Z.Λ.arithmeticActionImpl g ∘ Y.grImpl ξ
def SrcSubMembershipConstSrcData.MatrixMvPolynomialMatrixZeroLocus (P : submoduleInProof_22 Y.L) : Prop := (∀ i, P.e i = X.d ^ ((r' + j) * X.n (Y.e i))) ∧ (∀ ξ finiteIndexInProof, Y.al ξ = Y.al finiteIndexInProof → P.m ξ = P.m finiteIndexInProof) ∧ ∀ᵐ ξ ∂Y.L.τ,
  (∀ g ∈ mulMembership (P.m ξ), Z.Λ.subgroupEquiv g ∧ (∀ z z', natDegreeEqEval z = natDegreeEqEval z' → natDegreeEqEval (Z.Λ.arithmeticActionImpl g z) = natDegreeEqEval (Z.Λ.arithmeticActionImpl g z')) ∧
    (g ∈ mulMembership (P.n ξ) ↔ range (natDegreeEqEval ∘ Z.Λ.arithmeticActionImpl g ∘ Y.grImpl ξ) = range (natDegreeEqEval ∘ Y.grImpl ξ))) ∧
  (∀ g ∈ mulMembership (P.l ξ), range (Z.Λ.arithmeticActionImpl g ∘ Y.grImpl ξ) = range (Y.grImpl ξ)) ∧ ∀ g, (ξ, g) ∈ P.PrimrecPrimrecRelCondition → Z.Λ.subgroupEquiv g ∧ submoduleInProof_25 X r' j (Y.mvPolynomialEqAdjoin ξ g ∩ Y.subMemSubmodule ξ g ⁻¹' X.V) (Y.subMemSubmodule ξ g) ∧
    (P.t (ξ, g)).map Y.cod = ((X.X.T (Y.mvPolynomialEqAdjoin ξ g) (Y.subMemSubmodule ξ g)).map (Y.subMemSubmodule ξ g)).restrict X.V ∧
    ∀ᵐ x ∂P.t (ξ, g), (∀ k, Y.cod (fun n => x (n + k)) ∈ X.V) ∧ Z.Λ.arithmeticActionImpl (Y.L.s (ξ, x)) 0 = Y.c (Y.al ξ) (Y.cod x)
def SrcSubMembershipConstSrcData.KeepKeepData {H : MetricSpaceCountablePolynomialDep Y.L} (W : valuationSubringTotalDegree H) : Prop := W.b = Y.b ∧ (∀ ξ finiteIndexInProof, W.pa ξ = W.pa finiteIndexInProof ↔ Y.al ξ = Y.al finiteIndexInProof) ∧
  W.Q = ((X.τ.prod X.τ).prod Y.ρ).map (fun z => (Y.Θ (z.1.1, z.2), Y.Θ (z.1.2, z.2))) ∧ ∀ᵐ z ∂W.Q, ∃ (γ : E (R + s) → E (R + s)) (d : matrixSymplecticGroup Z.Λ.ι → matrixSymplecticGroup Z.Λ.ι),
    Z.Λ.SubmoduleIndepCondition γ ∧ Z.z (Y.al z.1.1, Y.cod z.1.2) =ᶠ[𝓝 (Y.cod z.1.2)] γ ∘ Z.z (Y.al z.2.1, Y.cod z.1.2) ∧ AnalyticAt ℝ d 1 ∧
    ∀ᶠ g in 𝓝[mulMembership (cjImpl (Y.b z.1)⁻¹ (H.m z.1.1))] 1, Z.Λ.subgroupEquiv (d g) ∧ matrixInProof_16 Z.Λ.valuationInProof_2 (d g) ∧ Z.Λ.SubmoduleIndepCondition (Z.Λ.arithmeticActionImpl (W.Γ z g * d g)⁻¹ ∘ γ ∘ Z.Λ.arithmeticActionImpl g)
def SrcSubMembershipConstSrcData.ZModTailDistSigData (H K : MetricSpaceCountablePolynomialDep Y.L) : Prop := ∀ᵐ ξ ∂Y.L.τ, ∃ k : Submodule ℝ (matrixSymplecticGroup Z.Λ.ι), AlgImpl Z.Λ.valuationInProof_2 k ∧
  (∀ v, v ∈ k ↔ v ∈ K.l ξ ∧ natDegreeEqEval (Z.Λ.arithmeticActionImpl v 0) = 0) ∧ k ⊔ H.l ξ = K.l ξ ∧ (∀ v ∈ k, (∀ z, natDegreeEqEval z = 0 → Z.Λ.arithmeticActionImpl v z = 0) → v ∈ H.l ξ) ∧
  (K.l ξ ≠ H.l ξ → ∃ v ∈ k, Z.Λ.arithmeticActionImpl v 0 ≠ 0)
def SrcSubMembershipConstSrcData.ChainLiftValidData (P : submoduleInProof_22 Y.L) (H : MetricSpaceCountablePolynomialDep Y.L) : Prop := H.l = P.l ∧ H.n = P.n ∧ H.m = P.m ∧ (∀ z, H.e z = P.e z.2) ∧
  ∀ᵐ y ∂Y.L.P, (∀ᵐ g ∂H.lam y.1, (y.1, g) ∈ P.PrimrecPrimrecRelCondition) ∧ ∀ g,
    (H.κ (y.1, g)).restrict (ball (Y.L.s y) (P.r y)) = ((P.t (y.1, g)).map fun x => Y.L.s (y.1, x)).restrict (ball (Y.L.s y) (P.r y))
end
def ForAllDataInProof (p : ∀ {R s κ r' j : ℕ} {X : Box (R + s) s κ} {submoduleInProof_7 : (E (r' + j) → E (R + s)) → Prop} {S : PolynomialMvPolynomialCondition X (r' + j) submoduleInProof_7} {Z : PosSubmoduleEquivTendstoLocallyData X}, SrcSubMembershipConstSrcData S Z → Prop) : Prop :=
  ∀ (R s κ r' j : ℕ) (X : Box (R + s) s κ) (submoduleInProof_7 : (E (r' + j) → E (R + s)) → Prop) (S : PolynomialMvPolynomialCondition X (r' + j) submoduleInProof_7) (Z : PosSubmoduleEquivTendstoLocallyData X) (Y : SrcSubMembershipConstSrcData S Z),
    (∀ ψ, submoduleInProof_7 ψ → submoduleInProof_25 X r' j (B _) ψ) → p Y
def BoxSubmoduleCondition : Prop := ∀ (R s κ r : ℕ) (X : Box (R + s) s κ) (submoduleInProof_7 : (E r → E (R + s)) → Prop) (S : PolynomialMvPolynomialCondition X r submoduleInProof_7) (Z : PosSubmoduleEquivTendstoLocallyData X), Nonempty (SrcSubMembershipConstSrcData S Z)
def IsOfFinOrderExpCondition_2 : Prop := ForAllDataInProof fun Y => ∃ P, Y.MatrixMvPolynomialMatrixZeroLocus P
def AnalyticAtCarrier : Prop := ForAllDataInProof fun Y => ∀ P H, Y.MatrixMvPolynomialMatrixZeroLocus P → Y.ChainLiftValidData P H → ∃ W : valuationSubringTotalDegree H, Y.KeepKeepData W
def IdealMvPolynomialCondition_3 : Prop := ForAllDataInProof fun Y => ∀ P H K, Y.MatrixMvPolynomialMatrixZeroLocus P → Y.ChainLiftValidData P H → K.Over H → Y.ZModTailDistSigData H K
def RangeGenCondition : Prop := ForAllDataInProof fun {_ _ _ _ _ _ _ S _} Y => ∀ P (H K : MetricSpaceCountablePolynomialDep Y.L) (W : valuationSubringTotalDegree H), Y.MatrixMvPolynomialMatrixZeroLocus P → Y.ChainLiftValidData P H → K.Over H → K.IsSaturatedIdealCondition → Y.KeepKeepData W →
  (∀ᵐ ξ ∂Y.L.τ, K.l ξ = H.l ξ) → LeadInlCarrier S
def ForAllDataOverCondition : Prop := ForAllDataInProof fun {_ _ _ _ _ _ _ _ Z} Y => ∀ P H K (W : valuationSubringTotalDegree H), Y.MatrixMvPolynomialMatrixZeroLocus P → Y.ChainLiftValidData P H → K.Over H → K.IsSaturatedIdealCondition → Y.KeepKeepData W → Y.ZModTailDistSigData H K →
  ¬ (∀ᵐ ξ ∂Y.L.τ, K.l ξ = H.l ξ) → ProdSubmoduleCondition Z
def BoxSubmoduleCondition_2 : Prop := ∀ (R s κ r' j : ℕ) (X : Box (R + s) s κ) (submoduleInProof_7 : (E (r' + j) → E (R + s)) → Prop) (S : PolynomialMvPolynomialCondition X (r' + j) submoduleInProof_7) (Z : PosSubmoduleEquivTendstoLocallyData X),
  (∀ ψ, submoduleInProof_7 ψ → submoduleInProof_25 X r' j (B _) ψ) → LeadInlCarrier S ∨ ProdSubmoduleCondition Z
theorem subMembershipSubsetClosure (h1 : BoxSubmoduleCondition) (h2 : IsOfFinOrderExpCondition_2) (h3 : SubmoduleLamCondition_2) (h4 : HImageDisjointAckConditionCondition) (h5 : AnalyticAtCarrier) (h6Impl : IdealMvPolynomialCondition_3) (h7 : RangeGenCondition) (h8Impl : ForAllDataOverCondition) : BoxSubmoduleCondition_2 := by
  intro R s κ r' j X submoduleInProof_7 S Z h
  obtain ⟨Y⟩ := h1 R s κ _ X submoduleInProof_7 S Z
  obtain ⟨P, hP⟩ := h2 R s κ r' j X submoduleInProof_7 S Z Y h
  obtain ⟨H, hH⟩ := h3 _ _ Y.L P Y.ok
  obtain ⟨K, hK, hM⟩ := h4 _ _ Y.L H Y.ok
  obtain ⟨W, hW⟩ := h5 R s κ r' j X submoduleInProof_7 S Z Y h P H hP hH
  by_cases hc : ∀ᵐ ξ ∂Y.L.τ, K.l ξ = H.l ξ
  · exact .inl (h7 R s κ r' j X submoduleInProof_7 S Z Y h P H K W hP hH hK hM hW hc)
  · exact .inr (h8Impl R s κ r' j X submoduleInProof_7 S Z Y h P H K W hP hH hK hM hW (h6Impl R s κ r' j X submoduleInProof_7 S Z Y h P H K hP hH hK) hc)

end ErgodicHeights

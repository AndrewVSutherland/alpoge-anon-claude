import P.TranscendenceValuations.ErgodicHeights.IsSaturated
import P.TranscendenceValuations.ErgodicHeights.ArithmeticAction

set_option autoImplicit false
noncomputable section
namespace ErgodicHeights.W
open MvPolynomial IntermediateField ValuationHeightToolkit Filter Topology Matrix MeasureTheory

structure frameInProof (W : submoduleInProof_6) (K : W.F) (R : ℕ) where
  t : Fin R → W.Ω
  D : Fin R → Derivation ℂ W.Ω W.Ω
  kill : ∀ i, ∀ a ∈ K, D i a = 0
  dual : ∀ i j, D i (t j) = if i = j then 1 else 0
  gen : PderivGtCondition K ∧ isAlgClosedIsLocalRing (K ∪ Set.range t) = ⊤ ∧ ∃ m : AlgebraicNumbersMatrixIntermediate W.s W.d ⊤, ∀ i, t i ∈ adjoin ℂ (totalDegreeEqAeval m.y)
abbrev subringInProof_9 (k R : ℕ) := Fin k × (Fin R →₀ ℕ)
def subringInProof {k R : ℕ} {A : Type} [CommRing A] (c : ℕ) (P : MvPolynomial (subringInProof_9 k R) A) : Prop := ∀ v ∈ P.vars, 0 < v.2.degree ∧ v.2.degree ≤ c
def derivMemW {R : ℕ} {A : Type} (D : Fin R → A → A) (α : Fin R →₀ ℕ) (a : A) : A := α.toMultiset.toList.foldr D a
def cardEqAlgebraMap {R : ℕ} (α : Fin R →₀ ℕ) : ℕ := ∏ i, (α i).factorial
section
variable {W : submoduleInProof_6} {K : W.F} {R k : ℕ} (f : frameInProof W K R) (c : ℕ)
abbrev mvPolynomialWittVector_2 (W : submoduleInProof_6) (R : ℕ) := MvPolynomial (Fin R) W.Ω
def prodGt (z : Fin k → mvPolynomialWittVector_2 W R) : subringInProof_9 k R → W.Ω := fun v => (z v.1).coeff v.2
def frameInProof.aevalIdentity_6 (a : W.Ω) : mvPolynomialWittVector_2 W R :=
  ∑ α ∈ (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => c)).erase 0, monomial α (derivMemW (fun i x => f.D i x) α a / (cardEqAlgebraMap α : W.Ω))
def frameInProof.mvPolynomialPolynomial_2 (σ : W.Ω ≃ₐ[ℂ] W.Ω) (z : mvPolynomialWittVector_2 W R) : mvPolynomialWittVector_2 W R := aeval (fun i => f.aevalIdentity_6 c (σ (f.t i))) (MvPolynomial.map (σ : W.Ω →+* W.Ω) z)
def MvPolynomialSubringCondition (Z : Set (Fin k → mvPolynomialWittVector_2 W R)) : Prop := ∃ T : Set (MvPolynomial (subringInProof_9 k R) W.Ω), (∀ P ∈ T, subringInProof c P) ∧ Z = {z | ∀ P ∈ T, eval (prodGt z) P = 0}
def frameInProof.AddBoundPderivGtSubmoduleAndData (Z : Set (Fin k → mvPolynomialWittVector_2 W R)) : Prop := MvPolynomialSubringCondition c Z ∧ ∃ b, 0 < b ∧ (∀ a, (W.s ^ b) a ∈ K ↔ a ∈ K) ∧ ∀ z, f.mvPolynomialPolynomial_2 c (W.s ^ b) ∘ z ∈ Z ↔ z ∈ Z
def DifferentiableOnIccCondition (X : Fin R → mvPolynomialWittVector_2 W R) (Z : Set (Fin k → mvPolynomialWittVector_2 W R)) : Prop := ∀ P : MvPolynomial (subringInProof_9 k R) W.Ω, subringInProof c P → (∀ z ∈ Z, eval (prodGt z) P = 0) → ∀ z ∈ Z,
  ∑ v ∈ P.vars, eval (prodGt z) (pderiv v P) * (∑ j, X j * pderiv j (z v.1)).coeff v.2 = 0
def frameInProof.prodMemF : Set (Fin R → mvPolynomialWittVector_2 W R) := {X | (∀ j, (X j).coeff 0 = 0) ∧ ∀ k (Z : Set (Fin k → mvPolynomialWittVector_2 W R)), f.AddBoundPderivGtSubmoduleAndData c Z → DifferentiableOnIccCondition c X Z}
def frameInProof.dEqAdd (φ v : Fin R → W.Ω) : Prop := φ ⬝ᵥ v = 1 ∧ ∀ e, 0 < e → e ≤ c → ∃ Y ∈ f.prodMemF c, ∀ j (α : Fin R →₀ ℕ), α.degree ≤ e →
  (Y j).coeff α = ((∑ i, φ i • X i : mvPolynomialWittVector_2 W R) ^ e).coeff α * v j
def frameInProof.CoeffFrameCondition : Prop := ∀ c (Y : Fin R → mvPolynomialWittVector_2 W R), (∀ j, (Y j).coeff 0 = 0) → Y ∈ f.prodMemF c
def frameInProof.matrixInProof_44 (u : Fin R → W.Ω) (a : W.Ω) : W.Ω := ∑ i, u i * f.D i a
def frameInProof.MatrixFrameCondition (U : Submodule W.Ω (Fin R → W.Ω)) : Prop := ∃ b, 0 < b ∧ ∀ u ∈ U, ∃ u' ∈ U, ∀ a, (W.s ^ b) (f.matrixInProof_44 u a) = f.matrixInProof_44 u' ((W.s ^ b) a)
def frameInProof.MatrixFrameCondition_2 (U : Submodule W.Ω (Fin R → W.Ω)) : Prop := f.MatrixFrameCondition U ∧ ∀ u ∈ U, ∀ u' ∈ U, (fun i => f.matrixInProof_44 u (u' i) - f.matrixInProof_44 u' (u i)) ∈ U
def frameInProof.elimInProof_6 (g : Fin R → mvPolynomialWittVector_2 W R) : Prop := (∀ j, (g j).coeff 0 = 0) ∧ (of fun i j => (g i).coeff (.single j 1)).det ≠ 0 ∧
  ∀ k (Z : Set (Fin k → mvPolynomialWittVector_2 W R)), f.AddBoundPderivGtSubmoduleAndData c Z ↔ (∀ Y ∈ f.prodMemF c, DifferentiableOnIccCondition c Y Z) ∧ ∃ T : Set (MvPolynomial (subringInProof_9 k R) ℂ), (∀ P ∈ T, subringInProof c P) ∧ MvPolynomialSubringCondition c Z ∧
    ∀ z : Fin k → mvPolynomialWittVector_2 W R, aeval g ∘ z ∈ Z ↔ ∀ P ∈ T, aeval (prodGt z) P = 0
def IsClosedIsOpenCondition (K : W.F) (P : W.V → W.Ω → W.F → Prop) : Prop := ∀ (m : AlgebraicNumbersMatrixIntermediate W.s W.d ⊤) (Z : Finset W.Ω), 0 ∉ Z → ∃ (V : W.V) (D : Ideal m.S.R) (u : W.Ω) (n : ℕ),
  (∀ a ∈ K, a ∈ V) ∧ TrdegOverCondition_2 V m.y D ∧ Algebra.trdeg ℂ (m.S.R ⧸ D) + 2 = m.S.n ∧ (∀ a ∈ Z, V.valuation a = 1) ∧ u ∈ adjoin ℂ (totalDegreeEqAeval m.y) ∧ V.valuation u < 1 ∧
    (∀ a ∈ adjoin ℂ (totalDegreeEqAeval m.y), V.valuation a < 1 → V.valuation a ≤ V.valuation u) ∧ P V u (adjoin ℂ (totalDegreeEqAeval ((W.s ^ (m.b * n)) ∘ m.y)))
def frameInProof.submoduleInProof_49 (U : Submodule W.Ω (Fin R → W.Ω)) : Prop := IsClosedIsOpenCondition K fun V u F => ∃ v ∈ U, (∀ i, v i ∈ V) ∧ f.matrixInProof_44 v u = 1 ∧ ∀ a ∈ F, a ∈ V → V.valuation (f.matrixInProof_44 v a) < 1
def frameInProof.submonoidInProof_6 (U : Submodule W.Ω (Fin R → W.Ω)) : Prop := IsClosedIsOpenCondition K fun V u _ => ∀ v ∈ U, (∀ i, v i ∈ V) → V.valuation (f.matrixInProof_44 v u) < 1
def frameInProof.FrameElimCondition (U : Submodule W.Ω (Fin R → W.Ω)) (K₁ : W.F) : Prop := ∀ a, a ∈ K₁ ↔ ∀ u ∈ U, f.matrixInProof_44 u a = 0
end
def FrameElimCondition_2 (P : ∀ {W : submoduleInProof_6} {K : W.F} {R : ℕ}, frameInProof W K R → Prop) : Prop := ∀ W K R (f : frameInProof W K R), P f
def ElimSubmonoidCondition : Prop := FrameElimCondition_2 fun f => ∀ c, ∃ g, f.elimInProof_6 c g
def SubmonoidFinrankCondition : Prop := FrameElimCondition_2 fun {_ K _} f => ∀ U, f.MatrixFrameCondition_2 U → f.submonoidInProof_6 U → ¬ f.FrameElimCondition U K
def FinrankTrdegCondition : Prop := FrameElimCondition_2 fun {W K _} f => ∀ U K₁, f.MatrixFrameCondition_2 U → f.FrameElimCondition U K₁ → aevalLeMul K₁ + Module.finrank W.Ω U = aevalLeMul (⊤ : W.F) ∨
  ∃ U' < U, f.MatrixFrameCondition U' ∧ ∃ (m : AlgebraicNumbersMatrixIntermediate W.s W.d ⊤) (Z : Finset W.Ω), 0 ∉ Z ∧ ∀ (V : W.V) D (n : ℕ), TrdegOverCondition_2 V m.y D → Algebra.trdeg ℂ (m.S.R ⧸ D) + 2 = m.S.n →
    (∀ a ∈ K, a ∈ V) → (∀ a ∈ Z, V.valuation a = 1) → ∀ v ∈ U, (∀ i, v i ∈ V) →
      (∀ a ∈ adjoin ℂ (totalDegreeEqAeval ((W.s ^ (m.b * n)) ∘ m.y)), a ∈ V → V.valuation (f.matrixInProof_44 v a) < 1) → ∃ v' ∈ U', ∀ i, V.valuation (v i - v' i) < 1
def MatrixCondition_13 : Prop := FrameElimCondition_2 fun {W K _} f => SubalgebraInsertCondition_2 K ⊤ → ∀ c, (∃ φ v, f.dEqAdd c φ v) ∧ ∀ U U', f.MatrixFrameCondition U → f.MatrixFrameCondition U' →
  (∀ φ v, f.dEqAdd c φ v → v ∈ U ∨ ∀ u ∈ U', φ ⬝ᵥ u = 0) → ∃ K₁ : W.F, PderivGtCondition K₁ ∧
    (K ≤ K₁ ∧ K₁ < ⊤ ∧ (∀ u, (∀ a ∈ K₁, f.matrixInProof_44 u a = 0) → u ∈ U) ∨ K < K₁ ∧ ∀ u ∈ U', ∀ a ∈ K₁, f.matrixInProof_44 u a = 0)
def IsAlgClosedCharZeroCondition_4 : Prop := FrameElimCondition_2 fun {_ K _} f => IsSaturatedIdealCondition K ⊤ → SubalgebraInsertCondition_2 K ⊤ → f.CoeffFrameCondition

section
variable {W : submoduleInProof_6} {N s κ : ℕ}
structure SubalgebraIsOpenIsConnectedAData (W : submoduleInProof_6) (N : ℕ) where
  A : Subalgebra ℂ W.Ω
  U : Set (E N)
  ι : A →ₐ[ℂ] E N → ℂ
  op : IsOpen U ∧ IsConnected U
  analyticAtGtPolynomial : ∀ a, AnalyticOnNhd ℂ (ι a) U ∧ (a ≠ 0 → ∃ x ∈ U, ι a x ≠ 0)
def SubalgebraIsOpenIsConnectedAData.Le (b b' : SubalgebraIsOpenIsConnectedAData W N) : Prop := b'.U ⊆ b.U ∧ ∀ a : b.A, ∃ a' : b'.A, a'.1 = a.1 ∧ Set.EqOn (b'.ι a') (b.ι a) b'.U
structure SubmoduleParSubalgebraMatrixBindData (W : submoduleInProof_6) (X : Box N s κ) extends SubalgebraIsOpenIsConnectedAData W N where
  m : AlgebraicNumbersMatrixIntermediate W.s W.d ⊤
  j : m.S.ι
  t : Fin N → A
  dom : U = B N ∧ X.d = (m.S.d : NNReal) ∧ m.S.n = N + 1 ∧ m.y j ≠ 0 ∧ (∀ i, m.y i / m.y j ∈ A) ∧ ∀ a ∈ A, a ∈ adjoin ℂ (totalDegreeEqAeval m.y)
  co : ∀ i, ∀ x ∈ B N, ι (t i) x = x i
  colIdentity : ∀ i (a a' a'' : A), (W.s ^ (m.b * X.n i)) a * a'' = a' → ∀ x ∈ B N, ι a x * ι a'' (X.β i x) = ι a' (X.β i x)
def evalFderiv {R k : ℕ} (e : Fin R → Fin N) (p : E N × (Fin k → E N → ℂ)) (P : MvPolynomial (subringInProof_9 k R) (E N → ℂ)) : ℂ :=
  eval (fun (v : subringInProof_9 k R) (x : E N) => derivMemW (fun i (u : E N → ℂ) y => fderiv ℂ u y (Pi.single (e i) 1)) v.2 (p.2 v.1) x / (cardEqAlgebraMap v.2 : ℂ)) P p.1
section
variable (X : Box N s κ) {R k : ℕ} (e : Fin R → Fin N) (c : ℕ) (𝓕 : Filter (E N × (Fin k → E N → ℂ)))
def SubalgebraMvPolynomialCondition_8 : Prop := ∀ i, ∀ S ∈ 𝓕, ∀ᶠ p in 𝓕, ∃ z, (X.β i p.1, z) ∈ S ∧ ∀ l, z l ∘ X.β i =ᶠ[𝓝 p.1] p.2 l
def SubalgebraMvPolynomialCondition_9 : Prop := ∀ i, ∀ S ∈ 𝓕, ∀ᶠ p in 𝓕, ∀ x ∈ X.V, X.β i x = p.1 → ∃ z, (x, z) ∈ S ∧ ∀ l, p.2 l ∘ X.β i =ᶠ[𝓝 x] z l
def subalgebraInProof_9 (U : Set (E N)) (P : MvPolynomial (subringInProof_9 k R) (E N → ℂ)) : Prop := subringInProof c P ∧ (∀ α, AnalyticOnNhd ℂ (P.coeff α) U) ∧ (∃ α, ∃ x ∈ U, P.coeff α x ≠ 0) ∧
  ∀ᶠ p in 𝓕, p.1 ∈ U → evalFderiv e p P = 0
def IsOpenIsConnectedCondition : Prop := ∀ U ⊆ B N, IsOpen U → IsConnected U → X.μ U ≠ 0 → ∀ P, subalgebraInProof_9 e c 𝓕 U P → ∃ P', P'.support ⊆ P.support ∧ subalgebraInProof_9 e c 𝓕 (B N) P'
end
variable {X : Box N s κ} (L : SubmoduleParSubalgebraMatrixBindData W X)
def aInProof_2 (W : submoduleInProof_6) := ∀ K : W.F, PderivGtCondition K → Σ m : AlgebraicNumbersMatrixIntermediate W.s W.d K, {j : m.S.ι // m.y j ≠ 0}
def CardMonoCondition (O : W.V) (μ : aInProof_2 W) {r : ℕ} (ψ : E r → E N) : Prop := ∀ (K : W.F) (k : PderivGtCondition K) (b : SubalgebraIsOpenIsConnectedAData W N) (q : (μ K k).1.S.ι → b.A), L.toSubalgebraIsOpenIsConnectedAData.Le b →
  (∀ i, (q i).1 = (μ K k).1.y i / (μ K k).1.y (μ K k).2) → ∃ (σ : W.Ω ≃ₐ[ℂ] W.Ω) (n : ℕ), PderivGtCondition (W := W) (K.map (σ : W.Ω →ₐ[ℂ] W.Ω)) ∧ TrdegOverCondition O (K.map (σ : W.Ω →ₐ[ℂ] W.Ω)) n ∧
    ∀ᵐ t ∂X.X.T (B r) ψ, ψ t ∈ b.U → n ≤ Module.finrank ℂ (LinearMap.range (fderiv ℂ (fun u i => b.ι (q i) (ψ u)) t).toLinearMap)
end
def CharZeroFamCondition : Prop := ∀ (W : submoduleInProof_6) (N s κ : ℕ) (X : Box N s κ) (L : SubmoduleParSubalgebraMatrixBindData W X) (K : W.F) (R : ℕ) (f : frameInProof W K R) (e : Fin R → Fin N) (k c : ℕ) (𝓕 : Filter (E N × (Fin k → E N → ℂ))),
  (∀ i, f.t i = L.t (e i)) → (∀ j ∉ Set.range e, (L.t j).1 ∈ K) → (∀ a, (W.s ^ L.m.b) a ∈ K ↔ a ∈ K) →
  Tendsto Prod.fst 𝓕 (MeasureTheory.ae X.μ) → (∀ᶠ p in 𝓕, ∀ i, AnalyticAt ℂ (p.2 i) p.1) →
  SubalgebraMvPolynomialCondition_8 X 𝓕 ∨ SubalgebraMvPolynomialCondition_9 X 𝓕 ∧ IsOpenIsConnectedCondition X e c 𝓕 →
  ∃ Z : Set (Fin k → mvPolynomialWittVector_2 W R), f.AddBoundPderivGtSubmoduleAndData c Z ∧ ∀ Y : Finset W.Ω, ∃ b : SubalgebraIsOpenIsConnectedAData W N, L.toSubalgebraIsOpenIsConnectedAData.Le b ∧ ↑Y ⊆ (b.A : Set W.Ω) ∧ X.μ b.U ≠ 0 ∧
    (∀ P : MvPolynomial (subringInProof_9 k R) b.A, subringInProof c P → ((∀ z ∈ Z, aeval (prodGt z) P = 0) ↔ ∀ᶠ p in 𝓕, p.1 ∈ b.U → evalFderiv e p (MvPolynomial.map b.ι.toRingHom P) = 0)) ∧
    ∀ n (Q : Fin n → MvPolynomial (subringInProof_9 k R) b.A) (g : Fin n → E N → ℂ), (∀ i, subringInProof c (Q i) ∧ AnalyticOnNhd ℂ (g i) b.U) →
      (∀ᶠ p in 𝓕, p.1 ∈ b.U → ∑ i, g i p.1 * evalFderiv e p (MvPolynomial.map b.ι.toRingHom (Q i)) = 0) →
      LinearIndependent W.Ω (fun i (z : Z) => aeval (prodGt z.1) (Q i)) → ∀ i, Set.EqOn (g i) 0 b.U
def filterInProof_11 (H : MvPolynomialIsHomogeneousCondition) : Prop := FrameElimCondition_2 fun {W K R} f => ∀ K₀, H W K₀ → ¬ K₀ ≤ K → ∃ (ω : Fin R → W.Ω) (b : ℕ) (c : ℂ), ω ≠ 0 ∧ 0 < b ∧ (∀ i j, f.D i (ω j) = f.D j (ω i)) ∧
  ∀ i, ∑ j, (W.s ^ b) (ω j) * f.D i ((W.s ^ b) (f.t j)) = c • ω i

structure CardSubMembershipCondition where
  W : submoduleInProof_6
  O : W.V
  K : W.F
  R : ℕ
  s : ℕ
  κ : ℕ
  r : ℕ
  j : ℕ
  X : Box (R + s) s κ
  L : SubmoduleParSubalgebraMatrixBindData W X
  f : frameInProof W K R
  μ : aInProof_2 W
  S : PolynomialMvPolynomialCondition X (r + j) fun ψ => submoduleInProof_25 X r j (B _) ψ ∧ CardMonoCondition L O μ ψ
  fr : (∀ i, f.t i = L.t (Fin.castAdd s i)) ∧ (∀ i, (L.t (Fin.natAdd R i)).1 ∈ K ∧ ∀ x ∈ B _, X.q x i = x (Fin.natAdd R i)) ∧
    ∀ a, (W.s ^ L.m.b) a ∈ K ↔ a ∈ K
  hyp : OverValuationCondition_2 O ∧ IsSaturatedIdealCondition K ⊤ ∧ SubalgebraInsertCondition_2 K ⊤ ∧ IsSaturatedIdealCondition_2 O ⊤ ∧ TrdegOverCondition O ⊤ (r + j) ∧ ∀ T, PderivGtCondition T → TrdegOverCondition O T 0 → aevalLeMul T = 0
def PolynomialIdentityDistIdentity_3 (H : MvPolynomialIsHomogeneousCondition) (h : matrixInProof_38) : Prop := ¬ SubmoduleIsSaturatedCondition H h → Nonempty CardSubMembershipCondition
def PolynomialIdentityDistIdentity : Prop := ∀ (D : CardSubMembershipCondition) (Z : PosSubmoduleEquivTendstoLocallyData D.X), D.f.CoeffFrameCondition → ¬ ProdSubmoduleCondition Z
def PolynomialIdentityDistIdentity_2 : Prop := ∀ D : CardSubMembershipCondition, ¬ LeadInlCarrier D.S
theorem polynomialIdentity_2 {H h} (a : PolynomialIdentityDistIdentity_3 H h) (existsNumberFieldFinrank : modularFormCard) (e : BoxSubmoduleCondition_2) (distIdentity_6 : IsAlgClosedCharZeroCondition_4) (powEqDet : PolynomialIdentityDistIdentity) (uniformBounds_18 : PolynomialIdentityDistIdentity_2) : SubmoduleIsSaturatedCondition H h := by
  by_contra n
  obtain ⟨D⟩ := a n
  obtain ⟨Z⟩ := existsNumberFieldFinrank _ _ _ D.X
  exact (e _ _ _ _ _ _ _ D.S Z fun _ p => p.1).elim (uniformBounds_18 D) (powEqDet D Z (distIdentity_6 _ _ _ D.f D.hyp.2.1 D.hyp.2.2.1))

end ErgodicHeights.W

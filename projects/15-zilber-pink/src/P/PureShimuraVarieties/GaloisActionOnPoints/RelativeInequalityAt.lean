import P.PureShimuraVarieties.GaloisActionOnPoints.FContractibleSpace
import P.PureShimuraVarieties.LieLattices.UniformBounds
import P.PureShimuraVarieties.LieLattices.SubmoduleMatrixBinaryPolynomial
set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints
open Matrix Complex Filter Topology
open SiegelModularVarieties (IdealIndRenameBindData)
open AutomorphicForms (adjoinEqA)

section
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : ι → E → E)
def natDegreeBound (x : ι) (F : E → ℂ) : E → ℂ := fun p => fderiv ℂ F p (V x p)
def jt (w : List ι) (F : E → ℂ) : E → ℂ := w.foldr (natDegreeBound V) F
def AnalyticAtFilterCondition (σ : ℂ ≃+* ℂ) (τ : ι → ι) (p p' : E) (F F' : E → ℂ) : Prop :=
  AnalyticAt ℂ F p ∧ AnalyticAt ℂ F' p' ∧ ∀ w, σ (jt V w F p) = jt V (w.map τ) F' p'
def filterInProof (p : E) (F : E → ℂ) : Prop := ∃ (m : ℕ) (u : E → Fin m → ℂ) (i₀ : Fin m), F =ᶠ[𝓝 p] (u · i₀) ∧ ∀ i,
  AnalyticAt ℂ (u · i) p ∧ ∀ x, ∃ P : MvPolynomial (Fin m) ℂ, natDegreeBound V x (u · i) =ᶠ[𝓝 p] fun q => MvPolynomial.eval (u q) P
end
def ElimInrCondition_3 (P : ∀ {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E], (ι → E → E) → Prop) : Prop :=
  ∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (V : ι → E → E),
    (∀ x p, AnalyticAt ℂ (V x) p) → P V
structure HasDerivAtCondition (D : Dt) extends MonodromyFramework.MatrixIsOpenConvexIsConnectedData D where
  A : Matrix (Fin N) (Fin D.n) ℂ
  differentiableOnIdentity : A * B = 1 ∧ B * A = D.pm D.y₀
section
variable {D : Dt} (K : HasDerivAtCondition D)
def HasDerivAtCondition.V (x : ℂ × MatrixMvPolynomialCondition D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) : ℂ × (Fin K.N → ℂ) :=
  (p.1 * (x.1 - (D.natDegreeNeEval_2 D.y₀ * ad D.L ℂ (D.e2 (-(K.B *ᵥ p.2)) *ᵥ x.2)).trace), K.A *ᵥ (D.e2 (-(K.B *ᵥ p.2)) *ᵥ x.2))
def HasDerivAtCondition.hat (k : ℕ) (f : DerivationMatrixCondition D) (p : ℂ × (Fin K.N → ℂ)) : ℂ := p.1 ^ k * f (K.pt p.2)
def HasDerivAtCondition.derivationMvPolynomial (k : ℕ) (x : MatrixMvPolynomialCondition D.n ℂ) (f : DerivationMatrixCondition D) : DerivationMatrixCondition D := fun y => natDegreeBound K.V (0, x) (K.hat k f) (1, K.cd y)
def numberFieldHeight.τ (c : numberFieldHeight D) (x : ℂ × MatrixMvPolynomialCondition D.n ℂ) : ℂ × MatrixMvPolynomialCondition D.n ℂ := (c.σ x.1, c.h *ᵥ (c.σ ∘ x.2))
def HasDerivAtCondition.G (c : numberFieldHeight D) := AnalyticAtFilterCondition K.V c.σ c.τ (1, K.cd c.y) (c.s, K.cd c.y')
def HasDerivAtCondition.J (c : numberFieldHeight D) (k : ℕ) (f f' : DerivationMatrixCondition D) : Prop := K.G c (K.hat k f) (K.hat k f')
def HasDerivAtCondition.idealInProof_4 (c : numberFieldHeight D) {κ : Type} (k : ℕ) (θ θ' : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) : Prop := ∀ i, K.J c k (θ · i) (θ' · i)
def HasDerivAtCondition.lam (c : numberFieldHeight D) : ℂ := c.s * (K.A.map star * c.h * (D.e2 (D.co D.y₀ c.y) * K.B.map star).map c.σ).det
variable (D)
def valuationStrictBound (h : FlipCondition D.n ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : MatrixMvPolynomialCondition D.n ℝ := Classical.epsilon (N.ComapIdentitySubmoduleCondition D h y)
def isHomogeneousEqEval_3 (h : FlipCondition D.n ℂ) (k : ℕ) (f : DerivationMatrixCondition D) : DerivationMatrixCondition D := fun y => f (valuationStrictBound D h y) / D.castGt h y ^ k
def idealMatrix {κ : Type} (g : FlipCondition D.n ℚ) (k : ℕ) (f : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) (i : κ) : ℂ := idealInProof D (matrixInProof_4 g) k (f · i) y
def idealEqFinrank (g : FlipCondition D.n ℚ) : FlipCondition D.n ℂ := (matrixInProof_4 g).map ofReal
def ModelEmbZetaZetaData (k : ℕ) (G : MatrixMvPolynomialCondition D.n ℝ → FlipCondition D.n ℂ) : Prop := (∀ i j, (G · i j) ∈ D.castGtDet) ∧ ∀ y ∈ D.X,
  (1 - D.natDegreeNeEval_2 y) * G y * D.natDegreeNeEval_2 D.y₀ = 0 ∧ ∀ γ ∈ D.subMembership 3, G (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ k • (adjoinEqA D γ * G y)
def submoduleInProof_28 (S : Set (MatrixMvPolynomialCondition D.n ℝ)) : Prop := ∀ x ∈ S, x ∈ D.X ∧ S ∈ 𝓝[D.X] x
def AlgebraicNumbersCondition (α : FlipCondition D.n ℚ) (y : MatrixMvPolynomialCondition D.n ℝ) (x : MatrixMvPolynomialCondition D.n ℚ) : Prop := SubsemiringDepSubringCondition D α ∧ matrixInProof_4 α *ᵥ y = y ∧ α ∈ Algebra.adjoin ℚ {ad D.L ℚ x}
end
def ProCondition (P : ∀ {D : Dt} (_ : HasDerivAtCondition D) (_ : ℕ) {r : ℕ}, (MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) → Prop) : Prop :=
  ∀ (D : Dt) K k r θ, BsImpl (D := D) 3 k θ → @P D K k r θ

def SubringCondition_9 : Prop := ElimInrCondition_3 fun {E ι} _ _ V => ∀ σ τ p p', (∃ S : Subring ((E → ℂ) × (E → ℂ)), ∀ a, a ∈ S ↔ AnalyticAtFilterCondition V σ τ p p' a.1 a.2) ∧
  (∀ a, AnalyticAtFilterCondition V σ τ p p' (fun _ => a) fun _ => σ a) ∧ (∀ F F', AnalyticAtFilterCondition V σ τ p p' F F' → (∀ x, AnalyticAtFilterCondition V σ τ p p' (natDegreeBound V x F) (natDegreeBound V (τ x) F')) ∧
    (F p ≠ 0 → AnalyticAtFilterCondition V σ τ p p' F⁻¹ F'⁻¹) ∧ (∀ G G', F =ᶠ[𝓝 p] G → F' =ᶠ[𝓝 p'] G' → AnalyticAtFilterCondition V σ τ p p' G G') ∧
    ((Function.Surjective fun x => V (τ x) p') → F =ᶠ[𝓝 p] 0 → F' =ᶠ[𝓝 p'] 0)) ∧
  (∀ T : Set ((E → ℂ) × (E → ℂ)), (∀ a ∈ T, AnalyticAt ℂ a.1 p ∧ AnalyticAt ℂ a.2 p' ∧ σ (a.1 p) = a.2 p' ∧ ∀ x,
    ∃ b ∈ Subring.closure T, natDegreeBound V x a.1 =ᶠ[𝓝 p] b.1 ∧ natDegreeBound V (τ x) a.2 =ᶠ[𝓝 p'] b.2) → ∀ a ∈ T, AnalyticAtFilterCondition V σ τ p p' a.1 a.2) ∧
  ∀ Φ : E → E, AnalyticAt ℂ Φ p → Φ p = p' → (∀ x, ∀ᶠ q in 𝓝 p, fderiv ℂ Φ q (V x q) = V (τ x) (Φ q)) →
    ∀ F, AnalyticAt ℂ F p' → AnalyticAtFilterCondition V (.refl ℂ) τ p p' (F ∘ Φ) F
def ElimValuationSubringCondition : Prop := ElimInrCondition_3 fun {_ ι} _ _ V => ∀ p F, filterInProof V p F → ∀ s : Finset ι, ∃ b : Finset ℂ,
  (∀ w, (∀ x ∈ w, x ∈ s) → jt V w F p ∈ Subring.closure (b : Set ℂ)) ∧ ∀ R : ℝ, ∃ C : ℝ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ b, ‖σ z‖ ≤ R) →
    ∀ w, (∀ x ∈ w, x ∈ s) → ‖σ (jt V w F p)‖ ≤ C ^ (w.length + 1) * w.length.factorial
def AnalyticAtIsLinearMapCondition : Prop := ∀ D, Nonempty (HasDerivAtCondition D)
def ModelHeightCondition : Prop := ∀ (D : Dt) (K : HasDerivAtCondition D), (∀ x p, AnalyticAt ℂ (K.V x) p) ∧ (∀ p, IsLinearMap ℂ (K.V · p) ∧ ∀ v, K.V (0, K.B *ᵥ v) p = (0, v)) ∧
  (∀ x z p F, AnalyticAt ℂ F p → natDegreeBound K.V x (natDegreeBound K.V z F) p - natDegreeBound K.V z (natDegreeBound K.V x F) p = -natDegreeBound K.V (0, ad D.L ℂ x.2 *ᵥ z.2) F p) ∧
  (∀ k x, ∀ f ∈ D.castGtDet, K.derivationMvPolynomial k x f ∈ D.castGtDet) ∧ ∀ y ∈ D.X, (∀ g, D.castGt g y = (K.A.map star * g * D.e2 (D.co D.y₀ y) * K.B.map star).det) ∧
    ∀ s, (∀ x, D.pm y *ᵥ x = 0 → K.V (0, x) (s, K.cd y) = K.V (-(D.natDegreeNeEval_2 y * ad D.L ℂ x).trace, 0) (s, K.cd y)) ∧
    ∀ k f, (s ≠ 0 → (AnalyticAtCondition_2 D f y ↔ AnalyticAt ℂ (K.hat k f) (s, K.cd y))) ∧ (AnalyticAtCondition_2 D f y → ∀ x,
      natDegreeBound K.V x (K.hat k f) =ᶠ[𝓝 (s, K.cd y)] K.hat k ((k * x.1) • f + K.derivationMvPolynomial k x.2 f))
def ToRCondition : Prop := ∀ (D : Dt) (K : HasDerivAtCondition D) h, N.IsUnitCondition D h → ∀ y ∈ D.X, ∀ y', N.ComapIdentitySubmoduleCondition D h y y' → valuationStrictBound D h y = y' ∧
  (∀ O ∈ 𝓝[D.X] y', ∀ᶠ a in 𝓝 h ×ˢ 𝓝[D.X] y, N.IsUnitCondition D a.1 → N.ComapIdentitySubmoduleCondition D a.1 a.2 (valuationStrictBound D a.1 a.2) ∧ valuationStrictBound D a.1 a.2 ∈ O) ∧
  Tendsto (fun a : FlipCondition D.n ℂ × MatrixMvPolynomialCondition D.n ℝ => D.castGt a.1 a.2) (𝓝 h ×ˢ 𝓝[D.X] y) (𝓝 (D.castGt h y)) ∧
  ∀ k f, AnalyticAtCondition_2 D f y' → AnalyticAtCondition_2 D (isHomogeneousEqEval_3 D h k f) y ∧ ∀ x, K.derivationMvPolynomial k x (isHomogeneousEqEval_3 D h k f) y = isHomogeneousEqEval_3 D h k (K.derivationMvPolynomial k (h *ᵥ x) f) y
def LamBijectiveCondition : Prop := ∀ (D : Dt) (K : HasDerivAtCondition D) (c : numberFieldHeight D), K.lam c ≠ 0 ∧ Function.Bijective c.τ ∧
  (∀ x, (D.pm c.y *ᵥ x = 0 ↔ D.pm c.y' *ᵥ (c.τ (0, x)).2 = 0) ∧ (D.pm c.y *ᵥ x = 0 →
    c.σ (D.natDegreeNeEval_2 c.y * ad D.L ℂ x).trace = (D.natDegreeNeEval_2 c.y' * ad D.L ℂ (c.τ (0, x)).2).trace)) ∧
  (∀ k f f', K.J c k f f' → AnalyticAtCondition_2 D f c.y ∧ AnalyticAtCondition_2 D f' c.y' ∧ c.σ (f c.y) = c.s ^ k * f' c.y' ∧
    (∀ f'', K.J c k f f'' ↔ f' =ᶠ[𝓝[D.X] c.y'] f'') ∧ ∀ l g g' a, K.J c l g g' → K.J c (k + l) (f * g) (f' * g') ∧
      (k = l → K.J c k (a • f + g) (c.σ a • f' + g'))) ∧
  (∀ (κ : Type) k j (θ θ' : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (P : MvPolynomial κ ℂ), K.idealInProof_4 c k θ θ' → P.IsHomogeneous j →
    K.J c (k * j) (fun y => MvPolynomial.eval (θ y) P) fun y => MvPolynomial.eval (θ' y) (P.map (c.σ : ℂ →+* ℂ))) ∧
  (∀ t ≠ 0, ∃ d : numberFieldHeight D, d.σ = c.σ ∧ d.y = c.y ∧ d.y' = c.y' ∧ d.h = c.h ∧ d.s = c.s * t ∧ ∀ k f f', K.J d k f f' ↔ K.J c k f (t ^ k • f')) ∧
  (∃ d : numberFieldHeight D, d.σ = c.σ.symm ∧ d.y = c.y' ∧ d.y' = c.y ∧ d.h = c.h⁻¹.map c.σ.symm ∧ c.σ (K.lam d) * K.lam c = 1 ∧
    ∀ k f f', K.J c k f f' ↔ K.J d k f' f) ∧
  (∀ d : numberFieldHeight D, d.y = c.y' → ∃ e : numberFieldHeight D, e.σ = c.σ.trans d.σ ∧ e.y = c.y ∧ e.y' = d.y' ∧ e.h = d.h * c.h.map d.σ ∧
    e.s = d.σ c.s * d.s ∧ K.lam e = d.σ (K.lam c) * K.lam d ∧ ∀ k f f' f'', K.J c k f f' → K.J d k f' f'' → K.J e k f f'') ∧
  (c.σ = .refl ℂ → N.ComapIdentitySubmoduleCondition D c.h c.y c.y' ∧ ∀ k f f', K.J c k f f' ↔
    AnalyticAtCondition_2 D f' c.y' ∧ f =ᶠ[𝓝[D.X] c.y] K.lam c ^ k • isHomogeneousEqEval_3 D c.h k f') ∧
  ∀ h, N.IsUnitCondition D h → ∀ y ∈ D.X, ∀ y', N.ComapIdentitySubmoduleCondition D h y y' → ∃ d : numberFieldHeight D, d.σ = .refl ℂ ∧ d.y = y ∧ d.y' = y' ∧ d.h = h ∧ K.lam d = 1
def OfRealCondition : Prop := ∀ (D : Dt) e, SubmoduleSpanCondition_4 D e → e * e = e ∧ (∀ x, e.map ofReal * ad D.L ℂ x = ad D.L ℂ (e.map ofReal *ᵥ x) ∧
    ad D.L ℂ x * e.map ofReal = ad D.L ℂ (e.map ofReal *ᵥ x)) ∧
  (∀ c : numberFieldHeight D, (∀ i j, c.σ (e i j) = e i j) → c.h * e.map ofReal = e.map ofReal * c.h) ∧ ∀ y ∈ D.X,
    (∀ h h', h * e.map ofReal = h' * e.map ofReal → valuationStrictBound D h y = valuationStrictBound D h' y ∧ D.castGt h y = D.castGt h' y) ∧
    ∀ h, N.IsUnitCondition D h → (∀ᶠ x in 𝓝[D.X] y, N.ComapIdentitySubmoduleCondition D h x x) → h * e.map ofReal = e.map ofReal
def DifferentiableAnalyticOnNhdCondition : Prop := ∀ (D : Dt) f, (D.OpensDifferentiableAtToMulData f ↔ ∀ y ∈ D.X, AnalyticAtCondition_2 D f y) ∧ (∀ y ∈ D.X, AnalyticAtCondition_2 D f y → ContinuousWithinAt f D.X y ∧
    (∀ᶠ x in 𝓝[D.X] y, AnalyticAtCondition_2 D f x) ∧ ∀ g, AnalyticAtCondition_2 D g y → f * g =ᶠ[𝓝[D.X] y] 0 → f =ᶠ[𝓝[D.X] y] 0 ∨ g =ᶠ[𝓝[D.X] y] 0) ∧
  ∀ g S, submoduleInProof_28 D S → IsPreconnected S → (∀ y ∈ S, AnalyticAtCondition_2 D f y ∧ AnalyticAtCondition_2 D g y) → ∀ y ∈ S, f =ᶠ[𝓝[D.X] y] g → Set.EqOn f g S

def ProConditionIdealCondition : Prop := ProCondition fun {D} _ k {r} θ => (∀ j f, (CardMonoCondition D (k * j) f → ∀ g, SubsemiringDepSubringCondition D g → CardMonoCondition D (k * j) (idealInProof D (matrixInProof_4 g) (k * j) f)) ∧
    ∀ P : Polynomial (MvPolynomial (Fin r) ℂ), P.Monic → D.OpensDifferentiableAtToMulData f →
      (∀ s, ∀ x ∈ D.X, (P.map (MvPolynomial.eval (s • θ x))).eval (s ^ j * f x) = 0) → CardMonoCondition D (k * j) f) ∧
  ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → DerivationMatrixCondition D), (∀ i, CardMonoCondition D (k * j i) (f i)) → ∀ y ∈ D.X, ∃ (j₁ : ℕ) (f₁ : DerivationMatrixCondition D)
    (𝒪 : Finset (memPts D.n)) (P : Polynomial (MvPolynomial (Fin r) ℂ)) (Q R : ι → Polynomial (MvPolynomial (Fin r) ℂ)),
    CardMonoCondition D (k * j₁) f₁ ∧ 1 ∈ 𝒪 ∧ (∀ β ∈ 𝒪, β ∈ D.subMembership 3) ∧ Set.InjOn (AutomorphicForms.idealInProof D · (k * j₁) f₁ y) 𝒪 ∧
    (∀ γ ∈ D.subMembership 3, ∃ β ∈ 𝒪, ∀ x ∈ D.X, AutomorphicForms.idealInProof D γ (k * j₁) f₁ x = AutomorphicForms.idealInProof D β (k * j₁) f₁ x ∧
      ∀ i, AutomorphicForms.idealInProof D γ (k * j i) (f i) x = AutomorphicForms.idealInProof D β (k * j i) (f i) x) ∧ (∀ i, (R i).Monic) ∧ ∀ s, ∀ x ∈ D.X,
    P.map (MvPolynomial.eval (s • θ x)) = ∏ β ∈ 𝒪, (Polynomial.X - Polynomial.C (s ^ j₁ * AutomorphicForms.idealInProof D β (k * j₁) f₁ x)) ∧ ∀ i,
      ((R i).map (MvPolynomial.eval (s • θ x))).eval (s ^ j i * f i x) = 0 ∧
      s ^ j i * f i x * (P.derivative.map (MvPolynomial.eval (s • θ x))).eval (s ^ j₁ * f₁ x) =
        ((Q i).map (MvPolynomial.eval (s • θ x))).eval (s ^ j₁ * f₁ x)
def MatrixSubmoduleCondition_2 : Prop := ProCondition fun {D} K k {r} θ => (∃ 𝒢 : Set (ℕ × (MatrixMvPolynomialCondition D.n ℝ → FlipCondition D.n ℂ)), 𝒢.Finite ∧ (∀ a ∈ 𝒢, ModelEmbZetaZetaData D (k * a.1) a.2) ∧
    ∀ y ∈ D.X, ∃ a ∈ 𝒢, (a.2 y).det ≠ 0) ∧ ∀ m G, ModelEmbZetaZetaData D (k * m) G →
  let H := fun j (f : DerivationMatrixCondition D) => ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = MvPolynomial.eval (θ y) P
  H (m * D.n) (fun y => (G y).det) ∧ H (k * m * K.N + 1) (fun y => (K.A.map star * G y * K.B.map star).det ^ k) ∧ ∀ a,
    (∀ i, H (m + 1) fun y => ∑ l, G y l a * K.derivationMvPolynomial k (Pi.single l 1) (θ · i) y) ∧ ∀ i j,
    H (m * (D.n + 1)) (fun y => ((G y).adjugate * of fun i j => ∑ l, G y l a * K.derivationMvPolynomial (k * m) (Pi.single l 1) (G · i j) y) i j) ∧
    H (m * (D.n + 1)) (fun y => ((G y).adjugate * ad D.L ℂ (fun l => G y l a) * G y) i j) ∧
    ∀ m' G', ModelEmbZetaZetaData D (k * m') G' → H (m * (D.n - 1) + m') fun y => ((G y).adjugate * G' y) i j
def submoduleSubmodule_2 : Prop := ProCondition fun {D} K k {_} _ => ∀ y ∈ D.X, ∀ j, (∀ f, CardMonoCondition D (k * j) f → filterInProof K.V (1, K.cd y) (K.hat (k * j) f)) ∧
  ∀ G, ModelEmbZetaZetaData D (k * j) G → ∀ a b, filterInProof K.V (1, K.cd y) (K.hat (k * j) (G · a b))
def IntermediateFieldCountableCondition : Prop := ∀ (D : Dt) (K : HasDerivAtCondition D) k f, ∀ y ∈ D.X, filterInProof K.V (1, K.cd y) (K.hat k f) → (∀ c : numberFieldHeight D, c.y = y → ∃ f', K.J c k f f') ∧
  (∃ b : Finset ℂ, ∀ c : numberFieldHeight D, c.y = y → c.y' = y → c.h = 1 → c.s = 1 → (∀ z ∈ b, c.σ z = z) → K.J c k f f) ∧
  ∀ c : (ℂ ≃+* ℂ) → numberFieldHeight D, (∀ᶠ σ in finrankEqProd, (c σ).σ = σ ∧ (c σ).y = y ∧ (c σ).y' = y ∧ (c σ).s = 1) → Tendsto (fun σ => (c σ).h) finrankEqProd (𝓝 1) →
    ∃ O ∈ 𝓝[D.X] y, ∃ f', (∀ᶠ σ in finrankEqProd, K.J (c σ) k f (f' σ) ∧ ∀ x ∈ O, AnalyticAtCondition_2 D (f' σ) x) ∧ TendstoUniformlyOn f' f finrankEqProd O
def HasDerivAtCondition.starIdentity_3 {D : Dt} (K : HasDerivAtCondition D) (p : ℂ × (Fin K.N → ℂ)) := D.e2 (K.B *ᵥ p.2) * K.B.map star
def MvPolynomialSubringCondition_2 : Prop := ∀ (D : Dt) (K : HasDerivAtCondition D) (c : numberFieldHeight D), let n := fun p => (K.A.map star).map c.σ * c.h⁻¹ * K.starIdentity_3 p
  (n (c.s, K.cd c.y')).det ≠ 0 ∧ (∀ i a, K.G c (K.starIdentity_3 · i a) fun p => (c.h⁻¹ * K.starIdentity_3 p * (n p)⁻¹) i a) ∧
    K.G c Prod.fst fun p => p.1 / ((n p).det * K.lam c)
def FullCondition_2 : Prop := ProCondition fun {D} K k {_} θ => ∀ (c : numberFieldHeight D) θ' m G (G' : MatrixMvPolynomialCondition D.n ℝ → FlipCondition D.n ℂ) S, ModelEmbZetaZetaData D (k * m) G → K.idealInProof_4 c k θ θ' →
  (∀ a b, K.J c (k * m) (G · a b) (G' · a b)) → submoduleInProof_28 D S → IsPreconnected S → c.y' ∈ S →
  (∀ x ∈ S, (∀ i, AnalyticAtCondition_2 D (θ' · i) x) ∧ ∀ a b, AnalyticAtCondition_2 D (G' · a b) x) → ∀ x ∈ S,
    (∀ 𝒯, D.Base 3 θ 𝒯 → (∃ T ∈ 𝒯, ∏ i ∈ T, θ' x i ≠ 0) → θ' x ≠ 0 → ∃ y ∈ D.X, IdealIndRenameBindData (θ' x) (c.σ ∘ θ y)) ∧
    ∀ y ∈ D.X, (G' x).det ≠ 0 → IdealIndRenameBindData (θ' x) (c.σ ∘ θ y) → ∃ d : numberFieldHeight D, d.σ = c.σ ∧ d.y = y ∧ d.y' = x ∧ K.idealInProof_4 d k θ θ' ∧
      d.h * (G y).map c.σ = d.s ^ (k * m) • (c.h * G' x) ∧ K.lam d ^ k = K.lam c ^ k
def ValuationSubringPolynomialCondition : Prop := ProCondition fun {D} K _ {r} θ => ∀ y ∈ D.X, ∃ I : Fin (K.N + 1) → Fin r,
  Function.Injective (fderiv ℂ (fun p a => K.hat 1 (θ · (I a)) p) (1, K.cd y)) ∧ ∀ i, ∃ (j : ℕ) (P : MvPolynomial (Option (Fin (K.N + 1))) ℂ),
    P.IsHomogeneous j ∧ (∀ x ∈ D.X, MvPolynomial.eval (fun a => θ x (a.elim i I)) P = 0) ∧
      ∃ x ∈ D.X, MvPolynomial.eval (fun a => θ x (a.elim i I)) (MvPolynomial.pderiv none P) ≠ 0
def MatrixIsNilpotentCondition : Prop := ProCondition fun {D} K k {_} θ => ∀ e (c d : numberFieldHeight D) θ', SubmoduleSpanCondition_4 D e → K.idealInProof_4 c k θ θ' → d.σ = c.σ → d.y' = c.y' → K.idealInProof_4 d k θ θ' →
  K.lam d ^ k = K.lam c ^ k ∧ ∃ β ∈ D.subMembership 3, d.y = arithmeticAction β c.y ∧ c.h * (e.map ofReal).map c.σ = d.h * adjoinEqA D β * (e.map ofReal).map c.σ ∧
    ∀ j f f', K.J d (k * j) f f' ↔ K.J c (k * j) (AutomorphicForms.idealInProof D β (k * j) f) f'
def GaloisTwistMatchesAt {D : Dt} (K : HasDerivAtCondition D) (k : ℕ) {r : ℕ} (θ θ' : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) (σ : ℂ ≃+* ℂ) (x : MatrixMvPolynomialCondition D.n ℝ) (d : numberFieldHeight D) : Prop :=
  d.σ = σ ∧ d.y' = x ∧ K.idealInProof_4 d k θ θ'
def ProConditionSubmoduleCondition : Prop := ProCondition fun {D} K k {_} θ => ∀ (c : numberFieldHeight D) θ' S (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → DerivationMatrixCondition D), submoduleInProof_28 D S →
  ContractibleSpace S → (∀ x ∈ S, ∃ d, GaloisTwistMatchesAt K k θ θ' c.σ x d) → c.y' ∈ S → K.idealInProof_4 c k θ θ' → (∀ i, CardMonoCondition D (k * j i) (f i)) →
  ∃ f' : ι → DerivationMatrixCondition D, (∀ i, K.J c (k * j i) (f i) (f' i)) ∧ ∀ x ∈ S, ∃ d, GaloisTwistMatchesAt K k θ θ' c.σ x d ∧ ∀ i, K.J d (k * j i) (f i) (f' i)
def ProConditionRelativeInequalityAt : Prop := ProCondition fun {D} K k {_} θ => ∀ σ θ', (∀ x ∈ D.X, ∃ d, GaloisTwistMatchesAt K k θ θ' σ x d) → ∀ x d x' d',
  GaloisTwistMatchesAt K k θ θ' σ x d → GaloisTwistMatchesAt K k θ θ' σ x' d' → K.lam d ^ k = K.lam d' ^ k

end PureShimura.GaloisActionOnPoints

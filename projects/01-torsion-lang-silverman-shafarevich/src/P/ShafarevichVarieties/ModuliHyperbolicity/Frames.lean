import P.ShafarevichVarieties.NonIsotrivialFamilies.Tangent
import P.ShafarevichVarieties.ModuliHyperbolicity.KahlerInnerProductSpace

noncomputable section

open MvPolynomial Filter Topology MeasureTheory Matrix
open scoped InnerProductSpace

namespace SmoothHypersurfaces.Hodge

variable {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

def size (F : addSubmonoidInProof n) : ℝ := ∑ α ∈ F.support, ‖F.coeff α‖

def OrderOneCentersIsolated (F : addSubmonoidInProof n) : Prop := ∀ x : Fin n → ℂ, (∀ i, eval x (pderiv i F) = 0) → x = 0

def AddSubmonoidCoeffCondition : Prop := ∀ n d : ℕ, (∀ (F G : addSubmonoidInProof n) (a : ℂ) α, ‖F.coeff α‖ ≤ size F ∧ size (F + G) ≤ size F + size G ∧
    size (a • F) = ‖a‖ * size F) ∧
  (∃ s : Finset (Fin n →₀ ℕ), (∀ α ∈ s, (monomial α (1 : ℂ)).IsHomogeneous d) ∧ ∀ F : addSubmonoidInProof n, F.IsHomogeneous d →
    F = ∑ α ∈ s, F.coeff α • monomial α (1 : ℂ) ∧ size F = ∑ α ∈ s, ‖F.coeff α‖) ∧
  (∀ (T : Type) (l : Filter T) (Φ : T → addSubmonoidInProof n) (F : addSubmonoidInProof n), F.IsHomogeneous d → (∀ᶠ t in l, (Φ t).IsHomogeneous d) →
    (IsHomogeneousTendstoCondition d l Φ F ↔ Tendsto (fun t => size (Φ t - F)) l (𝓝 0))) ∧
  ∀ (Φ : ℂ → addSubmonoidInProof n) (t₀ : ℂ), ValuationSubringAbsoluteValueData d Φ t₀ → IsHomogeneousTendstoCondition d (𝓝 t₀) Φ (Φ t₀) ∧ (∃ η : ℂ → addSubmonoidInProof n, ValuationSubringAbsoluteValueData d η t₀ ∧
    ∀ᶠ t in 𝓝 t₀, HasDerivAtCoeffCondition Φ (η t) t) ∧ ∀ η, HasDerivAtCoeffCondition Φ η t₀ → η.IsHomogeneous d ∧
      ∃ C : ℝ, ∀ᶠ t in 𝓝 t₀, size (Φ t - Φ t₀ - (t - t₀) • η) ≤ C * ‖t - t₀‖ ^ 2

def AddSubmonoidIsHomogeneousCondition_3 : Prop := ∀ (n d : ℕ) (B₀ : addSubmonoidInProof n →ₗ[ℂ] ℂ) (B₁ : addSubmonoidInProof n →ₗ[ℂ] addSubmonoidInProof n →ₗ[ℂ] ℂ)
  (B₂ : addSubmonoidInProof n →ₗ[ℂ] addSubmonoidInProof n →ₗ[ℂ] addSubmonoidInProof n →ₗ[ℂ] ℂ), (∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ξ : addSubmonoidInProof n, ζ.IsHomogeneous d → ξ.IsHomogeneous d →
    ‖B₀ ξ‖ ≤ C * size ξ ∧ ‖B₁ ζ ξ‖ ≤ C * size ζ * size ξ ∧ ‖B₂ ζ ζ ξ‖ ≤ C * size ζ ^ 2 * size ξ) ∧
  ∀ (ζ ξ : ℂ → addSubmonoidInProof n) (t₀ : ℂ), ValuationSubringAbsoluteValueData d ζ t₀ → ValuationSubringAbsoluteValueData d ξ t₀ →
    AnalyticAt ℂ (fun t => B₀ (ξ t) + B₁ (ζ t) (ξ t) + B₂ (ζ t) (ζ t) (ξ t)) t₀

def ProjectiveVarietiesCondition_6 : Prop := ∀ (n d : ℕ) (F : addSubmonoidInProof n), 1 ≤ d → F.IsHomogeneous d → (IsSmoothForm F ↔ OrderOneCentersIsolated F) ∧
  (OrderOneCentersIsolated F → ∀ i, ∃ N : ℕ, (X i : addSubmonoidInProof n) ^ N ∈ Ideal.span (Set.range fun j => pderiv j F))

def AddSubmonoidIsFormCondition_3 : Prop := ∀ (n d : ℕ) (F : addSubmonoidInProof n), 1 ≤ d → IsFormImpl d F → ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ ζ : addSubmonoidInProof n,
  ζ.IsHomogeneous d → size ζ < δ → IsFormImpl d (F + ζ) ∧
    ∀ x : Fin n → ℂ, ε * ‖x‖ ^ (d - 1) * ‖x‖ ≤ ‖fun i => eval x (pderiv i (F + ζ))‖ * ‖x‖

def AddSubmonoidIsFormCondition_5 : Prop := ∀ (n d : ℕ) (r : addSubmonoidInProof n → ℕ), 1 ≤ d → (∀ F, IsFormImpl d F → ∃ δ > (0 : ℝ), ∀ ζ : addSubmonoidInProof n,
  ζ.IsHomogeneous d → size ζ < δ → r (F + ζ) = r F) → ∀ F G, IsFormImpl d F → IsFormImpl d G → r F = r G

def MatrixMvPolynomialCondition_7 : Prop := ∀ (A : Type) [CommRing A] (n d : ℕ) (g g' : Matrix (Fin n) (Fin n) A)
  (F : MvPolynomial (Fin n) A), subst 1 F = F ∧ subst g (subst g' F) = subst (g' * g) F ∧
  (F.IsHomogeneous d → (subst g F).IsHomogeneous d) ∧ (IsUnit g → IsSmoothForm F → IsSmoothForm (subst g F)) ∧
  (∀ j, pderiv j (subst g F) = ∑ i, g i j • subst g (pderiv i F)) ∧ (∀ x, eval x (subst g F) = eval (g *ᵥ x) F) ∧
  ∀ (B : Type) [CommRing B] (φ : A →+* B), map φ (subst g F) = subst (g.map φ) (map φ F)

def MatrixAddSubmonoidCondition : Prop := ∀ n d : ℕ, (∀ (g : ℂ → Matrix (Fin n) (Fin n) ℂ) (Φ : ℂ → addSubmonoidInProof n) (t₀ : ℂ),
    (∀ i j, AnalyticAt ℂ (fun t => g t i j) t₀) → ValuationSubringAbsoluteValueData d Φ t₀ → ValuationSubringAbsoluteValueData d (fun t => subst (g t) (Φ t)) t₀) ∧
  (∀ (T : Type) (l : Filter T) (g : T → Matrix (Fin n) (Fin n) ℂ) (g₀ : Matrix (Fin n) (Fin n) ℂ) (Φ : T → addSubmonoidInProof n)
    (F : addSubmonoidInProof n), Tendsto g l (𝓝 g₀) → IsHomogeneousTendstoCondition d l Φ F → IsHomogeneousTendstoCondition d l (fun t => subst (g t) (Φ t)) (subst g₀ F)) ∧
  ∀ (g Y : Matrix (Fin n) (Fin n) ℂ) (Φ : ℂ → addSubmonoidInProof n) (η : addSubmonoidInProof n) (t₀ : ℂ), ValuationSubringAbsoluteValueData d Φ t₀ → HasDerivAtCoeffCondition Φ η t₀ →
    HasDerivAtCoeffCondition (fun t => subst g (Φ t)) (subst g η) t₀ ∧
    HasDerivAtCoeffCondition (fun t => subst (1 + (t - t₀) • Y) (Φ t)) (η + ∑ i, ∑ j, Y i j • (X j * pderiv i (Φ t₀))) t₀

def AddSubmonoidIsFormCondition_2 : Prop := ∀ (n d : ℕ) (F g : addSubmonoidInProof n), 2 ≤ d → IsFormImpl d F → g.totalDegree ≤ d - 1 →
  ∃ C ≥ (0 : ℝ), ∀ x, ‖eval x g‖ ^ 2 ≤ C * ∑ i, ‖eval x (pderiv i F)‖ ^ 2 + C

def CommuteMvPolynomialCondition : Prop := ∀ (σ R : Type) [Ring R] [Algebra ℂ R] (z : σ → R), (∀ i j, Commute (z i) (z j)) →
  ∃ φ : MvPolynomial σ ℂ →ₐ[ℂ] R, ∀ i, φ (X i) = z i

variable (n S) in
structure ModelInProof where
  (c c' e e' : Fin n ⊕ Fin n → Module.End ℂ S)
  π : ℕ → Module.End ℂ S
  m : addSubmonoidInProof n →ₐ[ℂ] Module.End ℂ S
  m' : addSubmonoidInProof n → Module.End ℂ S
  w : S
  l : S →ₗ[ℂ] ℂ
  alg : EndAdjCommKahlerData c c' π
  top : EndFinFiniteDimensionalKahlerData c c' π
  commuteInProof_10 : StrictMonoTendstoCondition c
  aevalIff_3 : EndAdjAntiKahlerData e e'
  polynomialEqMvPolynomial : ∀ i j, Commute (e i) (c j) ∧ Commute (e i) (c' j) ∧ Commute (e' i) (c j) ∧ Commute (e' i) (c' j)
  hInlIdentity_2 : ∀ i, m (X i) = c' (.inl i) + c (.inr i)
  eMembership : ∀ g, InrInlCondition_2 (m g) (m' g)
  computableGt_43 : ∀ i, c i w = 0
  e_w : ∀ i, e (.inr i) w = 0
  hOneIdentity_11 : l w = 1
  hInlEqZero : ∀ i u, l (e (.inl i) u) = 0
  hInrEqInl : ∀ i u, l (c (.inr i) u) = l (c' (.inl i) u)

namespace ModelInProof
variable (M : ModelInProof n S)

def p (i : Fin n) : Module.End ℂ S := (1 / 2 : ℂ) • (M.c (.inl i) - M.c' (.inr i))
def p' (i : Fin n) : Module.End ℂ S := (1 / 2 : ℂ) • (M.c' (.inl i) - M.c (.inr i))
def A (ζ : addSubmonoidInProof n) : Module.End ℂ S := ∑ i, M.e (.inl i) * M.m (pderiv i ζ)
def A' (ζ : addSubmonoidInProof n) : Module.End ℂ S := ∑ i, M.e' (.inl i) * M.m' (pderiv i ζ)
def D (F : addSubmonoidInProof n) : Module.End ℂ S := M.A F - ∑ i, M.e (.inr i) * M.p' i
def D' (F : addSubmonoidInProof n) : Module.End ℂ S := M.A' F - ∑ i, M.e' (.inr i) * M.p i
def P (F : addSubmonoidInProof n) : Module.End ℂ S := ∑ i, M.e (.inl i) * M.p i + ∑ i, M.e (.inr i) * M.m' (pderiv i F)
def P' (F : addSubmonoidInProof n) : Module.End ℂ S := ∑ i, M.e' (.inl i) * M.p' i + ∑ i, M.e' (.inr i) * M.m (pderiv i F)

structure AddStarRingEndMulCommuteData : Prop where
  commuteInProof_20 : ∀ i, InrInlCondition_2 (M.p i) (M.p' i)
  add' : ∀ g h, M.m' (g + h) = M.m' g + M.m' h
  isRatInProof : ∀ (a : ℂ) g, M.m' (a • g) = starRingEnd ℂ a • M.m' g
  mul' : ∀ g h, M.m' (g * h) = M.m' g * M.m' h
  one' : M.m' 1 = 1
  X' : ∀ i, M.m' (X i) = M.c (.inl i) + M.c' (.inr i)
  mm : ∀ g h, Commute (M.m g) (M.m h) ∧ Commute (M.m g) (M.m' h) ∧ Commute (M.m' g) (M.m' h)
  cm : ∀ i g, M.c (.inl i) * M.m g - M.m g * M.c (.inl i) = M.m (pderiv i g) ∧ Commute (M.c (.inr i)) (M.m g) ∧
    Commute (M.c' (.inl i)) (M.m g) ∧ M.m g * M.c' (.inr i) - M.c' (.inr i) * M.m g = M.m (pderiv i g)
  valuationBound_23 : ∀ i g, M.c (.inr i) * M.m' g - M.m' g * M.c (.inr i) = M.m' (pderiv i g) ∧ Commute (M.c (.inl i)) (M.m' g) ∧
    Commute (M.c' (.inr i)) (M.m' g) ∧ M.m' g * M.c' (.inl i) - M.c' (.inl i) * M.m' g = M.m' (pderiv i g)
  pm : ∀ i g, M.p i * M.m g - M.m g * M.p i = M.m (pderiv i g) ∧ Commute (M.p' i) (M.m g) ∧
    Commute (M.p i) (M.m' g) ∧ M.m' g * M.p' i - M.p' i * M.m' g = M.m' (pderiv i g)
  pp : ∀ i j, Commute (M.p i) (M.p j) ∧ Commute (M.p i) (M.p' j) ∧ Commute (M.p' i) (M.p' j)
  em : ∀ s g, Commute (M.e s) (M.m g) ∧ Commute (M.e s) (M.m' g) ∧ Commute (M.e' s) (M.m g) ∧ Commute (M.e' s) (M.m' g)
  epImpl : ∀ s i, Commute (M.e s) (M.p i) ∧ Commute (M.e s) (M.p' i) ∧ Commute (M.e' s) (M.p i) ∧ Commute (M.e' s) (M.p' i)
  enorm : ∀ s u, ‖M.e s u‖ ≤ ‖u‖ ∧ ‖M.e' s u‖ ≤ ‖u‖
  univSup_3 : ∀ g u, ‖M.m' g u‖ = ‖M.m g u‖
  expLenTagIdentity : ∀ i u, ‖M.p' i u‖ = ‖M.p i u‖

def AddSubmonoidTotalDegreeCondition (d : ℕ) (F : addSubmonoidInProof n) : Prop :=
  (∀ g : addSubmonoidInProof n, g.totalDegree ≤ d - 1 → ∃ C, ∀ u, ‖M.m g u‖ ≤ C * valuationLeOne (M.D F) (M.D' F) u) ∧
    ∀ i, ∃ C, ∀ u, ‖M.p i u‖ ≤ C * valuationLeOne (M.D F) (M.D' F) u

end ModelInProof

def NormedAddCommGroupInnerProduct_26 (Q : ∀ (n : ℕ) (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S], ModelInProof n S → Prop) : Prop :=
  ∀ (n : ℕ) (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (M : ModelInProof n S), Q n S M

def NormedAddCommGroupInnerProduct_3 : Prop := ∀ n : ℕ, ∃ (S : Type) (_ : NormedAddCommGroup S) (_ : InnerProductSpace ℂ S),
  Nonempty (ModelInProof n S)

def ModelCondition : Prop := NormedAddCommGroupInnerProduct_26 fun _ _ _ _ M => M.AddStarRingEndMulCommuteData

def AddSubmonoidPderivCondition_2 : Prop := NormedAddCommGroupInnerProduct_26 fun n _ _ _ M => ∀ F : addSubmonoidInProof n, ∀ L, L = ∑ i, M.p' i * M.p i +
    ∑ i, M.m' (pderiv i F) * M.m (pderiv i F) + ∑ i, ∑ j, (M.e (.inl i) * M.e' (.inr j) * M.m (pderiv i (pderiv j F)) +
      M.e (.inr i) * M.e' (.inl j) * M.m' (pderiv i (pderiv j F))) →
  M.D F * M.D' F + M.D' F * M.D F = L ∧ M.P F * M.P' F + M.P' F * M.P F = L

def AddSubmonoidCondition : Prop := NormedAddCommGroupInnerProduct_26 fun n _ _ _ M => ∀ F : addSubmonoidInProof n, EndAdjPsqKahlerData (M.D F) (M.D' F) (M.P F) (M.P' F)

def AddSubmonoidPderivCondition : Prop := NormedAddCommGroupInnerProduct_26 fun n _ _ _ M => ∀ F ζ : addSubmonoidInProof n,
  RenamingRangeImageCondition (M.D F) (M.D' F) (M.P F) (M.P' F) (M.m ζ) (M.m' ζ) (M.A ζ) (M.A' ζ) ∧ M.D (F + ζ) = M.D F + M.A ζ ∧
    M.D' (F + ζ) = M.D' F + M.A' ζ ∧ (∀ i, M.m (pderiv i F) = M.D F * M.e' (.inl i) + M.e' (.inl i) * M.D F) ∧
      ∀ u, M.l (M.D F u) = 0

def valuationInProof : Prop := ∀ n : ℕ, ∃ μ : Measure (Fin n → ℂ), ∀ α β : Fin n → ℕ,
  Integrable (fun x => ∏ i, (x i ^ α i * starRingEnd ℂ (x i) ^ β i)) μ ∧
    ∫ x, ∏ i, (x i ^ α i * starRingEnd ℂ (x i) ^ β i) ∂μ = if α = β then ∏ i, ((α i).factorial : ℂ) else 0

def MonomialFactorialCondition : Prop := NormedAddCommGroupInnerProduct_26 fun n _ _ _ M => ∀ (α β : Fin n →₀ ℕ) u v, (∀ i, M.c i u = 0) → (∀ i, M.c i v = 0) →
  ⟪M.m (monomial β 1) v, M.m (monomial α 1) u⟫_ℂ = (if α = β then ∏ i, ((α i).factorial : ℂ) else 0) * ⟪v, u⟫_ℂ

def AddSubmonoidTendstoCondition : Prop := NormedAddCommGroupInnerProduct_26 fun n S _ _ M => (∀ k u, ∃ (s : ℕ) (g h : Fin s → addSubmonoidInProof n) (v : Fin s → S),
  (∀ a i, M.c i (v a) = 0) ∧ M.π k u = ∑ a, M.m (g a) (M.m' (h a) (v a))) ∧
    ∀ (g : addSubmonoidInProof n) u, Tendsto (fun k => M.m g (M.π k u)) atTop (𝓝 (M.m g u))

def AddSubmonoidEvalCondition : Prop := NormedAddCommGroupInnerProduct_26 fun n _ _ _ M => ∀ (g : addSubmonoidInProof n) (h : Fin n → addSubmonoidInProof n) (a b : ℝ),
  (∀ x, ‖eval x g‖ ^ 2 ≤ a * ∑ i, ‖eval x (h i)‖ ^ 2 + b) → ∀ u, ‖M.m g u‖ ^ 2 ≤ a * ∑ i, ‖M.m (h i) u‖ ^ 2 + b * ‖u‖ ^ 2

def AddSubmonoidIsFormCondition_4 : Prop := NormedAddCommGroupInnerProduct_26 fun n _ _ _ M => ∀ (d : ℕ) (F : addSubmonoidInProof n), 2 ≤ d → IsFormImpl d F → M.AddSubmonoidTotalDegreeCondition d F

def UniformImpl : Prop := NormedAddCommGroupInnerProduct_26 fun n _ _ _ M => ∀ (d : ℕ) (F : addSubmonoidInProof n), 2 ≤ d → M.AddSubmonoidTotalDegreeCondition d F → ∃ C > (0 : ℝ),
  ∀ ζ : addSubmonoidInProof n, ζ.IsHomogeneous d → ∀ u v, ‖M.A ζ u‖ ≤ C * size ζ * valuationLeOne (M.D F) (M.D' F) u ∧
    ‖M.A' ζ u‖ ≤ C * size ζ * valuationLeOne (M.D F) (M.D' F) u ∧
      ‖⟪v, M.m ζ u⟫_ℂ‖ ≤ C * size ζ * valuationLeOne (M.D F) (M.D' F) v * valuationLeOne (M.D F) (M.D' F) u

def AddSubmonoidIsHomogeneousCondition_5 : Prop := NormedAddCommGroupInnerProduct_26 fun n S _ _ M => ∀ (d : ℕ) (F : addSubmonoidInProof n), 2 ≤ d → F.IsHomogeneous d → M.AddSubmonoidTotalDegreeCondition d F →
  ∃ h : ConeFintypeDecEqLabelData S, h.D = M.D F ∧ h.D' = M.D' F

def AddSubmonoidEndCondition : Prop := NormedAddCommGroupInnerProduct_26 fun n S _ _ M => ∀ (d : ℕ) (F ξ : addSubmonoidInProof n) (φ : addSubmonoidInProof n →ₐ[ℂ] Module.End ℂ S), 1 ≤ d →
  (∀ i, φ (X i) = (2 : ℂ) • M.c (.inr i)) → F.IsHomogeneous d → ξ.IsHomogeneous d → ξ ∉ tangentImpl F →
    ∃ q, (∀ i, M.e (.inr i) q = 0 ∧ φ (pderiv i F) q = 0) ∧ φ ξ q = M.w

def ClosedImpl : Prop := NormedAddCommGroupInnerProduct_26 fun n _ _ _ M => ∀ (d : ℕ) (F ξ : addSubmonoidInProof n), 1 ≤ d → F.IsHomogeneous d → ξ.IsHomogeneous d →
  ξ ∉ tangentImpl F → ∃ u, M.D F u = 0 ∧ M.l (M.m ξ u) = 1

def OrthonormalCondition {r : ℕ} (h : ConeFintypeDecEqLabelData S) (b : Fin r → S) : Prop :=
  Orthonormal ℂ b ∧ ∀ u, h.H u = ∑ i, ⟪b i, u⟫_ℂ • b i

def algebraMapLeMul {r : ℕ} (b : Fin r → S) (Y : Module.End ℂ S) : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j => ⟪b i, Y (b j)⟫_ℂ

def detIdentity {r : ℕ} (v : Fin r → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

def DetIdentityCondition {r : ℕ} (T U V : Matrix (Fin r) (Fin r) ℂ) (ε : ℝ) : Prop := Vᴴ * U = 1 ∧
  (∀ β, detIdentity (U *ᵥ β) ≤ detIdentity β + detIdentity (Tᴴ *ᵥ β) - detIdentity (T *ᵥ β) + ε * detIdentity β) ∧
    ∀ β, detIdentity (V *ᵥ β) ≤ detIdentity β + detIdentity (T *ᵥ β) - detIdentity (Tᴴ *ᵥ β) + ε * detIdentity β

def AddSubmonoidIsFormCondition : Prop := NormedAddCommGroupInnerProduct_26 fun n S _ _ M => ∀ (d r : ℕ) (F : addSubmonoidInProof n) (h : ConeFintypeDecEqLabelData S) (b : Fin r → S), 1 ≤ d → IsFormImpl d F →
  h.D = M.D F → OrthonormalCondition h b → (∀ ξ η, Commute (algebraMapLeMul b (M.m ξ)) (algebraMapLeMul b (M.m η))) ∧
    ∀ ξ : addSubmonoidInProof n, ξ.IsHomogeneous d → IsNilpotent (algebraMapLeMul b (M.m ξ)) ∧ (algebraMapLeMul b (M.m ξ) = 0 ↔ ξ ∈ tangentImpl F)

def FramesImpl : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S],
  (∀ (h : ConeFintypeDecEqLabelData S) (r : ℕ), Module.finrank ℂ (LinearMap.range h.H) = r → ∃ b : Fin r → S, OrthonormalCondition h b) ∧
  ∀ (h h₁ : ConeFintypeDecEqLabelData S) (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), EndKahlerShiftKahlerData h h₁ P P' x x' A A' δ →
    Module.finrank ℂ (LinearMap.range h₁.H) = Module.finrank ℂ (LinearMap.range h.H) ∧
    ∀ (r : ℕ) (b b₁ : Fin r → S), OrthonormalCondition h b → OrthonormalCondition h₁ b₁ → ∃ U V, DetIdentityCondition (algebraMapLeMul b x) U V (20 * δ ^ 3) ∧
      ∀ (y : Module.End ℂ S) (c : ℝ), Commute y h₁.D → (∀ u v, ‖⟪v, y u⟫_ℂ‖ ≤ c * valuationLeOne h.D h.D' v * valuationLeOne h.D h.D' u) →
        ∀ i j, ‖(Vᴴ * algebraMapLeMul b₁ y * U - algebraMapLeMul b (supportMemIdeal (h.D' * h.G) A y)) i j‖ ≤ 20 * c * δ ^ 3

structure AddSubmonoidMatrixCommCommuteData (d r : ℕ) (θ : addSubmonoidInProof n → addSubmonoidInProof n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) : Prop where
  comm : ∀ F ξ η, IsFormImpl d F → Commute (θ F ξ) (θ F η)
  nil : ∀ F ξ, IsFormImpl d F → ξ.IsHomogeneous d → IsNilpotent (θ F ξ)
  ker : ∀ F ξ, IsFormImpl d F → ξ.IsHomogeneous d → (θ F ξ = 0 ↔ ξ ∈ tangentImpl F)
  frame : ∀ F, IsFormImpl d F → ∃ (B₁ : addSubmonoidInProof n →ₗ[ℂ] addSubmonoidInProof n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (B₂ : addSubmonoidInProof n →ₗ[ℂ] addSubmonoidInProof n →ₗ[ℂ] addSubmonoidInProof n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (C δ : ℝ), 0 ≤ C ∧ 0 < δ ∧
    ∀ ζ : addSubmonoidInProof n, ζ.IsHomogeneous d → size ζ < δ → ∃ U V, DetIdentityCondition (θ F ζ) U V (C * size ζ ^ 3) ∧
      ∀ ξ : addSubmonoidInProof n, ξ.IsHomogeneous d → ∀ i j,
        ‖(Vᴴ * θ (F + ζ) ξ * U - (θ F ξ + B₁ ζ ξ + B₂ ζ ζ ξ)) i j‖ ≤ C * size ζ ^ 3 * size ξ

def AddSubmonoidMatrixCondition_3 : Prop := ∀ n d : ℕ, 2 ≤ d → ∃ (r : ℕ) (θ : addSubmonoidInProof n → addSubmonoidInProof n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ), AddSubmonoidMatrixCommCommuteData d r θ

end SmoothHypersurfaces.Hodge

import P.ShafarevichVarieties.ComputableSearch.NumberFieldFinrankCondition
import P.ShafarevichVarieties.ComputableSearch.Torsion
import P.ShafarevichVarieties.EffectiveSzpiroAndCount.HeightTransfer

noncomputable section

open MvPolynomial SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl
open Filter hiding map

namespace ProjectiveVarieties.E

section CMFieldPropertiesImpl
variable {s N p : ℕ} {L J V ι : Type} [Field L] [Fintype J] [Fintype ι]

def subalgebraInProof (Z : Set L) (b : ℕ) (q : MvPolynomial V L) : Prop := q.totalDegree ≤ b ∧ ∀ α, q.coeff α ∈ Z

def SubalgebraCondition (Z : Set L) (b : ℕ) (H : J → AddSubmonoidSubmoduleCarrier N L) (f : AddSubmonoidSubmoduleCarrier N L) : Prop := ∃ q : J → AddSubmonoidSubmoduleCarrier N L, (∀ j, subalgebraInProof Z b (q j)) ∧ f = ∑ j, q j * H j

def elimInProof_7 (c : ℕ) (G : J → AddSubmonoidSubmoduleCarrier N L) : J ⊕ (Fin c → J) × (Fin c → Fin N) → AddSubmonoidSubmoduleCarrier N L := Sum.elim G fun u => adjugateEqPerm G u.1 u.2

def existsNeZeroInjective (y : ι → L) : Set L := insert 0 (Set.range y)

def evalEqUniv (F : LieSubmoduleSubmoduleCondition_2 s N L) (z : elimInr s N → L) : AddSubmonoidSubmoduleCarrier N L := aeval (fun q => if q.1 = 0 then X q.2 else C (z q)) F

def Pt (G : J → AddSubmonoidSubmoduleCarrier N L) (x : Fin N → L) : Prop := x ≠ 0 ∧ ∀ j, eval x (G j) = 0

def IsHomogeneousEvalCondition_8 (n a b e : ℕ) (G : J → AddSubmonoidSubmoduleCarrier N L) : Prop := ∃ γ : singleIdentityLeD N n a L,
  (∀ l S, (γ l S).IsHomogeneous (e + a * (n + 1) + b)) ∧ ∀ x, Pt G x → (∃ l S, eval x (γ l S) ≠ 0) ∧
    ∀ w : Fin (n + 1) → Fin N → L, (∀ i j, ∑ m, eval x (pderiv m (G j)) * w i m = 0) → ∀ l l' S S',
      x l' ^ e * (∏ t, (Matrix.of fun i j => w i (S' t j)).det) * eval x (γ l S) =
        x l ^ e * (∏ t, (Matrix.of fun i j => w i (S t j)).det) * eval x (γ l' S')

def EvalSubalgebraConditionCondition (c d e : ℕ) (G : J → AddSubmonoidSubmoduleCarrier N L) : Prop := ∀ x, Pt G x → ∃ (ι : Fin c → J) (κ : Fin c → Fin N),
  eval x (adjugateEqPerm G ι κ) ≠ 0 ∧ ∀ j, SubalgebraCondition Set.univ (e + d)
    (Sum.elim (G ∘ ι) fun w : Fin e → Fin N => ∏ i, (X (w i) - C (x (w i)))) (G j)

def IsHomogeneousEvalCondition_7 (d e : ℕ) (G : J → AddSubmonoidSubmoduleCarrier N L) : Prop := (∀ l : Fin N → L, (∀ x, Pt G x → ∑ i, l i * x i = 0) → l = 0) ∧
  (∀ g : Fin N → AddSubmonoidSubmoduleCarrier N L, (∀ l, (g l).IsHomogeneous (e + 1)) →
    (∀ x, Pt G x → ∀ l l', x l' ^ e * eval x (g l) = x l ^ e * eval x (g l')) →
      ∃ f : Fin N → L, ∀ x, Pt G x → ∀ l, eval x (g l) = x l ^ e * ∑ i, f i * x i) ∧
  ∀ f : AddSubmonoidSubmoduleCarrier N L, f.IsHomogeneous d → (∀ x, Pt G x → eval x f = 0) → SubalgebraCondition Set.univ 0 G f

def IsHomogeneousSubalgebraCondition (n d a b e : ℕ) (G : Fin (s + 1) → AddSubmonoidSubmoduleCarrier N L) : Prop := (0 < d ∧ n + 1 ≤ N) ∧ (∀ j, (G j).IsHomogeneous d) ∧
  (∀ Y, instMulActionInProof Y (inrGt_2 G) = 0 → Y = 0) ∧ EvalSubalgebraConditionCondition (N - (n + 1)) d e G ∧ IsHomogeneousEvalCondition_7 d e G ∧
    ((∀ l, SubalgebraCondition Set.univ e (elimInProof_7 (N - (n + 1)) G) (X l ^ e)) → IsHomogeneousEvalCondition_8 n a b e G)

def CoeffMatrixCondition (Z : Set L) (c e : ℕ) (F : LieSubmoduleSubmoduleCondition_2 s N L) : Prop := (∀ α, F.coeff α ∈ Z) ∧ ∃ (z : Fin e → elimInr s N → L)
  (m : Fin N × Fin N → Fin e → L), (∀ t, (∀ q, z t q ∈ Z) ∧ ∀ u, m u t ∈ Z) ∧
    (∀ (Y : Matrix (Fin N) (Fin N) L) u, ∑ t, m u t * eval (z t) (instMulActionInProof Y F) = Y u.1 u.2) ∧
      ∀ l, SubalgebraCondition Z e (elimInProof_7 c fun t => evalEqUniv F (z t)) (X l ^ e)

def IsHomogeneousSubalgebraCondition_2 (Z : Set L) (n a b e e' : ℕ) (G : J → AddSubmonoidSubmoduleCarrier N L) (γ : singleIdentityLeD N n a L) : Prop :=
  (∀ l S, (γ l S).IsHomogeneous (e' + a * (n + 1) + b) ∧ subalgebraInProof Z e (γ l S)) ∧ ∀ l,
    (∃ h : (Fin (N - (n + 1)) → J) × (Fin (N - (n + 1)) → Fin N) → AddSubmonoidSubmoduleCarrier N L,
      (∀ u, subalgebraInProof Z e (h u) ∧ ∀ j, SubalgebraCondition Z e (G ∘ u.1) (h u * G j)) ∧
        ∃ k ≤ e, SubalgebraCondition Z e G (X l ^ k - ∑ u, h u * adjugateEqPerm G u.1 u.2)) ∧
    (∃ k ≤ e, SubalgebraCondition Z e (Sum.elim G fun u : Fin N × _ => γ u.1 u.2) (X l ^ k)) ∧
    ∀ (ι : Fin (N - (n + 1)) → J) κ μ l₁ l₂ S S', ∃ k ≤ e, SubalgebraCondition Z e G (X l ^ k * rel e' γ (G ∘ ι) κ μ l₁ l₂ S S')

def ProjectiveVarietiesCondition (Z : Set L) (e : ℕ) (t : L) : Prop := ∃ a : Fin (e + 1) → L, (∀ k, a k ∈ Z) ∧ t ^ (e + 1) = ∑ k, a k * t ^ (k : ℕ)

def MatrixEvalCondition (Z : Set L) (e : ℕ) (G : J → AddSubmonoidSubmoduleCarrier N L) : Prop := ∃ P P' : Matrix (Fin N) (Fin N) L, P * P' = 1 ∧
  ∀ i, (∀ j, eval (P i) (G j) = 0) ∧ ∀ j, ProjectiveVarietiesCondition Z e (P i j) ∧ ProjectiveVarietiesCondition Z e (P' i j)

def EffectiveFormValCondition (n a b e : ℕ) (G : J → AddSubmonoidSubmoduleCarrier N L) (y : ι → L) : Prop := ∃ u, u ≠ 0 ∧ EffectiveFormImpl.Val e y u ∧
  (∃ e' ≤ e, ∃ γ, IsHomogeneousSubalgebraCondition_2 {t | EffectiveFormImpl.Val e y (u * t)} n a b e e' G γ) ∧ MatrixEvalCondition {t | EffectiveFormImpl.Val e y (u * t)} e G

def MatrixAlgCondition (e : ℕ) (F : LieSubmoduleSubmoduleCondition_2 s N L) (y : ι → L) (τ : Fin p → L) : Prop := ∃ g g' : Matrix (Fin N) (Fin N) L, g * g' = 1 ∧
  (∀ i j, AlgImpl e y (g i j)) ∧ ∀ α, AlgImpl e τ ((aevalInProof g F).coeff α)

open Classical in
def projectiveVarieties (x : L) : L := if x = 0 then 1 else x⁻¹

open Classical in
def projectiveVarieties_3 (t : Fin p → L) (x : L) : L := if t = 0 then 1 else x

def EffectiveFormInjectiveCondition_2 (E e : ℕ) (y : ι → L) (τ : Fin p → L) : Prop := ∃ k ≤ e, ∃ q ≤ e, ∃ c ≤ e, ∃ m ≤ e, ∃ (f : Fin p → Fin k)
  (ξ : Fin k → L) (z : Fin q → L) (v : Fin q → Fin k → L) (t : Fin c → Fin q → Fin p → L) (π : (Fin m → Fin p) → L),
    EffectiveFormImpl.LeadInlCarrier E ξ ∧ f.Injective ∧ τ = ξ ∘ f ∧ π ≠ 0 ∧ (∀ I, ValCondition e y (π I)) ∧ (∀ i, ξ i ≠ 0 ∧ ValCondition e y (ξ i)) ∧
    (∀ l, z l ≠ 0 ∧ ValCondition e y (z l) ∧ EffectiveFormImpl.SubmonoidMatrixSubmoduleIdealData e ξ (z l) (v l) ∧ ∀ h a, ValCondition e y (t h l a)) ∧
    (∀ h a i, ∑ l, t h l a * (v l i / z l) = if i = f a then 1 else 0) ∧
    MvPolynomialSubmoduleSubgroupData e (fun _ : Unit => (0 : L)) (fun h (u : Option (Fin p) × (Fin m → Fin q)) =>
      projectiveVarieties (u.1.elim 1 τ * singleIdentity_2 π (t h ∘ u.2))) (fun _ _ => 0) ∧
    MvPolynomialSubmoduleSubgroupData e y (fun h => Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) => projectiveVarieties (u.1.elim 1 τ * singleIdentity_2 π (t h ∘ u.2)))
      fun l : Fin q ⊕ Fin q => projectiveVarieties_3 (t h (l.elim id id)) (l.elim z fun l => (z l)⁻¹)) fun _ _ => 0

end CMFieldPropertiesImpl

def InfiniteIdealCondition : Prop := ∀ (N r : ℕ) (k : Type) [Field k] [Infinite k] (I : Ideal (AddSubmonoidSubmoduleCarrier N k)),
  (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) →
  (∀ l : Fin (r + 1) → AddSubmonoidSubmoduleCarrier N k, (∀ i, (l i).IsHomogeneous 1) → ∃ R : AddSubmonoidSubmoduleCarrier (r + 1) k, R ≠ 0 ∧ aeval l R ∈ I) →
    ∃ l : Fin r → AddSubmonoidSubmoduleCarrier N k, (∀ i, (l i).IsHomogeneous 1) ∧
      ∀ (K : Type) [Field K] (φ : k →+* K) x, subringInProof_3 I φ x → ∃ i, eval₂ φ x (l i) ≠ 0

def CharZeroIntermediateFieldCondition_31 : Prop := ∀ (N c : ℕ) (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (ξ : Fin N → L)
  (κ : Fin c → Fin N) (G : Fin c → AddSubmonoidSubmoduleCarrier N k) (σ : L), IntermediateField.adjoin k (Set.range ξ) = ⊤ →
  (∀ j, aeval ξ (G j) = 0) → (AlgebraicIndependent k fun i : {i // i ∉ Set.range κ} => ξ i) →
  (∀ i, IsIntegral (Algebra.adjoin k (ξ '' (Set.range κ)ᶜ)) (ξ i)) → IsIntegral (Algebra.adjoin k (Set.range ξ)) σ →
    aeval ξ (adjugateEqPerm G id κ) * σ ∈ Algebra.adjoin k (Set.range ξ)

def CharZeroIsHomogeneousCondition_3 (Q : ∀ (N _n _a _b : ℕ) (k J : Type) [Field k] (_ : J → AddSubmonoidSubmoduleCarrier N k), Prop) : Prop :=
  ∀ (N n d a b : ℕ) (k J : Type) [Field k] [CharZero k] [Fintype J] (G : J → AddSubmonoidSubmoduleCarrier N k), (∀ j, (G j).IsHomogeneous d) →
    IdealMvPolynomialCutMoveData n d a b (inrBound (gen G)) → Q N n a b k J G

def IntermediateFieldAdjoinCondition_5 : Prop := CharZeroIsHomogeneousCondition_3 fun N n _ _ k J _ G => ∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L) (σ : L),
  IntermediateField.adjoin k (Set.range ξ) = ⊤ → (∀ f, aeval ξ f = 0 ↔ IsSaturated (gen G) f) →
  IsIntegral (Algebra.adjoin k (Set.range ξ)) σ → ∀ (ι : Fin (N - (n + 1)) → J) κ,
    aeval ξ (adjugateEqPerm G ι κ) * σ ∈ Algebra.adjoin k (Set.range ξ)

def GenElimCondition : Prop := CharZeroIsHomogeneousCondition_3 fun N n a b _ _ _ G => ∀ e, (∀ l, X l ^ e ∈ gen (elimInProof_7 (N - (n + 1)) G)) →
  ∃ γ, IsHomogeneousEvalCondition n a b e (gen G) γ

def CharZeroIsAlgClosedCondition_91 (Q : ∀ (N _d : ℕ) (k J : Type) [Field k] [Fintype J] (_ : J → AddSubmonoidSubmoduleCarrier N k), Prop) : Prop :=
  ∀ (N d : ℕ) (k J : Type) [Field k] [CharZero k] [IsAlgClosed k] [Fintype J] (G : J → AddSubmonoidSubmoduleCarrier N k),
    (∀ j, (G j).IsHomogeneous d) → Q N d k J G

def ProjectiveVarietiesCondition_6 : Prop := CharZeroIsAlgClosedCondition_91 fun _ d _ _ _ _ G => ∀ c, SubringGenCondition_2 c G ↔ ∀ e, EvalSubalgebraConditionCondition c d e G

def GenIsHomogeneousCondition : Prop := CharZeroIsAlgClosedCondition_91 fun _ d k _ _ _ G => ∀ c, SubringGenCondition_2 c G → ((∀ e, IsHomogeneousEvalCondition_7 d e G) ↔ IndexMatrixCondition (gen G) ∧
  MvPolynomialIsHomogeneousCondition_13 (inrBound (gen G)) ∧ ∀ f ∈ inrBound (gen G), f.IsHomogeneous d → f ∈ Submodule.span k (Set.range G))

def GenCondition : Prop := CharZeroIsAlgClosedCondition_91 fun N _ _ _ _ _ G => ∀ n a b e, n + 1 ≤ N → SubringGenCondition_2 (N - (n + 1)) G →
  (IsHomogeneousEvalCondition_8 n a b e G ↔ ∃ γ, IsHomogeneousEvalCondition n a b e (gen G) γ)

def IsHomogeneousCondition_2 : Prop := ∀ (s N n d a b : ℕ) (G : Fin (s + 1) → AddSubmonoidSubmoduleCarrier N ℂ), (∀ j, (G j).IsHomogeneous d) →
  (ArithmeticActionMvPolynomial n d a b (inrGt_2 G) ↔ ∀ e, IsHomogeneousSubalgebraCondition n d a b e G)

def IsHomogeneousSubringCondition : Prop := affineHeightIdeal fun σ c => ∀ N ≤ σ, ∀ (k J : Type) [Field k] [Fintype J] (G : J → AddSubmonoidSubmoduleCarrier N k) (d : J → ℕ),
  (∀ j, (G j).IsHomogeneous (d j) ∧ d j ≤ σ) → (∀ (K : Type) [Field K] (φ : k →+* K) x, ¬ subringInProof_3 (gen G) φ x) →
    ∀ e ≥ c, ∀ f : AddSubmonoidSubmoduleCarrier N k, f.IsHomogeneous e → f ∈ gen G

def ValuationSubringCondition_7 : Prop := ∀ (s N c d e : ℕ) (K L : Type) [Field K] [Field L] (φ : K →+* L) (F : LieSubmoduleSubmoduleCondition_2 s N K), SupportElimInrCondition d F →
  (∀ Z, CoeffMatrixCondition Z c e F → CoeffMatrixCondition (φ '' Z) c e (map φ F)) ∧ ∀ (O : ValuationSubring K) (Z : Set L), Z ⊆ φ '' O →
    CoeffMatrixCondition Z c e (map φ F) → MvPolynomialSubtypeCondition c d O F

def InjectiveRangeCondition_5 : Prop := ∀ (N n d a b e e' : ℕ) (A L J : Type) [CommRing A] [Field L] [Fintype J] (ι : A →+* L) (Z : Set L)
  (G : J → AddSubmonoidSubmoduleCarrier N A), Function.Injective ι → Z ⊆ Set.range ι → (∀ j, (G j).IsHomogeneous d) →
  (MatrixEvalCondition Z e (toAffinePoint ι G) → IndexMatrixCondition (gen G)) ∧ ∀ γ, n + 1 ≤ N → IsHomogeneousSubalgebraCondition_2 Z n a b e e' (toAffinePoint ι G) γ →
    SubringGenCondition_2 (N - (n + 1)) G ∧ ∃ γ₀, (∀ l S, map ι (γ₀ l S) = γ l S) ∧ IsHomogeneousEvalCondition n a b e' (gen G) γ₀

def AtTopCondition_5 : Prop := ∀ (N n d a b : ℕ) (K J : Type) [Field K] [Fintype J] (G : J → AddSubmonoidSubmoduleCarrier N K), n + 1 ≤ N →
  IsHomogeneousGenCondition n d a b G → ∃ (T : Set K) (e' : ℕ) (γ : singleIdentityLeD N n a K), T.Finite ∧ ∀ᶠ e in atTop, ∀ (L : Type) [Field L]
    (φ : K →+* L) (Z : Set L), φ '' T ⊆ Z → IsHomogeneousSubalgebraCondition_2 Z n a b e e' (toAffinePoint φ G) fun l S => map φ (γ l S)

end ProjectiveVarieties.E

import P.CurvesOverFunctionFields.PlacesAndReductionData.ParRed
import P.CurvesOverFunctionFields.PlacesAndReductionData.CardInjectiveSupportMonomialPrimes

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

section ProjectiveVarietiesCondition_3
variable {L V : Type} [Field L] [AddCommGroup V] [Module L V]

def finInf (ζ : L) (T : End L V) (W : Submodule L V) (j : ℕ) : ℕ := finrank L ↥(W ⊓ T.eigenspace (ζ ^ j))

def rangeFinInf (e : ℕ) (ζ : L) (T : End L V) (W : Submodule L V) : ℝ := ∑ j ∈ range e, finInf ζ T W j * ((j : ℝ) / e)

def matrixEqExp (e : ℕ) (ζ : L) (T : End L V) (W : Submodule L V) : ℝ := ∑ j ∈ Ico 1 e, (finInf ζ T W j : ℝ)

structure SubmoduleFinrankBoundCondition (e : ℕ) (ζ : L) (T : End L V) (W : Submodule L V) : Prop where
  pos : 0 < e
  prim : IsPrimitiveRoot ζ e
  fin : Module.Finite L W
  map : ∀ v ∈ W, T v ∈ W
  pow : ∀ v ∈ W, (T ^ e) v = v

variable (L) in
def mvPolynomialLeCard {α : Type} (E : Finset α) (signIdentity : α → α) : Submodule L (α → L) :=
  .span L {h | ∃ β ∈ E, h = Pi.single β 1 + Pi.single (signIdentity β) 1}

end ProjectiveVarietiesCondition_3

section MvPolynomialPolynomialConstBallData
variable {L K : Type} [Field L] [Field K] [Algebra L K]

def arithmeticActionImpl (φ : K ≃ₐ[L] K) (P : PlaceImpl L K) : PlaceImpl L K := P.injectiveIdentity_2 ⟨φ.toRingEquiv, .refl L, φ.commutes⟩

def mapsToIdentity (φ : K ≃ₐ[L] K) (P : PlaceImpl L K) : ℕ := Function.minimalPeriod (arithmeticActionImpl φ) P

def aevalIdentity_12 (φ : K ≃ₐ[L] K) (P : PlaceImpl L K) : L := P.val (φ P.aevalIff_4 / P.aevalIff_4)

def pull (X : Frame L K) (φ : K ≃ₐ[L] K) : End L K := LinearMap.mulRight L (X.D (φ X.x) ^ 2) ∘ₗ φ.toLinearMap

structure CellData (X : Frame L K) (E : EqnLocallyOpensToBaseData L K) (φ : K ≃ₐ[L] K) (e : ℕ) (ζ : L) (d s : ℕ) : Prop where
  pos : 0 < e
  prim : IsPrimitiveRoot ζ e
  pow : φ ^ e = 1
  red : ∀ P, E P = 0 ∨ E P = 1
  inv : ∀ P, E (arithmeticActionImpl φ P) = E P
  card : E.asIdealEqP = s
  deg : d + 2 = 2 * genusImpl L K + s
  intermediateFieldAlgebraicNumbers : 0 < d

end MvPolynomialPolynomialConstBallData

def FrameCondition_10 (p : ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (_ : Frame L K) (_ : EqnLocallyOpensToBaseData L K)
    (_ : K ≃ₐ[L] K) (_ : ℕ) (_ : L) (_ _ : ℕ), Prop) : Prop :=
  ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [IrreducibleSubmoduleCondition L K] (X : Frame L K) (E : EqnLocallyOpensToBaseData L K) (φ : K ≃ₐ[L] K)
    (e : ℕ) (ζ : L) (d s : ℕ), CellData X E φ e ζ d s → p L K X E φ e ζ d s

section FintFieldAlgRedData
variable {L : Type} [Field L]

structure IsUnitCondition (S : FintFieldAlgRedData L) where
  I : S.subsemiringDep S
  Φ : (∀ i, S.K i) ≃ₐ[L] (∀ i, S.K i)
  π : Equiv.Perm S.endInProof
  map : ∀ f i, Φ f (I.π i) = I.φ i (f i)
  colIdentity : ∀ β, π β = I.colIdentity β
  topInProof : ∀ β, π (S.topInProof β) = S.topInProof (π β)

namespace IsUnitCondition
variable {S : FintFieldAlgRedData L} (G : IsUnitCondition S)

def σ : Equiv.Perm S.ι := G.I.π

def T : End L (∀ i, S.K i) :=
  LinearMap.mulRight L ((fun i => (S.X i).D (G.Φ (fun j => (S.X j).x) i)) ^ 2) ∘ₗ G.Φ.toLinearMap

def PowFixesComponentVia (k : ℕ) (i : S.ι) (φ : S.K i ≃ₐ[L] S.K i) : Prop :=
  (G.σ ^ k) i = i ∧ (∀ f, (G.Φ ^ k) f i = φ (f i)) ∧ ∀ P, (G.π ^ k) ⟨i, P⟩ = ⟨i, arithmeticActionImpl φ P⟩

def submoduleMatrix_2 (i : S.ι) : Prop := G.PowFixesComponentVia 1 i 1

def existsMatrixFull : Finset S.endInProof := S.topIdentity.filter fun β => G.π β ≠ β ∧ G.π β ≠ S.signIdentity β

def A (e : ℕ) (ζ : L) : ℝ := rangeFinInf e ζ G.T (S.mvPowerSeries_2 2 0)

end IsUnitCondition

def zMemRange (S : FintFieldAlgRedData L) (i : S.ι) : Submodule L (∀ i, S.K i) :=
  ((S.X i).R 2 (S.wittVectorRangeBound i)).map (LinearMap.single L S.K i)

def normLeN (S : FintFieldAlgRedData L) (e : ℕ) (lam : S.endInProof → ℕ) (β : S.endInProof) : ℝ := ((lam β + lam (S.signIdentity β) : ℕ) : ℝ) / e

structure DataImpl (S : FintFieldAlgRedData L) (G : IsUnitCondition S) (e : ℕ) (ζ : L) (lam : S.endInProof → ℕ) : Prop where
  pos : 0 < e
  prim : IsPrimitiveRoot ζ e
  primInProof : S.GenusRangeBoundCondition
  conn : S.submonoidMatrix
  pow : G.Φ ^ e = 1
  len : ∀ β ∈ S.rangeBound, 0 < lam β ∧ lam (G.π β) = lam β
  edge : ∀ β ∈ S.rangeBound, ∀ k φ φ', (G.π ^ k) β = β → G.PowFixesComponentVia k β.1 φ → G.PowFixesComponentVia k (S.topInProof β).1 φ' →
    aevalIdentity_12 φ β.2 * aevalIdentity_12 φ' (S.topInProof β).2 = ζ ^ (k * lam β)

def TopIdentityGenusCondition (S : FintFieldAlgRedData L) (l : S.endInProof → ℝ) (p : ℝ) : Prop :=
  (∃ τ : S.endInProof → ℝ, (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ (∀ i, ∑ β ∈ S.topIdentity with β.1 = i, τ β ≤ S.d i) ∧
    p ≤ ∑ β ∈ S.topIdentity, (2 * τ β - τ β ^ 2) * l β / 2) ∨
  ∃ β ∈ S.topIdentity, genusImpl L (S.K β.1) = 1 ∧ S.d β.1 = 1 ∧ p ≤ 4 * l β

end FintFieldAlgRedData

def LamDataCondition (p : ∀ (L : Type) [Field L] (S : FintFieldAlgRedData L) (_ : IsUnitCondition S) (_ : ℕ) (_ : L) (_ : S.endInProof → ℕ), Prop) : Prop :=
  ∀ (L : Type) [Field L] (S : FintFieldAlgRedData L) (G : IsUnitCondition S) (e : ℕ) (ζ : L) (lam : S.endInProof → ℕ), DataImpl S G e ζ lam → p L S G e ζ lam

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

def topEqAlg (C : MvPolynomialDenCondition L F t) (γ : Ω ≃ₐ[C.N.1] Ω) : CommAlgebraMapNeTopData Ω F F := ⟨C.ρ γ, γ.toRingEquiv, C.heightConjectureIffRoot γ⟩

structure KillingFormToSubmoduleCondition {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S) (j : CommAlgebraMapNeTopData Ω F F) (G : IsUnitCondition S) (k : ℕ) : Prop where
  v : ∀ i f, M.v ((G.σ ^ k) i) (j.σ f) = M.v i f
  red : ∀ i i' f (y : ∀ i, S.K i), (G.σ ^ k) i = i' → M.v i f ≤ 1 → y i = M.red i f →
    (G.Φ ^ k) y i' = M.red i' (j.σ f)
  cls : ∀ β x, M.Over (x.injectiveIdentity_2 j) ((G.π ^ k) β) ↔ M.Over x β

def PrimCondition (C : MvPolynomialDenCondition L F t) (b : FieldPointAbsoluteValueStrictData L t) {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S) (N' : GenElimCondition L t) : Prop :=
  ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.MatrixAlgCondition γ b → (∀ a ∈ N'.1, γ a = a) →
    ∀ i f, M.v i (C.ρ γ f) = M.v i f ∧ (M.v i f ≤ 1 → M.v i (C.ρ γ f - f) < 1)

structure lamInProof (N N' : GenElimCondition L t) (b : FieldPointAbsoluteValueStrictData L t) (e : ℕ) (u : Ω) (ζ : L) (γ : Ω ≃ₐ[N.1] Ω) : Prop where
  pos : 0 < e
  prim : IsPrimitiveRoot ζ e
  size : 0 < logLeNatAbs (b.1 u) ∧ e * logLeNatAbs (b.1 u) = b.mvPolynomialIdentity N
  atTopAlgebraMap : b.MatrixAlgCondition γ b
  powIdentity_48 : γ u = algebraMap L Ω ζ * u
  pow : ∀ a ∈ N'.1, (γ ^ e) a = a
  int : ∀ a ∈ N'.1, ∃ n : ℤ, logLeNatAbs (b.1 a) = n * logLeNatAbs (b.1 u)
  gen : ∀ γ' : Ω ≃ₐ[N.1] Ω, b.MatrixAlgCondition γ' b → ∃ j : ℕ, ∀ a ∈ N'.1, γ' a = (γ ^ j) a

structure SubgroupSubalgebraCondition (C : MvPolynomialDenCondition L F t) (b : FieldPointAbsoluteValueStrictData L t) {r : ℕ} (q : Fin r → F) (c : Fin r → Ω) : Prop where
  span : Submodule.span Ω (Set.range q) = C.X.R 2 0
  inv : ∀ γ j, C.ρ γ (q j) = q j
  on : UnivSupCondition b.1 (C.ν 2 b) fun j => c j • q j
  size : ∀ j, 0 ≤ logLeNatAbs (b.1 (c j)) ∧ logLeNatAbs (b.1 (c j)) < b.mvPolynomialIdentity C.N

def canonInProof (N : GenElimCondition L t) (b : FieldPointAbsoluteValueStrictData L t) : ℝ := 1 - b.mvPolynomialIdentity N + 2 * min 0 (logLeNatAbs (b.1 t))

def arithmeticEqMvPolynomial (X : Frame Ω F) {r : ℕ} (a₀ : Derivation ℤ F F) (a : Fin r → Derivation ℤ F F) (e : Fin (r + 1) → F) : Ω :=
  (Matrix.of fun i j => flipCondition X (Matrix.vecCons a₀ a i) (e j)).det

def polynomialMvPolynomial_2 (C : MvPolynomialDenCondition L F t) {r : ℕ} (a₀ : Derivation ℤ F F) (a : Fin r → Derivation ℤ F F) (e : Fin (r + 1) → F)
    (b : FieldPointAbsoluteValueStrictData L t) : ℝ := logLeNatAbs (integralIdentity Ω (C.ν 2 b) e) - logLeNatAbs (b.1 (arithmeticEqMvPolynomial C.X a₀ a e)) - canonInProof C.N b

def GenusConditionEtaleCoordinates_3 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (t : Ω)
    (_ : MvPolynomialDenCondition L F t) (_ : FieldPointAbsoluteValueStrictData L t) (S : FintFieldAlgRedData L), EtaleCoordinates Ω F S → Prop) : Prop :=
  GenusCondition fun L Ω F _ _ _ _ _ _ t C => ∀ (b : FieldPointAbsoluteValueStrictData L t) (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S), IdealMvPolynomialCutMoveData C.X b.1 M →
    S.GenusRangeBoundCondition → C.DifferentiableOnIccCondition b M → p L Ω F t C b S M

def GenusConditionCondition_16 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (t : Ω)
    (_ : MvPolynomialDenCondition L F t) (r : ℕ) (_ : Derivation ℤ Ω Ω) (_ : Fin r → Derivation ℤ Ω Ω) (_ : Derivation ℤ F F),
    (Fin r → Derivation ℤ F F) → Prop) : Prop :=
  GenusCondition fun L Ω F _ _ _ _ _ _ t C => ∀ (r : ℕ) d₀ (d : Fin r → _) a₀ a, DerivationCardGenusDeltaData C d₀ d a₀ a →
    p L Ω F t C r d₀ d a₀ a

end Arithmetic.FunctionFieldCurves.AutomorphismAge

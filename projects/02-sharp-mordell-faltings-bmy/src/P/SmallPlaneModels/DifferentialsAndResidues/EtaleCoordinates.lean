import P.SmallPlaneModels.DifferentialsAndResidues.Canon
import P.SmallPlaneModels.DifferentialsAndResidues.Canon2
import P.SmallPlaneModels.DifferentialsAndResidues.FilterAtTop
import P.SmallPlaneModels.DifferentialsAndResidues.KOfEquivEquiv

noncomputable section
namespace Arithmetic.FunctionFieldValuations
open AlgebraicFunctionFields.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L]

def gen (R : Subring K) (s : Set L) : Subring L := Subring.closure (algebraMap K L '' R ∪ s)

instance (R : Subring K) (s : Set L) : Algebra R (gen R s) := (((algebraMap K L).comp R.subtype).codRestrict (gen R s)
  fun a => Subring.subset_closure (.inl ⟨a, a.2, rfl⟩)).toAlgebra

def genInProof_3 {R : Subring K} {s t : Set L} (h : gen R s ≤ gen R t) : gen R s →ₐ[R] gen R t :=
  { Subring.inclusion h with commutes' := fun _ => rfl }

def subringInProof_23 (R : Subring K) (φ : L) : Subring L := (integralClosure (gen R {φ}) L).toSubring

def SubringCondition_4 (C : Subring L) (x : L) : Prop := x ≠ 0 ∧ x ∈ C ∧ x⁻¹ ∈ C

def HermiteCondition (W : ValuationSubring K) (U : ValuationSubring L) : Prop := ∀ a, algebraMap K L a ∈ U ↔ a ∈ W

variable (K) in
def MatrixAlgCondition (U : ValuationSubring L) (x : L) : Prop := x ∈ U ∧ ∀ a : K, 1 ≤ U.valuation (x - algebraMap K L a)

def isGaloisLeFinrank (S : Set L) : ValuationSubring L := if h : ∃ U : ValuationSubring L, (U : Set L) = S then h.choose else ⊤

variable (W : ValuationSubring K)

variable (L) in
@[ext] structure OrderEmbOfFinCondition : Type where
  V : ValuationSubring L
  above : HermiteCondition W V
  factorialBound : ∃ x, MatrixAlgCondition K V x

namespace OrderEmbOfFinCondition
variable {W} (V : OrderEmbOfFinCondition L W)

abbrev AlgebraicClosureMvPolynomialCarrier : Type := ResidueField V.V

def mvPolynomialIdentity_12 : W →+* V.V := ((algebraMap K L).comp W.subtype).codRestrict V.V fun a => (V.above a).2 a.2

instance : IsLocalHom V.mvPolynomialIdentity_12 := ⟨fun a h => by
  obtain ⟨u, hu⟩ := h.exists_right_inv
  have e : algebraMap K L a * u = 1 := congrArg Subtype.val hu
  have a0 : (a : K) ≠ 0 := fun z => by simp [z] at e
  have : algebraMap K L (a : K)⁻¹ ∈ V.V := by rw [map_inv₀, ← eq_inv_of_mul_eq_one_right e]; exact u.2
  exact .of_mul_eq_one ⟨_, (V.above _).1 this⟩ (Subtype.ext (mul_inv_cancel₀ a0))⟩

instance : Algebra (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier := (ResidueField.map V.mvPolynomialIdentity_12).toAlgebra

def polynomialIdentity (x : L) : V.AlgebraicClosureMvPolynomialCarrier := if h : x ∈ V.V then residue V.V ⟨x, h⟩ else 0

def g : ℤ := genusImpl (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier

end OrderEmbOfFinCondition

variable (L) in
abbrev AnalyticOnNhdSubfieldCondition : Type := Σ V : OrderEmbOfFinCondition L W, valuationSubringInProof (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier

def isReducedCompleteOrthogonal (f : L) : Set (OrderEmbOfFinCondition L W) := {V | MatrixAlgCondition K V.V f}

def bijectiveKer (Q : valuationSubringInProof K L) : ValuationSubring L := isGaloisLeFinrank {x | Q.1 x ≤ 1 ∧ Q.ev x ∈ W}

def detLog (f : L) (U : ValuationSubring L) : Subring L := Subring.closure {x | ∃ φ ∈ ({f, f⁻¹} : Set L), φ ∈ U ∧
  ∃ s ∈ subringInProof_23 W.toSubring φ, U.valuation s = 1 ∧ s * x ∈ subringInProof_23 W.toSubring φ}

variable {W}

def AnalyticOnNhdSubfieldCondition.ring (b : AnalyticOnNhdSubfieldCondition L W) : ValuationSubring L := isGaloisLeFinrank {x | x ∈ b.1.V ∧ b.2.1 (b.1.polynomialIdentity x) ≤ 1}

def AnalyticOnNhdSubfieldCondition.detLog (b : AnalyticOnNhdSubfieldCondition L W) (f : L) : Subring L := FunctionFieldValuations.detLog W f b.ring

variable (W) in
structure ValuationSubringTranscendentalPair (f : L) {m : ℕ} (Q : Fin m → valuationSubringInProof K L) : Type where
  N : Finset (AnalyticOnNhdSubfieldCondition L W)
  logLeLogHeight : Fin m → AnalyticOnNhdSubfieldCondition L W
  tr : Transcendental K f
  on : ∀ b ∈ N, b.1 ∈ isReducedCompleteOrthogonal W f
  hMem_4 : ∀ j, (logLeLogHeight j).1 ∈ isReducedCompleteOrthogonal W f
  pair : ∀ b ∈ N, ∃ b' ∈ N, b' ≠ b ∧ b'.detLog f = b.detLog f
  off : ∀ j, logLeLogHeight j ∉ N
  inj : Function.Injective logLeLogHeight
  centre : ∀ j, (logLeLogHeight j).detLog f = detLog W f (bijectiveKer W (Q j))
  count : 2 * (genusImpl K L : ℤ) - 2 ≤ ∑ᶠ V ∈ isReducedCompleteOrthogonal W f, (2 * V.g - 2) + N.card

namespace ValuationSubringTranscendentalPair
variable {f : L} {m : ℕ} {Q : Fin m → valuationSubringInProof K L} (ν : ValuationSubringTranscendentalPair W f Q)

def rangeBound (V : OrderEmbOfFinCondition L W) : ℤ := (ν.N.filter fun b => b.1 = V).card

def formallySmoothIsLocalRing (V : OrderEmbOfFinCondition L W) : ℤ := ν.rangeBound V + (Finset.univ.filter fun j => (ν.logLeLogHeight j).1 = V).card

def MatrixCondition_4 : Prop := ∀ V ∈ isReducedCompleteOrthogonal W f, 0 < 2 * V.g - 2 + ν.formallySmoothIsLocalRing V

def ContinuousOnClosedBallCondition : Prop := (∀ b, b ∈ ν.N ∨ b ∈ Set.range ν.logLeLogHeight → ∃ a : K, W.valuation a = 1 ∧
  b.2.valuationIdentity (b.1.polynomialIdentity (f - algebraMap K L a)) = 1) ∧ ∀ b : AnalyticOnNhdSubfieldCondition L W, b.1 ∈ isReducedCompleteOrthogonal W f → |b.2.valuationIdentity (b.1.polynomialIdentity f)| ≤ 1

end ValuationSubringTranscendentalPair

variable (W) in
structure SubringResidueFieldUnitData (f : L) : Type where
  t : Subring L → L
  D : Dv K L
  E : ∀ V : OrderEmbOfFinCondition L W, Dv (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier
  unit : ∀ b : AnalyticOnNhdSubfieldCondition L W, b.1 ∈ isReducedCompleteOrthogonal W f → b.1.V.valuation (t (b.detLog f)) = 1
  specIdentity : ∀ Q, D Q = -Q.valuationIdentity (t (detLog W f (bijectiveKer W Q)))
  closed : ∀ b : AnalyticOnNhdSubfieldCondition L W, b.1 ∈ isReducedCompleteOrthogonal W f → E b.1 b.2 = -b.2.valuationIdentity (b.1.polynomialIdentity (t (b.detLog f)))

def SubringResidueFieldUnitData.ValuationSubringAlgebraMapCondition_4 {f : L} (c : SubringResidueFieldUnitData W f) (y : ∀ V : OrderEmbOfFinCondition L W, V.AlgebraicClosureMvPolynomialCarrier) : Prop := (∀ V ∈ isReducedCompleteOrthogonal W f, y V ∈ pImpl (c.E V)) ∧
  ∀ b b' : AnalyticOnNhdSubfieldCondition L W, b.1 ∈ isReducedCompleteOrthogonal W f → b'.1 ∈ isReducedCompleteOrthogonal W f → b.detLog f = b'.detLog f →
    b.2.ev (y b.1 / b.1.polynomialIdentity (c.t (b.detLog f))) = b'.2.ev (y b'.1 / b'.1.polynomialIdentity (c.t (b'.detLog f)))

def diagonalEqSubmoduleZMod (G : K[X][Y]) : K[X][Y] := G.sum fun n a => monomial n (derivative a)

def evalIdentity_27 (G : K[X][Y]) : K[X][Y] := diagonalEqSubmoduleZMod (diagonalEqSubmoduleZMod G) * derivative (derivative G) - diagonalEqSubmoduleZMod (derivative G) ^ 2

variable (K L) in
structure EtaleCoordinates (m : ℕ) : Type where
  φ : L
  z : L
  G : K[X][Y]
  h : K[X][Y]
  logLeLogHeight : Option (Fin m)

namespace EtaleCoordinates
variable {m : ℕ} (c : EtaleCoordinates K L m) (R : Subring K) (Q : Fin m → valuationSubringInProof K L)

def val (p : K[X][Y]) : L := aevalAeval c.φ c.z p

abbrev ring : Subring L := gen R {c.φ, c.z, (c.val c.h)⁻¹}

def existsMvPolynomialAeval_2 : L := c.logLeLogHeight.elim 1 fun j => c.φ - algebraMap K L ((Q j).ev c.φ)

def valuationBound_8 (d : Derivation K L L) : L := d c.φ / (c.val (derivative c.G) * c.existsMvPolynomialAeval_2 Q)

structure ValuationCondition : Prop where
  tr : Transcendental K c.φ
  monic : c.G.Monic
  degree : c.G.natDegree = finrank K⟮c.φ⟯ L
  root : c.val c.G = 0
  top : K⟮c.φ, c.z⟯ = ⊤
  coeff : ∀ i j, (c.G.coeff i).coeff j ∈ R ∧ (c.h.coeff i).coeff j ∈ R
  ne : c.val c.h ≠ 0
  nodal : ∃ p ∈ ({diagonalEqSubmoduleZMod c.G, derivative c.G, evalIdentity_27 c.G} : Set K[X][Y]), SubringCondition_4 (c.ring R) (c.val p)
  off : ∀ j, c.logLeLogHeight ≠ some j → 1 < (Q j).1 c.φ ∨ (Q j).1 (c.val c.h) < 1
  point : ∀ j, c.logLeLogHeight = some j → SubringCondition_4 (c.ring R) (c.val (derivative c.G)) ∧
    (∀ y ∈ ({c.φ, c.z, (c.val c.h)⁻¹} : Set L), (Q j).1 y ≤ 1 ∧ (Q j).ev y ∈ R) ∧
    (c.z - algebraMap K L ((Q j).ev c.z)) / c.existsMvPolynomialAeval_2 Q ∈ c.ring R

def IsSmoothInProof : Prop := ∃ α ∈ c.ring R, ∃ β ∈ c.ring R, α * c.val (diagonalEqSubmoduleZMod c.G) + β * c.val (derivative c.G) = 1

end EtaleCoordinates

def OfEquivEquivCondition (R : Subring K) {n : ℕ} (e : Fin n → L) (y : L) : Prop := ∃ a : Fin n → K, (∀ i, a i ∈ R) ∧ y = ∑ i, a i • e i

def TraceAevalCondition (φ y : L) (p : K[X]) : Prop := (Algebra.trace K⟮φ⟯ L y : L) = aeval φ p

variable (K L) in
structure BaseRedAlgebraMapOnFunData (m : ℕ) : Type where
  n : ℕ
  e : Fin n → L
  f : L
  η : L
  valuationConditionIff : Bool → Finset (EtaleCoordinates K L m)

namespace BaseRedAlgebraMapOnFunData
variable {m : ℕ} (Δ : BaseRedAlgebraMapOnFunData K L m) (R : Subring K) (Q : Fin m → valuationSubringInProof K L)

def φ (b : Bool) : L := if b then Δ.f⁻¹ else Δ.f

def u (b : Bool) : L := if b then Δ.η * Δ.f ^ 2 else Δ.η

abbrev ring (b : Bool) : Subring L := gen R (Set.range fun i => Δ.e i / Δ.u b)

structure ValuationCondition (d : Derivation K L L) (k : ℕ) : Prop where
  tr : Transcendental K Δ.f
  indep : LinearIndependent K Δ.e
  span : ∀ C, ValuationSubringValuationIdentity d C → Submodule.span K (Set.range Δ.e) = pImpl (k • (C + ∑ j, mvPolynomialEqAeval (Q j)))
  mem : ∀ b, OfEquivEquivCondition R Δ.e (Δ.u b) ∧ Δ.φ b ∈ Δ.ring R b
  integral : ∀ b i, Δ.e i / Δ.u b ∈ subringInProof_23 R (Δ.φ b)
  normal : ∀ b, subringInProof_23 (⊤ : Subring K) (Δ.φ b) ≤ Δ.ring ⊤ b
  chartImpl : ∀ b, ∀ c ∈ Δ.valuationConditionIff b, c.φ = Δ.φ b ∧ c.ValuationCondition R Q ∧ c.z ∈ Δ.ring R b ∧ (∀ i, Δ.e i / Δ.u b ∈ c.ring R) ∧
    SubringCondition_4 (c.ring R) (Δ.u b / c.valuationBound_8 Q d ^ k)
  cover : ∀ b, ∃ β : EtaleCoordinates K L m → L, (∀ c, β c ∈ Δ.ring R b) ∧ ∑ c ∈ Δ.valuationConditionIff b, β c * c.val c.h = 1
  discr : ∀ b, ∃ (β : Fin (finrank K⟮Δ.φ b⟯ L) → L) (p : Matrix _ _ K[X]) (i : ℕ), (∀ a, β a ∈ Δ.ring R b) ∧
    (∀ a a', TraceAevalCondition (Δ.φ b) (β a * β a') (p a a')) ∧ SubringCondition_4 R (p.det.coeff i)
  dual : ∃ (γ : Fin Δ.n → L) (p : Fin Δ.n → Fin Δ.n → K[X]) (i : Fin Δ.n → ℕ), (∀ a, γ a ∈ Δ.ring R false) ∧
    (∀ a a', TraceAevalCondition Δ.f (Δ.e a / Δ.η * γ a') (p a a')) ∧ SubringCondition_4 R (Matrix.of fun a a' => (p a a').coeff (i a')).det

end BaseRedAlgebraMapOnFunData

def natDegreeLtDerivative {F ι : Type} [Field F] (ρ : ι → F) (j : ι) : Subring F :=
  Subring.closure (Set.range (Rat.cast : ℚ → F) ∪ Set.range fun i => ρ i / ρ j)

structure GenIndexLocRedData {m : ℕ} (Q : Fin m → valuationSubringInProof K L) (d : Derivation K L L) (k : ℕ) : Type where
  n : ℕ
  ρ : Fin n → K
  J : Finset (Fin n)
  Δ : Fin n → BaseRedAlgebraMapOnFunData K L m
  r : Fin n → K
  ne : ∀ j ∈ J, ρ j ≠ 0 ∧ r j ≠ 0
  cover : ∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → ∃ j ∈ J, natDegreeLtDerivative ρ j ≤ W.toSubring
  good : ∀ j ∈ J, (Δ j).ValuationCondition (natDegreeLtDerivative ρ j) Q d k
  glue : ∀ j ∈ J, ∀ j' ∈ J, r j' / r j ∈ natDegreeLtDerivative ρ j ∧
    (∀ i, OfEquivEquivCondition (natDegreeLtDerivative ρ j) (Δ j).e ((r j' / r j) • (Δ j').e i)) ∧
      ∀ b, OfEquivEquivCondition (natDegreeLtDerivative ρ j) (Δ j).e ((r j' / r j) • (Δ j').u b)

end Arithmetic.FunctionFieldValuations

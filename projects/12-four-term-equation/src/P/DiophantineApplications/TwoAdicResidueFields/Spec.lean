import P.DiophantineApplications.DirectionalValuations.Local
import P.DiophantineApplications.DirectionalValuations.OverOdd

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial

variable (K : Type) {F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

def InfDetFinDimData (w : Valuation F Γ) : Prop := ∀ c c' : K, w (ι c) ≤ w (ι c') ↔ ‖c‖ ≤ ‖c'‖
def valuationInProof (t : F) : Set (Valuation F Γ) :=
  {w | InfDetFinDimData K w ∧ ∀ P : K[X], w (aeval t P) = P.support.sup fun n => w (ι (P.coeff n))}
def placeMax (t : F) (k : ℕ) : Set F := {g | ∀ u, PlaceImpl K u → u g ≤ max 1 (u t) ^ k}
def Le (t g : F) (r : ℝ) : Prop := ∀ w ∈ valuationInProof K t, ∀ c : K, r ≤ ‖c‖ → w g ≤ w (ι c)
def LtImpl (t g : F) (r : ℝ) : Prop := ∃ r' < r, Le K t g r'
def mvPolynomialInProof_3 (q : ℝ) : ℝ := (2 : ℝ) ^ (-q)

variable {K}
def SubringOrderExponentTestData (D : Derivation K F F) : Prop :=
  ∀ (base : Set F) (algebraMapIff : (F → F) → Set F), base.Finite → (∀ δ, (algebraMapIff δ).Finite) →
    ∃ C : Complex 2 K F D base algebraMapIff, Nonempty (Core C) ∧ (∀ x, LevelSeven.PrimrecSuccBaseCondition (C.S x) ∅ ∧ InfDetFinDimData K (C.S x).finsuppStrictBound) ∧
      (∀ g ∈ base, ∀ h ∈ base, ∀ w ∈ valuationInProof K (g / h), ∃ x, (C.S x).finsuppStrictBound.IsEquiv w) ∧
      ∀ e e', C.Edge e e' → ∀ g ∈ algebraMapIff ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
        (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1

structure Frame (D : Derivation K F F) (t : F) where
  V : Type
  finite : Finite V
  root : V
  S : V → DualNumberInProof 2 K F D
  algebraicIndependentIdentity : ∀ x, (S x).finsuppStrictBound ∈ valuationInProof K t
  gEqInl : ∀ w ∈ valuationInProof K t, ∃ x, (S x).finsuppStrictBound.IsEquiv w
  levelSeven : ∀ x, LevelSeven.PrimrecSuccBaseCondition (S x) ∅
  Adj : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Adj ⟨y, d⟩ ⟨z, d'⟩) root x

variable {D : Derivation K F F} {t : F}
def Frame.ValuationCondition (Φ : Frame D t) (k : ℕ) (y : Φ.V → F) : Prop :=
  (∀ x d, (Φ.S x).w d (y x) ≤ max 1 ((Φ.S x).w d t) ^ k) ∧
  ∀ e e', Φ.Adj e e' → ∀ m ∈ ({1, t} : Set F), (Φ.S e.1).w e.2 m = max 1 ((Φ.S e.1).w e.2 t) →
    (Φ.S e'.1).w e'.2 m = max 1 ((Φ.S e'.1).w e'.2 t) ∧ ∃ c : K,
      (Φ.S e.1).w e.2 (y e.1 / m ^ k - ι c) < 1 ∧ (Φ.S e'.1).w e'.2 (y e'.1 / m ^ k - ι c) < 1
def Frame.SignIdentityWittVectorCondition (Φ : Frame D t) (G : Set (ℕ × F)) : Prop :=
  ∀ s ∈ G, s.2 ∈ placeMax K t s.1 → Le K t s.2 1 → Φ.ValuationCondition s.1 fun _ => s.2

variable (K t)
structure Spec : Prop where
  val : ∀ k g r u (b c : K), g ∈ placeMax K t k → 0 ≤ r → Le K t g r → PlaceImpl K u → u (t - ι b) < 1 → ‖b‖ ≤ 1 →
    u (g - ι c) < 1 → ‖c‖ ≤ r
  comapIdentity_2 : ∀ k g, g ∈ placeMax K t k → ¬ LtImpl K t g 1 → ∃ (u : Valuation F Γ) (b c : K), PlaceImpl K u ∧ u (t - ι b) < 1 ∧
    ‖b‖ ≤ 1 ∧ u (g - ι c) < 1 ∧ 1 ≤ ‖c‖
  opt : ∀ k n (f : Fin n → F) g, g ∈ placeMax K t k → (∀ i, f i ∈ placeMax K t k ∧ Le K t (f i) 1) →
    (∀ c : Fin n → K, LtImpl K t (∑ i, ι (c i) * f i) 1 → ∀ i, ‖c i‖ < 1) →
    ∃ c : Fin n → K, ∀ (π : K) (c' : Fin n → K),
      LtImpl K t ((g - ∑ i, ι (c i) * f i) / ι π - ∑ i, ι (c' i) * f i) 1 → ∀ i, ‖c' i‖ < 1

variable {K} (D) (a : Fin 4 → F) (la : K)
def siImpl : F := a 2 - 1
def indepConditionFlow : F := a 0 - a 1
def natDegreeEqEval (i j : Fin 4) : F := coordinateWronskian D a j i / ι la
def eeImpl : F := a 0 ^ 4 + 1 - a 1 ^ 4 - a 2 ^ 4
structure IndepCondition : Prop where
  flow : PairSpaceCondition D
  aevalEqAlgebraMap : IsCurveFunctionField K F
  bindEqAdd : FourTermEighthPowers.SubMatrixRelEqCases D a
  filterInProof_10 : FourTermEighthPowers.PlaceMaxCondition K a
  one : a 3 = 1
  ne : la ≠ 0
  le : ∀ i j, Le K (a 1) (a i) 1 ∧ Le K (a 1) (natDegreeEqEval D a la i j) 1
  speed : LtImpl K (a 1) (natDegreeEqEval D a la 0 2 - a 0 * a 2) 1
def SubReadSurjReadData : Prop := ∀ (G : Set (ℕ × F)) (μ : ℝ) (κ π : K) (y0Impl y1Impl : F), G.Finite → mvPolynomialInProof_3 (1 / 4) ≤ μ → μ ≤ 1 →
  Le K (a 1) (siImpl a) μ → Le K (a 1) (indepConditionFlow a) μ → ‖2 * κ‖ * μ ^ 2 < ‖π‖ → y0Impl ∈ placeMax K (a 1) 3 → y1Impl ∈ placeMax K (a 1) 3 →
  Le K (a 1) (ι κ * eeImpl a ^ 2 * natDegreeEqEval D a la 0 2 / 2 - a 1 ^ 7 * y0Impl - y1Impl) ‖π‖ →
  ∃ Φ : Frame D (a 1), Φ.SignIdentityWittVectorCondition G ∧ ∃ y y', Φ.ValuationCondition 3 y ∧ Φ.ValuationCondition 3 y' ∧ ∀ x, (Φ.S x).finsuppStrictBound
    ((ι κ * eeImpl a ^ 2 * natDegreeEqEval D a la 0 2 / 2 - a 1 ^ 7 * y0Impl - y1Impl) / ι π - a 1 ^ 7 * y x - y' x) < 1
def IntermediateFieldValMaskMaskData : Prop := IndepCondition D a la ∧ Spec K (a 1) ∧ SubReadSurjReadData D a la

variable (K)
def StepSubmoduleSystemCondition (v : K) : Prop :=
  LtImpl K (a 1) (siImpl a - ι v * (1 + a 1)) ‖v‖ ∧ LtImpl K (a 1) (indepConditionFlow a - ι v * (1 + a 1)) ‖v‖
def FilterCondition : Prop := ∃ v : K, ‖v‖ = 1 ∧ ‖v - 1‖ = 1 ∧ StepSubmoduleSystemCondition K a v
def NormedAddCommGroupInnerProduct : Prop := LtImpl K (a 1) (siImpl a) 1 ∧ LtImpl K (a 1) (indepConditionFlow a) 1
def AtTopHQCondition : Prop := ∃ (u : Valuation F Γ) (c : K), PlaceImpl K u ∧ u (a 0) < 1 ∧ u (a 1 - ι c) < 1 ∧ mvPolynomialInProof_3 (1 / 4) ≤ ‖c‖ ∧ ‖c‖ ≤ 1
def DisjointSubgroupEquivCondition : Prop := Le K (a 1) (siImpl a) (mvPolynomialInProof_3 (1 / 4)) ∧ Le K (a 1) (indepConditionFlow a) (mvPolynomialInProof_3 (1 / 4))
def ForAllDataSubmoduleCondition : Prop := ∃ (α v₁ v₂ ρ : K) (s : F), α ^ 4 = 2 ∧ ‖α‖ < ‖v₁‖ ∧ ‖v₁‖ < 1 ∧ ‖v₁ - v₂‖ ≤ ‖ρ‖ ∧
  ρ ^ 2 = α * v₁ * (1 + v₂) ∧ siImpl a = ι v₁ * a 1 + ι v₂ + ι ρ * s ∧ LtImpl K (a 1) (s ^ 2 - a 1) 1 ∧
  Le K (a 1) (indepConditionFlow a - siImpl a) ‖ρ‖
def arithmeticAbelianHeights_3 (t x y z : F) (r : ℝ) : Prop := ∃ k c : K, ‖k - 1‖ < 1 ∧ ‖c ^ 4 - 2‖ < 1 / 2 ∧
  Le K t (x ^ 2 + ι k * y ^ 2 - ι c * z) r
def CondSuccCondition (r : ℝ) : Prop := arithmeticAbelianHeights_3 K (a 1) (a 0) (a 1) (a 2) r ∧ arithmeticAbelianHeights_3 K (a 1) (a 2) 1 (a 0 * a 1) r
variable {K}
def PrimeAlgebraicNumbersPadicAlgClMul : Prop := (∃ v : K, ‖v ^ 8 - 2‖ < 1 / 2 ∧ StepSubmoduleSystemCondition K a v) ∧ (∃ s, LtImpl K (a 1) (s ^ 2 - a 1) 1) ∧
  (∃ k k' : K, Le K (a 1) (a 2 ^ 8 - ι k * a 1 ^ 8 - ι k') (mvPolynomialInProof_3 (7 / 4))) ∧
  ∃ k : K, Le K (a 1) (natDegreeEqEval D a la 0 2 - ι k * a 0 * a 2) (mvPolynomialInProof_3 (3 / 2))

def BoxCondition_2 {R : Type} [Field R] (u : Fin 4 → R) : Prop := ∃ (σ : Equiv.Perm (Fin 4)) (α A B C E : R), α ^ 4 = 2 ∧
  A ^ 8 = u (σ 0) ∧ B ^ 8 = u (σ 1) ∧ C ^ 8 = -u (σ 2) ∧ E ^ 8 = -u (σ 3) ∧
  A ^ 2 + B ^ 2 = α * C * E ∧ C ^ 2 + E ^ 2 = α * A * B
def algebraMapIff {R : Type} [Field R] (a : Fin 4 → R) : Fin 4 → R := ![a 0 ^ 8, -a 1 ^ 8, -a 2 ^ 8, a 3 ^ 8]

end Arithmetic.TwoAdicEighthPowers

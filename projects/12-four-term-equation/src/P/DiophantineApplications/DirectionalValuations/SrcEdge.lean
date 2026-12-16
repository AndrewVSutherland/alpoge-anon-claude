import P.DiophantineApplications.PadicValuationGraphs.IsCurveFunctionField

noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Arithmetic.FourTermSeventhPowers

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : GenIndexLocRedData l D)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

def GenIndexLocRedData.AtTopMeasureCondition : Prop := ∀ i, ∃ η Φ, CharZeroMvPolynomialCondition_2 (A.z i) (A.c i) η Φ ∧ (A.H i).tosubmoduleInProof_22.SignIdentityWittVectorCondition η ∧ SubElimCondition (A.z i) (A.c i) η
def GenIndexLocRedData.SubmoduleMatrixCondition_3 (s : A.I × K) (w : Valuation F Γ) : Prop := (subalgebraInProof (A.c s.1) s.2 ∨ s.2 = 0) ∧
  Odd (primrecSucc (w (A.z s.1 - ι s.2))) ∧
  ∀ g h, (∀ ρ, IntegralIdentityLogCondition (A.c s.1) s.2 ρ → (A.H s.1).v s.2 ρ g ≤ (A.H s.1).v s.2 ρ h) → w g ≤ w h
def GenIndexLocRedData.drop (s : A.I × K) (w : Valuation F Γ) : ℤ := primrecSucc (w (A.z s.1 - ι s.2)) - primrecSucc (w (D (A.z s.1)))
def GenIndexLocRedData.HyperbolicNumberFieldCondition (base : Set F) (s : A.I × K) (w : Valuation F Γ) : Prop := ∃ P : Set K,
  (∀ b ∈ P, subalgebraInProof (A.c s.1) b ∧ ∀ g ∈ base, primrecSucc ((A.H s.1).u b g) = 0) ∧
  ∀ g, (∀ b ∈ P, (A.H s.1).u b g ≤ 1) → 0 ≤ primrecSucc (w g)
def GenIndexLocRedData.PlacePrimrecSuccCondition_2 (T : Set F) (s : A.I × K) (w : Valuation F Γ) : Prop := subalgebraInProof (A.c s.1) s.2 ∧ ∀ g ∈ T,
  primrecSucc (w g) = primrecSucc ((A.H s.1).u s.2 g) ∧ (w g ≤ 1 → (A.H s.1).u s.2 g ≤ 1) ∧
  ∀ t : K, t ≠ 0 → (A.H s.1).u s.2 (g - ι t) < 1 → w g = w (ι t)

structure InjInjectiveCatData (base : Set F) (T : A.I × K → Set F) where
  V : Type
  finite : Finite V
  root : V
  S : V → DualNumberInProof p K F D
  src : (Σ x, (S x).Dir) → A.I × K
  mvPolynomialEqLam : ∀ e, A.SubmoduleMatrixCondition_3 (src e) ((S e.1).w e.2) ∧ (S e.1).δ e.2 = (A.H (src e).1).δ (src e).2 ∧
    A.drop (src e) ((S e.1).w e.2) ≤ 1
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  kinds : ∀ e, (∃ e', Edge e e') ∨ A.HyperbolicNumberFieldCondition base (src e) ((S e.1).w e.2) ∨
    A.PlacePrimrecSuccCondition_2 (T (src e)) (src e) ((S e.1).w e.2)
  edge : ∀ e e', Edge e e' → src e = src e' ∧ ∃ len : ℝ, 0 < len ∧
    ∀ g ∈ T (src e), primrecSucc ((S e'.1).w e'.2 g) = -primrecSucc ((S e.1).w e.2 g) ∧
      logLeNatAbs ((S e'.1).w e'.2 g) = logLeNatAbs ((S e.1).w e.2 g) - len * primrecSucc ((S e.1).w e.2 g) ∧
      ((S e.1).w e.2 g ≤ 1 ↔ (S e'.1).w e'.2 g ≤ 1)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) root x
  core : V → Prop
  up : ∀ x, (S x).Dir
  toFunInvFun : ∀ x, Bool → (S x).Dir
  height : V → ℕ
  side : ∀ e e', Edge e e' → (¬ core e'.1 ∧ e'.2 = up e'.1 ∧ height e'.1 < height e.1) ∨
    (¬ core e.1 ∧ e.2 = up e.1) ∨ (core e.1 ∧ core e'.1 ∧ MeasureSubgroupEquivCondition (S e.1) e.2 ∧
      A.drop (src e) ((S e.1).w e.2) ≤ 0 ∧ ∃ b, e.2 = toFunInvFun e.1 b)
  subCard : ∀ x, ¬ core x → A.drop (src ⟨x, up x⟩) ((S x).w (up x)) ≤ 0
  full : ∀ g ∈ base, ∀ h ∈ base, D (g / h) ≠ 0 → ∃ x d, (S x).w d g < (S x).w d h
  marks : ∀ i a, subalgebraInProof (A.c i) a → (∃ g ∈ base, primrecSucc ((A.H i).u a g) ≠ 0) →
    ∃ e, src e = (i, a) ∧ A.PlacePrimrecSuccCondition_2 (T (i, a)) (i, a) ((S e.1).w e.2)
end

def OverBaseCondition : Prop := Over fun _ _ _ _ _ D => ∀ l (A : GenIndexLocRedData l D), PairSpaceCondition D → ∀ base T, base.Finite →
  (∀ s, (T s).Finite) → Nonempty (InjInjectiveCatData A base T)
def OverMaxConditionCondition_2 : Prop := Over fun p _ _ _ _ D => ∀ l α x y, MaxCondition_5 p l → NumberFieldSmoothCurveCondition_2 D α x y → ‖α‖ ≤ 1 →
  ‖α ^ 3 - 27‖ = 1 → ∃ A : GenIndexLocRedData l D, A.AtTopMeasureCondition
def OverMaxConditionCondition : Prop := Over fun p _ _ _ _ D => ∀ l α x y, MaxCondition_5 p l → NumberFieldSmoothCurveCondition_2 D α x y → 1 < ‖α‖ →
  ∃ A : GenIndexLocRedData l D, A.AtTopMeasureCondition
def CardConditionCondition_32 : Prop := MatrixLinearIndependentCondition → RestrictIsOpenBaseSecData → OverValuationCondition_4 → OverValuationConditionCondition → OverMaxConditionCondition_2
def CardConditionCondition_36 : Prop := MatrixLinearIndependentCondition → RestrictIsOpenBaseSecData → OverValuationCondition_4 → OverValuationConditionCondition → OverMaxConditionCondition
def CardConditionEndConditionCondition : Prop := OverBaseCondition → CardCondition_21

theorem arithmeticInProof_336 (h : CardConditionCondition_32) : BaseValuationConditionCondition := fun h1 h2 h3 h4 p _ F _ _ D l α x y a b c d =>
  (h h1 h2 h3 h4 p F D l α x y a b c d).nonempty

theorem arithmeticInProof_269 (h : CardConditionCondition_36) : CardConditionCondition_14 := fun h1 h2 h3 h4 p _ F _ _ D l α x y a b c =>
  (h h1 h2 h3 h4 p F D l α x y a b c).nonempty

end Arithmetic.PadicValuationGraphs

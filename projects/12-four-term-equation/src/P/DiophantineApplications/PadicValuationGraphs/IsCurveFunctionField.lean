import P.DiophantineApplications.PadicValuationGraphs.Place

noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Classical Arithmetic.FourTermSeventhPowers Polynomial IntermediateField Module

section SectionsConesFramesSeparatesData
variable (k K : Type) [Field k] [Field K] [Algebra k K]
def IsCurveFunctionField : Prop :=
  (∃ t : K, Transcendental k t ∧ FiniteDimensional k⟮t⟯ K) ∧ ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x
def regularDifferentials : Submodule k Ω[K⁄k] :=
  ⨅ (O : ValuationSubring K) (_ : ∀ c : k, algebraMap k K c ∈ O),
    Submodule.span k {s | ∃ c ∈ O, ∃ u ∈ O, s = c • KaehlerDifferential.D k K u}
def functionFieldGenus : ℕ := finrank k (regularDifferentials k K)
def pointsImpl : Set (ValuationSubring K) :=
  {O | (∀ c : k, algebraMap k K c ∈ O) ∧ ∀ y ∈ O, ∃ c : k, O.valuation (y - algebraMap k K c) < 1}
variable {k K}
def TranscendentalAevalCondition (f : k[X]) (t y : K) : Prop :=
  Transcendental k t ∧ k⟮t, y⟯ = ⊤ ∧ y ^ 2 = aeval t f ∧ finrank k⟮t⟯ K = 2
def MordellImpl : Prop := ∀ g, 2 ≤ g → ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Type) [Field K] [Algebra F K], IsCurveFunctionField F K → functionFieldGenus F K = g → (pointsImpl F K).encard ≤ B
def CharZeroTrdegCondition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
  Squarefree f → 0 < f.natDegree → TranscendentalAevalCondition f t y → functionFieldGenus k K = (f.natDegree - 1) / 2
def CastPosDefCondition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ t : K, Transcendental k t → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ V : Submodule k K,
    (∀ f, f ∈ V ↔ ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → f ∈ O ∨ (t ∉ O ∧ f / t ^ n ∈ O)) →
      finrank k V + functionFieldGenus k K = n * finrank k⟮t⟯ K + 1
def ModelIntermediateFieldCondition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin n) K),
  3 ≤ n → n < N → F.IsHomogeneous N →
  (∀ x : Fin n → AlgebraicClosure K, (∀ i, MvPolynomial.aeval x (MvPolynomial.pderiv i F) = 0) → x = 0) →
  ∃ G : MvPolynomial (Fin n) K, ¬ F ∣ G ∧ ∀ x : Fin n → K, MvPolynomial.eval x F = 0 → MvPolynomial.eval x G = 0
end SectionsConesFramesSeparatesData

def NumberFieldMvPolynomialCondition_9 (Q : ∀ (k L : Type) [Field k] [Field L] [Algebra k L], Prop) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (N : ℕ) (c : Fin 4 → k) (S : Set (Fin 4 → k)), 4 < N → (∀ i, c i ≠ 0) →
    S.Infinite → (∀ s ∈ S, s 0 = 1 ∧ ∑ i, c i * s i ^ N = 0) →
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (a : Fin 4 → L), IsCurveFunctionField k L ∧ Q k L ∧ a 0 = 1 ∧
      ∑ i, algebraMap k L (c i) * a i ^ N = 0 ∧
      {s ∈ S | ∃ O ∈ pointsImpl k L, ∀ i, O.valuation (a i - algebraMap k L (s i)) < 1}.Infinite
def SquarefreeNatDegreeCondition (k L : Type) [Field k] [Field L] [Algebra k L] : Prop := (∃ t : L, k⟮t⟯ = ⊤) ∨
  ∃ (f : k[X]) (t y : L), Squarefree f ∧ f.natDegree = 3 ∧ TranscendentalAevalCondition f t y
def BinaryPolynomialNatDegreeCondition : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L], IsCurveFunctionField k L →
  functionFieldGenus k L ≤ 1 → (pointsImpl k L).Nonempty → SquarefreeNatDegreeCondition k L
def TopologicalSpaceNcardCondition : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L], IsCurveFunctionField k L →
  ∀ g : L, g ≠ 0 → {O ∈ pointsImpl k L | O.valuation g ≠ 1}.Finite

def Over (P : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F],
    Derivation (PadicAlgCl p) F F → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F] (D), P p F D

def DepTauCardDepData : Prop := Over fun _ _ _ _ _ D => ∀ z c η Φ, CharZeroMvPolynomialCondition_2 z c η Φ → ∃ H : submoduleInProof_22 D z c, H.SignIdentityWittVectorCondition η
def OverSubmoduleCondition : Prop := Over fun _ _ _ _ _ D => ∀ z c η Φ, CharZeroMvPolynomialCondition_2 z c η Φ → ∀ H : submoduleInProof_22 D z c, H.SignIdentityWittVectorCondition η → SubElimCondition z c η
def SpaceAnalyticAtCondition : Prop := Over fun p _ F _ _ D => ∀ l z c η Φ, MaxCondition_5 p l → CharZeroMvPolynomialCondition_2 z c η Φ → ∀ H : submoduleInProof_22 D z c, H.SignIdentityWittVectorCondition η →
  ∀ a ρ, IntegralIdentityLogCondition c a ρ → ∃ δ : F → F, IsHomogeneousSubalgebraCondition p (H.v a ρ) δ ∧ δ (z - algebraMap _ F a) = 0 ∧
    ∀ t, δ (algebraMap _ F t) = algebraMap _ F (t * l t)
def MatrixLinearIndependentCondition : Prop := Over fun p _ _ _ _ D => ∀ l z c η Φ, MaxCondition_5 p l → CharZeroMvPolynomialCondition_2 z c η Φ → D z ≠ 0 →
  ∃ H : EtaleCoordinates l D z c, H.tosubmoduleInProof_22.SignIdentityWittVectorCondition η ∧ SubElimCondition z c η
def RestrictIsOpenBaseSecData : Prop := Over fun p _ F _ _ D => ∀ l z c (H : EtaleCoordinates l D z c) (b : Bool), (b = false → c ≠ 0) →
  ∃ w, H.Germ b w ∧ IsHomogeneousSubalgebraCondition p w (H.δ 0) ∧ (∀ g, ∃ t : PadicAlgCl p, logLeNatAbs (w g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0)) ∧
    ∀ g, w g ≤ 1 → ∃ t : PadicAlgCl p, w (g - algebraMap _ F t) < 1
def OverValuationCondition_4 : Prop := Over fun p _ F _ _ D => ∀ z η Φ (w : Valuation F Γ) δ δ', CharZeroMvPolynomialCondition_2 z (0 : PadicAlgCl p) η Φ →
  SubElimCondition z (0 : PadicAlgCl p) η → D z ≠ 0 → (∀ g, primrecSucc (w g) = 0) → (∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖) →
  (∀ P : (PadicAlgCl p)[X], w (aeval z P) = P.support.sup fun n => w (algebraMap _ F (P.coeff n))) →
  (∀ g ∈ detLog z (0 : PadicAlgCl p) η, w g ≤ 1) → IsHomogeneousSubalgebraCondition p w δ → IsHomogeneousSubalgebraCondition p w δ' →
  (∀ t : PadicAlgCl p, δ (algebraMap _ F t) = δ' (algebraMap _ F t)) →
  ∃ φ : F, ∀ g, w (δ' g - δ g - φ * D g) ≤ w p * w g
def OverValuationConditionCondition : Prop := Over fun _ _ _ _ _ D => ∀ α x y, NumberFieldSmoothCurveCondition_2 D α x y → α ^ 3 ≠ 27 → PairSpaceCondition D
def ValuationCondition : Prop := Over fun p _ _ _ _ D => ∀ l α x y, MaxCondition_5 p l → NumberFieldSmoothCurveCondition_2 D α x y → ‖α‖ ≤ 1 → ‖α ^ 3 - 27‖ = 1 →
  Nonempty (GenIndexLocRedData l D)
def OrderOfFinInfCondition : Prop := Over fun p _ _ _ _ D => ∀ l α x y, MaxCondition_5 p l → NumberFieldSmoothCurveCondition_2 D α x y → 1 < ‖α‖ → Nonempty (GenIndexLocRedData l D)
def SubgroupSubalgebraCondition (p : ℕ) {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) : Prop :=
  ∀ (base : Set F) (algebraMapIff : (F → F) → Set F), base.Finite → (∀ δ, (algebraMapIff δ).Finite) →
    ∃ C : Complex p K F D base algebraMapIff, Nonempty (Core C)
def CardCondition_21 : Prop := Over fun p _ _ _ _ D => ∀ l, PairSpaceCondition D → GenIndexLocRedData l D → SubgroupSubalgebraCondition p D
def PrimePadicAlgClCondition_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : PadicAlgCl p), p ≠ 3 →
  ∃ α, lamInProof α ∧ j * (α ^ 3 - 27) = α ^ 3 * (α ^ 3 - 24) ^ 3
def AbsoluteValueCastCondition (Q : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F],
    Derivation (PadicAlgCl p) F F → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (e : k →+* PadicAlgCl p)
    (f : k[X]) (t y : L), p ≠ 3 → Squarefree f → f.natDegree = 3 → TranscendentalAevalCondition f t y →
    ∃ (F : Type) (_ : Field F) (_ : Algebra (PadicAlgCl p) F) (D : Derivation (PadicAlgCl p) F F) (j : L →+* F)
      (κ : PadicAlgCl p) (E : Derivation k L L), Q p F D ∧ (∀ c, j (algebraMap k L c) = algebraMap _ F (e c)) ∧
      κ ≠ 0 ∧ (∀ g, D (j g) = algebraMap _ F κ * j (E g)) ∧
      ∀ O ∈ pointsImpl k L, ∃ u, PlaceImpl (PadicAlgCl p) u ∧ ∀ g, u (j g) ≤ 1 ↔ g ∈ O
def ModelInProof : Prop := AbsoluteValueCastCondition fun _ _ _ _ _ D => ∃ α x y, lamInProof α ∧ NumberFieldSmoothCurveCondition_2 D α x y
def FilterCondition_3 : Prop := AbsoluteValueCastCondition fun p _ _ _ _ D => PairSpaceCondition D ∧ SubgroupSubalgebraCondition p D
def MvPolynomialPolynomialConstBallData : Prop := NumberFieldMvPolynomialCondition_9 SquarefreeNatDegreeCondition

def GermCondition : Prop := DepTauCardDepData → OverSubmoduleCondition → SpaceAnalyticAtCondition → MatrixLinearIndependentCondition
def BaseValuationConditionCondition : Prop := MatrixLinearIndependentCondition → RestrictIsOpenBaseSecData → OverValuationCondition_4 → OverValuationConditionCondition → ValuationCondition
def CardConditionCondition_14 : Prop := MatrixLinearIndependentCondition → RestrictIsOpenBaseSecData → OverValuationCondition_4 → OverValuationConditionCondition → OrderOfFinInfCondition
def RegularModelCondition : Prop := PrimePadicAlgClCondition_2 → ModelInProof
def ModelValuationConditionCondition : Prop := PrimePadicAlgClCondition → ModelInProof → OverValuationConditionCondition → ValuationCondition → OrderOfFinInfCondition → CardCondition_21 → FilterCondition_3
def TaylorExpansionCondition_3 : Prop := CastPosDefCondition → CharZeroTrdegCondition → BinaryPolynomialNatDegreeCondition
def MordellCondition : Prop := ModelIntermediateFieldCondition → NumberFieldMvPolynomialCondition_9 fun _ _ _ _ _ => True
def AddSubmonoidProjectiveVarieties_5 : Prop := (NumberFieldMvPolynomialCondition_9 fun _ _ _ _ _ => True) → MordellImpl → BinaryPolynomialNatDegreeCondition → MvPolynomialPolynomialConstBallData

theorem neZeroEval (h0 : PrimePadicAlgClCondition) (h1 : DepTauCardDepData) (h2 : OverSubmoduleCondition) (h3 : SpaceAnalyticAtCondition) (h4 : GermCondition) (h5 : RestrictIsOpenBaseSecData) (h6Impl : OverValuationCondition_4)
    (h7 : OverValuationConditionCondition) (h8Impl : BaseValuationConditionCondition) (h9Impl : CardConditionCondition_14) (h10Impl : CardCondition_21) (h11Impl : PrimePadicAlgClCondition_2) (h12 : RegularModelCondition) (h13 : ModelValuationConditionCondition) : FilterCondition_3 :=
  h13 h0 (h12 h11Impl) h7 (h8Impl (h4 h1 h2 h3) h5 h6Impl h7) (h9Impl (h4 h1 h2 h3) h5 h6Impl h7) h10Impl

theorem mvPolynomialIff_13 (i1Impl : ModelIntermediateFieldCondition) (i2Impl : MordellImpl) (i3Impl : CastPosDefCondition) (i4Impl : CharZeroTrdegCondition) (h1 : TaylorExpansionCondition_3) (h2 : MordellCondition)
    (h3 : AddSubmonoidProjectiveVarieties_5) : MvPolynomialPolynomialConstBallData := h3 (h2 i1Impl) i2Impl (h1 i3Impl i4Impl)

end Arithmetic.PadicValuationGraphs

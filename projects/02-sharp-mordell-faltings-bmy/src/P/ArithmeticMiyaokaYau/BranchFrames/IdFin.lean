import P.ArithmeticMiyaokaYau.BranchFrames.ParFrame
import P.ArithmeticMiyaokaYau.BranchFrames.FieldRangeDim2

noncomputable section

namespace Arithmetic.EffectiveFormImpl.LamMvPolynomialCondition

open Module FunctionFieldCurves IntermediateField DynamicalSetting Parshin Parshin.DataImpl Parshin.UnivFilterCondition
open Parshin.DataImpl.SubringOrderExponentTestData (NameSpanChartKindData)
open scoped Classical

abbrev ContinuousDifferentiableCondition (S : DepTauCardDepData) (w : ℕ) : Type := Fin S.g × Fin (dim S.g w) × Fin S.M

abbrev DimCarrier_2 (S : DepTauCardDepData) : Type := Fin S.g ⊕ ContinuousDifferentiableCondition S 2 ⊕ ContinuousDifferentiableCondition S S.n₀ ⊕ ContinuousDifferentiableCondition S S.n₀ ⊕ ContinuousDifferentiableCondition S S.n₁ ⊕
  ContinuousDifferentiableCondition S (2 * S.n₀ + S.n₁ - 1) ⊕ ContinuousDifferentiableCondition S (2 * S.n₀ + S.n₁ + 1) ⊕ (Fin S.g × Fin S.r × Fin (dim S.g 2))

abbrev CardZModCondition (S : DepTauCardDepData) : Type := DimCarrier_2 S ⊕ Fin S.s ⊕ (Fin S.r × Fin S.s) ⊕ Fin S.M ⊕ Fin S.M' ⊕ Fin S.M₁ ⊕
  (Fin (dim S.g S.m) × Fin S.M') ⊕ (Fin S.g × Fin S.M₁)

def cardLeMul (S : DepTauCardDepData) : PowBoundAddBoundLamSqLeData (CardZModCondition S) S :=
  ⟨fun i => .inr (.inl i), fun a i => .inr (.inr (.inl (a, i))), fun j => .inr (.inr (.inr (.inl j))),
    fun j => .inr (.inr (.inr (.inr (.inl j)))), fun j => .inr (.inr (.inr (.inr (.inr (.inl j))))),
    fun i j => .inr (.inr (.inr (.inr (.inr (.inr (.inl (i, j))))))),
    fun i j => .inr (.inr (.inr (.inr (.inr (.inr (.inr (i, j))))))), fun ν =>
    ⟨.inl (.inl ν), fun i j => .inl (.inr (.inl (ν, i, j))), fun i j => .inl (.inr (.inr (.inl (ν, i, j)))),
      fun i j => .inl (.inr (.inr (.inr (.inl (ν, i, j))))),
      fun i j => .inl (.inr (.inr (.inr (.inr (.inl (ν, i, j)))))),
      fun i j => .inl (.inr (.inr (.inr (.inr (.inr (.inl (ν, i, j))))))),
      fun i j => .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl (ν, i, j)))))))),
      fun i j => .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (ν, i, j))))))))⟩⟩

variable {S : DepTauCardDepData}

def coordImpl {k : Type} (z : PowBoundAddBoundLamSqLeData k S) : CardZModCondition S → k :=
  Sum.elim (Sum.elim (fun ν => (z.c ν).q) <| Sum.elim (fun t => (z.c t.1).A t.2.1 t.2.2) <|
    Sum.elim (fun t => (z.c t.1).B t.2.1 t.2.2) <| Sum.elim (fun t => (z.c t.1).B' t.2.1 t.2.2) <|
    Sum.elim (fun t => (z.c t.1).C t.2.1 t.2.2) <| Sum.elim (fun t => (z.c t.1).D t.2.1 t.2.2) <|
    Sum.elim (fun t => (z.c t.1).E t.2.1 t.2.2) fun t => (z.c t.1).p t.2.1 t.2.2) <|
  Sum.elim z.b <| Sum.elim (fun t => z.u t.1 t.2) <| Sum.elim z.ξ <| Sum.elim z.finiteIndexInProof <| Sum.elim z.ξ₁ <|
    Sum.elim (fun t => z.V t.1 t.2) fun t => z.V₁ t.1 t.2

theorem coordEqZ {k : Type} (z : PowBoundAddBoundLamSqLeData k S) : (cardLeMul S).map (coordImpl z) = z := rfl

theorem inrEqZ {k W : Type} (y : W ⊕ CardZModCondition S → k) (z : PowBoundAddBoundLamSqLeData k S) (h : y ∘ Sum.inr = coordImpl z) :
    ((cardLeMul S).map Sum.inr).map y = z := by
  rw [← coordEqZ z, ← h]
  rfl

theorem coordIdentity_5 {k k' : Type} (z : PowBoundAddBoundLamSqLeData k S) (φ : k → k') : coordImpl (z.map φ) = φ ∘ coordImpl z := by
  funext i
  rcases i with (i | i | i | i | i | i | i | i) | i | i | i | i | i | i | i <;> rfl

theorem coord_mem {k : Type} {z : PowBoundAddBoundLamSqLeData k S} {T : Set k} (h : z.SubalgebraCondition T) (i : CardZModCondition S) : coordImpl z i ∈ T := by
  obtain ⟨h1, h2, h3, h4, h5, h6Impl, h7, h8Impl⟩ := h
  rcases i with (i | i | i | i | i | i | i | i) | i | i | i | i | i | i | i
  exacts [(h8Impl _).1, (h8Impl _).2.1 _ _, ((h8Impl _).2.2.1 _ _).1, ((h8Impl _).2.2.1 _ _).2, (h8Impl _).2.2.2.1 _ _,
    (h8Impl _).2.2.2.2.1 _ _, (h8Impl _).2.2.2.2.2.1 _ _, (h8Impl _).2.2.2.2.2.2 _ _, h1 _, h2 _ _, h3 _, h4 _, h5 _, h6Impl _ _,
    h7 _ _]

abbrev LeadInlCarrier (S : DepTauCardDepData) (n : ℕ) : Type := NameSpanChartKindData S.g n S.n₀ S.n₁ S.s S.r

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (c : LeadInlCarrier S n → k)

def pts : Fin S.s → k := fun j => c (.inr (.inl j))

def inrInl_28 : Fin S.r → Fin S.s → k := fun a j => c (.inr (.inr (.inl (a, j))))

def differentiableAtEqToP (ν : Fin S.g) (w : ℕ) : Matrix (Fin (dim S.g w)) (Fin (dim S.g w)) k := fun i j =>
  if h : w ∈ toNNRealIdentity S.n₀ S.n₁ then c (.inr (.inr (.inr (.inr ⟨(ν, ⟨w, h⟩), (i, j)⟩)))) else 0

variable (X : Frame k K) (e : ∀ w, Fin (dim S.g w) → K)

def existsMvPolynomialIdeal (f : Fin (dim S.g S.m) ⊕ Fin S.g → K) (Q : Fin S.M ⊕ Fin S.M' ⊕ Fin S.M₁ → PlaceImpl k K) : BaseRedAlgebraMapOnFunData k K S :=
  ⟨X, pts c, inrInl_28 c, fun ν => c (.inr (.inr (.inr (.inl ν)))), fun ν w i => ∑ j, differentiableAtEqToP c ν w i j • e w j,
    fun i => f (.inl i), fun i => f (.inr i), fun j => Q (.inl j), fun j => Q (.inr (.inl j)),
    fun j => Q (.inr (.inr j))⟩

def Core (t : CardZModCondition S → k) : Prop := ∃ f Q, (existsMvPolynomialIdeal c X e f Q).InjOnSubmoduleCondition ∧ t = coordImpl (existsMvPolynomialIdeal c X e f Q).ackBound

def subringInProof_3 (t : CardZModCondition S → k) (z : Fin 2 → K) : Prop := ModelInProof (fun i => c (.inl i)) z ∧
  ∃ X e, DistCondition S.g S.n₀ S.n₁ S.L S.L z X (pts c) e ∧ Core c X e t

def inlMemCone (f : IntermediateFieldAlgebraicClosure S.g S.n₀ S.n₁ → K) (w : ℕ) (j : Fin (dim S.g w)) : K :=
  if h : w ∈ toNNRealIdentity S.n₀ S.n₁ then f ⟨⟨w, h⟩, j⟩ else 0

theorem coreIdentity_8 : Core c X (inlMemCone fun j => e j.1 j.2) = Core c X e := by
  have : existsMvPolynomialIdeal c X (inlMemCone fun j => e j.1 j.2) = existsMvPolynomialIdeal c X e := by
    funext f Q
    unfold existsMvPolynomialIdeal
    congr 1
    funext ν w i
    by_cases h : w ∈ toNNRealIdentity S.n₀ S.n₁ <;> simp [differentiableAtEqToP, inlMemCone, h]
  unfold Core
  rw [this]

end

def ValuationSubmonoidCondition {n n' : ℕ} (p : Fin n' → MvPolynomial (Fin S.s) ℤ) (y : LeadInlCarrier S n ⊕ CardZModCondition S → ℂ) : Prop :=
  LinearIndependentAevalCondition p (pts (y ∘ .inl)) (inrInl_28 (y ∘ .inl)) ∧ ∃ C : FieldAlgTopParData, C.TotalDegreeTopCondition (2 * n) ∧ subringInProof_3 (y ∘ .inl) (y ∘ .inr) C.z

section
variable {P : Type} [CardNatAbsCondition P] {S : P → DepTauCardDepData}

structure ClsPrimesCondition (S : P → DepTauCardDepData) : Prop where
  g : lamInProof fun π => (S π).g
  n₀ : lamInProof fun π => (S π).n₀
  n₁ : lamInProof fun π => (S π).n₁
  m : lamInProof fun π => (S π).m
  s : lamInProof fun π => (S π).s
  r : lamInProof fun π => (S π).r
  M : lamInProof fun π => (S π).M
  M' : lamInProof fun π => (S π).M'
  M₁ : lamInProof fun π => (S π).M₁
  L : lamInProof fun π => (S π).L
  L' : lamInProof fun π => (S π).L'
  L₁ : lamInProof fun π => (S π).L₁

theorem addIdentity_277 (S : DepTauCardDepData) :
    sz S = S.g + S.n₀ + S.n₁ + S.A + S.m + S.s + S.r + S.M + S.M' + S.M₁ + S.L + S.L' + S.L₁ := rfl

theorem evalEqUniv_2 (h : lamInProof S) : ClsPrimesCondition S := by
  constructor <;> exact h.lamInProof_14 fun π => by rw [addIdentity_277, subalgebraMatrix_2]; omega

theorem lamGtDim {g w : P → ℕ} (hg : lamInProof g) (hw : lamInProof w) : lamInProof fun π => dim (g π) (w π) := by
  unfold Parshin.dim
  fun_prop

theorem lamInProof_41 {a b w : P → ℕ} (ha : lamInProof a) (hb : lamInProof b) (hw : ∀ π, w π ∈ toNNRealIdentity (a π) (b π)) : lamInProof w :=
  lamInProof.lamInProof_2 (g := fun π => 2 * a π + b π + 2) (by fun_prop) fun π => by
    have := hw π
    simp only [toNNRealIdentity, Finset.mem_insert, Finset.mem_singleton] at this
    omega

theorem lamConstGt (a b : P → ℕ) : FormsNcardCondition fun π => toNNRealIdentity (a π) (b π) :=
  ⟨fun _ => inferInstance, (lamInProof.const 5).lamInProof_2 fun π => by
    rw [Nat.card_eq_finsetCard]
    exact Finset.card_le_five⟩

theorem lamFinGt (h : lamInProof S) : FormsNcardCondition fun π => CardZModCondition (S π) := by
  obtain ⟨g, n₀, n₁, m, s, r, M, M', M₁, -, -, -⟩ := evalEqUniv_2 h
  have e {w : P → ℕ} (hw : lamInProof w) : FormsNcardCondition fun π => ContinuousDifferentiableCondition (S π) (w π) :=
    (FormsNcardCondition.fin g).inlMemInr ((FormsNcardCondition.fin (lamGtDim g hw)).inlMemInr (.fin M))
  exact ((FormsNcardCondition.fin g).mprInProof <| (e (.const 2)).mprInProof <| (e n₀).mprInProof <| (e n₀).mprInProof <| (e n₁).mprInProof <| (e (by fun_prop)).mprInProof <|
    (e (by fun_prop)).mprInProof ((FormsNcardCondition.fin g).inlMemInr ((FormsNcardCondition.fin r).inlMemInr (.fin (lamGtDim g (.const 2)))))).mprInProof <|
    (FormsNcardCondition.fin s).mprInProof <| ((FormsNcardCondition.fin r).inlMemInr (.fin s)).mprInProof <| (FormsNcardCondition.fin M).mprInProof <| (FormsNcardCondition.fin M').mprInProof <| (FormsNcardCondition.fin M₁).mprInProof <|
    ((FormsNcardCondition.fin (lamGtDim g m)).inlMemInr (.fin M')).mprInProof ((FormsNcardCondition.fin g).inlMemInr (.fin M₁))

theorem finFunPropGt (h : lamInProof S) {n : P → ℕ} (hn : lamInProof n) : FormsNcardCondition fun π => LeadInlCarrier (S π) (n π) := by
  obtain ⟨g, n₀, n₁, -, s, r, -, -, -, -, -, -⟩ := evalEqUniv_2 h
  have f1 : FormsNcardCondition fun π => Fin (n π + 1) := .fin (by fun_prop)
  have f2 : FormsNcardCondition fun p : Σ π, Fin (S π).g × toNNRealIdentity (S π).n₀ (S π).n₁ => Fin (dim (S p.1).g p.2.2) :=
    .fin (lamGtDim (g.comp (.matrixGt_2 .id')) (lamInProof_41 (n₀.comp (.matrixGt_2 .id')) (n₁.comp (.matrixGt_2 .id')) fun p => p.2.2.2))
  exact (f1.inlMemInr f1).mprInProof <| (FormsNcardCondition.fin s).mprInProof <| ((FormsNcardCondition.fin r).inlMemInr (.fin s)).mprInProof <| (FormsNcardCondition.fin g).mprInProof <|
    ((FormsNcardCondition.fin g).inlMemInr (lamConstGt _ _)).matrixGt_2 (f2.inlMemInr f2)

end

end Arithmetic.EffectiveFormImpl.LamMvPolynomialCondition

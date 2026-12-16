import P.CurvesOverFunctionFields.PlacesAndReductionData.DisjointUnion
import P.CurvesOverFunctionFields.PlacesAndReductionData.NormValuationMeanVData
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity

noncomputable section

namespace Arithmetic.FunctionFieldCurves

open Module Polynomial
open scoped NNReal Classical

structure ValuationCharCharZeroOffDiagData (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0) : Prop where
  char : CharZero L
  isAlgClosedInProof_2 : IsAlgClosed L
  closed : IsAlgClosed Ω
  const : ∀ a : L, a ≠ 0 → b (algebraMap L Ω a) = 1
  residue : ∀ a, b a ≤ 1 → ∃ c : L, b (a - algebraMap L Ω c) < 1
  small : ∃ c, c ≠ 0 ∧ b c < 1

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def genIdentity (b : Valuation Ω ℝ≥0) (p : Polynomial Ω) : ℝ≥0 := p.support.sup fun k => b (p.coeff k)

def InlConditionLamCondition (b : Valuation Ω ℝ≥0) (p : Polynomial Ω) (p' : Polynomial L) : Prop :=
  ∀ k, b (p.coeff k - algebraMap L Ω (p'.coeff k)) < 1

variable (L) in
structure ValuationCoeffGenIdentityOffDiagData (b : Valuation Ω ℝ≥0) : Prop where
  coeff : ∀ p k, b (p.coeff k) ≤ genIdentity b p
  hitImpl : ∀ p, ∃ k, genIdentity b p = b (p.coeff k)
  zero : ∀ p, genIdentity b p = 0 ↔ p = 0
  add : ∀ p q, genIdentity b (p + q) ≤ max (genIdentity b p) (genIdentity b q)
  mul : ∀ p q, genIdentity b (p * q) = genIdentity b p * genIdentity b q
  const : ∀ c, genIdentity b (C c) = b c
  lin : ∀ c, genIdentity b (X - C c) = max 1 (b c)
  eval : ∀ p c, b c ≤ 1 → b (p.eval c) ≤ genIdentity b p
  red : ∀ p, genIdentity b p ≤ 1 → ∃ p' : Polynomial L, InlConditionLamCondition b p p'
  uniq : ∀ p (p' p'' : Polynomial L), InlConditionLamCondition b p p' → InlConditionLamCondition b p p'' → p' = p''
  size : ∀ p (p' : Polynomial L), InlConditionLamCondition b p p' → genIdentity b p ≤ 1 ∧ (p' = 0 ↔ genIdentity b p < 1)
  lift : ∀ p' : Polynomial L, InlConditionLamCondition b (p'.map (algebraMap L Ω)) p'
  polynomialIdentityIdentity_2 : ∀ p q (p' q' : Polynomial L), InlConditionLamCondition b p p' → InlConditionLamCondition b q q' → InlConditionLamCondition b (p + q) (p' + q')
  polynomialIdentityIdentity : ∀ p q (p' q' : Polynomial L), InlConditionLamCondition b p p' → InlConditionLamCondition b q q' → InlConditionLamCondition b (p * q) (p' * q')
  polynomialIdentityEqDet : ∀ (d : ℕ) (m : Matrix (Fin d) (Fin d) (Polynomial Ω)) (m' : Matrix (Fin d) (Fin d) (Polynomial L)),
    (∀ i j, InlConditionLamCondition b (m i j) (m' i j)) → InlConditionLamCondition b m.det m'.det
  between : ∀ c c' : Ω, b c < b c' → ∃ e, b c < b e ∧ b e < b c'
  subfieldIdentity_2 : ∀ s : ℝ≥0, 0 < s → ∃ c, c ≠ 0 ∧ b c < s

def GroundBasisCondition (b : Valuation Ω ℝ≥0) {ι : Type} (v : ι → Valuation F ℝ≥0) (z : F) : Prop :=
  ∀ w, ContinuousOnPtsCondition b w z ↔ ∃ i, v i = w

def univSup_5 {ι : Type} [Fintype ι] (v : ι → Valuation F ℝ≥0) (a : F) : ℝ≥0 := Finset.univ.sup fun i => v i a

def StrictDerivationCondition (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) : Prop :=
  (∀ c, w (algebraMap Ω F c) = b c) ∧ ∀ f, ∃ c, w f = b c

variable (Ω) in
abbrev coeffEqSupport (c : L) : F := algebraMap Ω F (algebraMap L Ω c)

def metricStrictBound (x : F) (a a' : Ω) : F := (x - algebraMap Ω F a) / algebraMap Ω F (a' - a)

structure ValuationOffDiagOffOffDiagData (b : Valuation Ω ℝ≥0) (B : Finset Ω) (p : Ω × Ω → Ω) : Prop where
  ofRealEqZero : ∀ π ∈ B.offDiag, b (p π - π.1) = b (π.2 - π.1)
  off : ∀ π ∈ B.offDiag, ∀ a ∈ B, b (π.2 - π.1) ≤ b (p π - a)
  signIdentity : ∀ π ∈ B.offDiag, ∀ π' ∈ B.offDiag, π ≠ π' → b (π.2 - π.1) ≤ b (p π - p π')

def algebraMapInProof_19 (x : F) (p : Ω × Ω → Ω) (π : Ω × Ω) : F := algebraMap Ω F (π.2 - π.1) / (x - algebraMap Ω F (p π))

def FintFieldAlgRedData.cardFactorial (S : FintFieldAlgRedData L) (β : S.endInProof) : ℤ := (S.X β.1).K β.2

namespace ValuationRedRedData
variable {S : FintFieldAlgRedData L} (V : ValuationRedRedData F S) (b : Valuation Ω ℝ≥0)

variable (Ω) in
def A (f : F) : Set F := {a | (∀ x : PlaceImpl Ω F, x.oneLeFinrank 0 f → x.oneLeFinrank 0 a) ∧ ∀ i, V.v i a ≤ 1}

def ev (β : S.endInProof) (a : F) : L := β.2.val (V.red β.1 a)

def CoeffEvalCondition (f : F) (β : S.endInProof) : Prop := β.2.oneLeFinrank 0 (V.red β.1 f)

def AevalNormCondition (β : S.endInProof) (a : F) : Prop := V.v β.1 a ≤ 1 ∧ β.2.oneLeFinrank 1 (V.red β.1 a)

variable (Ω) in
def ArithmeticOrderCarrier (f : F) (β β' : S.endInProof) : Prop := V.CoeffEvalCondition f β ∧ V.CoeffEvalCondition f β' ∧ ∀ a ∈ V.A Ω f, V.ev β a = V.ev β' a

def submoduleResidueField (f : F) (β : S.endInProof) (x : PlaceImpl Ω F) : Prop :=
  V.CoeffEvalCondition f β ∧ x.oneLeFinrank 0 f ∧ ∀ a ∈ V.A Ω f, b (x.val a - algebraMap L Ω (V.ev β a)) < 1

variable (Ω) in
def idealInProof (β : S.endInProof) (a : F) : ℤ := β.2.valuationIdentity (V.red β.1 ((Classical.epsilon fun c : Ω => V.v β.1 (c • a) = 1) • a))

def Loc (β : S.endInProof) (C : PlaceImpl Ω F → Prop) : Set F :=
  {a | (∀ x, C x → x.oneLeFinrank 0 a) ∧ V.v β.1 a ≤ 1 ∧ V.v (S.topInProof β).1 a ≤ 1}

structure SchemeBranchSmoothCurveIntegralData : Prop where
  offDiagInProof : ∀ i, StrictDerivationCondition b (V.v i)
  smul : ∀ i (c : Ω) a, V.v i (c • a) = b c * V.v i a
  scale : ∀ i a, a ≠ 0 → ∃ c : Ω, V.v i (c • a) = 1
  zero : ∀ i, V.red i 0 = 0
  one : ∀ i, V.red i 1 = 1
  neg : ∀ i a, V.v i a ≤ 1 → V.red i (-a) = -V.red i a
  sub : ∀ i a a', V.v i a ≤ 1 → V.v i a' ≤ 1 → V.red i (a - a') = V.red i a - V.red i a'
  pow : ∀ i a (n : ℕ), V.v i a ≤ 1 → V.red i (a ^ n) = V.red i a ^ n
  inv : ∀ i a, V.v i a = 1 → V.red i a⁻¹ = (V.red i a)⁻¹
  sum : ∀ i (J : Type) (s : Finset J) (a : J → F), (∀ j ∈ s, V.v i (a j) ≤ 1) →
    V.red i (∑ j ∈ s, a j) = ∑ j ∈ s, V.red i (a j)
  prod : ∀ i (J : Type) (s : Finset J) (a : J → F), (∀ j ∈ s, V.v i (a j) ≤ 1) →
    V.red i (∏ j ∈ s, a j) = ∏ j ∈ s, V.red i (a j)
  const : ∀ i (c : Ω) (l : L), b (c - algebraMap L Ω l) < 1 → V.red i (algebraMap Ω F c) = algebraMap L (S.K i) l
  polynomialIdentityEqResidue : ∀ i (c : Ω) (l : L) a, b (c - algebraMap L Ω l) < 1 → V.v i a ≤ 1 → V.red i (c • a) = l • V.red i a
  poly : ∀ i f (p : Polynomial Ω) (p' : Polynomial L), V.v i f ≤ 1 → InlConditionLamCondition b p p' →
    V.red i (aeval f p) = aeval (V.red i f) p'
  algebraicIndependentIdentity : ∀ i f, ContinuousOnPtsCondition b (V.v i) f ↔ V.v i f ≤ 1 ∧ ∀ l : L, V.red i f ≠ algebraMap L (S.K i) l
  offDiagInProof_2 : ∀ i, ContinuousOnPtsCondition b (V.v i) (V.z i)
  qEqIdeal : ∀ (β : S.endInProof) a (c : Ω), V.v β.1 (c • a) = 1 → V.idealInProof Ω β a = β.2.valuationIdentity (V.red β.1 (c • a))
  mulEqAdd_3 : ∀ β a a', a ≠ 0 → a' ≠ 0 → V.idealInProof Ω β (a * a') = V.idealInProof Ω β a + V.idealInProof Ω β a'
  submoduleInProof_136 : ∀ β (c : Ω), c ≠ 0 → V.idealInProof Ω β (algebraMap Ω F c) = 0

structure AlgebraMapSubringSelfOffDiagData (f : F) : Prop where
  algebraicIndependentIdentity : ∀ i, ContinuousOnPtsCondition b (V.v i) f
  tNeAlgebraMap : ∀ c : Ω, f ≠ algebraMap Ω F c
  ring : ∃ R : Subring F, (R : Set F) = V.A Ω f
  self : f ∈ V.A Ω f
  const : ∀ c : Ω, b c ≤ 1 → algebraMap Ω F c ∈ V.A Ω f
  reg : ∀ a ∈ V.A Ω f, ∀ β, V.CoeffEvalCondition f β → V.CoeffEvalCondition a β
  point : ∀ a ∈ V.A Ω f, ∀ x : PlaceImpl Ω F, x.oneLeFinrank 0 f → b (x.val f) ≤ 1 → b (x.val a) ≤ 1
  val : ∀ a ∈ V.A Ω f, ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → w f ≤ 1 →
    w a ≤ 1 ∧ ∀ l : L, w (f - coeffEqSupport Ω l) < 1 → ∃ l' : L, w (a - coeffEqSupport Ω l') < 1
  addIdentity_16 : ∀ β, V.CoeffEvalCondition f β → ∀ a ∈ V.A Ω f, ∀ a' ∈ V.A Ω f, V.ev β (a + a') = V.ev β a + V.ev β a'
  searchProcedureMvPolynomial : ∀ β, V.CoeffEvalCondition f β → ∀ a ∈ V.A Ω f, ∀ a' ∈ V.A Ω f, V.ev β (a * a') = V.ev β a * V.ev β a'
  constEqC : ∀ β (c : Ω) (l : L), b (c - algebraMap L Ω l) < 1 → V.ev β (algebraMap Ω F c) = l
  fibre : ∀ l : L, {β : S.endInProof | V.CoeffEvalCondition f β ∧ V.ev β f = l}.Finite ∧
    ∀ i, ∃ P : PlaceImpl L (S.K i), V.CoeffEvalCondition f ⟨i, P⟩ ∧ V.ev ⟨i, P⟩ f = l
  fin : ∀ β, {β' | V.ArithmeticOrderCarrier Ω f β β'}.Finite
  closedIffMvPolynomial : ∀ β β' x, V.submoduleResidueField b f β x → (V.submoduleResidueField b f β' x ↔ V.ArithmeticOrderCarrier Ω f β β')
  clear : ∀ a : F, ∃ p : Polynomial Ω, genIdentity b p = 1 ∧ (∀ x : PlaceImpl Ω F, x.oneLeFinrank 0 f → x.oneLeFinrank 0 (aeval f p * a)) ∧
    ∀ c, p.IsRoot c → ∃ x : PlaceImpl Ω F, x.oneLeFinrank 0 f ∧ x.val f = c ∧ ¬x.oneLeFinrank 0 a

structure ValuationSubringTranscendentalPair (f : F) : Prop where
  full : GroundBasisCondition b V.v f
  glue : ∀ β ∈ S.rangeBound, V.ArithmeticOrderCarrier Ω f β (S.topInProof β)
  count : 2 * (genusImpl Ω F + S.n) ≤ 2 * ∑ i, genusImpl L (S.K i) + S.rangeBound.card + 2

structure Germ (β : S.endInProof) (C : PlaceImpl Ω F → Prop) : Prop where
  hitImpl : ∃ x, C x
  value : ∀ a ∈ V.Loc β C, V.CoeffEvalCondition a β ∧ ∀ x, C x → b (x.val a - algebraMap L Ω (V.ev β a)) < 1
  lift : ∀ y, β.2.oneLeFinrank 0 y → ∃ a ∈ V.Loc β C, V.red β.1 a = y ∧
    (β ∈ S.rangeBound → V.red (S.topInProof β).1 a = algebraMap L _ (β.2.val y))
  slope : ∀ a, a ≠ 0 → ∑ᶠ (x) (_ : C x), x.valuationIdentity a = V.idealInProof Ω β a + if β ∈ S.rangeBound then V.idealInProof Ω (S.topInProof β) a else 0

def SecNilIsNilpotentSecData (β β' : S.endInProof) (C : PlaceImpl Ω F → Prop) (t : F) : Prop := (∀ x, C x → x.valuationIdentity t = 0) ∧ V.v β.1 t ≠ V.v β'.1 t

structure RootParFinrankBoundJacData (X : Frame Ω F) (B : Finset Ω) (f : F) : Prop where
  full : GroundBasisCondition b V.v f
  hasDerivAtEqEta : ∀ y : PlaceImpl Ω F, y.oneLeFinrank 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B
  vert : ∀ i, ∃ π ∈ B.offDiag, V.z i = metricStrictBound X.x π.1 π.2
  pole : ∃ p, ValuationOffDiagOffOffDiagData b B p ∧ ∀ π ∈ B.offDiag, algebraMapInProof_19 X.x p π ∈ V.A Ω f
  isOpenMemTarget : ∀ y : PlaceImpl Ω F, (y.oneLeFinrank 0 X.x → y.val X.x ∈ B) → y.oneLeFinrank 0 f ∧ b (y.val f) ≤ 1
  inf : ∀ β : S.endInProof, ¬β.2.oneLeFinrank 0 (S.X β.1).x → V.CoeffEvalCondition f β

variable (Ω) in
def subgroupEquivEval (f : F) (β : S.endInProof) : ℕ := {β' | V.ArithmeticOrderCarrier Ω f β β'}.ncard

def up (X : Frame Ω F) (f : F) (β : S.endInProof) : ℤ := ∑ᶠ (x) (_ : V.submoduleResidueField b f β x), X.K x

variable (Ω) in
def transitionMapImpl (f : F) (β : S.endInProof) : ℤ := ∑ᶠ (β') (_ : V.ArithmeticOrderCarrier Ω f β β'), S.cardFactorial β'

def lamInProof (X : Frame Ω F) (f : F) (β : S.endInProof) : Prop := (∀ β', V.ArithmeticOrderCarrier Ω f β β' → β' = β) ∨
  ∃ β', β' ≠ β ∧ (∀ γ, V.ArithmeticOrderCarrier Ω f β γ ↔ γ = β ∨ γ = β') ∧ (S.cardFactorial β ≠ 0 ∨ S.cardFactorial β' ≠ 0) ∧
    ∃ a : Ω, V.SecNilIsNilpotentSecData β β' (V.submoduleResidueField b f β) (X.x - algebraMap Ω F a)

variable (Ω) in
def OrderDualCondition (f : F) (R : Finset S.endInProof) : Prop :=
  (∀ β ∈ R, V.CoeffEvalCondition f β) ∧ ∀ β ∈ R, ∀ β' ∈ R, V.ArithmeticOrderCarrier Ω f β β' → β = β'

end ValuationRedRedData

def ValuationCondition_24 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F],
    Valuation Ω ℝ≥0 → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (b : Valuation Ω ℝ≥0),
    ValuationCharCharZeroOffDiagData L b → p L Ω F b

def ValuationCondition_29 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
    (_ : Valuation Ω ℝ≥0) (S : FintFieldAlgRedData L), ValuationRedRedData F S → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (b : Valuation Ω ℝ≥0)
    (S : FintFieldAlgRedData L) (V : ValuationRedRedData F S), ValuationCharCharZeroOffDiagData L b → ValuationAlgebraMapInjRedData b V → p L Ω F b S V

def OffDiagCondition (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F], Ω → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (t : Ω),
    ElimInrCondition L t → p L Ω F t

end Arithmetic.FunctionFieldCurves

import P.CurvesOverFunctionFields.PluriformReduction.SpaceContinuousOnCondition

noncomputable section

namespace Arithmetic.FunctionFieldCurves

open Module
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

structure DerivationPosLastInclusionData {K : Type} [Field K] [Algebra L K] (T : K) (pt : Option L → PlaceImpl L K) : Prop where
  bij : Function.Bijective pt
  inf : ∀ c, (pt none).valuationIdentity (T - algebraMap L K c) = -1
  fin : ∀ l c, (pt (some l)).valuationIdentity (T - algebraMap L K c) = if l = c then 1 else 0
  genusImpl : genusImpl L K = 0

variable (L Ω F) in
structure CutOutInWeightImpl where
  K : Type
  [field : Field K]
  [alg : Algebra L K]
  [aevalEqAlgebraMap : IrreducibleSubmoduleCondition L K]
  X : Frame L K
  pt : Option L → PlaceImpl L K
  line : DerivationPosLastInclusionData X.x pt
  m : Valuation F ℝ≥0
  red : F → K
  z : F
  τ : PlaceImpl Ω F → Option L

attribute [instance] CutOutInWeightImpl.field CutOutInWeightImpl.alg CutOutInWeightImpl.aevalEqAlgebraMap

abbrev CutOutInWeightImpl.topPos (C : CutOutInWeightImpl L Ω F) : FintFieldAlgRedData L where
  ι := Unit
  K _ := C.K
  X _ := C.X
  topInProof := id
  pos := ⟨()⟩
  hTopIdentity _ := rfl
  fin := by simp
  other _ h := (h rfl).elim

abbrev CutOutInWeightImpl.scaleInProof (C : CutOutInWeightImpl L Ω F) : ValuationRedRedData F C.topPos := ⟨fun _ => C.m, fun _ => C.red, fun _ => C.z⟩

structure SubalgebraEndTopIntIdemData (b : Valuation Ω ℝ≥0) {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S) (β : S.endInProof) (c : Ω) (C : CutOutInWeightImpl L Ω F) : Prop where
  idealMembership : M.SubmoduleSubmoduleConditionCondition b β c
  mid : M.ParAlgebraMapCondition b β c C.m
  verts : ValuationAlgebraMapInjRedData b C.scaleInProof
  coord : C.z = M.par β / algebraMap Ω F c
  out : ∀ x, M.Over x β → (C.τ x = none ↔ b c < b (x.val (M.par β)))
  dir : ∀ x, M.Over x β → ∀ l, C.τ x = some l ↔ b (x.val (M.par β) / c - algebraMap L Ω l) < 1

namespace FintFieldAlgRedData
variable (S : FintFieldAlgRedData L)

def RangeBoundTopCondition_5 (E : Finset S.endInProof) : Prop := ∀ β ∈ E, β ∈ S.rangeBound ∧ S.topInProof β ∉ E

def inlInr_54 {E : Finset S.endInProof} (C : E → CutOutInWeightImpl L Ω F) : S.ι ⊕ E → Type
  | .inl i => S.K i
  | .inr e => (C e).K

instance instInlInr {E : Finset S.endInProof} (C : E → CutOutInWeightImpl L Ω F) : ∀ i, Field (S.inlInr_54 C i)
  | .inl i => S.field i
  | .inr e => (C e).field

instance instInlInr_2 {E : Finset S.endInProof} (C : E → CutOutInWeightImpl L Ω F) : ∀ i, Algebra L (S.inlInr_54 C i)
  | .inl i => S.alg i
  | .inr e => (C e).alg

instance instInlInr_3 {E : Finset S.endInProof} (C : E → CutOutInWeightImpl L Ω F) : ∀ i, IrreducibleSubmoduleCondition L (S.inlInr_54 C i)
  | .inl i => S.aevalEqAlgebraMap i
  | .inr e => (C e).aevalEqAlgebraMap

def toLexIdentity {E : Finset S.endInProof} (C : E → CutOutInWeightImpl L Ω F) (β : S.endInProof) : Σ i, PlaceImpl L (S.inlInr_54 C i) := ⟨.inl β.1, β.2⟩

def placeInlInr {E : Finset S.endInProof} (C : E → CutOutInWeightImpl L Ω F) (e : E) (l : Option L) : Σ i, PlaceImpl L (S.inlInr_54 C i) :=
  ⟨.inr e, (C e).pt l⟩

structure RingExpCharProveClosedDistance {E : Finset S.endInProof} (C : E → CutOutInWeightImpl L Ω F) where
  topInProof : (Σ i, PlaceImpl L (S.inlInr_54 C i)) → Σ i, PlaceImpl L (S.inlInr_54 C i)
  hTopIdentity : ∀ β, topInProof (topInProof β) = β
  fin : {β | topInProof β ≠ β}.Finite
  other : ∀ β, topInProof β ≠ β → (topInProof β).1 ≠ β.1
  keep : ∀ β, β ∉ E → S.topInProof β ∉ E → topInProof (S.toLexIdentity C β) = S.toLexIdentity C (S.topInProof β)
  head : ∀ e : E, topInProof (S.toLexIdentity C e.1) = S.placeInlInr C e none
  tail : ∀ e : E, topInProof (S.toLexIdentity C (S.topInProof e.1)) = S.placeInlInr C e (some 0)
  free : ∀ e l, l ≠ 0 → topInProof (S.placeInlInr C e (some l)) = S.placeInlInr C e (some l)

def RingExpCharProveClosedDistance.topPos {S : FintFieldAlgRedData L} {E : Finset S.endInProof} {C : E → CutOutInWeightImpl L Ω F} (I : S.RingExpCharProveClosedDistance C) : FintFieldAlgRedData L where
  ι := S.ι ⊕ E
  K := S.inlInr_54 C
  X | .inl i => S.X i
    | .inr e => (C e).X
  topInProof := I.topInProof
  pos := S.pos.map .inl
  hTopIdentity := I.hTopIdentity
  fin := I.fin
  other := I.other

def RingExpCharProveClosedDistance.scaleInProof {S : FintFieldAlgRedData L} {E : Finset S.endInProof} {C : E → CutOutInWeightImpl L Ω F} (I : S.RingExpCharProveClosedDistance C) (V : ValuationRedRedData F S) : ValuationRedRedData F I.topPos where
  v := Sum.elim V.v fun e => (C e).m
  red | .inl i => V.red i
      | .inr e => (C e).red
  z := Sum.elim V.z fun e => (C e).z

def next (T : Set S.ι) (β : S.endInProof) : S.endInProof := if (S.topInProof β).1 ∈ T then S.signIdentity β else S.topInProof β

structure SmallGenusMatrixNewData (T : Set S.ι) : Prop where
  small : ∀ i ∈ T, genusImpl L (S.K i) = 0 ∧ (S.val i = 1 ∨ S.val i = 2)
  matrixInProof_15 : S.OrderDualCondition T
  topIdentity : ∀ β ∈ S.rangeBound, (S.topInProof β).1 ∈ T → S.signIdentity β ≠ β → (S.signIdentity β).1 ≠ β.1

def toExtInProof_4 (T : Set S.ι) (β : Σ i : {i // i ∉ T}, PlaceImpl L (S.K i.1)) : S.endInProof := ⟨β.1.1, β.2⟩

structure logSubIff (T : Set S.ι) where
  topInProof : (Σ i : {i // i ∉ T}, PlaceImpl L (S.K i.1)) → Σ i : {i // i ∉ T}, PlaceImpl L (S.K i.1)
  pos : Nonempty {i // i ∉ T}
  hTopIdentity : ∀ β, topInProof (topInProof β) = β
  fin : {β | topInProof β ≠ β}.Finite
  other : ∀ β, topInProof β ≠ β → (topInProof β).1 ≠ β.1
  spec : ∀ β, S.toExtInProof_4 T (topInProof β) = S.next T (S.toExtInProof_4 T β)

def logSubIff.topPos {S : FintFieldAlgRedData L} {T : Set S.ι} (D : S.logSubIff T) : FintFieldAlgRedData L where
  ι := {i // i ∉ T}
  K i := S.K i.1
  X i := S.X i.1
  topInProof := D.topInProof
  pos := D.pos
  hTopIdentity := D.hTopIdentity
  fin := D.fin
  other := D.other

def GenusCondition_4 : Prop := ∀ i, 0 ≤ S.d i ∧ (S.d i = 0 → genusImpl L (S.K i) = 0)

end FintFieldAlgRedData

namespace EtaleCoordinates
variable {S S' : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S)

def DualNumberInProof (i : S.ι) (x : PlaceImpl Ω F) : Prop := ∃ γ : S.endInProof, γ.1 = i ∧ M.Over x γ

def EtaleCoordinatesCondition_8 (b : Valuation Ω ℝ≥0) (β : S.endInProof) (m : Valuation F ℝ≥0) : Prop :=
  ∃ c, c ≠ 0 ∧ 2 * logLeNatAbs (b c) = M.lengthInProof β ∧ M.ParAlgebraMapCondition b β c m

def IsAlgebraicInlIdentityCondition (j : CommAlgebraMapNeTopData Ω F F) : Prop := ∀ i, ∃ i', ∀ f, M.v i' (j.σ f) = M.v i f

def SubgroupEquivBoxPminData : Prop := ∀ β a (c c' : Ω), M.v β.1 (c • a) = 1 → M.v (S.topInProof β).1 (c' • a) = 1 →
  ∑ᶠ (x) (_ : M.Over x β), x.valuationIdentity a = β.2.valuationIdentity (M.red β.1 (c • a)) +
    if β ∈ S.rangeBound then (S.topInProof β).2.valuationIdentity (M.red (S.topInProof β).1 (c' • a)) else 0

def IdealIndRenameBindData (b : Valuation Ω ℝ≥0) : Prop := ∀ β, M.par β ∈ M.idealMvPowerSeries β ∧ β.2.valuationIdentity (M.red β.1 (M.par β)) = 1 ∧
  (β ∈ S.rangeBound → ∃ c, c ≠ 0 ∧ b c < 1 ∧ M.par β * M.par (S.topInProof β) = algebraMap Ω F c)

def AlgebraMapCondition_3 (b : Valuation Ω ℝ≥0) : Prop :=
  ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → ∃ β, ∀ a ∈ M.idealMvPowerSeries β, w a ≤ 1

def ValuationSubringIntComputablePred (M' : EtaleCoordinates Ω F S') (e : S.endInProof ≃ S'.endInProof) : Prop := ∀ β, M'.v (e β).1 = M.v β.1 ∧ ∀ f, M.v β.1 f ≤ 1 →
  (e β).2.valuationIdentity (M'.red (e β).1 f) = β.2.valuationIdentity (M.red β.1 f) ∧ (e β).2.val (M'.red (e β).1 f) = β.2.val (M.red β.1 f)

def IndexMatrixCondition (β : S.endInProof) (p : F) : Prop :=
  (∀ x, M.DualNumberInProof (S.topInProof β).1 x → x.oneLeFinrank 0 p) ∧ M.v β.1 p = 1 ∧ β.2.valuationIdentity (M.red β.1 p) = 1

structure RankMatrixCondition (M' : EtaleCoordinates Ω F S') where
  ι : S.ι ↪ S'.ι
  up : S.endInProof ↪ S'.endInProof
  fst : ∀ β, (up β).1 = ι β.1
  gEqInl : ∀ (β' : S'.endInProof) i, β'.1 = ι i → ∃ β, up β = β'
  genusImpl : ∀ i, genusImpl L (S'.K (ι i)) = genusImpl L (S.K i)
  v : ∀ i, M'.v (ι i) = M.v i
  ord : ∀ β a, (up β).2.valuationIdentity (M'.red (up β).1 a) = β.2.valuationIdentity (M.red β.1 a)

def endInProof_2 {T : Set S.ι} (D : S.logSubIff T) (sp : PlaceImpl Ω F → D.topPos.endInProof) (p : S.endInProof → F) : EtaleCoordinates Ω F D.topPos where
  v i := M.v i.1
  red i := M.red i.1
  z i := M.z i.1
  sp := sp
  par β := if (S.topInProof (S.toExtInProof_4 T β)).1 ∈ T then p (S.toExtInProof_4 T β) else M.par (S.toExtInProof_4 T β)

def isIntegralAdjoin {E : Finset S.endInProof} {C : E → CutOutInWeightImpl L Ω F} (I : S.RingExpCharProveClosedDistance C) (sp : PlaceImpl Ω F → I.topPos.endInProof) (p : I.topPos.endInProof → F) :
    EtaleCoordinates Ω F I.topPos := { I.scaleInProof M.toValuationRedRedData with sp := sp, par := p }

end EtaleCoordinates

variable (L) in
def IntegralIdentityLogCondition (b : Valuation Ω ℝ≥0) (j : CommAlgebraMapNeTopData Ω F F) : Prop :=
  (∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c) ∧ ∀ c, b (j.τ c) = b c

structure EtaleCoordinatesNewAllNewData {S S' : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} {M' : EtaleCoordinates Ω F S'} (e : M.RankMatrixCondition M') (E : Finset S.endInProof)
    (new : S.endInProof → S'.ι) : Prop where
  all : ∀ i', (∃ i, e.ι i = i') ∨ ∃ β ∈ E, new β = i'
  indepFunGt : ∀ β ∈ E, (∀ i, e.ι i ≠ new β) ∧ genusImpl L (S'.K (new β)) = 0 ∧ S'.val (new β) = 2
  inj : Set.InjOn new E
  nodes : ∀ β, e.up β ∈ S'.rangeBound ↔ β ∈ S.rangeBound
  val : ∀ i, S'.val (e.ι i) = S.val i
  keep : ∀ β, β ∉ E → S.topInProof β ∉ E → S'.topInProof (e.up β) = e.up (S.topInProof β)
  cut : ∀ β ∈ E, (S'.topInProof (e.up β)).1 = new β ∧ (S'.topInProof (e.up (S.topInProof β))).1 = new β
  par : ∀ β, M'.par (e.up β) = M.par β

structure EtaleCoordinatesCutOutInWeightData {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S) {E : Finset S.endInProof} {C : E → CutOutInWeightImpl L Ω F} (I : S.RingExpCharProveClosedDistance C)
    (sp : PlaceImpl Ω F → I.topPos.endInProof) (p : I.topPos.endInProof → F) : Prop where
  keep : ∀ β, β ∉ E → S.topInProof β ∉ E → ∀ x, (M.isIntegralAdjoin I sp p).Over x (S.toLexIdentity C β) ↔ M.Over x β
  cut : ∀ e l x, (M.isIntegralAdjoin I sp p).Over x (S.placeInlInr C e l) ↔ M.Over x e.1 ∧ (C e).τ x = l
  toLexIdentity : ∀ β, p (S.toLexIdentity C β) = M.par β
  inf : ∀ e, p (S.placeInlInr C e none) = (C e).z⁻¹
  fin : ∀ e l, p (S.placeInlInr C e (some l)) = (C e).z - algebraMap Ω F (algebraMap L Ω l)
  nodes : (∀ β, S.toLexIdentity C β ∈ I.topPos.rangeBound ↔ β ∈ S.rangeBound) ∧
    ∀ e l, S.placeInlInr C e l ∈ I.topPos.rangeBound ↔ l = none ∨ l = some 0
  cases : ∀ β' : I.topPos.endInProof, (∃ β, β' = S.toLexIdentity C β) ∨ ∃ e l, β' = S.placeInlInr C e l

end Arithmetic.FunctionFieldCurves

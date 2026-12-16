import P.PureShimuraVarieties.RootsAndWeights.OutParamNoIndex

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.K
open Finset AckLeAckLtAckRightTheory Matrix P
variable {s : Sc} {i j k l n : ℕ} {K α β γ δ σ τ υ ι E : Type} [Field K] [LstSubgroupCondition K α] [LstSubgroupCondition K β] [LstSubgroupCondition K γ] [LstSubgroupCondition K δ] [LstSubgroupCondition K E]

theorem natDegreeNeEval_2 (s : Sc) (n : ℕ) {f : α → β} {j : ℕ} [h : MvPolynomialCarrier_3 K s f j] (l : j ≤ n := by first | decide | omega) : addSubmonoidInProof K (s.mvPolynomialInProof_3 n) f :=
  mono h.p.h (s.up l)
theorem integralBound (s : Sc) (n : ℕ) {b : β} {j : ℕ} [h : MvPolynomialCarrier_3 K s (fun _ : Unit => b) j] (l : j ≤ n := by first | decide | omega) :
    MvPolynomialMatrixCondition K (s.mvPolynomialInProof_3 n) b := fun x =>
  let ⟨P, p, e⟩ := natDegreeNeEval_2 s n (h := h) l x
  (congrArg _ ((e ()).trans ((congrArg _ (MvPolynomial.eq_C_of_isEmpty (σ := Empty) P)).trans (MvPolynomial.eval_C _)))).mpr (p.2 0)
instance MvPolynomialCarrier_3.subringLinearMap {f : α → β} [h : valuationSubringInProof K s f i] : MvPolynomialCarrier_3 K s f i := ⟨h⟩
namespace valuationSubringInProof
theorem up {f : α → β} (h : valuationSubringInProof K s f i) (l : i ≤ j := by omega) : valuationSubringInProof K s f j := ⟨h.c.trans (s.up l), mono h.h (s.up l)⟩
theorem subringLinearMap {f : α → β} [mulIdentity s (contDiffAtEqFderiv K α) i] {R : ℕ} (h : addSubmonoidInProof K R f) [mulIdentity s R j] : valuationSubringInProof K s f (max i j) := ⟨subgroupEquivEval s _ _, mono h (subgroupEquivEval s _ _)⟩
theorem casesZero {f : α → β} (c : contDiffAtEqFderiv K α ≤ s.mvPolynomialInProof_3 i) (h : addSubmonoidInProof K (finrankEqSubmodule^[k] (s.mvPolynomialInProof_3 i)) f) (l : k ≤ 99 := by omega) : valuationSubringInProof K s f (i + 1) :=
  ⟨c.trans s.up, mono h (s.mulEqDiagonal i k l)⟩
theorem continuousAtGt {f g : α → β} (h : valuationSubringInProof K s f i) (e : ∀ a, g a = f a) : valuationSubringInProof K s g i := funext e ▸ h
theorem comp {g : β → γ} (h : valuationSubringInProof K s g i) (α : Type) [LstSubgroupCondition K α] (f : α → β) (j : ℕ) [h' : MvPolynomialCarrier_3 K s f j] :
    valuationSubringInProof K s (fun a => g (f a)) (max i j + 1) := casesZero h'.p.up.c (P.comp h'.p.up.c h.up.c (starIdentity (s.factorialBoundIdentity _)) h'.p.up.h h.up.h)
section
variable [Fintype σ] [Fintype τ]
local instance (priority := 20) productSubmodules {f : α → σ → β} [mulIdentity s (contDiffAtEqFderiv K α) i] [h : ∀ x, valuationSubringInProof K s (fun a => f a x) j] : valuationSubringInProof K s f (max i j) :=
  ⟨subgroupEquivEval s _ _, fun y => (h y.1).up.h y.2⟩
instance (priority := 30) eNNRealIdentity {f : α → σ → β} {x : σ} [h : valuationSubringInProof K s f i] : valuationSubringInProof K s (fun a => f a x) i := ⟨h.c, fun y => h.h (x, y)⟩
instance (priority := 30) row {f : α → Matrix σ τ β} {x : σ} [h : valuationSubringInProof K s f i] : valuationSubringInProof K s (fun a => (f a x : τ → β)) i :=
  ⟨h.c, fun y => h.h (x, y)⟩
theorem existsNeZeroInjective {f : α → Matrix σ τ β} (h : valuationSubringInProof K s f i) (x y) : valuationSubringInProof K s (fun a => f a x y) i := ⟨h.c, fun z => h.h (x, y, z)⟩
theorem algebraMapLeMul {f : α → Matrix σ τ β} (c : contDiffAtEqFderiv K α ≤ s.mvPolynomialInProof_3 i) (h : ∀ x y, valuationSubringInProof K s (fun a => f a x y) i) : valuationSubringInProof K s f i :=
  ⟨c, fun y => (h y.1 y.2.1).h y.2.2⟩
local instance of' {f : α → σ → τ → β} [h : valuationSubringInProof K s f i] : valuationSubringInProof K s (fun a => Matrix.of (f a)) i := ⟨h.c, h.h⟩
instance algebraicIndependentEqZero {f : α → Matrix σ τ β} [h : valuationSubringInProof K s f i] : valuationSubringInProof K s (fun a => (f a)ᵀ) i := algebraMapLeMul h.c fun x y => h.existsNeZeroInjective y x
instance instValuationSubringSubmatrix {σ' τ' : Type} [Fintype σ'] [Fintype τ'] {f : α → Matrix σ τ β} {p : σ' → σ} {q : τ' → τ} [h : valuationSubringInProof K s f i] :
    valuationSubringInProof K s (fun a => (f a).submatrix p q) i := algebraMapLeMul h.c fun x y => h.existsNeZeroInjective (p x) (q y)
local instance aevalIdentity_5 {f : α → σ → β} {p : τ → σ} [h : valuationSubringInProof K s f i] : valuationSubringInProof K s (fun a => f a ∘ p) i := ⟨h.c, fun y => h.h (p y.1, y.2)⟩
local instance elim {_ : Fintype (σ ⊕ τ)} {f : α → σ → β} {g : α → τ → β} [h : valuationSubringInProof K s f i] [h' : valuationSubringInProof K s g j] :
    valuationSubringInProof K s (fun a => Sum.elim (f a) (g a)) (max i j) :=
  ⟨h.up.c, fun | (.inl x, y) => h.up.h (x, y) | (.inr x, y) => h'.up.h (x, y)⟩
instance aevalEquivEqMinpoly {f : α → Matrix σ τ β} {g : β → γ} [h' : valuationSubringInProof K s g j] [h : valuationSubringInProof K s f i] : valuationSubringInProof K s (fun a => (f a).map g) (max j i + 1) :=
  algebraMapLeMul h.up.c fun x y => h'.comp α (fun a => f a x y) i
end
instance computableGt {f : α → β × γ} [h : valuationSubringInProof K s f i] : valuationSubringInProof K s (fun a => (f a).1) i := ⟨h.c, fun y => h.h (.inl y)⟩
instance snd {f : α → β × γ} [h : valuationSubringInProof K s f i] : valuationSubringInProof K s (fun a => (f a).2) i := ⟨h.c, fun y => h.h (.inr y)⟩
local instance mk' {f : α → β} {g : α → γ} [h : valuationSubringInProof K s f i] [h' : valuationSubringInProof K s g j] : valuationSubringInProof K s (fun a => (f a, g a)) (max i j) :=
  ⟨h.up.c, Sum.rec h.up.h h'.up.h⟩
local instance computableGt_2 {p : Prop} {_ : Decidable p} {f g : α → β} [h : valuationSubringInProof K s f i] [h' : valuationSubringInProof K s g j] :
    valuationSubringInProof K s (fun a => if p then f a else g a) (max i j) := by split_ifs; exacts [h.up, h'.up]
instance (priority := 2000) id' [h : mulIdentity s (contDiffAtEqFderiv K α) i] : valuationSubringInProof K s (fun a : α => a) i := ⟨h.le, addSubmonoidGtA (starIdentity (s.factorialBoundIdentity i))⟩
instance instValuationSubring_4 [h : mulIdentity s (contDiffAtEqFderiv K α) i] : valuationSubringInProof K s (id : α → α) i := id'
instance fstImpl [h : mulIdentity s (contDiffAtEqFderiv K (α × β)) i] : valuationSubringInProof K s (Prod.fst : α × β → α) i := computableGt (h := id')
instance sndImpl [h : mulIdentity s (contDiffAtEqFderiv K (α × β)) i] : valuationSubringInProof K s (Prod.snd : α × β → β) i := snd (h := id')
instance (priority := 2000) const {b : β} [h : CsImpl K s b j] [mulIdentity s (contDiffAtEqFderiv K α) i] : valuationSubringInProof K s (fun _ : α => b) (max i j) := ⟨subgroupEquivEval s _ _, coeffEqSupport h.up⟩
theorem comp₂ {g : β → γ → δ} (h : valuationSubringInProof K s (fun p : β × γ => g p.1 p.2) i) (α : Type) [LstSubgroupCondition K α] (f : α → β) (f' : α → γ) (j k : ℕ)
    [u : MvPolynomialCarrier_3 K s f j] [v : MvPolynomialCarrier_3 K s f' k] : valuationSubringInProof K s (fun a => g (f a) (f' a)) (max i (max j k) + 1) :=
  h.comp α (fun a => (f a, f' a)) _ (h' := ⟨mk' (h := u.p) (h' := v.p)⟩)
section
variable [AddCommGroup β] [v : ProjectiveVarietiesCondition_3 K β] {f g : α → β}
theorem sum' {t : Finset ι} {f : ι → α → β} (c : contDiffAtEqFderiv K α ≤ s.mvPolynomialInProof_3 i) (u : t.card ≤ s.mvPolynomialInProof_3 i) (h : ∀ x ∈ t, valuationSubringInProof K s (f x) i) :
    valuationSubringInProof K s (fun a => ∑ x ∈ t, f x a) (i + 1) := casesZero c (ofFnEqCoeff fun y => by
  simpa only [← Finset.sum_apply, ← fun a => show LstSubgroupCondition.e _ = ∑ x ∈ t, LstSubgroupCondition.e (f x a) from map_sum (AddMonoidHom.mk' _ v.add) _ t] using
    P.mprInProof u fun x m => co (h x m).h y)
local instance mprInProof {t : Finset ι} {f : α → ι → β} [mulIdentity s (contDiffAtEqFderiv K α) i] [mulIdentity s t.card k] [h : ∀ x, valuationSubringInProof K s (fun a => f a x) j] :
    valuationSubringInProof K s (fun a => t.sum (f a)) (max i (max k j) + 1) := sum' (subgroupEquivEval s _ _) (subgroupEquivEval s _ _) fun x _ => (h x).up
variable [h : valuationSubringInProof K s f i] [h' : valuationSubringInProof K s g j]
local instance add : valuationSubringInProof K s (fun a => f a + g a) (max i j + 1) := (sum' (t := univ) (f := fun b a => cond b (f a) (g a)) h.up.c (starIdentity (s.factorialBoundIdentity _) (k := 2))
  fun | true, _ => h.up | false, _ => h'.up).continuousAtGt fun _ => by simp
omit h' in
local instance existsCharZeroIsAlgClosed : valuationSubringInProof K s (fun a => -f a) (i + 1) := casesZero (k := 8) h.c (ofFnEqCoeff fun y => (congrArg _ (funext fun a => (congrFun (map_neg (AddMonoidHom.mk' _ v.add) _) y).trans
  (by simp))).mpr (P.inlMemInr (t := univ) (f := fun b a => cond b (LstSubgroupCondition.e (K := K) (f a) y) ((-1 : ℤ) : K)) h.c (starIdentity (s.factorialBoundIdentity i) (k := 2))
    fun | true, _ => co h.h y | false, _ => coeffEqSupport fun _ => subringInProof_14 (by simpa using starIdentity (s.factorialBoundIdentity i) (k := 1)) (starIdentity (s.factorialBoundIdentity i))))
local instance intermediateFieldGt : valuationSubringInProof K s (fun a => f a - g a) (max i (j + 1) + 1) := (add (g := fun a => -g a)).continuousAtGt fun _ => sub_eq_add_neg _ _
end
variable [CommRing E] [r : subringPadicAlgCl K E]
theorem prodMemCard {t : Finset ι} {f : ι → α → E} (c : contDiffAtEqFderiv K α ≤ s.mvPolynomialInProof_3 i) (u : t.card ≤ s.mvPolynomialInProof_3 i) (h : ∀ x ∈ t, valuationSubringInProof K s (f x) i) :
    valuationSubringInProof K s (fun a => ∏ x ∈ t, f x a) (i + 1) := casesZero c (r.prod (s.factorialBoundIdentity i) c u fun x m => (h x m).h)
instance inlMemInr {t : Finset ι} {f : α → ι → E} [mulIdentity s (contDiffAtEqFderiv K α) i] [mulIdentity s t.card k] [h : ∀ x, valuationSubringInProof K s (fun a => f a x) j] :
    valuationSubringInProof K s (fun a => t.prod (f a)) (max i (max k j) + 1) := prodMemCard (subgroupEquivEval s _ _) (subgroupEquivEval s _ _) fun x _ => (h x).up
instance mul {f g : α → E} [h : valuationSubringInProof K s f i] [h' : valuationSubringInProof K s g j] : valuationSubringInProof K s (fun a => f a * g a) (max i j + 1) :=
  (prodMemCard (t := univ) (f := fun b a => cond b (f a) (g a)) h.up.c (starIdentity (s.factorialBoundIdentity _) (k := 2)) fun | true, _ => h.up | false, _ => h'.up).continuousAtGt
    fun _ => by simp
instance pow {f : α → E} [h : valuationSubringInProof K s f i] [mulIdentity s n j] : valuationSubringInProof K s (fun a => f a ^ n) (max i j + 1) :=
  (prodMemCard (t := range n) (f := fun _ => f) h.up.c (subgroupEquivEval s _ _) fun _ _ => h.up).continuousAtGt fun _ => by simp
instance evalLePow {E : Type} [LstSubgroupCondition K E] [Field E] [subringPadicAlgCl K E] {f : α → E} {c : E} [CsImpl K s c j] [h : valuationSubringInProof K s f i] :
    valuationSubringInProof K s (fun a => f a / c) (max i (max i (j + 1)) + 1) :=
  have : mulIdentity s (contDiffAtEqFderiv K α) i := ⟨h.c⟩
  mul.continuousAtGt fun _ => div_eq_mul_inv _ _
section
variable [Fintype σ] [Fintype τ] [Fintype υ] [mulIdentity s (Fintype.card τ) k]
local instance inlIdentity_2 {f g : α → τ → E} [h : valuationSubringInProof K s f i] [valuationSubringInProof K s g j] : valuationSubringInProof K s (fun a => f a ⬝ᵥ g a) (max k (max i j + 1) + 1) :=
  sum' h.up.c (subgroupEquivEval s (Fintype.card τ) _) fun _ _ => mul.up
local instance valuationStrictBound {f : α → Matrix σ τ E} {g : α → τ → E} [h : valuationSubringInProof K s f i] [valuationSubringInProof K s g j] :
    valuationSubringInProof K s (fun a => f a *ᵥ g a) (max k (max i j + 1) + 1) := ⟨h.up.c, fun y => (inlIdentity_2 (h := row (h := h))).h y.2⟩
local instance zModMatrix {f : α → τ → E} {g : α → Matrix τ σ E} [h : valuationSubringInProof K s f i] [valuationSubringInProof K s g j] :
    valuationSubringInProof K s (fun a => f a ᵥ* g a) (max k (max j i + 1) + 1) := valuationStrictBound.continuousAtGt fun _ => (mulVec_transpose _ _).symm
instance ofRealIdentity_4 {f : α → Matrix σ τ E} {g : α → Matrix τ υ E} [h : valuationSubringInProof K s f i] [h' : valuationSubringInProof K s g j] :
    valuationSubringInProof K s (fun a => f a * g a) (max k (max i j + 1) + 1) := algebraMapLeMul h.up.c fun x y => inlIdentity_2 (f := fun a => f a x) (g := fun a => (g a)ᵀ y)
instance totalDegreeEqTrace {f : α → Matrix τ τ E} [h : valuationSubringInProof K s f i] : valuationSubringInProof K s (fun a => (f a).trace) (max k i + 1) :=
  sum' h.up.c (subgroupEquivEval s (Fintype.card τ) _) fun _ _ => (eNNRealIdentity (h := row (h := h))).up
variable [DecidableEq τ]
instance instValuationSubringInstHMul {f g : α → Matrix τ τ E} [valuationSubringInProof K s f i] [valuationSubringInProof K s g j] :
    valuationSubringInProof K s (fun a => @HMul.hMul _ _ _ instHMul (f a) (g a)) (max k (max i j + 1) + 1) := ofRealIdentity_4
instance sNeMass {f : α → Matrix τ τ E} [valuationSubringInProof K s f i] : valuationSubringInProof K s (fun a => f a ^ 2) (max k (max i i + 1) + 1) := ofRealIdentity_4.continuousAtGt fun _ => pow_two _
instance expIdentity {f : α → Matrix τ τ E} [valuationSubringInProof K s f i] : valuationSubringInProof K s (fun a => f a ^ 3) (max k (max i (max k (max i i + 1) + 1) + 1) + 1) :=
  ofRealIdentity_4.continuousAtGt fun _ => pow_three _
instance det {f : α → Matrix τ τ E} [h : valuationSubringInProof K s f i] : valuationSubringInProof K s (fun a => (f a).det) (max k i + 3) :=
  have : mulIdentity s (contDiffAtEqFderiv K α) i := ⟨h.c⟩
  (sum' h.up.c (Fintype.card_perm.trans_le (subgroupEquivEval s _ _)) fun p _ =>
    have : mulIdentity s (Equiv.Perm.sign p : ℤ).natAbs 0 := ⟨(Int.units_natAbs _).trans_le (starIdentity s.factorialBound)⟩
    mul.up).continuousAtGt fun _ => det_apply' _
omit [mulIdentity s (Fintype.card τ) k]
local instance ringHomEqSupport {f : α → τ → E} [h : valuationSubringInProof K s f i] : valuationSubringInProof K s (fun a => diagonal (f a)) i :=
  have : mulIdentity s (contDiffAtEqFderiv K α) i := ⟨h.c⟩
  algebraMapLeMul h.c fun _ _ => computableGt_2.up
instance _root_.PureShimuraBounds.K.CsImpl.matrixEqOne_19 : CsImpl K s (1 : Matrix τ τ E) 1 := ⟨fun y => by
  change IsAlgebraicSubringCondition _ (LstSubgroupCondition.e (if y.1 = y.2.1 then (1 : E) else 0) y.2.2)
  split_ifs; exacts [CsImpl.ackMembership.al _, CsImpl.aevalIff.up (by omega) _]⟩
instance _root_.PureShimuraBounds.K.CsImpl.singleIdentity_6 {x : τ} : CsImpl K s (Pi.single x 1 : τ → E) 1 :=
  (funext fun _ => one_eq_pi_single : (1 : Matrix τ τ E) x = Pi.single x 1) ▸ CsImpl.row (h := CsImpl.matrixEqOne_19)
end
end valuationSubringInProof
variable (K E β) in
class MatrixSymCondition [SMul E β] : Prop where
  h : ∀ {α : Type} [LstSubgroupCondition K α] {s i} {f : α → E} {g : α → β}, valuationSubringInProof K s f i → valuationSubringInProof K s g i → valuationSubringInProof K s (fun a => f a • g a) (i + 1)
section
variable [SMul E β] [SMul E γ] [u : MatrixSymCondition K β E] [v : MatrixSymCondition K γ E] [Fintype σ] [Fintype τ]
instance : MatrixSymCondition K (σ → β) E := ⟨fun h h' => ⟨h.up.c, fun y => (u.h h (.eNNRealIdentity (h := h'))).h y.2⟩⟩
instance : MatrixSymCondition K (Matrix σ τ β) E := inferInstanceAs (MatrixSymCondition K (σ → τ → β) E)
instance : MatrixSymCondition K (β × γ) E := ⟨fun h h' => ⟨h.up.c, Sum.rec (u.h h (.computableGt (h := h'))).h (v.h h (.snd (h := h'))).h⟩⟩
local instance valuationSubringInProof.smul {f : α → E} {g : α → β} [h : valuationSubringInProof K s f i] [h' : valuationSubringInProof K s g j] : valuationSubringInProof K s (fun a => f a • g a) (max i j + 1) := u.h h.up h'.up
end
instance [CommRing E] [subringPadicAlgCl K E] : MatrixSymCondition K E E := ⟨fun h h' => (valuationSubringInProof.mul (h := h) (h' := h')).up⟩

namespace MvPolynomialCarrier_3
variable [Fintype σ] [Fintype τ]
instance (priority := 20) productSubmodules {f : α → σ → β} [mulIdentity s (contDiffAtEqFderiv K α) i] [h : ∀ x, MvPolynomialCarrier_3 K s (fun a => f a x) j] : MvPolynomialCarrier_3 K s f (max i j) :=
  ⟨.productSubmodules (h := fun x => (h x).p)⟩
instance (priority := 20) mk' {f : α → β} {g : α → γ} [h : MvPolynomialCarrier_3 K s f i] [h' : MvPolynomialCarrier_3 K s g j] : MvPolynomialCarrier_3 K s (fun a => (f a, g a)) (max i j) :=
  ⟨.mk' (h := h.p) (h' := h'.p)⟩
instance of' {f : α → σ → τ → β} [h : MvPolynomialCarrier_3 K s f i] : valuationSubringInProof K s (fun a => Matrix.of (f a)) i := .of' (h := h.p)
instance aevalIdentity_5 {f : α → σ → β} {p : τ → σ} [h : MvPolynomialCarrier_3 K s f i] : valuationSubringInProof K s (fun a => f a ∘ p) i := .aevalIdentity_5 (h := h.p)
instance elim {_ : Fintype (σ ⊕ τ)} {f : α → σ → β} {g : α → τ → β} [h : MvPolynomialCarrier_3 K s f i] [h' : MvPolynomialCarrier_3 K s g j] :
    valuationSubringInProof K s (fun a => Sum.elim (f a) (g a)) (max i j) := .elim (h := h.p) (h' := h'.p)
section
variable {f g : α → β} [h : MvPolynomialCarrier_3 K s f i] [h' : MvPolynomialCarrier_3 K s g j]
instance computableGt_2 {p : Prop} {_ : Decidable p} : valuationSubringInProof K s (fun a => if p then f a else g a) (max i j) := .computableGt_2 (h := h.p) (h' := h'.p)
instance smul [SMul E β] [MatrixSymCondition K β E] {c : α → E} [valuationSubringInProof K s c k] : valuationSubringInProof K s (fun a => c a • g a) (max k j + 1) := .smul (h' := h'.p)
variable [AddCommGroup β] [ProjectiveVarietiesCondition_3 K β]
instance add : valuationSubringInProof K s (fun a => f a + g a) (max i j + 1) := .add (h := h.p) (h' := h'.p)
instance intermediateFieldGt : valuationSubringInProof K s (fun a => f a - g a) (max i (j + 1) + 1) := .intermediateFieldGt (h := h.p) (h' := h'.p)
instance existsCharZeroIsAlgClosed : valuationSubringInProof K s (fun a => -f a) (i + 1) := .existsCharZeroIsAlgClosed (h := h.p)
instance mprInProof {t : Finset ι} {f : α → ι → β} [mulIdentity s (contDiffAtEqFderiv K α) i] [mulIdentity s t.card k] [h : ∀ x, MvPolynomialCarrier_3 K s (fun a => f a x) j] :
    valuationSubringInProof K s (fun a => t.sum (f a)) (max i (max k j) + 1) := .mprInProof (h := fun x => (h x).p)
end
variable [CommRing E] [subringPadicAlgCl K E] {f g : α → τ → E} [h : MvPolynomialCarrier_3 K s f i] [h' : MvPolynomialCarrier_3 K s g j]
instance ringHomEqSupport [DecidableEq τ] : valuationSubringInProof K s (fun a => diagonal (f a)) i := .ringHomEqSupport (h := h.p)
variable [mulIdentity s (Fintype.card τ) k]
instance inlIdentity_2 : valuationSubringInProof K s (fun a => f a ⬝ᵥ g a) (max k (max i j + 1) + 1) := have := h'.p; .inlIdentity_2 (h := h.p)
instance valuationStrictBound {M : α → Matrix σ τ E} [valuationSubringInProof K s M l] : valuationSubringInProof K s (fun a => M a *ᵥ g a) (max k (max l j + 1) + 1) := have := h'.p; .valuationStrictBound
instance zModMatrix {M : α → Matrix τ σ E} [valuationSubringInProof K s M l] : valuationSubringInProof K s (fun a => f a ᵥ* M a) (max k (max l i + 1) + 1) := .zModMatrix (h := h.p)
end MvPolynomialCarrier_3
end PureShimuraBounds.K

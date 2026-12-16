import P.PureShimuraVarieties.RootsAndWeights.IdStar

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.K
open Finset AckLeAckLtAckRightTheory Matrix P
variable {s : Sc} {i j k n : ℕ} {K α β γ : Type} [Field K] [LstSubgroupCondition K α] [LstSubgroupCondition K β] [LstSubgroupCondition K γ] {T : intermediateFieldInProof K}

class logDet {K : Type} [Field K] (T : intermediateFieldInProof K) (s : Sc) {α : Type} [LstSubgroupCondition K α] (S : T.W → α → Prop) (j : outParam ℕ) : Prop where
  c : contDiffAtEqFderiv K α ≤ s.mvPolynomialInProof_3 j
  h : EqvAddSubmonoidCondition T (s.mvPolynomialInProof_3 j) S
class FInProof {K : Type} [Field K] (T : intermediateFieldInProof K) (s : Sc) : Prop where
  h : subringInProof_3 K fun α β _ _ R => ∀ w (a : α) w' a', Eqv T (s.F R) w a w' a' → ∀ b : β, ∃ b', Eqv T R w (a, b) w' (a', b')
theorem SubringEqvCondition.sAImpl (h : SubringEqvCondition T) {R : ℕ} (b : ContainsSpecialLinearImpl R) : FInProof T (sAImpl b) := ⟨h⟩
theorem SubringEqvCondition.monoMvPolynomial (h : SubringEqvCondition T) {F : ℕ → ℕ} (g : submoduleCompletion F) {R : ℕ} (b : ContainsSpecialLinearImpl R) : FInProof T (monoMvPolynomial g b) :=
  ⟨fun α β _ _ R b n n' w a w' a' e => h α β R b n n' w a w' a' (eqvInProof_4 e ((rBound_3 8 _).trans (g.le R)))⟩
variable (T) in
class IntermediateFieldLeAntisymmIffClass : Prop where h : ∀ w x, x = 0 ↔ T.r w x 0 ∧ T.r w 0 x
instance : IntermediateFieldLeAntisymmIffClass intermediateFieldInProof_2 := ⟨fun _ _ => ⟨fun h => ⟨h, h.symm⟩, And.left⟩⟩
instance : IntermediateFieldLeAntisymmIffClass intermediateFieldInProof_9 := ⟨fun _ _ => le_antisymm_iff⟩
instance : IntermediateFieldLeAntisymmIffClass intermediateFieldInProof_21 := ⟨fun _ _ => by simp [intermediateFieldInProof_21]⟩
theorem aMembership_2 (s : Sc) (n : ℕ) {S : T.W → α → Prop} {j : ℕ} [h : logDet T s S j] (l : j ≤ n := by first | decide | omega) : EqvAddSubmonoidCondition T (s.mvPolynomialInProof_3 n) S :=
  eqvAddSubmonoid h.h (s.up l)
theorem natDegreeBound (s : Sc) (n : ℕ) {α : Type} [LstSubgroupCondition ℂ α] {S : ValuationSubring ℂ → α → Prop} {j : ℕ} [logDet intermediateFieldInProof_21 s (fun O a => S O.1 a) j]
    (l : j ≤ n := by first | decide | omega) : IntermediateFieldValuationSubring (s.mvPolynomialInProof_3 n) S := aMembership_2 s n l
namespace logDet
variable {S S' : T.W → α → Prop}
theorem up (h : logDet T s S i) (l : i ≤ j := by omega) : logDet T s S j := ⟨h.c.trans (s.up l), eqvAddSubmonoid h.h (s.up l)⟩
theorem subringLinearMap [mulIdentity s (contDiffAtEqFderiv K α) i] {R : ℕ} (h : EqvAddSubmonoidCondition T R S) [mulIdentity s R j] : logDet T s S (max i j) := ⟨subgroupEquivEval s _ _, eqvAddSubmonoid h (subgroupEquivEval s _ _)⟩
theorem continuousAtGt (h : logDet T s S i) (e : ∀ w a, S' w a ↔ S w a) : logDet T s S' i := ⟨h.c, fun _ _ _ _ q k => (e _ _).2 (h.h _ _ _ _ q ((e _ _).1 k))⟩
theorem comp {S : T.W → β → Prop} (h : logDet T s S i) (α : Type) [LstSubgroupCondition K α] (f : α → β) (j : ℕ) [h' : MvPolynomialCarrier_3 K s f j] :
    logDet T s (fun w a => S w (f a)) (max i j + 1) :=
  ⟨h'.p.up.c, eqvAddSubmonoid (powGt_16 h'.p.up.c h.up.c (starIdentity (s.factorialBoundIdentity _)) h'.p.up.h h.up.h) (s.mulEqDiagonal _ 28)⟩
theorem comp₂ {S : T.W → β → γ → Prop} (h : logDet T s (fun w (p : β × γ) => S w p.1 p.2) i) (α : Type) [LstSubgroupCondition K α] (f : α → β) (g : α → γ)
    (j k : ℕ) [MvPolynomialCarrier_3 K s f j] [MvPolynomialCarrier_3 K s g k] : logDet T s (fun w a => S w (f a) (g a)) (max i (max j k) + 1) :=
  h.comp α (fun a => (f a, g a)) _ (h' := .mk')
instance (priority := 50) hIntervalIntegrableGt {ι : Sort*} {S : T.W → α → ι → Prop} [mulIdentity s (contDiffAtEqFderiv K α) i] [h : ∀ x, logDet T s (fun w a => S w a x) j] :
    logDet T s (fun w a => ∀ x, S w a x) (max i j) := ⟨subgroupEquivEval s _ _, fun _ _ _ _ e k x => (h x).up.h _ _ _ _ e (k x)⟩
instance (priority := 50) priorityMulIdentity {ι : Sort*} {S : T.W → α → ι → Prop} [mulIdentity s (contDiffAtEqFderiv K α) i] [h : ∀ x, logDet T s (fun w a => S w a x) j] :
    logDet T s (fun w a => Exists (S w a)) (max i j) := ⟨subgroupEquivEval s _ _, fun _ _ _ _ e => .imp fun x => (h x).up.h _ _ _ _ e⟩
instance (priority := 2000) const {p : Prop} [h : mulIdentity s (contDiffAtEqFderiv K α) i] : logDet T s (fun _ (_ : α) => p) i := ⟨h.le, fun _ _ _ _ _ => id⟩
section
variable [h : logDet T s S i] [h' : logDet T s S' j]
instance depGt : logDet T s (fun w a => S w a ∧ S' w a) (max i j) := ⟨h.up.c, fun _ _ _ _ e => .imp (h.up.h _ _ _ _ e) (h'.up.h _ _ _ _ e)⟩
instance instLogDetMax_2 : logDet T s (fun w a => S w a ∨ S' w a) (max i j) := ⟨h.up.c, fun _ _ _ _ e => .imp (h.up.h _ _ _ _ e) (h'.up.h _ _ _ _ e)⟩
instance instMaxInProof : logDet T s (fun w a => S w a → S' w a) (max i j) :=
  ⟨h.up.c, fun _ _ _ _ e k u => h'.up.h _ _ _ _ e (k (h.up.h _ _ _ _ (singleSubalgebra e) u))⟩
instance iff : logDet T s (fun w a => S w a ↔ S' w a) (max i j) := (depGt (h := instMaxInProof) (h' := instMaxInProof)).up.continuousAtGt fun _ _ => iff_def
omit h' in
instance (priority := 1100) negDotProduct : logDet T s (fun w a => ¬S w a) i := ⟨h.c, fun _ _ _ _ e k u => k (h.h _ _ _ _ (singleSubalgebra e) u)⟩
end
instance totalDegreeEqAeval_2 {f : α → γ} {p : T.W → α → γ → Prop} [h : logDet T s (fun w a => p w a (f a)) i] : logDet T s (fun w a => f a ∈ {x | p w a x}) i := h
section
variable [b : FInProof T s] {S : T.W → α → β → Prop} [h : logDet T s (fun w (p : α × β) => S w p.1 p.2) i]
instance (priority := 100) ex : logDet T s (fun w a => Exists (S w a)) (i + 1) :=
  have c : contDiffAtEqFderiv K α + contDiffAtEqFderiv K β ≤ s.mvPolynomialInProof_3 i := Fintype.card_sum.ge.trans h.c
  ⟨(le_of_add_le_left c).trans s.up, fun w a w' a' e ⟨x, k⟩ => (b.h α β _ (s.factorialBoundIdentity i) (le_of_add_le_left c) (le_of_add_le_right c) w a w' a'
    (s.succImpl i ▸ e) x).imp fun _ q => h.h _ _ _ _ q k⟩
instance (priority := 100) all : logDet T s (fun w a => ∀ x, S w a x) (i + 1) :=
  (negDotProduct (h := ex (S := fun w a x => ¬S w a x) (h := negDotProduct))).continuousAtGt fun _ _ => not_exists_not.symm
end
theorem rel {f g : α → K} [h : valuationSubringInProof K s f i] [h' : valuationSubringInProof K s g j] : logDet T s (fun w a => T.r w (f a) (g a)) (max i j) :=
  ⟨h.up.c, P.rel h.up.h h'.up.h⟩
instance eq [t : IntermediateFieldLeAntisymmIffClass T] {f g : α → β} [h : MvPolynomialCarrier_3 K s f i] [h' : MvPolynomialCarrier_3 K s g j] : logDet T s (fun _ a => f a = g a) (max i j + 2) :=
  have h := h.p; have h' := h'.p
  have : mulIdentity s (contDiffAtEqFderiv K α) i := ⟨h.c⟩
  (hIntervalIntegrableGt (h := fun x =>
    have : valuationSubringInProof K s (fun a => LstSubgroupCondition.e (K := K) (f a) x - LstSubgroupCondition.e (K := K) (g a) x) _ := .intermediateFieldGt (h := ⟨h.c, co h.h x⟩) (h' := ⟨h'.c, co h'.h x⟩)
    depGt (h := rel (h := this) (g := fun _ => 0)) (h' := rel (h' := this) (f := fun _ => 0)))).up.continuousAtGt fun w _ =>
      (LstSubgroupCondition.e (K := K)).injective.eq_iff.symm.trans (funext_iff.trans (forall_congr' fun _ => sub_eq_zero.symm.trans (t.h w _)))
section
variable {α : Type} [LstSubgroupCondition ℝ α] {f g : α → ℝ} [h : valuationSubringInProof ℝ s f i] [valuationSubringInProof ℝ s g j]
instance le : logDet intermediateFieldInProof_9 s (fun _ a => f a ≤ g a) (max i j) := rel (T := intermediateFieldInProof_9)
instance valuationStrictBound_2 : logDet intermediateFieldInProof_9 s (fun _ a => f a < g a) (max j i) := (negDotProduct (h := le)).continuousAtGt fun _ _ => lt_iff_not_ge
instance (priority := 1100) mulIdentityNatAbs : logDet intermediateFieldInProof_9 s (fun _ a => |f a| ≤ g a) (max i j + 1) := depGt.up.continuousAtGt fun _ _ => abs_le
instance (priority := 1100) idealEqLog {f : α → ℂ} [h : valuationSubringInProof ℝ s f i] : logDet intermediateFieldInProof_9 s (fun _ a => ‖f a‖ ≤ g a) (max i j + 2) :=
  have : mulIdentity s (contDiffAtEqFderiv ℝ α) i := ⟨h.c⟩
  (inferInstance : logDet intermediateFieldInProof_9 s (fun _ a => 0 ≤ g a ∧ ‖f a‖ ^ 2 ≤ g a * g a) _).up.continuousAtGt fun _ a =>
    ⟨fun k => ⟨(norm_nonneg _).trans k, by nlinarith [norm_nonneg (f a)]⟩, fun k => by nlinarith [norm_nonneg (f a), k.1, k.2]⟩
instance pderivEqTotalDegree [FInProof intermediateFieldInProof_9 s] {σ : Type} [Fintype σ] [mulIdentity s (Fintype.card σ) k] {f : α → Matrix σ σ ℝ} [h : valuationSubringInProof ℝ s f i] :
    logDet intermediateFieldInProof_9 s (fun _ a => (f a).PosDef) (max i k + 9) :=
  have : mulIdentity s (contDiffAtEqFderiv ℝ α) i := ⟨h.c⟩
  have := h.comp
  (inferInstance : logDet intermediateFieldInProof_9 s (fun _ a => (f a)ᵀ = f a ∧ ∀ x, x ≠ 0 → 0 < x ⬝ᵥ f a *ᵥ x) _).up.continuousAtGt fun _ _ => posDef_iff_dotProduct_mulVec
omit h [valuationSubringInProof ℝ s g j]
theorem fderivEqZero [LstSubgroupCondition ℂ α] [InrInlCondition α] {S : α → Prop} (h : logDet intermediateFieldInProof_2 s (fun _ => S) i) [mulIdentity s (contDiffAtEqFderiv ℝ α) j] : logDet intermediateFieldInProof_9 s (fun _ => S) (max i j + 1) :=
  ⟨subgroupEquivEval s _ _, eqvAddSubmonoid (elimCard_11 (s.factorialBoundIdentity _) h.up.c (subgroupEquivEval s _ _) h.up.h) (s.mulEqDiagonal _ 48)⟩
end
variable {α : Type} [LstSubgroupCondition ℂ α] {f g : α → ℂ}
theorem comapIffValuation {S : α → Prop} (h : logDet intermediateFieldInProof_2 s (fun _ => S) i) : logDet intermediateFieldInProof_21 s (fun _ => S) (i + 1) :=
  ⟨h.up.c, eqvAddSubmonoid (powGtS (s.factorialBoundIdentity _) h.c h.h) (s.mulEqDiagonal _ 12)⟩
variable [h : valuationSubringInProof ℂ s f i]
section
variable [valuationSubringInProof ℂ s g j]
instance comapIffValuation_5 : logDet intermediateFieldInProof_21 s (fun O a => O.1.valuation (f a) ≤ O.1.valuation (g a)) (max i j) := rel (T := intermediateFieldInProof_21)
instance comapIffValuation_9 : logDet intermediateFieldInProof_21 s (fun O a => O.1.valuation (f a) < O.1.valuation (g a)) (max j i) := (negDotProduct (h := comapIffValuation_5)).continuousAtGt fun _ _ => lt_iff_not_ge
instance comapIffValuation_10 : logDet intermediateFieldInProof_21 s (fun O a => O.1.valuation (f a) = O.1.valuation (g a)) (max i j) :=
  (depGt (h := comapIffValuation_5) (h' := comapIffValuation_5)).up.continuousAtGt fun _ _ => le_antisymm_iff
end
include h in
theorem ackMembership : valuationSubringInProof ℂ s (fun _ : α => (1 : ℂ)) (max i 1) := have : mulIdentity s (contDiffAtEqFderiv ℂ α) i := ⟨h.c⟩; .const
instance instLogDetIntermediateField_4 : logDet intermediateFieldInProof_21 s (fun O a => O.1.valuation (f a) ≤ 1) (i + 1) :=
  have := ackMembership (h := h); (comapIffValuation_5 (f := f) (g := fun _ => 1)).up.continuousAtGt fun _ _ => by rw [map_one]
instance instLogDetIntermediateField : logDet intermediateFieldInProof_21 s (fun O a => O.1.valuation (f a) < 1) (i + 1) :=
  have := ackMembership (h := h); (comapIffValuation_9 (f := f) (g := fun _ => 1)).up.continuousAtGt fun _ _ => by rw [map_one]
instance instLogDetIntermediateField_2 : logDet intermediateFieldInProof_21 s (fun O a => O.1.valuation (f a) = 1) (i + 1) :=
  have := ackMembership (h := h); (comapIffValuation_10 (f := f) (g := fun _ => 1)).up.continuousAtGt fun _ _ => by rw [map_one]
instance zModIff : logDet intermediateFieldInProof_21 s (fun O a => f a ∈ O.1) (i + 1) := instLogDetIntermediateField_4.continuousAtGt fun O _ => (O.1.valuation_le_one_iff _).symm
end logDet
theorem detNeAlgebraMap (c : contDiffAtEqFderiv K (α × Unit) ≤ s.mvPolynomialInProof_3 j) : MvPolynomialCarrier_3 K s (fun a : α => (a, ())) j :=
  ⟨le_of_add_le_left (Fintype.card_sum.ge.trans c), Sum.rec (addSubmonoidGtA (starIdentity (s.factorialBoundIdentity j))) (·.elim)⟩
theorem inrAevalIff (s : Sc) (n : ℕ) {f : α → β} {j : ℕ} [h : MvPolynomialCarrier_3 K s (fun p : α × Unit => f p.1) j] (l : j < n := by first | decide | omega) :
    addSubmonoidInProof K (s.mvPolynomialInProof_3 n) f := (h.p.comp α _ _ (h' := detNeAlgebraMap h.p.c)).up.h
theorem mvPolynomialValuationSubring (s : Sc) (n : ℕ) {S : T.W → α → Prop} {j : ℕ} [h : logDet T s (fun w (p : α × Unit) => S w p.1) j]
    (l : j < n := by first | decide | omega) : EqvAddSubmonoidCondition T (s.mvPolynomialInProof_3 n) S := (h.comp α _ _ (h' := detNeAlgebraMap h.c)).up.h
theorem mvPolynomialInProof_181 (s : Sc) (n : ℕ) {α : Type} [LstSubgroupCondition ℂ α] {S : ValuationSubring ℂ → α → Prop} {j : ℕ}
    [logDet intermediateFieldInProof_21 s (fun O (p : α × Unit) => S O.1 p.1) j] (l : j < n := by first | decide | omega) : IntermediateFieldValuationSubring (s.mvPolynomialInProof_3 n) S := mvPolynomialValuationSubring s n l

section
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
variable {R n : ℕ} (b : ContainsSpecialLinearImpl R) (l : n ≤ R)
example (coeffEqSign : SubringAddSubmonoidCondition_2) (c : Fin n → Matrix (Fin n) (Fin n) ℤ) (h : ∀ i j k, (c i j k).natAbs ≤ R) :
    IntermediateFieldValuationSubring (A 30 R) fun O (x : Fin n → ℂ) => ∀ g : Matrix (Fin n) (Fin n) ℂ, (∀ i j, g i j ∈ O) → g.det ≠ 0 → ∃ t : ℂ, O.valuation t < 1 ∧
      g *ᵥ x = t • x + ∑ i, x i • (fun j => (c i j j : ℂ)) ∧ ¬(g * g - 1).trace = 2 := by
  have := coeffEqSign.sAImpl b
  have : mulIdentity (sAImpl b) n 0 := ⟨l⟩
  have : ∀ i j k, mulIdentity (sAImpl b) (c i j k).natAbs 0 := fun i j k => ⟨h i j k⟩
  exact natDegreeBound (sAImpl b) 30
example (coeffEqSign : SubringAddSubmonoidCondition_3) (S : (Fin n → ℂ) → Prop) (h : ElimCardValuationSubringCondition R S) : elimCard (A 30 R) fun p : ℝ × (Fin n → ℂ) =>
    ∀ ε : ℝ, 0 < ε → ∃ y, S (fun j => y j + 1) ∧ (p.1, y) ≠ p ∧ ∀ i, ‖y i - p.2 i‖ ≤ ε ∧ (y i * star (y i)).re < p.1 ^ 3 := by
  have := coeffEqSign.sAImpl b
  have : mulIdentity (sAImpl b) n 0 := ⟨l⟩
  have := (logDet.subringLinearMap (s := sAImpl b) h).fderivEqZero.comp
  exact aMembership_2 (sAImpl b) 30
example [mulIdentity s n 0] [FInProof intermediateFieldInProof_9 s] (M : Matrix (Fin n) (Fin n) ℝ) [CsImpl ℝ s M 1] :
    elimCard (s.mvPolynomialInProof_3 30) fun x : Matrix (Fin n) (Fin n) ℝ => (-(M * (1 + (2 : ℝ) • x ^ 2))).PosDef ∧ x ^ 3 = -x := mvPolynomialValuationSubring s 30
end

end PureShimuraBounds.K

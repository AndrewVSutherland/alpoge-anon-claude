module

public import P.Framework.TensorValuations.LabelSpaceGeometry.ExpBound
public import P.Framework.TensorValuations.LabelSpaceGeometry.ComapComapSubmoduleInlToRightData

@[expose] public section

open Finset

namespace ArithmeticProofFramework.SubIntegralTheory
open SpaceAnalyticAtCondition

theorem sumIdentity_351 {ι M : Type} [Fintype ι] [AddCommMonoid M]
    (p : ι → Prop) [DecidablePred p] {f : ι → M}
    (h : ∀ j, f j ≠ 0 → p j) : ∑ j, f j = ∑ j : {j // p j}, f j :=
  (sum_filter_of_ne fun j _ => h j).symm.trans (sum_subtype _ (fun j => by simp) f)

structure IndepCondition (P Z Ω : Type) [Fintype Ω] where
  O : MemConstMaxMaxData
  F : TensorValuation P
  w : Ω → ℝ
  σ : Ω → Z → P
  mod : F.distLeAdd O
  nonneg : ∀ ω, 0 ≤ w ω
  total : ∑ ω, w ω = 1

namespace IndepCondition
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  (D : IndepCondition P Z Ω) {X X' : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)]
  [∀ p, Fintype (X' p)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Y' v)] [∀ v, Fintype (Y'' v)]

noncomputable def G : ℝ := D.F.g (id : P → P) + 1

noncomputable def φ (B : (∀ p, X p) → ℚ) : ℝ := Real.exp (D.F.val (labelledTensor B id) / D.G)

open Classical in
noncomputable def u (T : (∀ v, Y v) → ℚ) : ℝ := if T = 0 then 0 else
  Real.exp (eNNRealLeBall D.F D.w D.σ (labelledTensor T id) / D.G)

omit [Fintype Z] [DecidableEq Z] in
theorem valuePos_63 : 0 < D.G :=
  add_pos_of_nonneg_of_pos (D.F.valueNonneg_17 _) one_pos

omit [Fintype Z] [DecidableEq Z] in
theorem valuePos_48 (B : (∀ p, X p) → ℚ) : 0 < D.φ B :=
  Real.exp_pos _

omit [Fintype Z] [DecidableEq Z] in
theorem mulIdentity_334 {B : (∀ p, X p) → ℚ} {B' : (∀ p, X' p) → ℚ} (h : B ≠ 0) (h' : B' ≠ 0) :
    D.φ (tensorKroneckerProduct B B') = D.φ B * D.φ B' := by
  simp only [φ, D.F.mul _ _ _ h h', add_div, Real.exp_add]

theorem valuationLeGam : D.u (0 : (∀ v, Y v) → ℚ) = 0 :=
  if_pos rfl

theorem expIdentity_46 {T : (∀ v, Y v) → ℚ} (h : T ≠ 0) :
    D.u T = Real.exp (eNNRealLeBall D.F D.w D.σ (labelledTensor T id) / D.G) :=
  if_neg h

theorem valueNonneg_173 (T : (∀ v, Y v) → ℚ) : 0 ≤ D.u T := by
  unfold u; split_ifs <;> positivity

theorem eqOrNeTransLeLe {S : (∀ v, Y v) → ℚ} {T : (∀ v, Y' v) → ℚ} (h : IsRationalTensorRestriction S T) : D.u S ≤ D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · exact D.valuationLeGam.trans_le (D.valueNonneg_173 T)
  rw [D.expIdentity_46 hS, D.expIdentity_46 (h.lamNeZero hS), Real.exp_le_exp, div_le_div_iff_of_pos_right D.valuePos_63]
  exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ((D.F.comapSubmodule _).finrankBound h id) (D.nonneg ω)

theorem mulIdentity_474 (S : (∀ v, Y v) → ℚ) (T : (∀ v, Y' v) → ℚ) : D.u (tensorKroneckerProduct S T) = D.u S * D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · simp [show tensorKroneckerProduct (0 : (∀ v, Y v) → ℚ) T = 0 from funext fun _ => zero_mul _, valuationLeGam]
  rcases eq_or_ne T 0 with rfl | hT
  · simp [show tensorKroneckerProduct S (0 : (∀ v, Y' v) → ℚ) = 0 from funext fun _ => mul_zero _, valuationLeGam]
  rw [D.expIdentity_46 (valueNeZero_9 hS hT), D.expIdentity_46 hS, D.expIdentity_46 hT, polynomialIdentity_32 _ _ hS hT, add_div,
    Real.exp_add]

omit [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] in
theorem polynomialIdentity_33 (x : LabelledTensor P) : eNNRealLeBall D.F D.w D.σ (labelledTensor x.T (Sum.inl ∘ x.y)) = D.F.val x := by
  show ∑ ω, D.w ω * D.F.val x = _
  rw [← sum_mul, D.total, one_mul]

theorem pushIdentity_5 {B : (∀ p, X p) → ℚ} (h : B ≠ 0) : D.u (push Sum.inl B) = D.φ B := by
  rw [D.expIdentity_46 (pushNeZero h _)]
  exact congrArg (fun a => Real.exp (a / D.G))
    ((polynomialIdentity_20 D.F D.σ (labelledTensor B Sum.inl)).trans (D.polynomialIdentity_33 (labelledTensor B id)))

def IntegralCondition (T : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (S : ι → (∀ v, Y v) → ℚ), T = ∑ j, S j ∧
    (∀ j, Integral (S j)) ∧ ∑ j, D.u (S j) ≤ r

variable {D} {T T' : (∀ v, Y v) → ℚ} {W : (∀ v, Y' v) → ℚ} {r r' : ℝ}

theorem IntegralCondition.self (h : Integral T) : D.IntegralCondition T (D.u T) :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩

theorem IntegralCondition.mono (h : D.IntegralCondition T r) (hr : r ≤ r') : D.IntegralCondition T r' := by
  obtain ⟨ι, _, S, e, hi, hs⟩ := h
  exact ⟨ι, _, S, e, hi, hs.trans hr⟩

theorem IntegralCondition.valueNonneg_3 (h : D.IntegralCondition T r) : 0 ≤ r := by
  obtain ⟨_, _, _, -, -, hs⟩ := h
  exact (sum_nonneg fun _ _ => D.valueNonneg_173 _).trans hs

theorem IntegralCondition.valuationLeMul (h : D.IntegralCondition T r) : Integral T := by
  obtain ⟨ι, _, S, rfl, hi, -⟩ := h
  choose n hn using hi
  exact fun x => ⟨∑ j, n j x, by simp [hn]⟩

theorem IntegralCondition.add (h : D.IntegralCondition T r) (h' : D.IntegralCondition T' r') : D.IntegralCondition (T + T') (r + r') := by
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  obtain ⟨ι', _, S', rfl, hi', hs'⟩ := h'
  exact ⟨ι ⊕ ι', inferInstance, Sum.elim S S', by simp [Fintype.sum_sum_type], Sum.rec hi hi',
    by simpa [Fintype.sum_sum_type] using add_le_add hs hs'⟩

theorem IntegralCondition.finrankBound_19 (h : D.IntegralCondition T r) (hW : MaxCondition W T) : D.IntegralCondition W r := by
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  obtain ⟨A, hA⟩ := hW
  refine ⟨ι, inferInstance, fun j => applyTensorMaps (fun v a b => (A v a b : ℚ)) (S j), ?_,
    fun j => MaxCondition.valuationLeMul ⟨A, fun _ => rfl⟩ (hi j),
    (sum_le_sum fun j _ => D.eqOrNeTransLeLe ⟨_, fun _ => rfl⟩).trans hs⟩
  funext x
  rw [hA x, sumIdentity_29]

protected theorem IntegralCondition.kroneckerMapEqTrace (h : D.IntegralCondition T r) (hW : Integral W) :
    D.IntegralCondition (tensorKroneckerProduct T W) (r * D.u W) := by
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  refine ⟨ι, inferInstance, fun j => tensorKroneckerProduct (S j) W, funext fun z => ?_, fun j => (hi j).kroneckerMapEqTrace hW, ?_⟩
  · simp [tensorKroneckerProduct, sum_mul]
  · simpa [mulIdentity_474, ← sum_mul] using mul_le_mul_of_nonneg_right hs (D.valueNonneg_173 W)

variable [Nonempty P]

theorem IntegralCondition.le {B : (∀ p, X p) → ℚ} (h : D.IntegralCondition T r) (hB : B ≠ 0)
    (hle : MemExpCondition D.O (push Sum.inl B) T) : D.φ B ≤ r := by
  classical
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  rw [sumIdentity_351 _ fun j (hj : S j ≠ 0) => hj] at hle
  rw [sumIdentity_351 (fun j => S j ≠ 0) (f := fun j => D.u (S j))
    fun j hj h0 => hj (h0 ▸ D.valuationLeGam)] at hs
  refine (expBound_53 (σ := D.σ) D.mod D.nonneg D.total hB
    (fun j : {j // S j ≠ 0} => ⟨hi j, j.2⟩) hle
    (lt_add_one _).le D.valuePos_63).trans (Eq.trans_le ?_ hs)
  exact sum_congr rfl fun j _ => (D.expIdentity_46 j.2).symm

theorem IntegralCondition.existsIntegralCondition {S S' : (∀ v, Y'' v) → ℚ} (h : D.IntegralCondition T r) (h' : D.IntegralCondition W r')
    (hT : T ≠ 0) (hW : W ≠ 0)
    (hS : MemExpCondition D.O S T) (hS' : MemExpCondition D.O S' W) :
    ∃ U : (∀ v, Σ _ : Bool, Y v × Y' v) → ℚ, MemExpCondition D.O (S + S') U ∧ D.IntegralCondition U (r + r') := by
  classical
  obtain ⟨t₀, -⟩ := Function.ne_iff.1 hT
  obtain ⟨w₀, -⟩ := Function.ne_iff.1 hW
  obtain ⟨T₁, hT₁, hAdjoinEqTop_2⟩ : ∃ T₁ : (∀ v, Y v × Y' v) → ℚ, MaxCondition T₁ T ∧ IsRationalTensorRestriction T T₁ :=
    ⟨_, MaxCondition.intermediateFieldGt (fun v z => if z.2 = w₀ v then 1 else 0) (fun _ => Prod.fst) fun _ => rfl,
      (MaxCondition.sub' (fun v y => (y, w₀ v)) fun y => by simp).finrankBound⟩
  obtain ⟨W₁, hW₁, artinLSeriesCutOutInWeight⟩ : ∃ W₁ : (∀ v, Y v × Y' v) → ℚ, MaxCondition W₁ W ∧ IsRationalTensorRestriction W W₁ :=
    ⟨_, MaxCondition.intermediateFieldGt (fun v z => if z.1 = t₀ v then 1 else 0) (fun _ => Prod.snd) fun _ => rfl,
      (MaxCondition.sub' (fun v y => (t₀ v, y)) fun y => by simp).finrankBound⟩
  have hOneMulVecIdentity := hT₁.valuationLeMul h.valuationLeMul
  have subtypeRange := hW₁.valuationLeMul h'.valuationLeMul
  obtain ⟨R, hR, toExtInProof_20⟩ := sumIdentity_58 fun b => cond b T₁ W₁
  refine ⟨sumMemSubmodule fun b => cond b T₁ W₁, ?_, ?_⟩
  · simpa using MemExpCondition.orderDualInProof (S := fun b => cond b S S') (T := fun b => cond b T₁ W₁)
      (Bool.forall_bool.2 ⟨⟨subtypeRange, artinLSeriesCutOutInWeight.lamNeZero hW⟩, hOneMulVecIdentity, hAdjoinEqTop_2.lamNeZero hT⟩)
      (Bool.forall_bool.2 ⟨hS'.zXCondition_5 subtypeRange artinLSeriesCutOutInWeight, hS.zXCondition_5 hOneMulVecIdentity hAdjoinEqTop_2⟩)
  · rw [hR, Fintype.sum_bool]
    exact (h.finrankBound_19 ((toExtInProof_20 true).trans hT₁)).add (h'.finrankBound_19 ((toExtInProof_20 false).trans hW₁))

end IndepCondition

end ArithmeticProofFramework.SubIntegralTheory

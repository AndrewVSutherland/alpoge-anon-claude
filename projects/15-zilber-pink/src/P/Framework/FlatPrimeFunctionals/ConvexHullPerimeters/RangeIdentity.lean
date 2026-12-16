module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.IsClosedIInterProdPUnit
public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.ToLexIdentity

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TensorFamilyValuation
set_option linter.unusedSectionVars false
variable {B P₀ J : Type} [Fintype B] [DecidableEq B] [Fintype J] {G : ℝ}

def supIdentity (B J : Type) (R : LabelledTensor P₀) : FamIsClosedIInterData (P₀ ⊕ J) B :=
  ⟨Unit, Unit, R.V, R.X, FamImpl.famInProof_6 B R.T, Sum.inl ∘ R.y⟩

structure PosMatrixSubData (F : TensorValuation P₀) (𝒲 : Set (FamIsClosedIInterData (P₀ ⊕ J) B × ℝ)) : Prop where
  one : ∃ w ∈ 𝒲, w.1.T ≠ 0 ∧ w.2 ≤ 0
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, ∃ w'' ∈ 𝒲, (w.1 * w'.1).Le w''.1 ∧ w''.2 ≤ w.2 + w'.2
  bound : ∀ w ∈ 𝒲, ∀ R : LabelledTensor P₀, R.T ≠ 0 → (supIdentity B J R).Le w.1 → F.val R ≤ w.2

def valuationBound_9 (F : TensorValuation P₀) (G : ℝ) (𝒲 : Set (FamIsClosedIInterData (P₀ ⊕ J) B × ℝ)) (U : FamIsClosedIInterData (P₀ ⊕ J) B) : Set ℝ :=
  {r | ∃ R : LabelledTensor P₀, ∃ w ∈ 𝒲, R.T ≠ 0 ∧ (supIdentity B J R).Le (U * w.1) ∧
    r = Real.exp (F.val R / G) * Real.exp (-w.2 / G)}

def rangeIdentity_5 (F : TensorValuation P₀) (G : ℝ) (𝒲 : Set (FamIsClosedIInterData (P₀ ⊕ J) B × ℝ)) (U : FamIsClosedIInterData (P₀ ⊕ J) B) : ℝ :=
  sSup (valuationBound_9 F G 𝒲 U)

theorem tEqFam {V : Type} {X : V → Type} (T : FamImpl B Unit Unit V X) :
    T = FamImpl.famInProof_6 B (T default default) := by
  funext z w
  rw [Subsingleton.elim z default, Subsingleton.elim w default]
  rfl

theorem famIdentity_19 {Z W V Z' W' V' ι : Type} {X : V → Type} {X' : V' → Type} (s : Finset ι)
    (T : ι → FamImpl B Z W V X) (U : FamImpl B Z' W' V' X') :
    famInProof_8 (∑ i ∈ s, T i) U = ∑ i ∈ s, famInProof_8 (T i) U := by
  funext z w x; simp only [famInProof_8, singleIdentity_2, Finset.sum_apply, sum_mul]

theorem famIdentity_11 {Z W V Z' W' V' : Type} {X : V → Type} {X' : V' → Type} (S T : FamImpl B Z W V X)
    (U : FamImpl B Z' W' V' X') : famInProof_8 (S + T) U = famInProof_8 S U + famInProof_8 T U := by
  funext z w x; simp only [famInProof_8, singleIdentity_2, Pi.add_apply, add_mul]

variable {F : TensorValuation P₀} {𝒲 : Set (FamIsClosedIInterData (P₀ ⊕ J) B × ℝ)} (p₀ : P₀) (hG0Impl : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G) (defaultInProof_2 : PosMatrixSubData F 𝒲)

theorem rangeIdentityNonneg (U : FamIsClosedIInterData (P₀ ⊕ J) B) : 0 ≤ rangeIdentity_5 F G 𝒲 U :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, h⟩ => h ▸ by positivity

theorem powBoundInProof_61 {U : FamIsClosedIInterData (P₀ ⊕ J) B} {a : ℝ} (ha : 0 ≤ a) (h : ∀ R : LabelledTensor P₀, ∀ w ∈ 𝒲, R.T ≠ 0 →
    (supIdentity B J R).Le (U * w.1) → Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ a) :
    rangeIdentity_5 F G 𝒲 U ≤ a :=
  Real.sSup_le (by rintro _ ⟨R, w, hw, h0, H, rfl⟩; exact h R w hw h0 H) ha

include p₀ hG0Impl hG defaultInProof_2

theorem bddAboveValuationBound (U : FamIsClosedIInterData (P₀ ⊕ J) B) : BddAbove (valuationBound_9 F G 𝒲 U) := by
  haveI : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine ⟨Real.exp (Real.log U.size), ?_⟩
  rintro _ ⟨R, w, hw, h0, H, rfl⟩
  have H' : ZXCondition (FamImpl.famInProof_6 B R.T) (Sum.inl ∘ R.y) (famInProof_8 U.T w.1.T) (Sum.elim U.y w.1.y) := H
  rw [tEqEvalIdentity U.T, famIdentity_19] at H'
  obtain ⟨R', hR, hR'⟩ := ZXCondition.mulEqSupport_2 _ H'
  have hs : R.T = ∑ i, R' i default default := by
    simpa only [FamImpl.famInProof_6, Finset.sum_apply] using congrFun (congrFun hR default) default
  have key := F.infinitePlaceLeLogHeight (fun i => R' i default default) R.y (s := w.2) (fun i hi => by
      have h := hR' i
      rw [tEqFam (R' i)] at h
      exact defaultInProof_2.bound w hw _ hi
        ((show (supIdentity B J (labelledTensor _ R.y)).Le (U.existsEncArr (evalIdentity_2 i _) * w.1) from h).trans
        (((U.evalIdentity_77 i _).zXCondition _).trans (FamIsClosedIInterData.zXCondition_9 _)))) (hs ▸ h0)
  rw [← hs] at key
  have hl := mul_le_mul_of_nonneg_right (hG _ R.y) (Real.log_natCast_nonneg U.size)
  rw [← Real.exp_add, Real.exp_le_exp, ← add_div, div_le_iff₀ hG0Impl]
  change F.val R ≤ w.2 + F.g R.y * Real.log U.size at key
  linarith

theorem expLeRangeIdentity_2 {U : FamIsClosedIInterData (P₀ ⊕ J) B} (R : LabelledTensor P₀) {w} (hw : w ∈ 𝒲) (h0 : R.T ≠ 0)
    (H : (supIdentity B J R).Le (U * w.1)) :
    Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ rangeIdentity_5 F G 𝒲 U :=
  le_csSup (bddAboveValuationBound p₀ hG0Impl hG defaultInProof_2 U) ⟨R, w, hw, h0, H, rfl⟩

theorem rangeIdentity_146 : MonoFamIsClosedIInterData (rangeIdentity_5 F G 𝒲) where
  nonneg := rangeIdentityNonneg
  mono S T h := powBoundInProof_61 (rangeIdentityNonneg _) fun R w hw h0 H =>
    expLeRangeIdentity_2 p₀ hG0Impl hG defaultInProof_2 R hw h0 (H.trans (h.zXCondition w.1))
  add S T T' := powBoundInProof_61 (add_nonneg (rangeIdentityNonneg _) (rangeIdentityNonneg _)) fun R w hw h0 H => by
    have H' : ZXCondition (FamImpl.famInProof_6 B R.T) (Sum.inl ∘ R.y) (famInProof_8 T w.1.T + famInProof_8 T' w.1.T)
        (Sum.elim S.y w.1.y) := by rw [← famIdentity_11]; exact H
    obtain ⟨R₁, R₂, hR, h₁, h₂⟩ := ZXCondition.sEqZXCondition H'
    rw [tEqFam R₁] at h₁; rw [tEqFam R₂] at h₂
    have hs : R.T = R₁ default default + R₂ default default :=
      congrFun (congrFun hR default) default
    rcases eq_or_ne (R₁ default default) 0 with e₁ | e₁
    · rw [e₁, zero_add] at hs; rw [← hs] at h₂
      exact (expLeRangeIdentity_2 p₀ hG0Impl hG defaultInProof_2 (U := S.existsEncArr T') R hw h0 h₂).trans
        (le_add_of_nonneg_left (rangeIdentityNonneg _))
    rcases eq_or_ne (R₂ default default) 0 with e₂ | e₂
    · rw [e₂, add_zero] at hs; rw [← hs] at h₁
      exact (expLeRangeIdentity_2 p₀ hG0Impl hG defaultInProof_2 (U := S.existsEncArr T) R hw h0 h₁).trans
        (le_add_of_nonneg_right (rangeIdentityNonneg _))
    have h := F.expBound_68 _ _ R.y (hG _ R.y) hG0Impl e₁ e₂
    rw [← hs] at h
    exact (mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-w.2 / G))).trans
      ((add_mul ..).le.trans (add_le_add (expLeRangeIdentity_2 p₀ hG0Impl hG defaultInProof_2 (U := S.existsEncArr T) (labelledTensor _ R.y) hw e₁ h₁)
      (expLeRangeIdentity_2 p₀ hG0Impl hG defaultInProof_2 (U := S.existsEncArr T') (labelledTensor _ R.y) hw e₂ h₂)))

theorem rangeIdentityEqOne : rangeIdentity_5 F G 𝒲 1 = 1 := by
  haveI : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine le_antisymm (powBoundInProof_61 zero_le_one fun R w hw h0 H => ?_) ?_
  · rw [← Real.exp_add, Real.exp_le_one_iff, ← add_div, div_le_iff₀ hG0Impl, zero_mul]
    linarith [defaultInProof_2.bound w hw R h0 (H.trans (FamIsClosedIInterData.zXCondition_9 _))]
  obtain ⟨w, hw, h0, h2⟩ := defaultInProof_2.one
  let R := labelledTensor (fun _ : (∀ _ : Empty, Unit) => (1 : ℚ)) (Empty.elim : Empty → P₀)
  have H : (supIdentity B J R).Le (1 * w.1) :=
    (show (supIdentity B J R).Le 1 from zXCondition_8 (submoduleMemSubring B 1) Empty.elim _ default default
      fun e => e.elim).trans ((FamIsClosedIInterData.logBound_2 h0).trans (FamIsClosedIInterData.zXCondition_7 w.1))
  refine le_trans ?_
    (expLeRangeIdentity_2 p₀ hG0Impl hG defaultInProof_2 R hw (fun h => one_ne_zero (congrFun h fun e => e.elim)) H)
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (div_nonneg (F.valueNonneg_3 _) hG0Impl.le))
    (Real.one_le_exp (div_nonneg (by linarith) hG0Impl.le))

theorem rangeIdentityLeExp_2 (A : LabelledTensor P₀) (U : FamIsClosedIInterData (P₀ ⊕ J) B) :
    rangeIdentity_5 F G 𝒲 (supIdentity B J A * U) ≤ Real.exp (F.val A / G) * rangeIdentity_5 F G 𝒲 U :=
  powBoundInProof_61 (mul_nonneg (Real.exp_nonneg _) (rangeIdentityNonneg _)) fun R w hw h0 H => by
    obtain ⟨R', h0Impl, hR', hle⟩ := zXConditionDistinct F p₀ (H.trans (FamIsClosedIInterData.equivProdAssoc _ _ _)) h0
    have e := Real.exp_le_exp.2 (div_le_div_of_nonneg_right hle hG0Impl.le)
    rw [add_div, Real.exp_add] at e
    exact (mul_le_mul_of_nonneg_right e (Real.exp_nonneg _)).trans ((mul_assoc ..).le.trans
      (mul_le_mul_of_nonneg_left (expLeRangeIdentity_2 p₀ hG0Impl hG defaultInProof_2 (U := U) _ hw h0Impl hR') (Real.exp_nonneg _)))

theorem expLeRangeIdentity (A : LabelledTensor P₀) (hA : A.T ≠ 0) (U : FamIsClosedIInterData (P₀ ⊕ J) B) :
    Real.exp (F.val A / G) * rangeIdentity_5 F G 𝒲 U ≤ rangeIdentity_5 F G 𝒲 (supIdentity B J A * U) := by
  rw [← le_div_iff₀' (Real.exp_pos _)]
  refine powBoundInProof_61 (div_nonneg (rangeIdentityNonneg _) (Real.exp_nonneg _)) fun R w hw h0 H => ?_
  rw [le_div_iff₀' (Real.exp_pos _)]
  have hSupIdentityIdentity_3 : (supIdentity B J (labelledTensor (singleIdentity_2 A.T R.T) (Sum.elim A.y R.y))).Le (supIdentity B J A * supIdentity B J R) :=
    ZXCondition.zXConditionY (Equiv.punitProd _).symm (fun _ => ((), ())) (g := id)
      (fun v _ _ h => h v (by cases v <;> rfl)) fun _ _ _ => rfl
  have h := expLeRangeIdentity_2 p₀ hG0Impl hG defaultInProof_2 (U := supIdentity B J A * U) _ hw (singleIdentityNeZero hA h0)
    (hSupIdentityIdentity_3.trans ((H.pivotInProof _).trans (FamIsClosedIInterData.zXCondition_10 _ _ _)))
  rwa [polynomialIdentity_29 F hA h0, add_div, Real.exp_add, mul_assoc] at h

theorem rangeIdentityLeExp {w} (hw : w ∈ 𝒲) (U : FamIsClosedIInterData (P₀ ⊕ J) B) :
    rangeIdentity_5 F G 𝒲 (w.1 * U) ≤ Real.exp (w.2 / G) * rangeIdentity_5 F G 𝒲 U :=
  powBoundInProof_61 (mul_nonneg (Real.exp_nonneg _) (rangeIdentityNonneg _)) fun R w' hw' h0 H => by
    obtain ⟨w'', hw'', hle, h2⟩ := defaultInProof_2.mul w hw w' hw'
    have h := expLeRangeIdentity_2 p₀ hG0Impl hG defaultInProof_2 R hw'' h0
      (((H.trans (FamIsClosedIInterData.equivProdAssoc _ _ _)).trans (FamIsClosedIInterData.actInProof_10 _ _ _)).trans (hle.pivotInProof U))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _))
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have := div_le_div_of_nonneg_right (show -w'.2 ≤ w.2 + -w''.2 by linarith) hG0Impl.le
    rw [add_div] at this
    linarith

theorem intermediateFieldEqAlgebraMap : ∃ ψ : FamNodeData (P₀ ⊕ J) B G, ψ.StrictDerivationCondition F id Sum.inl ∧ ∀ w ∈ 𝒲, w.1.T ≠ 0 →
    ψ.val w.1.T w.1.y ≤ w.2 := by
  haveI : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  have hm := rangeIdentity_146 p₀ hG0Impl hG defaultInProof_2
  obtain ⟨g, ⟨hg, hR⟩, g1, idealIdentity⟩ := (coneGtSize.aevalEqRange {r |
      (∃ A : LabelledTensor P₀, r = (1, supIdentity B J A, Real.exp (F.val A / G), 1)) ∨
      (∃ A : LabelledTensor P₀, A.T ≠ 0 ∧ r = (Real.exp (F.val A / G), 1, 1, supIdentity B J A)) ∨
      ∃ w ∈ 𝒲, r = (1, w.1, Real.exp (w.2 / G), 1)}).finInf (f := rangeIdentity_5 F G 𝒲) ⟨hm, by
    rintro r (⟨A, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨w, hw, rfl⟩) U <;>
      simp only [one_mul, hm.congr (FamIsClosedIInterData.zXCondition_9 _) (FamIsClosedIInterData.zXCondition_7 _)]
    exacts [rangeIdentityLeExp_2 p₀ hG0Impl hG defaultInProof_2 A U, expLeRangeIdentity p₀ hG0Impl hG defaultInProof_2 A hA U,
      rangeIdentityLeExp p₀ hG0Impl hG defaultInProof_2 hw U]⟩ (rangeIdentityEqOne p₀ hG0Impl hG defaultInProof_2)
  obtain ⟨ψ, hψ⟩ := logIdentity_36 hG0Impl hg g1 idealIdentity
  refine ⟨ψ, fun T y => ?_, fun w hw hT => ?_⟩
  · rcases eq_or_ne T 0 with rfl | hT
    · rw [valueEqZero_198, ψ.zero, F.zero]
    have hupImpl := hR _ (Or.inl ⟨labelledTensor T y, rfl⟩) 1
    have hlo := hR _ (Or.inr (Or.inl ⟨labelledTensor T y, hT, rfl⟩)) 1
    simp only [idealIdentity, g1, one_mul, mul_one] at hupImpl hlo
    refine (hψ (supIdentity B J (labelledTensor T y)) (famIff.2 hT)).trans ?_
    rw [le_antisymm hupImpl hlo, Real.log_exp, mul_div_cancel₀ _ hG0Impl.ne']
    rfl
  · have h := hR _ (Or.inr (Or.inr ⟨w, hw, rfl⟩)) 1
    simp only [idealIdentity, g1, one_mul, mul_one] at h
    rw [hψ w.1 hT, ← le_div_iff₀' hG0Impl, Real.log_le_iff_le_exp
      (zero_lt_one.trans_le (g1 ▸ hg.mono _ _ (FamIsClosedIInterData.logBound_2 hT)))]
    exact h

end ArithmeticProofFramework.FlatRealization.TensorFamilyValuation

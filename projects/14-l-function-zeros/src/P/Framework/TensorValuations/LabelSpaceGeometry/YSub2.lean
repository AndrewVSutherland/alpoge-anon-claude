module

public import P.Framework.TensorValuations.LabelSpaceGeometry.YSub

@[expose] public section

open Finset

namespace ArithmeticProofFramework.SubIntegralTheory.IndepCondition
open SpaceAnalyticAtCondition

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  (D : IndepCondition P Z Ω) {X : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Y' v)] [∀ v, Fintype (Y'' v)]

def IntegralPushCondition (U : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (X : P → Type) (_ : ∀ p, Fintype (X p)) (B : (∀ p, X p) → ℚ) (Y' : P ⊕ Z → Type)
    (_ : ∀ v, Fintype (Y' v)) (T : (∀ v, Y' v) → ℚ),
    Integral B ∧ B ≠ 0 ∧ MemExpCondition D.O (tensorKroneckerProduct (push Sum.inl B) U) T ∧ D.IntegralCondition T (r * D.φ B)

variable {D} {U U' : (∀ v, Y v) → ℚ} {r r' : ℝ}

omit [∀ v, Fintype (Y v)] in
theorem IntegralPushCondition.mono (h : D.IntegralPushCondition U r) (hr : r ≤ r') : D.IntegralPushCondition U r' := by
  obtain ⟨X, _, B, Y', _, T, hB, h0, hT, hP⟩ := h
  exact ⟨X, inferInstance, B, Y', inferInstance, T, hB, h0, hT, hP.mono (by nlinarith [D.valuePos_48 B])⟩

omit [∀ v, Fintype (Y v)] in
theorem IntegralPushCondition.valueNonneg_3 (h : D.IntegralPushCondition U r) : 0 ≤ r := by
  obtain ⟨X, _, B, Y', _, T, -, -, -, hP⟩ := h
  exact (mul_nonneg_iff_of_pos_right (D.valuePos_48 B)).1 hP.valueNonneg_3

variable [Nonempty P]

theorem IntegralPushCondition.finrankBound {W : (∀ v, Y' v) → ℚ} (h : D.IntegralPushCondition U r) (hW : IsRationalTensorRestriction W U) : D.IntegralPushCondition W r := by
  obtain ⟨X, _, B, Y', _, T, hB, h0, hT, hP⟩ := h
  exact ⟨X, inferInstance, B, Y', inferInstance, T, hB, h0,
    MemExpCondition.inlLeRfl_2 hP.valuationLeMul ((IsRationalTensorRestriction.reflImpl _).kroneckerMapEqTrace hW) hT, hP⟩

theorem existsIntegral {V : Type} {A : V → Type} [Fintype V] [DecidableEq V]
    [Nonempty V] [∀ v, Fintype (A v)] (T : (∀ v, A v) → ℚ) :
    ∃ T' : (∀ v, A v) → ℚ, Integral T' ∧ IsRationalTensorRestriction T T' ∧ IsRationalTensorRestriction T' T := by
  obtain ⟨q, hq, hT⟩ := cNeNatAbs T
  refine ⟨_, hT, ?_, IsRationalTensorRestriction.smul _ T⟩
  simpa [hq.ne'] using IsRationalTensorRestriction.smul (q : ℚ)⁻¹ ((q : ℚ) • T)

theorem IntegralPushCondition.self (U : (∀ v, Y v) → ℚ) : D.IntegralPushCondition U (D.u U) := by
  obtain ⟨U', hU', h, h'⟩ := existsIntegral U
  have hB : Integral (1 : (P → Unit) → ℚ) := fun _ => ⟨1, by simp⟩
  have hI := (hB.push Sum.inl).kroneckerMapEqTrace hU'
  refine ⟨fun _ => Unit, inferInstance, 1, _, _, _, hB, one_ne_zero,
    MemExpCondition.zXCondition_2 hI ((IsRationalTensorRestriction.reflImpl _).kroneckerMapEqTrace h),
    (IntegralCondition.self hI).mono (le_of_eq ?_)⟩
  rw [D.mulIdentity_474, D.pushIdentity_5 one_ne_zero, (D.eqOrNeTransLeLe h').antisymm (D.eqOrNeTransLeLe h), mul_comm]

theorem IntegralPushCondition.add (h : D.IntegralPushCondition U r) (h' : D.IntegralPushCondition U' r') : D.IntegralPushCondition (U + U') (r + r') := by
  rcases eq_or_ne U 0 with rfl | hU
  · simpa using h'.mono (le_add_of_nonneg_left h.valueNonneg_3)
  rcases eq_or_ne U' 0 with rfl | hU'
  · simpa using h.mono (le_add_of_nonneg_right h'.valueNonneg_3)
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hT, hP⟩ := h
  obtain ⟨X', _, B', Y₂, _, T', hB', h0Impl, hT', hP'⟩ := h'
  have hT0Impl : T ≠ 0 := fun e => valueNeZero_9 (pushNeZero h0 _) hU (sEqZero (e ▸ hT))
  have hAlgebraMapNeMapNeZero_2 : T' ≠ 0 := fun e => valueNeZero_9 (pushNeZero h0Impl _) hU' (sEqZero (e ▸ hT'))
  obtain ⟨V, hV, hIntermediateFieldIdentity⟩ := (hP.kroneckerMapEqTrace (hB'.push Sum.inl)).existsIntegralCondition (hP'.kroneckerMapEqTrace (hB.push Sum.inl))
    (valueNeZero_9 hT0Impl (pushNeZero h0Impl _)) (valueNeZero_9 hAlgebraMapNeMapNeZero_2 (pushNeZero h0 _))
    (S := tensorKroneckerProduct (push Sum.inl (tensorKroneckerProduct B B')) U) (S' := tensorKroneckerProduct (push Sum.inl (tensorKroneckerProduct B B')) U')
    (MemExpCondition.inlLeRfl_2 (hP.valuationLeMul.kroneckerMapEqTrace (hB'.push _)) (IsRationalTensorRestriction.sub'
      (fun _ z => ((fun p => (z.1 p).1, z.2), fun p => (z.1 p).2)) fun _ => mul_right_comm _ _ _)
      (hT.kroneckerMapEqTrace _ (hB'.push Sum.inl)))
    (MemExpCondition.inlLeRfl_2 (hP'.valuationLeMul.kroneckerMapEqTrace (hB.push _)) (IsRationalTensorRestriction.sub'
      (fun _ z => ((fun p => (z.1 p).2, z.2), fun p => (z.1 p).1)) fun _ => mul_rotate _ _ _)
      (hT'.kroneckerMapEqTrace _ (hB.push Sum.inl)))
  refine ⟨fun p => X p × X' p, inferInstance, tensorKroneckerProduct B B', _, inferInstance, V, hB.kroneckerMapEqTrace hB',
    valueNeZero_9 h0 h0Impl, ?_, hIntermediateFieldIdentity.mono (le_of_eq ?_)⟩
  · convert hV using 1; ext; simp [tensorKroneckerProduct, mul_add]
  · rw [D.pushIdentity_5 h0, D.pushIdentity_5 h0Impl, D.mulIdentity_334 h0 h0Impl]; ring

theorem IntegralPushCondition.existsIntegralFinrankBound (h : D.IntegralPushCondition U r) (W : (∀ v, Y' v) → ℚ) :
    D.IntegralPushCondition (tensorKroneckerProduct W U) (D.u W * r) := by
  obtain ⟨W', hW', hWW', hConstIdentity_4⟩ := existsIntegral W
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hT, hP⟩ := h
  refine ⟨X, inferInstance, B, _, inferInstance, _, hB, h0,
    MemExpCondition.inlLeRfl_2 (hP.valuationLeMul.kroneckerMapEqTrace hW') ((IsRationalTensorRestriction.sub'
    (fun _ z => ((z.1, z.2.2), z.2.1)) fun _ => by unfold tensorKroneckerProduct; ring).trans
    ((IsRationalTensorRestriction.reflImpl _).kroneckerMapEqTrace hWW')) (hT.kroneckerMapEqTrace _ hW'), (hP.kroneckerMapEqTrace hW').mono (le_of_eq ?_)⟩
  rw [(D.eqOrNeTransLeLe hConstIdentity_4).antisymm (D.eqOrNeTransLeLe hWW')]; ring

theorem IntegralPushCondition.hTExistsIntegral {T : (∀ p, X p) → ℚ} (h0 : T ≠ 0)
    (h : D.IntegralPushCondition (tensorKroneckerProduct (push Sum.inl T) U) r) : D.IntegralPushCondition U ((D.φ T)⁻¹ * r) := by
  obtain ⟨T', hT', hTT', hHTIdentity⟩ := existsIntegral T
  obtain ⟨X₁, _, B, Y₁, _, S, hB, hB0, hS, hP⟩ := h
  have h0Impl : T' ≠ 0 := hTT'.lamNeZero h0
  have hφ : D.φ T' = D.φ T := by
    rw [← D.pushIdentity_5 h0Impl, ← D.pushIdentity_5 h0,
      (D.eqOrNeTransLeLe (hHTIdentity.push _)).antisymm (D.eqOrNeTransLeLe (hTT'.push _))]
  refine ⟨fun p => X₁ p × X p, inferInstance, tensorKroneckerProduct B T', _, inferInstance, S, hB.kroneckerMapEqTrace hT',
    valueNeZero_9 hB0 h0Impl, MemExpCondition.inlLeRfl_2 hP.valuationLeMul
    ((IsRationalTensorRestriction.sub' (fun _ z => (fun p => (z.1 p).1, (fun p => (z.1 p).2, z.2)))
    fun _ => mul_assoc _ _ _).trans ((IsRationalTensorRestriction.reflImpl _).kroneckerMapEqTrace ((hHTIdentity.push _).kroneckerMapEqTrace (IsRationalTensorRestriction.reflImpl _)))) hS,
    hP.mono (le_of_eq ?_)⟩
  rw [D.mulIdentity_334 hB0 h0Impl, hφ]; field_simp [(D.valuePos_48 T).ne']

theorem IntegralPushCondition.hUExistsIntegral {S : (∀ v, Y' v) → ℚ} {T : (∀ v, Y'' v) → ℚ} (hST : MemExpCondition D.O S T)
    (h : D.IntegralPushCondition (tensorKroneckerProduct T U) r) : D.IntegralPushCondition (tensorKroneckerProduct S U) r := by
  obtain ⟨U₁, hU₁, hExistsIntegral, hSubmoduleEqBy_30⟩ := existsIntegral U
  obtain ⟨X, _, B, Y₁, _, R, hB, h0, hR, hP⟩ := h
  have h2 := MemExpCondition.inlLeRfl_2 hP.valuationLeMul (((IsRationalTensorRestriction.reflImpl T).kroneckerMapEqTrace ((IsRationalTensorRestriction.reflImpl _).kroneckerMapEqTrace hSubmoduleEqBy_30)).trans
    (IsRationalTensorRestriction.sub' (fun _ z => (z.2.1, (z.1, z.2.2))) fun _ => mul_left_comm _ _ _)) hR
  refine ⟨X, inferInstance, B, _, inferInstance, R, hB, h0, MemExpCondition.inlLeRfl_2 hP.valuationLeMul ((IsRationalTensorRestriction.sub'
    (fun _ z => (z.2.1, (z.1, z.2.2))) fun _ => mul_left_comm _ _ _).trans
    ((IsRationalTensorRestriction.reflImpl S).kroneckerMapEqTrace ((IsRationalTensorRestriction.reflImpl _).kroneckerMapEqTrace hExistsIntegral)))
    ((hST.kroneckerMapEqTrace _ ((hB.push Sum.inl).kroneckerMapEqTrace hU₁)).trans hP.valuationLeMul h2), hP⟩

theorem IntegralPushCondition.logBound_2 (h : D.IntegralPushCondition (fun _ : P ⊕ Z → Unit => 1) r) : 1 ≤ r := by
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hT, hP⟩ := h
  refine (le_mul_iff_one_le_left (D.valuePos_48 B)).1 (hP.le h0 (MemExpCondition.inlLeRfl_2 hP.valuationLeMul
    (IsRationalTensorRestriction.sub' (fun _ x => (x, ())) fun _ => (mul_one _).symm) hT))

variable (D)

noncomputable def ν (U : MulUnusedSectionVarsTheory.DerivationConstLinOrdCases ℚ (P ⊕ Z)) : ℝ := sInf {r | D.IntegralPushCondition U.f r}

variable {D} {A A' : MulUnusedSectionVarsTheory.DerivationConstLinOrdCases ℚ (P ⊕ Z)}

omit [Nonempty P] in
theorem dimBound_7 (h : D.IntegralPushCondition A.f r) : D.ν A ≤ r :=
  csInf_le ⟨0, fun _ hr => IntegralPushCondition.valueNonneg_3 hr⟩ h

theorem rBound_18 (h : ∀ r', D.IntegralPushCondition A.f r' → r ≤ r') : r ≤ D.ν A :=
  le_csInf ⟨_, IntegralPushCondition.self A.f⟩ h

theorem mulBoundInProof_83 {c : ℝ} (hc : 0 < c) (h : ∀ r, D.IntegralPushCondition A.f r → D.IntegralPushCondition A'.f (c * r)) :
    D.ν A' ≤ c * D.ν A :=
  (div_le_iff₀' hc).1 (rBound_18 fun r hr => (div_le_iff₀' hc).2 (dimBound_7 (h r hr)))

theorem monoRBound : MulUnusedSectionVarsTheory.ProjectiveVarietiesCondition_2 D.ν where
  mono S T H := rBound_18 fun r hr => dimBound_7 (hr.finrankBound H)
  add X _ F G := sub_le_iff_le_add.1 (rBound_18 fun r hr =>
    sub_le_comm.1 (rBound_18 fun r' hr' => sub_le_iff_le_add'.2 (dimBound_7 (hr.add hr'))))
  zero X _ := le_antisymm (dimBound_7 ((IntegralPushCondition.self 0).mono D.valuationLeGam.le)) (rBound_18 fun _ hr => hr.valueNonneg_3)

theorem oneIdentity_60 : D.ν 1 = 1 := by
  have hu : D.u (fun _ : P ⊕ Z → Unit => (1 : ℚ)) = 1 := by
    rw [D.expIdentity_46 (by exact one_ne_zero), valueEqZero_305]; simp
  exact le_antisymm (dimBound_7 (hu ▸ IntegralPushCondition.self _)) (rBound_18 fun _ hr => hr.logBound_2)

end ArithmeticProofFramework.SubIntegralTheory.IndepCondition

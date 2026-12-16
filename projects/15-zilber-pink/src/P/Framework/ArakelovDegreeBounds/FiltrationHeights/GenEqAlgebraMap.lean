module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.FromColsHS
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.ExistsIdealMvPolynomial
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SchemeSetting
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Swap
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ToFunElim
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.RelBound

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace FromColsSubTheory
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {ι ι' κ J : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  [Fintype J] [DecidableEq J]

omit [Fintype ι] [Fintype κ] [Fintype J] in
theorem blockDiagonalIdentity_4 (t : J → Matrix κ ι ℤ) :
    intMatrixCast ℚ (blockDiagonal t) = blockDiagonal fun j => intMatrixCast ℚ (t j) :=
  blockDiagonal_map _ _ Int.cast_zero

private theorem matrixEqSum_28 : ∀ (I : Type) [Fintype I] [DecidableEq I] (S : I → A.M.Sub ι),
    (∀ j, A.IsStepGenerated (S j)) → ∀ t : I → Matrix κ ι ℚ,
      d.rationalMapDegreeDefect (SubmoduleSystem.Sub.pi S) (blockDiagonal t) = ∑ j, d.rationalMapDegreeDefect (S j) (t j) := by
  intro I _
  refine Fintype.induction_empty_option (P := fun I _ => ∀ [DecidableEq I] (S : I → A.M.Sub ι),
    (∀ j, A.IsStepGenerated (S j)) → ∀ t : I → Matrix κ ι ℚ,
      d.rationalMapDegreeDefect (SubmoduleSystem.Sub.pi S) (blockDiagonal t) = ∑ j, d.rationalMapDegreeDefect (S j) (t j)) ?_ ?_ ?_ I
  · intro I I' _ e ih _ S hS t
    let := Fintype.ofEquiv I' e.symm
    classical
    rw [← e.sum_comp, ← ih (fun j => S (e j)) (fun j => hS (e j)) (fun j => t (e j)),
      ← d.submatrixIdentity_6 ((Equiv.refl ι).prodCongr e) ((Equiv.refl κ).prodCongr e)
        (submoduleSystemSub_3 fun j => hS (e j))]
    congr 1
    · exact AnalyticOnNhdBallMapsToKroneckerData.sIdentity_6 fun x => by
        rw [AnalyticOnNhdBallMapsToKroneckerData.iffSub, submoduleSystemIff, submoduleSystemIff]; exact e.forall_congr_right.symm
    · ext ⟨k, j⟩ ⟨i, j'⟩
      by_cases h : j = j' <;> simp [blockDiagonal_apply, h]
  · intro _ S hS t
    simp [d.valueEqZero_62 (submoduleSystemSub_3 hS) (AnalyticOnNhdBallMapsToKroneckerData.sIdentity_2 _ _)]
  · intro I _ ih _ S hS t
    classical
    let e (X : Type) : X ⊕ X × I ≃ X × Option I :=
      ⟨Sum.elim (·, none) fun p => (p.1, some p.2),
        fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j),
        by rintro (_ | _) <;> rfl, by rintro ⟨_, _ | _⟩ <;> rfl⟩
    have hS' j : A.IsStepGenerated (S (some j)) := hS _
    rw [Fintype.sum_option, ← ih _ hS' fun j => t (some j), ← d.matrixEqAdd_5 (hS none) (submoduleSystemSub_3 hS'),
      ← d.submatrixIdentity_6 (e ι) (e κ) (submoduleSystemDirectSumSubmodules (hS none) (submoduleSystemSub_3 hS'))]
    congr 1
    · exact AnalyticOnNhdBallMapsToKroneckerData.sIdentity_6 fun x => by rw [AnalyticOnNhdBallMapsToKroneckerData.iffSub, directSumSubmodulesIffInl, submoduleSystemIff, submoduleSystemIff, Option.forall]; rfl
    · ext ⟨k, _ | j⟩ ⟨i, _ | j'⟩ <;> simp [e, blockDiagonal_apply, fromBlocks]

theorem integralIdentityIdentity_39 {S : J → A.M.Sub ι} (hS : ∀ j, A.IsStepGenerated (S j)) (t : J → Matrix κ ι ℤ) :
    d.integralMapDegreeDefect (SubmoduleSystem.Sub.pi S) (blockDiagonal t) = ∑ j, d.integralMapDegreeDefect (S j) (t j) := by
  rw [← d.integralIdentityIdentity_4 (submoduleSystemSub_3 hS), blockDiagonalIdentity_4, matrixEqSum_28 d J S hS]
  simp [d.integralIdentityIdentity_4 (hS _)]
theorem submoduleSystemEqSum_3 {S : J → A.M.Sub ι} (hS : ∀ j, A.IsStepGenerated (S j)) (t : J → Matrix κ ι ℚ) :
    d.rationalMapDegreeDefect (SubmoduleSystem.Sub.pi S) (blockDiagonal t) = ∑ j, d.rationalMapDegreeDefect (S j) (t j) :=
  matrixEqSum_28 d J S hS t
variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ}

theorem fromColsLeLog (h₀ : A.IsStepGenerated S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {U : A.M.Sub Unit}
    (hU : A.IsStepGenerated U) {c q : ℚ} (hc : 0 < c) (hq : 0 < q) (hn : StepLogCondition_2 t (q / c : ℚ)) :
    d.rationalMapDegreeDefect (directSumSubspace S₀ U) (fromCols (c • t) (q • 1)) ≤ (1 - FiniteMassSubmoduleSystem.rank U) * Real.log c +
      FiniteMassSubmoduleSystem.rank U * Real.log q + d.rationalMapDegreeDefect S₀ t - d.supportGtLog S₀ t U + 3 * lamBinEntropy (2 * Fintype.card ι + 1) := by
  have e1 : fromCols (c • t) (q • 1) = c • fromCols t ((q / c) • (1 : Matrix Unit Unit ℚ)) := by
    ext k (i | u) <;> simp [smul_smul, mul_div_cancel₀ q hc.ne']
  have key := (abs_le.1 (d.matrixLeCard_2 h₀ ht hU (div_pos hq hc) hn)).2
  rw [Rat.cast_div, Real.log_div (Rat.cast_ne_zero.2 hq.ne') (Rat.cast_ne_zero.2 hc.ne')] at key
  rw [e1, d.addIdentity_31 (submoduleSystemDirectSumSubmodules h₀ hU) _ hc.ne', directSumSubmodulesIdentity, ht, top_sup_eq, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.mass,
    abs_of_pos (Rat.cast_pos.2 hc), Fintype.card_unit, Nat.cast_one, mul_one, one_mul]
  linear_combination key
theorem fromColsBound_2 {Γ : A.M.Sub ι'} (hΓ : A.IsStepGenerated Γ) (h₀ : A.IsStepGenerated S₀)
    (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {U : J → A.M.Sub Unit} (hU : ∀ j, A.IsStepGenerated (U j))
    {r : Matrix J ι' ℚ} {g : J → Matrix ι ι' ℚ} {c : J → ℚ} {q : ℚ} (hc : ∀ j, c j ≠ 0)
    (hg : ∀ j, StepLogCondition_2 (g j) 1) (hmapImpl : ∀ j, (Γ.map (g j) : A.M.Sub ι) ≤ S₀)
    (hr : ∀ j i, r j i = c j * (t * g j) () i)
    (top : ((directSumSubspace Γ (BinaryForms.piSubspace U)).map (fromCols r (q • 1)) : A.M.Sub J) = ⊤) :
    d.rationalMapDegreeDefect (directSumSubspace Γ (BinaryForms.piSubspace U)) (fromCols r (q • 1)) ≤
      ∑ j, d.rationalMapDegreeDefect (directSumSubspace S₀ (U j)) (fromCols (c j • t) (q • 1)) +
      3 * lamBinEntropy ((Fintype.card ι + 1) * Fintype.card J + (Fintype.card ι' + Fintype.card J)) := by
  let T : Matrix J ((ι ⊕ Unit) × J) ℚ := fun j =>
    blockDiagonal (fun j => fromCols (c j • t) (q • 1)) ((), j)
  let G : Matrix ((ι ⊕ Unit) × J) (ι' ⊕ J) ℚ := fun p a =>
    Sum.elim (fun i => fromCols (g p.2) 0 i a) (fun _ => fromCols 0 1 p.2 a) p.1
  have hw j : A.IsStepGenerated (directSumSubspace S₀ (U j)) := submoduleSystemDirectSumSubmodules h₀ (hU j)
  have hT : fromCols r (q • 1) = T * G := by
    ext j (i' | j') <;> simp only [Matrix.mul_apply] <;> simp [T, G, Matrix.mul_apply,
      Fintype.sum_prod_type, Fintype.sum_sum_type, blockDiagonal_apply, hr, Finset.mul_sum,
      mul_assoc, ite_mul]
  have hG : StepLogCondition_2 G 1 := by
    rintro ⟨i | u, j⟩ (i' | j') <;> simp [G]
    · exact hg j i i'
    · rw [Matrix.one_apply]; split_ifs <;> simp
  have h₁ : ((directSumSubspace Γ (BinaryForms.piSubspace U)).map G : A.M.Sub _) ≤ SubmoduleSystem.Sub.pi fun j => directSumSubspace S₀ (U j) := by
    rintro _ ⟨x, hx, rfl⟩
    refine submoduleSystemIff.2 fun j => directSumSubmodulesIffInl.2 ⟨?_, ?_⟩
    · convert hmapImpl j ⟨_, (directSumSubmodulesIffInl.1 hx).1, rfl⟩ using 1
      funext i; rw [arithmeticActionEqSum, arithmeticActionEqSum]; simp [G, Fintype.sum_sum_type]
    · convert AnalyticOnNhdBallMapsToKroneckerData.iffEquivIdentity.1 (directSumSubmodulesIffInl.1 hx).2 j using 1
      funext u; rw [arithmeticActionEqSum]; simp [G, Fintype.sum_sum_type, Matrix.one_apply]
  have le := monoIdentity T h₁
  rw [SubmoduleSystem.Sub.hIdentity, ← hT, top] at le
  have key := d.optionEquivLeftEqZero (submoduleSystemSub_3 hw) (submoduleSystemDirectSumSubmodules hΓ (submoduleSystem hU)) one_pos hG h₁ (by simp [hT])
    (top.trans (top_unique le).symm)
  have hvImpl := submoduleSystemEqSum_3 d hw fun j => fromCols (c j • t) (q • 1)
  rw [← d.submatrixIdentity_6 (Equiv.refl _) (Equiv.punitProd J) (submoduleSystemSub_3 hw), AnalyticOnNhdBallMapsToKroneckerData.equivEqS] at hvImpl
  erw [hvImpl] at key
  simpa using key
omit [DecidableEq J] in
theorem genEqAlgebraMap (t : Matrix Unit ι ℚ) {c : J → ℚ} (hc : ∀ j, 0 < c j) :
    ∃ q : ℚ, 0 < q ∧ ∀ j, StepLogCondition_2 t (q / c j : ℚ) := by
  obtain ⟨q, hq, h⟩ := ((Filter.eventually_gt_atTop 0).and (Filter.eventually_all.2 fun j =>
    Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun i =>
      Filter.eventually_ge_atTop (|t k i| * c j))).exists
  exact ⟨q, hq, fun j k i => by exact_mod_cast (le_div_iff₀ (hc j)).2 (h j k i)⟩
end FromColsSubTheory
end ArithmeticProofFramework

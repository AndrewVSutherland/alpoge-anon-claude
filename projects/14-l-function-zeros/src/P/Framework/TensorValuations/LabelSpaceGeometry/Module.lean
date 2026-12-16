module

public import P.Framework.TensorValuations.LabelSpaceGeometry.FinrankBoundIffToSubring
public import P.Framework.TensorValuations.LabelSpaceGeometry.ComapSubmodule
import P.Framework.TensorValuations.LabelSpaceGeometry.SubProtected

@[expose] public section


open Finset

namespace ArithmeticProofFramework.OrderDual

open MulUnusedSectionVarsTheory (Cone DerivationConstLinOrdCases matrixInProof_26 ProjectiveVarietiesCondition_2 submoduleAddSubmonoid coneCard)

theorem mulIdentity_854 {M : Type*} [Mul M] [One M] {c : M → ℝ} {C : Set (M → ℝ)}
    (hC : Cone c C) (S T : M) {l : ℝ}
    (hl : 0 ≤ l) (p : ℕ → M → ℝ) (hp : ∀ m, p m ∈ C) (h1 : ∀ m, 1 ≤ p (m + 1) 1)
    (step : ∀ m W, l * p (m + 1) (T * W) ≤ p m (S * W)) :
    ∃ f ∈ C, f 1 = 1 ∧ ∀ W, l * f (T * W) ≤ f (S * W) := by
  obtain ⟨f, hf, f1, hR⟩ := hC.mvPolynomialIffHyperfilter (Set.range fun W => (l, T * W, 1, S * W))
    (fun r => r.1 * p 0 r.2.1) fun ε hε => by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      have hpos : ∀ m U, 0 ≤ p m U := fun m U => (hC.valuationLePow _ (hp m) U).1
      have hf1 : (N : ℝ) ≤ (∑ m ∈ range (N + 1), p m) 1 := by
        have := sum_le_sum fun i (_ : i ∈ range N) => h1 i
        simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
        rw [Finset.sum_apply, sum_range_succ']
        linarith [hpos 0 1]
      rw [div_lt_iff₀ hε] at hN
      have hSubMemPow : 1 ≤ ε * (∑ m ∈ range (N + 1), p m) 1 := by nlinarith
      refine ⟨_, hC.mprInProof p hp _, by nlinarith, ?_⟩
      rintro _ ⟨W, rfl⟩
      have hs := sum_le_sum fun m (_ : m ∈ range (N + 1)) => step m W
      rw [← mul_sum, sum_range_succ] at hs
      simp only [Finset.sum_apply, sum_range_succ' _ N] at *
      nlinarith [mul_le_mul_of_nonneg_left hSubMemPow (mul_nonneg hl (hpos 0 (T * W))),
        mul_nonneg hl (hpos (N + 1) (T * W))]
  exact ⟨f, hf, f1, fun W => by simpa using hR _ ⟨W, rfl⟩⟩

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {O : MemConstMaxMaxData}

noncomputable def ν (O : MemConstMaxMaxData) (B : (∀ v, Y v) → ℚ) (U : DerivationConstLinOrdCases ℚ V) : ℝ :=
  (sInf {J : ℕ | MemExpCondition O U.f (tensorKroneckerProduct (equalityTensor (A := Fin J) univ) B)} : ℕ)

variable [Inhabited V] {B : (∀ v, Y v) → ℚ}

omit [Inhabited V] in
theorem dimBound_7 {U : DerivationConstLinOrdCases ℚ V} {J : ℕ} (h : MemExpCondition O U.f (tensorKroneckerProduct (equalityTensor (A := Fin J) univ) B)) :
    ν O B U ≤ J :=
  Nat.cast_le.mpr (Nat.sInf_le h)

theorem existsUnivSInfMem (hB : Integral B) (h0 : B ≠ 0) (U : DerivationConstLinOrdCases ℚ V) :
    ∃ J : ℕ, ν O B U = J ∧ MemExpCondition O U.f (tensorKroneckerProduct (equalityTensor (A := Fin J) univ) B) :=
  ⟨_, rfl, Nat.sInf_mem (s := {J : ℕ | MemExpCondition O U.f (tensorKroneckerProduct (equalityTensor (A := Fin J) univ) B)})
    ⟨_, MemExpCondition.zXCondition_2 ((integralInProof_2 _).kroneckerMapEqTrace hB) (SpaceAnalyticAtCondition.MvPolynomialSubmoduleSubgroupData.card U.f h0)⟩⟩

theorem monoRBound (hB : Integral B) (h0 : B ≠ 0) : ProjectiveVarietiesCondition_2 (ν O B) where
  mono S T h := by
    obtain ⟨J, hJImpl, h'⟩ := existsUnivSInfMem (O := O) hB h0 T
    rw [hJImpl]
    exact dimBound_7 (MemExpCondition.inlLeRfl_2 ((integralInProof_2 _).kroneckerMapEqTrace hB) h h')
  add X _ F G := by
    obtain ⟨J, hJImpl, h⟩ := existsUnivSInfMem (O := O) hB h0 (matrixInProof_26 F)
    obtain ⟨J', hJ', h'⟩ := existsUnivSInfMem (O := O) hB h0 (matrixInProof_26 G)
    have := dimBound_7 (U := matrixInProof_26 (F + G)) (existsIntegralCondition hB h0 h h')
    push_cast at this
    linarith
  zero X _ := le_antisymm
    (by simpa using dimBound_7 (U := matrixInProof_26 0) (J := 0)
          (MemExpCondition.zXCondition_2 ((integralInProof_2 _).kroneckerMapEqTrace hB) (longMap _).finrankBound))
    (by unfold ν; positivity)

theorem backSmul {X' : V → Type} [∀ v, Fintype (X' v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, X' v) → ℚ} {U : (∀ v, Z v) → ℚ} (hB : Integral B) (h : MemExpCondition O S T)
    (h' : MemExpCondition O (tensorKroneckerProduct T U) B) : MemExpCondition O (tensorKroneckerProduct S U) B := by
  obtain ⟨q, hq, hLogLeU⟩ := cNeNatAbs U
  have hU := IsRationalTensorRestriction.smul (q : ℚ)⁻¹ ((q : ℚ) • U)
  rw [inv_smul_smul₀ (Nat.cast_pos.mpr hq).ne'] at hU
  exact MemExpCondition.inlLeRfl_2 hB ((IsRationalTensorRestriction.reflImpl S).kroneckerMapEqTrace hU)
    ((h.kroneckerMapEqTrace _ hLogLeU).trans hB (MemExpCondition.inlLeRfl_2 hB ((IsRationalTensorRestriction.reflImpl T).kroneckerMapEqTrace (IsRationalTensorRestriction.smul _ U)) h'))

def orderDualInProof_2 (O : MemConstMaxMaxData) (V : Type) [Fintype V] [DecidableEq V] :
    Set (ℝ × DerivationConstLinOrdCases ℚ V × ℝ × DerivationConstLinOrdCases ℚ V) :=
  {r | ∃ S T : DerivationConstLinOrdCases ℚ V, MemExpCondition O S.f T.f ∧ r = (1, S, 1, T)}

theorem mulBoundInProof_140 (hB : Integral B) (h0 : B ≠ 0) :
    ∀ r ∈ orderDualInProof_2 O V, ∀ U, r.1 * ν O B (r.2.1 * U) ≤ r.2.2.1 * ν O B (r.2.2.2 * U) := by
  rintro _ ⟨S, T, h, rfl⟩ U
  obtain ⟨J, hJImpl, h'⟩ := existsUnivSInfMem (O := O) hB h0 (T * U)
  rw [one_mul, one_mul, hJImpl]
  exact dimBound_7 (U := S * U) (backSmul ((integralInProof_2 _).kroneckerMapEqTrace hB) h h')

theorem matrixBound_168 {A A' : Type} [Fintype A] [Fintype A'] (S : (V → A) → ℚ) {T : (V → A') → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (m : ℕ) (W : DerivationConstLinOrdCases ℚ V) :
    ν O (tensorPower (m + 1) T) (matrixInProof_26 (tensorPower (m + 1) S) * (matrixInProof_26 T * W)) ≤
      ν O (tensorPower m T) (matrixInProof_26 (tensorPower m S) * (matrixInProof_26 S * W)) := by
  obtain ⟨J, hJImpl, h⟩ := existsUnivSInfMem (O := O) (hT.finrankEqSubmodule m) (valueNeZero_8 h0 m) (matrixInProof_26 (tensorPower m S) * (matrixInProof_26 S * W))
  rw [hJImpl]
  refine dimBound_7 (MemExpCondition.inlLeRfl_2 ((integralInProof_2 _).kroneckerMapEqTrace (hT.finrankEqSubmodule _))
    (IsRationalTensorRestriction.sub' (S := tensorKroneckerProduct (tensorPower (m + 1) S) (tensorKroneckerProduct T W.f)) (T := tensorKroneckerProduct (tensorKroneckerProduct (tensorPower m S) (tensorKroneckerProduct S W.f)) T)
      (fun v x => ((Fin.tail x.1, x.1 0, x.2.2), x.2.1)) fun x => ?_)
    (MemExpCondition.zXCondition_5 ((integralInProof_2 _).kroneckerMapEqTrace (hT.finrankEqSubmodule _)) (h.kroneckerMapEqTrace T hT)
      (IsRationalTensorRestriction.sub' (fun v x => (x.1.1, Fin.cons x.2 x.1.2)) fun x => ?_)))
  · simp only [tensorKroneckerProduct, tensorPower, Fin.prod_univ_succ, Fin.tail]
    ring
  · dsimp [tensorKroneckerProduct, tensorPower]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring

theorem existsExpMatrix {A A' : Type} [Fintype A] [Fintype A'] {S : (V → A) → ℚ} {T : (V → A') → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (h : ¬MemExpCondition O S T) :
    ∃ φ : DerivationConstLinOrdCases ℚ V → ℝ, submoduleAddSubmonoid φ ∧ φ (matrixInProof_26 T) < φ (matrixInProof_26 S) ∧
      ∀ S' T' : DerivationConstLinOrdCases ℚ V, MemExpCondition O S'.f T'.f → φ S' ≤ φ T' := by
  have := mt (MemExpCondition.univValueNonneg hT h0) h
  push_neg at this
  obtain ⟨η, hη, hno⟩ := this
  have hC := (coneCard (K := ℚ) (V := V)).aevalEqRange (orderDualInProof_2 O V)
  have hν := fun m => And.intro (monoRBound (O := O) (hT.finrankEqSubmodule m) (valueNeZero_8 h0 m))
    (mulBoundInProof_140 (O := O) (hT.finrankEqSubmodule m) (valueNeZero_8 h0 m))
  obtain ⟨f, hf, f1, hstepImpl⟩ := mulIdentity_854 hC (matrixInProof_26 S) (matrixInProof_26 T) (Real.exp_pos η).le
    (fun m => Real.exp (-(η * m)) • fun W => ν O (tensorPower m T) (matrixInProof_26 (tensorPower m S) * W))
    (fun m => hC.smul _ (hC.tr _ (hν m) _) _ (Real.exp_pos _).le) (fun m => by
      obtain ⟨J, hJImpl, conjInProof_14⟩ := existsUnivSInfMem (O := O) (hT.finrankEqSubmodule (m + 1)) (valueNeZero_8 h0 (m + 1))
        (matrixInProof_26 (tensorPower (m + 1) S))
      have hlt := lt_of_not_ge fun hle => hno (m + 1) J m.succ_pos hle conjInProof_14
      simp only [Pi.smul_apply, smul_eq_mul, hC.one _ (hν (m + 1)), hJImpl, Real.exp_neg]
      rw [inv_mul_eq_div, one_le_div (Real.exp_pos _)]
      exact hlt.le) fun m W => by
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Real.exp_add]
      rw [show η + -(η * ↑(m + 1)) = -(η * m) by push_cast; ring]
      exact mul_le_mul_of_nonneg_left (matrixBound_168 S hT h0 m W) (Real.exp_pos _).le
  obtain ⟨φ, hφ, hR⟩ := ProjectiveVarietiesCondition_2.aevalIdentity_2 hf.1 f1 (insert (Real.exp η, matrixInProof_26 T, 1, matrixInProof_26 S) (orderDualInProof_2 O V)) (by
    rintro r (rfl | hr) U
    · simpa using hstepImpl U
    · exact hf.2 r hr U)
  obtain ⟨t, ht⟩ := Function.ne_iff.mp h0
  have h1 := hR _ (Set.mem_insert _ _)
  have h2 := hφ.logBound_2 T t ht
  refine ⟨φ, hφ, ?_, fun S' T' h => by
    simpa using hR (1, S', 1, T') (Set.mem_insert_of_mem _ ⟨S', T', h, rfl⟩)⟩
  dsimp only at h1
  nlinarith [Real.add_one_lt_exp hη.ne']

theorem logIdentity_14 {φ : DerivationConstLinOrdCases ℚ V → ℝ} (hφ : submoduleAddSubmonoid φ)
    (hmodImpl : ∀ S T : DerivationConstLinOrdCases ℚ V, MemExpCondition O S.f T.f → φ S ≤ φ T) :
    ∃ F : TensorValuation V, F.distLeAdd O ∧ ∀ x : LabelledTensor V, F.val x = Real.log (φ (matrixInProof_26 (push x.y x.T))) := by
  obtain ⟨F, hF⟩ := TensorValuation.logIdentity_8 hφ
  refine ⟨F, fun {W} X' Y' _ _ _ _ S T y _ _ hS0 _ h => ?_, hF⟩
  rcases isEmpty_or_nonempty W with _ | _
  · exact (F.const S y isEmptyElim).trans_le (F.const T y isEmptyElim).ge
  rw [hF, hF]
  obtain ⟨t, ht⟩ := Function.ne_iff.mp (pushNeZero hS0 y)
  exact Real.log_le_log (by linarith [hφ.logBound_2 _ t ht]) (hmodImpl _ _ (h.push y))

theorem h0Push {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.distLeAdd O → F.val (labelledTensor S id) ≤ F.val (labelledTensor T id)) : MemExpCondition O S T := by
  by_contra hST
  obtain ⟨φ, hφ, hlt, hmodImpl⟩ := existsExpMatrix (hT.push id) (pushNeZero h0 id) fun h' =>
    hST (MemExpCondition.inlLeRfl_2 hT (SpaceAnalyticAtCondition.pushInProof_6 S) (MemExpCondition.zXCondition_5 hT h' (SpaceAnalyticAtCondition.pushInProof_9 T)))
  obtain ⟨F, hF, hvalImpl⟩ := logIdentity_14 hφ hmodImpl
  have := h F hF
  rw [hvalImpl, hvalImpl] at this
  obtain ⟨t, ht⟩ := Function.ne_iff.mp (pushNeZero h0 id)
  exact absurd this (not_le.mpr (Real.log_lt_log (by linarith [hφ.logBound_2 _ t ht]) hlt))

end ArithmeticProofFramework.OrderDual

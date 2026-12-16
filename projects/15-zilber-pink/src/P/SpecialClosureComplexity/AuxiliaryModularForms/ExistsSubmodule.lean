import P.SpecialClosureComplexity.AuxiliaryModularForms.NumberFieldsLemmas
import P.SpecialClosureComplexity.AuxiliaryModularForms.SignIdentityMatrix

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.IsAlgebraicSubringCondition_2.Q
open Matrix Complex Filter Topology PureShimura.InvariantKernel
open PureShimura.AutomorphicForms (adjoinEqA kroneckerMapEqTrace cardEqT BasisAevalIdentityCondition)
open PureShimura.AutomorphicForms.P (arithmeticActionIdentity arithmeticActionMembership valuationSubringValuation mulIdentity_14 castGtMembership mvPolynomialEqSum logBound_2)
open Z.idealMvPolynomial_2 (subgroupEquiv_2)
theorem matrixConditionGt_9 {n c : ℕ} (a : PureShimuraBounds.NumberFieldFullCondition.C.algInProof_5 n c) : PureShimuraBounds.ValInvImpTheory.valuationLePow (fun h : MatrixCondition_15 periodPair_4 => h n) c := ⟨a.1, fun D l ι q δ R k s x hx d0 d1 tendstoGtAtTop toSubringInProof sep signIdentity => by
  classical
  rw [← Finset.sum_image (f := fun y => √(matrixZMod D x y ^ k)) fun i _ j _ e => by_contra fun n =>
    d0.not_ge (((sep i).2 j n).trans_eq (by rw [e, valueEqZero_433]))]
  refine a.2 D l δ R k _ x hx d0 d1 tendstoGtAtTop toSubringInProof fun y m => ?_
  obtain ⟨i, auxTerm, rfl⟩ := Finset.mem_image.1 m
  exact ⟨(sep i).1, signIdentity i auxTerm, fun y' m' n => let ⟨j, _, e⟩ := Finset.mem_image.1 m'
    e ▸ (sep i).2 j fun z => n (z ▸ e)⟩⟩
end PureShimura.IsAlgebraicSubringCondition_2.Q
namespace PureShimura.IsAlgebraicSubringCondition_2.Q
open Matrix Complex Filter Topology Asymptotics Metric PureShimura.InvariantKernel
open SubgroupZModCondition (ValuationLamCondition)
open W (existsFderivContDiff)
open PureShimura.AutomorphicForms (adjoinEqA kroneckerMapEqTrace cardEqT BasisAevalIdentityCondition)
open PureShimura.AutomorphicForms.P (subalgebraInProof_6 arithmeticActionIdentity arithmeticActionEqEval arithmeticActionMembership castGtMembership mvPolynomialEqSum continuousOnGtFderiv)
open Z.idealMvPolynomial_2 (subgroupEquiv_2)
attribute [local irreducible] matrixZMod derivLogDeriv AutomorphicForms.cardEqT Dt.castGt
theorem existsSubmodule_31 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (cn : BasisAevalIdentityCondition) (normLeR : ModelClosedConditionCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) {n c₀ c₁ c₂ : ℕ} (_ : c₀ ≤ submoduleInProof_30) (_ : c₁ ≤ submoduleInProof_30) (_ : c₂ ≤ submoduleInProof_30)
    (nu : PureShimuraBounds.NumberFieldFullCondition.C.algMatrixCondition n c₀) (uniformPoints_6 : PureShimuraBounds.NumberFieldFullCondition.C.algInProof_6 n c₁) (ta : PureShimuraBounds.NumberFieldFullCondition.C.algInProof_5 n c₂) : ∃ c ≤ PureShimuraBounds.A 12 submoduleInProof_30, PureShimuraBounds.NumberFieldFullCondition.C.cardConditionAlg_3 n c := by
  classical
  obtain ⟨p0, nu⟩ := nu
  obtain ⟨p1, uniformPoints_6⟩ := uniformPoints_6
  obtain ⟨p2, ta⟩ := matrixConditionGt_9 ta
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = 2 ^ c₀ * (c₂ * 2 ^ c₂) := ⟨_, rfl⟩
  refine ⟨4 * (256 * H ^ 3 * c₂ * c₁) + c₀ * c₂ * 2 + 2, by subst hH; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun D Γ M Z Ξ l lv signIdentity j k hk => ?_⟩
  have N : matrixInProof_2 c₀ D := fun x a y b => let ⟨u1, primrecGtUnpair, wittVector, u4, _⟩ := nu D l x a y b
    ⟨u1, primrecGtUnpair, wittVector, ((normLeR D y b).2.2.1 x a).2.2.1, u4⟩
  have gMemIdeal := fun y : Ξ => (signIdentity y y.2).1
  have : ∀ y : Ξ, ∃ β χ, InvariantKernel.HasDerivAtCondition c₁ D 1 y.1 (d := existsFderivContDiff D) β χ := fun y => by
    obtain ⟨d, -, e, h⟩ := uniformPoints_6 D l 1 y ⟨⟨⟨by simp, by simp⟩, fun y q => by rwa [one_mulVec]⟩, mul_one _, one_mulVec _, gMemIdeal y⟩
    obtain rfl := e rfl
    exact h
  choose β χ ch using this
  obtain ⟨m, g, m0, m1, hg⟩ := normLePow j
  have mvPolynomialInProof : (4 * (256 * H ^ 3 * c₂ * c₁) + c₀ * c₂ * 2) * ((Z + 2) ^ 2 * (j + 1)) ≤ k := by
    rw [pow_add, mul_assoc] at hk
    exact (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le).trans hk
  have k1Impl : c₀ * c₂ * 2 ≤ k := (le_add_self.trans (Nat.le_mul_of_pos_right _ (by positivity))).trans mvPolynomialInProof
  have k2Impl : 256 * H ^ 3 * c₂ * c₁ * ((Z + 2) ^ 2 * (j + 1)) ≤ k / 4 := (Nat.le_div_iff_mul_le four_pos).2
    (le_trans (le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ le_self_add)) mvPolynomialInProof)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (lt_of_lt_of_le (by positivity) k1Impl)
  have c1 : (1 : ℝ) ≤ c₁ := Nat.one_le_cast.2 p1
  have prodEqMul : (1 : ℝ) ≤ m := Nat.one_le_cast.2 m0
  have A1 := one_le_pow₀ (n := c₀) (one_le_two (α := ℝ))
  have B1Impl := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 p2) (one_le_pow₀ (n := c₂) (one_le_two (α := ℝ)))
  replace hH : (H : ℝ) = 2 ^ c₀ * (c₂ * 2 ^ c₂) := by exact_mod_cast hH
  have SubalgebraAddBoundMatrixIdentityData : (0 : ℝ) ≤ Z := Z.cast_nonneg
  obtain ⟨ε, ε0, hAevalIdentity_11⟩ : ∃ ε : ℝ, 0 < ε ∧ 4 * H * (Z + 2) * ε = 1 := ⟨_, by rw [hH]; positivity, mul_inv_cancel₀ (by rw [hH]; positivity)⟩
  have h1 : H * ε * (Z + 2) = 1 / 4 := by linarith
  have h2 : 2 ^ c₀ * ε ≤ H * ε := mul_le_mul_of_nonneg_right (hH ▸ le_mul_of_one_le_right (by positivity) B1Impl) ε0.le
  have h3 := le_mul_of_one_le_left ε0.le A1
  have h4 : H * ε ≤ 1 / 8 := by nlinarith
  let a : (Fin (existsFderivContDiff D) → Fin j) → Fin (existsFderivContDiff D) → ℂ := fun I l => (ε / (2 * m) : ℝ) • g (I l)
  have a1 : ∀ I, ‖a I‖ ≤ ε := fun I => (pi_norm_le_iff_of_nonneg ε0.le).2 fun l => (norm_smul _ _).trans_le (by
    rw [Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (hg _).1 ε0.le)
  have a2 := fun I => mem_ball_zero_iff.2 ((a1 I).trans_lt (show ε < 1 by linarith))
  have pXImpl := fun y I => ((ch y).pt _ (a2 I)).1.1
  have dl : ∀ y I, derivLogDeriv D y.1 (χ y (a I)) ≤ ε ^ 2 := fun y I => le_trans (by simpa only [(ch y).gEqInl.1, zero_sub, norm_neg] using
    (((ch y).pt 0 (mem_ball_self one_pos)).2.2 _ (a2 I)).2) (pow_le_pow_left₀ (norm_nonneg _) (a1 I) 2)
  have d1 : (ε / (2 * m)) ^ 2 / c₁ ≤ ε ^ 2 := (div_le_self (by positivity) c1).trans
    (pow_le_pow_left₀ (by positivity) (div_le_self ε0.le (by linarith)) 2)
  have e1 : ε ^ 2 ≤ 1 := pow_le_one₀ ε0.le (by linarith)
  let e := (Fintype.equivFinOfCardEq (α := Ξ × (Fin (existsFderivContDiff D) → Fin j)) (n := Ξ.card * j ^ complexDimension D.L D.y₀) (by simp)).symm
  obtain ⟨f, isHomogeneousIdentity, hf⟩ := wittVector_3 cn normLeR addBound_2 N p0 (ta D l) p2 lv.2.2.2 (P := fun i => χ (e i).1 (a (e i).2)) (fun _ => pXImpl _ _)
    (by positivity) (d1.trans e1) (fun i i' γ q l => by
      rw [← e.injective.eq_iff]
      generalize e i = u at l ⊢
      generalize e i' = u' at l ⊢
      obtain ⟨⟨y, I⟩, y', I'⟩ := u, u'
      have auImpl := subgroupEquiv_2 (lv.2.2.2 q)
      have t1 := N.submoduleMemSupRightMem (z := arithmeticAction γ y') (gMemIdeal y) (pXImpl y I) ((dl y I).trans e1)
      have t2 := N.submoduleMemSupRightMem (z := arithmeticAction γ y') (pXImpl y I) (arithmeticActionMembership auImpl (pXImpl y' I')) (l.le.trans (d1.trans e1))
      rw [arithmeticActionIdentity_37 cn auImpl, (N _ (gMemIdeal y') _ (pXImpl y' I')).2.2.2.1] at t2
      obtain ⟨rfl, z⟩ := (signIdentity y y.2).2 y' y'.2 γ q (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (subIdentity_110.symm.trans_le <| show _ ≤ 10 * (H * ε) ^ 2 from
        calc _ ≤ 2 * (1 * 1 * ε ^ 2) + 2 * (2 ^ c₀ * (2 * (1 * ε ^ 2) + 2 * (2 ^ c₀ * ε ^ 2))) := t1.trans (by
              simp only [one_mul]
              gcongr
              exacts [dl y I, t2.trans (by gcongr; exacts [l.le.trans d1, dl y' I'])])
          _ ≤ 2 * (2 ^ c₀ * 2 ^ c₀ * ε ^ 2) + 2 * (2 ^ c₀ * (2 * (2 ^ c₀ * ε ^ 2) + 2 * (2 ^ c₀ * ε ^ 2))) := by gcongr
          _ = 10 * (2 ^ c₀ * ε) ^ 2 := by ring
          _ ≤ _ := by gcongr) SubalgebraAddBoundMatrixIdentityData) (by nlinarith [mul_le_mul h4 (show H * ε * Z ≤ 1 / 4 by linarith) (by positivity) (by norm_num)]))
      obtain rfl := Subtype.ext z
      refine ⟨Prod.ext rfl (funext fun r => by_contra fun n => l.not_ge ?_), rfl⟩
      rw [arithmeticActionEqEval, div_le_iff₀' (by positivity)]
      refine le_trans (pow_le_pow_left₀ (by positivity) (le_trans ?_ (norm_le_pi_norm _ r)) 2) (((ch y').pt _ (a2 I)).2.2 _ (a2 I')).1
      rw [Pi.sub_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact le_mul_of_one_le_right (by positivity) ((hg _).2 _ n)) k1Impl (by
      have u1 : (m : ℝ) ^ 2 ≤ 2 * (j + 1) := by exact_mod_cast m1
      have primrecGtUnpair : c₂ * 2 ^ c₂ ≤ (H : ℝ) := hH ▸ le_mul_of_one_le_left (by positivity) A1
      rw [div_pow, div_div, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      calc _ = 8 * (c₂ * 2 ^ c₂) * c₂ * c₁ * m ^ 2 * (1 : ℝ) ^ 2 := by ring
        _ ≤ 8 * H * c₂ * c₁ * (2 * (j + 1)) * (4 * H * (Z + 2) * ε) ^ 2 := by rw [hAevalIdentity_11]; gcongr
        _ = (256 * H ^ 3 * c₂ * c₁ * ((Z + 2) ^ 2 * (j + 1)) : ℕ) * ε ^ 2 := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 k2Impl) (by positivity))
  refine ⟨f, isHomogeneousIdentity, fun b o => norm_le_zero_iff.1 ?_⟩
  have := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ‖b‖ * (1 / 8) + ‖b‖ / 2)).2 fun i => ((hf b).2 i).trans (add_le_add
    ((oneLeFderiv cn normLeR addBound_2 N (gMemIdeal _) (ch _) (AutomorphicForms.P.sumIdentity_5 _ fun i => (subalgebraInProof_6 D).smul_mem (isHomogeneousIdentity i).1 (b i)) (hf b).1 (o _ (e i).1.2)
      (mem_ball_zero_iff.1 (a2 _))).trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (le_trans ?_ h4)
        (norm_nonneg _)))) le_rfl)
  · linarith [norm_nonneg b]
  have u := mul_le_mul_of_nonneg_left (a1 (e i).2) (zero_le_one.trans A1)
  exact (mul_le_mul_of_nonneg_left ((pow_le_of_le_one (by positivity) (by linarith) k.succ_ne_zero).trans u)
    (by positivity)).trans_eq (by rw [hH]; ring)
end PureShimura.IsAlgebraicSubringCondition_2.Q

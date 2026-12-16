import P.DiophantineApplications.DirectionalValuations.Submodule2
import P.DiophantineApplications.DirectionalValuations.CoeffCondition

noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Arithmetic.FourTermSeventhPowers Classical
namespace baseSubalgebra

section padicAlgCl_25
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : GenIndexLocRedData l D} {j : A.I}
  {a ρ : PadicAlgCl p} {o : Bool} {w : Valuation F Γ}
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem SubmoduleMvPolynomialCondition.isOpenMemTarget {c : K} (h : SubmoduleMvPolynomialCondition c a ρ o) {x y : ℝ} (hx : x < ‖ρ‖) (hy : ‖ρ‖ < y) : ∃ r > 0, x ≤ r ∧ r ≤ y ∧
    (if o then ‖ρ‖ < r else r < ‖ρ‖) ∧ ∀ τ : K, min r ‖ρ‖ < ‖τ‖ → ‖τ‖ < max r ‖ρ‖ → IntegralIdentityLogCondition c a τ ∧
      if o then ‖ρ‖ < ‖τ‖ ∧ ‖τ‖ < y else x < ‖τ‖ ∧ ‖τ‖ < ‖ρ‖ := by
  have p0 : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have d := h.2.2
  cases o
  · rw [if_neg Bool.false_ne_true] at d
    have hc : (if ‖c‖ < ‖a‖ then ‖ρ‖ / 2 else max ‖c‖ (‖ρ‖ / 2)) < ‖ρ‖ := by
      split_ifs with h'
      exacts [half_lt_self p0, max_lt ((lt_max_iff.1 d.2).resolve_left h') (half_lt_self p0)]
    have h0 : 0 < (if ‖c‖ < ‖a‖ then ‖ρ‖ / 2 else max ‖c‖ (‖ρ‖ / 2)) := by
      split_ifs
      exacts [half_pos p0, lt_max_of_lt_right (half_pos p0)]
    have hm := max_lt hx hc
    refine ⟨_, lt_max_of_lt_right h0, le_max_left x _, (hm.trans hy).le, hm, fun τ t t' => ?_⟩
    rw [min_eq_left hm.le, max_lt_iff] at t
    rw [max_eq_right hm.le] at t'
    refine ⟨⟨h.1, norm_pos_iff.1 (h0.trans t.2), t'.trans_le d.1, ?_⟩, t.1, t'⟩
    have := t.2
    split_ifs at this with h'
    exacts [lt_max_of_lt_left h', lt_max_of_lt_right ((le_max_left _ _).trans_lt this)]
  · rw [if_pos rfl] at d
    have hm := lt_min hy d.1
    refine ⟨_, p0.trans hm, (hx.trans hm).le, min_le_left _ _, hm, fun τ t t' => ?_⟩
    rw [min_eq_right hm.le] at t
    rw [max_eq_left hm.le, lt_min_iff] at t'
    exact ⟨h.subIff_2 t t'.2, t, t'.1⟩

variable (A j) in
theorem ifNegNormPosIff (hc : A.c j ≠ 0) (h : IntegralIdentityLogCondition (A.c j) 0 ρ) (S : DualNumberInProof p K F D) (d : S.Dir)
    (h0 : S.finsuppStrictBound = (A.H j).v 0 ρ) (hw : NumberFieldCloseLogHeightSetupData A j 0 ρ o (S.w d)) : MeasureSubgroupEquivCondition S d := by
  obtain ⟨padicAlgCl_21, hValueNonneg_22, hst⟩ := A.dirInProof j
  simp only [if_neg hc] at hst
  have p0 : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have hd : SubmoduleMvPolynomialCondition (A.c j) 0 ρ o := ⟨h.1, h.2.1, by
    split_ifs
    exacts [⟨h.2.2.1, h.2.2.2.le⟩, ⟨h.2.2.1.le, h.2.2.2⟩]⟩
  have hconst : ∀ t : K, t ≠ 0 → logLeNatAbs (S.w d (ι t)) = Real.log ‖t‖ := fun t _ => by rw [S.size, h0, (A.H j).norm]
  have hbound : ∀ g : F, g ≠ 0 → ∀ τ : K, ‖((primrecSucc (S.w d g) : ℤ) : K)‖ ≠ ‖τ‖ → D g / g - ι (padicAlgCl_21 * τ) ≠ 0 ∧
      Real.log (‖padicAlgCl_21‖ * max ‖((primrecSucc (S.w d g) : ℤ) : K)‖ ‖τ‖) ≤ logLeNatAbs (S.w d (D g / g - ι (padicAlgCl_21 * τ))) := by
    intro g hg τ hτ
    obtain ⟨P, Q, hs, -⟩ := (A.H j).split g hg
    obtain ⟨n1, n2Impl⟩ := polynomialGerm.aevalDistinct_19 _ _ g P Q (hs 0 ρ h)
    obtain ⟨ε, e, -, k1Impl, k2Impl, a1, a2⟩ := polynomialGerm.existsCoeffCondition_3 P (fun e => n1 (by simp [e])) _ p0
    obtain ⟨ε', e', -, k1', matrixIdentity_41, b1Impl, b2Impl⟩ := polynomialGerm.existsCoeffCondition_3 Q (fun e => n2Impl (by simp [e])) _ p0
    have m0 := lt_min e e'
    obtain ⟨k, k', dom⟩ : ∃ k k', ∀ t : ℝ, (if o then ‖ρ‖ < t ∧ t < ‖ρ‖ + min ε ε' else ‖ρ‖ - min ε ε' < t ∧ t < ‖ρ‖) →
        polynomialGerm.CoeffCondition_25 P t k ∧ polynomialGerm.CoeffCondition_25 Q t k' := by
      have l1 := min_le_left ε ε'
      have l2Impl := min_le_right ε ε'
      cases o
      · exact ⟨k2Impl, matrixIdentity_41, fun t ⟨t1, t2⟩ => ⟨a2 t (by linarith) t2, b2Impl t (by linarith) t2⟩⟩
      · exact ⟨k1Impl, k1', fun t ⟨t1, t2⟩ => ⟨a1 t t1 (by linarith), b1Impl t t1 (by linarith)⟩⟩
    obtain ⟨r, tendstoGtAtTop, -, -, r1, r2⟩ := hd.isOpenMemTarget (sub_lt_self _ m0) (lt_add_of_pos_right _ m0)
    have e1 := (hw.subInProof_8 h.2.1 hg (n := (k : ℤ) - k') tendstoGtAtTop r1 fun σ t1 t2 => ⟨(r2 σ t1 t2).1,
      (polynomialGerm.logIdentity_123 (A.H j).tosubmoduleInProof_22 σ (r2 σ t1 t2).1 g P Q (hs 0 σ (r2 σ t1 t2).1) k k'
        (dom _ (r2 σ t1 t2).2).1 (dom _ (r2 σ t1 t2).2).2).trans (by push_cast; rfl)⟩).2
    have hn : ‖((primrecSucc (S.w d g) : ℤ) : K)‖ = ‖(((k : ℤ) - k' : ℤ) : K)‖ := by
      rw [e1]
      split_ifs
      exacts [by rw [Int.cast_neg, norm_neg], rfl]
    rw [hn] at hτ ⊢
    have ev : subringInProof_10 (A.c j) 0 ρ o fun σ => D g / g - ι (padicAlgCl_21 * τ) ≠ 0 ∧
        Real.log (‖padicAlgCl_21‖ * max ‖(((k : ℤ) - k' : ℤ) : K)‖ ‖τ‖) ≤ logLeNatAbs ((A.H j).v 0 σ (D g / g - ι (padicAlgCl_21 * τ))) := by
      refine ⟨|Real.log r - Real.log ‖ρ‖|, abs_pos.2 (sub_ne_zero.2 fun e => ?_), fun σ s t1 t2 => ?_⟩
      · rw [Real.log_injOn_pos tendstoGtAtTop p0 e] at r1
        simp at r1
      have s0 : 0 < ‖σ‖ := norm_pos_iff.2 s.2.1
      have : min r ‖ρ‖ < ‖σ‖ ∧ ‖σ‖ < max r ‖ρ‖ := by
        cases o
        · rw [abs_of_neg (sub_neg.2 (Real.log_lt_log tendstoGtAtTop r1)), abs_lt] at t2
          exact ⟨min_lt_of_left_lt ((Real.log_lt_log_iff tendstoGtAtTop s0).1 (by linarith [t2.1])), lt_max_of_lt_right t1⟩
        · rw [abs_of_pos (sub_pos.2 (Real.log_lt_log p0 r1)), abs_lt] at t2
          exact ⟨min_lt_of_right_lt t1, lt_max_of_lt_left ((Real.log_lt_log_iff s0 tendstoGtAtTop).1 (by linarith [t2.2]))⟩
      have zilberPinkConjectureEqToL := dom _ (r2 σ this.1 this.2).2
      exact polynomialGerm.algebraMapNeLog (A.H j).tosubmoduleInProof_22 padicAlgCl_21 hValueNonneg_22 hst σ s g hg P Q (hs 0 σ s) k k' zilberPinkConjectureEqToL.1 zilberPinkConjectureEqToL.2 τ hτ
    obtain ⟨-, -, -, x0, -⟩ := ev.denumerableIdentity h
    refine ⟨x0, not_lt.1 fun hlt => ?_⟩
    generalize D g / g - ι (padicAlgCl_21 * τ) = x at *
    generalize Real.log (‖padicAlgCl_21‖ * max ‖(((k : ℤ) - k' : ℤ) : K)‖ ‖τ‖) = L at *
    have smImpl : subringInProof_10 (A.c j) 0 ρ o fun σ =>
        |Real.log ‖σ‖ - Real.log ‖ρ‖| < (L - logLeNatAbs (S.w d x)) / (|(primrecSucc (S.w d x) : ℝ)| + 1) :=
      ⟨_, by have := sub_pos.2 hlt; positivity, fun _ _ _ t => t⟩
    obtain ⟨σ, -, t, ⟨c1, c2⟩, c3Impl⟩ := ((ev.depGt smImpl).depGt (hw x x0)).denumerableIdentity h
    have ofNatCond := (lt_div_iff₀ (by positivity)).1 c2
    have ofNatCond_2 := c1.2
    rw [c3Impl] at ofNatCond_2
    nlinarith [neg_abs_le (primrecSucc (S.w d x) : ℝ)]
  refine ⟨padicAlgCl_21, hValueNonneg_22, fun g hg => ⟨?_, ?_⟩⟩
  · by_cases hm : primrecSucc (S.w d g) = 0
    · rw [hm]
      simp
    have hMinpolyIdentity : ((primrecSucc (S.w d g) : ℤ) : PadicAlgCl p) ≠ 0 := Int.cast_ne_zero.2 hm
    have h0 : ‖((primrecSucc (S.w d g) : ℤ) : PadicAlgCl p)‖ ≠ ‖(0 : PadicAlgCl p)‖ := by
      rw [norm_zero]
      exact norm_ne_zero_iff.2 hMinpolyIdentity
    obtain ⟨hNeInProof, hle⟩ := hbound g hg 0 h0
    simp only [mul_zero, map_zero, sub_zero, norm_zero] at hNeInProof hle
    have e1 : ((primrecSucc (S.w d g) : ℤ) : F) * algebraMap (PadicAlgCl p) F padicAlgCl_21 =
        algebraMap (PadicAlgCl p) F (((primrecSucc (S.w d g) : ℤ) : PadicAlgCl p) * padicAlgCl_21) := by
      rw [map_mul, map_intCast]
    have hmkImpl : ((primrecSucc (S.w d g) : ℤ) : PadicAlgCl p) * padicAlgCl_21 ≠ 0 := mul_ne_zero hMinpolyIdentity hValueNonneg_22
    rw [e1, polynomialGerm.iffValuationNeZeroIff S d
      ((_root_.map_ne_zero (algebraMap (PadicAlgCl p) F)).2 hmkImpl) hNeInProof, hconst _ hmkImpl, norm_mul]
    rw [max_eq_left (norm_nonneg _)] at hle
    rwa [mul_comm]
  · intro κ hκ
    have hκ' : κ ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.map_zero] at hκ
      exact absurd hκ (not_lt.2 zero_le)
    have hAlgebraMapNeRoot_2 : algebraMap (PadicAlgCl p) F κ ≠ 0 := (_root_.map_ne_zero _).2 hκ'
    have hIsFractionRingIdentity : ‖((primrecSucc (S.w d g) : ℤ) : PadicAlgCl p)‖ = ‖κ / padicAlgCl_21‖ := by
      by_contra hNeInProof
      obtain ⟨hx, hle⟩ := hbound g hg (κ / padicAlgCl_21) hNeInProof
      rw [mul_div_cancel₀ _ hValueNonneg_22] at hx hle
      have hle' : S.finsuppStrictBound (algebraMap (PadicAlgCl p) F κ) ≤
          S.finsuppStrictBound (D g / g - algebraMap (PadicAlgCl p) F κ) := by
        rw [polynomialGerm.iffValuationNeZeroIff S d hAlgebraMapNeRoot_2 hx, hconst κ hκ']
        refine le_trans ?_ hle
        apply Real.log_le_log (norm_pos_iff.2 hκ')
        have h2 : ‖κ‖ = ‖padicAlgCl_21‖ * ‖κ / padicAlgCl_21‖ := by
          rw [norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hValueNonneg_22)]
        rw [h2]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
      exact absurd hκ (not_lt.2 hle')
    have hMinpolyIdentity : ((primrecSucc (S.w d g) : ℤ) : PadicAlgCl p) ≠ 0 := by
      intro h
      rw [h, norm_zero, eq_comm, norm_eq_zero] at hIsFractionRingIdentity
      exact div_ne_zero hκ' hValueNonneg_22 hIsFractionRingIdentity
    have hmkImpl : ((primrecSucc (S.w d g) : ℤ) : PadicAlgCl p) * padicAlgCl_21 ≠ 0 := mul_ne_zero hMinpolyIdentity hValueNonneg_22
    have hnorm : ‖((primrecSucc (S.w d g) : ℤ) : PadicAlgCl p) * padicAlgCl_21‖ = ‖κ‖ := by
      rw [norm_mul, hIsFractionRingIdentity, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hValueNonneg_22)]
    have e1 : ((primrecSucc (S.w d g) : ℤ) : F) * algebraMap (PadicAlgCl p) F padicAlgCl_21 =
        algebraMap (PadicAlgCl p) F (((primrecSucc (S.w d g) : ℤ) : PadicAlgCl p) * padicAlgCl_21) := by
      rw [map_mul, map_intCast]
    have hm0 : algebraMap (PadicAlgCl p) F (((primrecSucc (S.w d g) : ℤ) : PadicAlgCl p) * padicAlgCl_21)
        ≠ 0 := (_root_.map_ne_zero _).2 hmkImpl
    rw [e1]
    apply le_antisymm
    · rw [polynomialGerm.iffValuationNeZeroIff S d hm0 hAlgebraMapNeRoot_2, hconst _ hmkImpl, hconst _ hκ', hnorm]
    · rw [polynomialGerm.iffValuationNeZeroIff S d hAlgebraMapNeRoot_2 hm0, hconst _ hmkImpl, hconst _ hκ', hnorm]
end padicAlgCl_25

end baseSubalgebra

end Arithmetic.PadicValuationGraphs

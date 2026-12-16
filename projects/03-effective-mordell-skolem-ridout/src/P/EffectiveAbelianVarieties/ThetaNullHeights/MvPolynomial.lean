import P.EffectiveAbelianVarieties.ThetaNullHeights.MatrixSummableCondition
import P.EffectiveAbelianVarieties.ThetaNullHeights.NeSummable
import P.EffectiveAbelianVarieties.ThetaNullHeights.ExistsIdealMvPolynomial
import P.EffectiveAbelianVarieties.ThetaNullHeights.HvFactorialPos
import P.EffectiveAbelianVarieties.ThetaNullHeights.LiftConditionLiftCondition
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.SNeFractionalIdeal
import P.EffectiveAbelianVarieties.ThetaNullHeights.ExistsNullCondition
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight
open MvPolynomial Complex
open scoped Nat

def phaseInProof_9 (g n : ℕ) : ℕ :=
  4 * (MvPolynomialTotalDegreeCondition_20.arithmeticAbelianHeights_15 g ((g + g) * n) + MvPolynomialTotalDegreeCondition_20.arithmeticExplicitInequalities (g + g) n + n + 1)

open Arithmetic.V.EffectiveForm in
theorem powBoundInProof_882 {G : ℕ → ℕ} (h : ValuationCondition G) (g n : ℕ) : phaseInProof_9 g n ≤ G^[50] (g + n) := by
  set b := g + n
  have hg : ∀ i, g ≤ G^[i] b := fun i => (Nat.le_add_right g n).trans (h.bLePow i b)
  have hn : ∀ i, n ≤ G^[i] b := fun i => (Nat.le_add_left n g).trans (h.bLePow i b)
  have hc : ∀ i c, c ≤ 1000 → c ≤ G^[i + 2] b := fun i c hc =>
    hc.trans ((h.powBoundInProof_7 b).trans (h.powLeSize (by omega) le_rfl))
  have h1 : g + g ≤ G^[3] b := h.add_memInProof (hg 2) (hg 2)
  have h2 : (g + g) * n ≤ G^[4] b := h.mulLeMax (h.up h1 le_rfl) (hn 3)
  have h3 : g + (g + g) * n ≤ G^[5] b := h.add_memInProof (hg 4) h2
  have h4 : g + (g + g) * n + 4 ≤ G^[6] b := h.add_memInProof h3 (hc 3 4 (by norm_num))
  have h5 : 4 * (g + (g + g) * n + 4) ≤ G^[7] b := h.mulLeMax (hc 4 4 (by norm_num)) h4
  have h6Impl : 2 ^ (4 * (g + (g + g) * n + 4)) ≤ G^[8] b := h.powLeExp h5
  have h7 : (g + 1)! ≤ G^[4] b := h.factorialLeExp (h.add_memInProof (hg 2) (hc 0 1 (by norm_num)))
  have h8Impl : MvPolynomialTotalDegreeCondition_20.arithmeticAbelianHeights_15 g ((g + g) * n) ≤ G^[9] b := by
    unfold MvPolynomialTotalDegreeCondition_20.arithmeticAbelianHeights_15
    exact h.mulLeMax h6Impl (h.up h7 (by omega))
  have h9Impl : n + 1 ≤ G^[3] b := h.add_memInProof (hn 2) (hc 0 1 (by norm_num))
  have h10Impl : (n + 1) * (g + g) ≤ G^[4] b := h.mulLeMax h9Impl h1
  have h11Impl : MvPolynomialTotalDegreeCondition_20.arithmeticExplicitInequalities (g + g) n ≤ G^[5] b := by
    unfold MvPolynomialTotalDegreeCondition_20.arithmeticExplicitInequalities
    exact h.derivIdealSheafIterate_pow_le (h.up h9Impl (by omega)) h10Impl
  have h12 := h.add_memInProof h8Impl (h.up h11Impl (by omega))
  have h13 := h.add_memInProof h12 (hn 10)
  have depCondition_6 := h.add_memInProof h13 (hc 9 1 (by norm_num))
  have depInProof_131 := h.mulLeMax (hc 10 4 (by norm_num)) depCondition_6
  unfold phaseInProof_9
  exact h.up depInProof_131 (by norm_num)

namespace MvPolynomialTotalDegreeCondition_20

variable {g : ℕ}

def MvPolynomialTotalDegreeCondition_7 (n M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) : Prop := ∀ P : MvPolynomial (Fin g) ℂ, P ≠ 0 →
  P.totalDegree ≤ n → ∃ c : CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M, evalCexp τ c P ≠ 0

theorem polynomialLeNatDegree {σ ι : Type} (f : σ → MvPolynomial ι ℂ) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (P : MvPolynomial σ ℂ) : (aeval f P).totalDegree ≤ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hd)
  rw [Finsupp.sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (d i) (hf i)

theorem mvPolynomialIdentity_23 {σ ι : Type} (f : σ → MvPolynomial ι ℂ) (x : ι → ℂ) (P : MvPolynomial σ ℂ) :
    eval x (aeval f P) = eval (fun i => eval x (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, algebraMap_eq, eval_C, eval_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]

theorem aevalIdentity_52 {σ ι κ : Type} (f : σ → MvPolynomial ι ℂ) (h : ι → MvPolynomial κ ℂ) (P : MvPolynomial σ ℂ) :
    aeval h (aeval f P) = aeval (fun i => aeval h (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, AlgHom.commutes, aeval_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, aeval_X]

def mvPolynomialInProof_407 (A : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ) : MvPolynomial (Fin g) ℂ :=
  aeval (fun j => ∑ i, X i * C (A i j)) P

theorem mvPolynomialIdentity_560 (A B : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ) :
    mvPolynomialInProof_407 B (mvPolynomialInProof_407 A P) = mvPolynomialInProof_407 (B * A) P := by
  rw [mvPolynomialInProof_407, mvPolynomialInProof_407, mvPolynomialInProof_407, aevalIdentity_52]
  refine congrArg (fun f => aeval f P) (funext fun j => ?_)
  simp only [map_sum, map_mul, aeval_X, aeval_C, algebraMap_eq, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  rw [Finset.sum_comm]

theorem mvPolynomialEqP_17 (P : MvPolynomial (Fin g) ℂ) : mvPolynomialInProof_407 1 P = P := by
  rw [mvPolynomialInProof_407]
  convert aeval_X_left_apply P
  simp [Matrix.one_apply]

theorem mvPolynomialLeTotalDegree_22 (A : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ) :
    (mvPolynomialInProof_407 A P).totalDegree ≤ P.totalDegree := by
  refine polynomialLeNatDegree _ (fun j => ?_) P
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  simp

theorem detZeroPow (hL : EquivPermCondition_5) {n M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M)
    {Ω W : Matrix (Fin g) (Fin g) ℂ} (mvPowerSeriesPderiv : SiegelImpl Ω) (st : ExplicitAbelianVarieties.MatrixTranslateIsSymmPhaseCases Ω W) (hW : MvPolynomialTotalDegreeCondition_7 n M W) :
    MvPolynomialTotalDegreeCondition_7 n M Ω := by
  obtain ⟨T, f, rfl, hf⟩ := st.existsMatrix_7
  obtain ⟨hFaithfulSMulIdentity, -, κ, hκ⟩ := hf Ω mvPowerSeriesPderiv
  obtain ⟨s, -, -, hs⟩ := hL g M hM h4 T
  obtain ⟨A, hA⟩ := hs Ω (f Ω) κ mvPowerSeriesPderiv hFaithfulSMulIdentity hκ
  have hValueNonneg_22 : κ ≠ 0 := hκ.1
  have hA0Impl : A.det ≠ 0 := by
    intro h
    have h' := hA.det
    rw [h, zero_pow (by norm_num)] at h'
    exact hValueNonneg_22 (pow_eq_zero_iff (by norm_num) |>.mp h'.symm)
  intro P hP hdegImpl
  have hP' : mvPolynomialInProof_407 A P ≠ 0 := by
    intro h0
    apply hP
    have := congrArg (mvPolynomialInProof_407 A⁻¹) h0
    rwa [mvPolynomialIdentity_560, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA0Impl), mvPolynomialEqP_17,
      mvPolynomialInProof_407, map_zero] at this
  obtain ⟨c', hc'⟩ := hW _ hP' ((mvPolynomialLeTotalDegree_22 A P).trans hdegImpl)
  obtain ⟨c₁, e₁⟩ := s.surjective c'.1
  obtain ⟨c₂, e₂⟩ := s.surjective c'.2
  have hph : ∀ b, s.phase b ≠ 0 := fun b h0 => by
    have := s.powEqOne b
    rw [h0, zero_pow (Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne'))] at this
    exact zero_ne_one this
  refine ⟨(c₁, c₂), ?_⟩
  rw [hA.harmonic]
  show κ ^ 2 * s.phase c₁ * s.phase c₂ * evalCexp (f Ω) (s.map c₁, s.map c₂) (mvPolynomialInProof_407 A P) ≠ 0
  have hc : (s.map c₁, s.map c₂) = c' := by rw [e₁, e₂]
  rw [hc]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hValueNonneg_22) (hph _)) (hph _)) hc'

theorem pushNegNe (hI : MatrixMvPolynomialCondition_30) (hG : MvPolynomialTotalDegreeCondition_43) (hT : MatrixSummableCondition) {n M : ℕ} (hM : 0 < M)
    (hlev : phaseInProof_9 g n ≤ M) {W : Matrix (Fin g) (Fin g) ℂ} (hWs : SiegelImpl W) (hW : ExplicitAbelianVarieties.MatrixIsSymmHermiteHermiteData W) :
    MvPolynomialTotalDegreeCondition_7 n M W := by
  intro P hP hdegImpl
  by_contra hallImpl
  push_neg at hallImpl
  have hM0Impl : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hInsert : MvPolynomialTotalDegreeCondition_20.arithmeticAbelianHeights_15 g ((g + g) * n) + MvPolynomialTotalDegreeCondition_20.arithmeticExplicitInequalities (g + g) n + n + 1 ≤ M := by
    unfold phaseInProof_9 at hlev
    omega
  set Q : MvPolynomial (Fin g ⊕ Fin g) ℂ :=
    aeval (fun j : Fin g => C ((M : ℂ)⁻¹) * (X (Sum.inl j) + C I * X (Sum.inr j))) P with hQ
  have hEvalIdentity_38 : ∀ y : Fin g ⊕ Fin g → ℝ, eval (fun i => (y i : ℂ)) Q =
      evalInProof_13 P (fun j => y (Sum.inl j) / M) (fun j => y (Sum.inr j) / M) := fun y => by
    rw [hQ, mvPolynomialIdentity_23, evalInProof_13]
    refine congrArg (fun x => eval x P) (funext fun j => ?_)
    simp only [map_mul, map_add, eval_C, eval_X, ofReal_div, ofReal_natCast]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hDegreeEqWithBot : Q.totalDegree ≤ n := by
    refine (polynomialLeNatDegree _ (fun j => ?_) P).trans hdegImpl
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp
    · exact (totalDegree_mul _ _).trans (by simp)
  obtain ⟨j, hj⟩ := Finite.exists_max fun j : Fin g ⊕ Fin g → Fin (n + 1) =>
    ‖eval (fun i => ((j i : ℕ) : ℂ)) Q‖
  set m := ‖eval (fun i => ((j i : ℕ) : ℂ)) Q‖ with hm
  set gb : ℝ := (MvPolynomialTotalDegreeCondition_20.arithmeticExplicitInequalities (g + g) n : ℝ) with phaseInProof_13
  have hbound := hG (Fin g ⊕ Fin g) n Q m hDegreeEqWithBot hj
  simp only [Fintype.card_sum, Fintype.card_fin] at hbound
  have hF : ∀ x x' : Fin g → ℝ, ‖evalInProof_13 P x x'‖ ≤ m * gb * (1 + M * (∑ i, |x i| + ∑ i, |x' i|)) ^ ((g + g) * n) :=
    fun x x' => by
      have h := hbound (Sum.elim (fun i => M * x i) fun i => M * x' i)
      rw [hEvalIdentity_38] at h
      simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_sum_type, abs_mul, Nat.abs_cast] at h
      have e1 : (fun i => (M : ℝ) * x i / M) = x := funext fun i => by field_simp
      have e2 : (fun i => (M : ℝ) * x' i / M) = x' := funext fun i => by field_simp
      rw [e1, e2, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add] at h
      exact h
  have hJLeM : ∀ i, (j i : ℕ) < M := fun i => by have := (j i).isLt; omega
  set a : Fin g → Fin M := fun i => ⟨j (Sum.inl i), hJLeM _⟩
  set a' : Fin g → Fin M := fun i => ⟨j (Sum.inr i), hJLeM _⟩
  set v : Fin g → ℝ := fun i => ((a i : ℕ) : ℝ) / M
  set v' : Fin g → ℝ := fun i => ((a' i : ℕ) : ℝ) / M
  have finsuppSingle_53 : ∀ b : Fin g → Fin M, (∀ i, (b i : ℕ) ≤ n) → ∀ i, |((b i : ℕ) : ℝ) / M| ≤ 1 := fun b hb i => by
    rw [abs_of_nonneg (by positivity), div_le_one (by exact_mod_cast hM)]
    have := hb i
    exact_mod_cast (by omega : (b i : ℕ) ≤ M)
  have hvImpl := finsuppSingle_53 a fun i => Nat.lt_succ_iff.mp (j (Sum.inl i)).isLt
  have hv' := finsuppSingle_53 a' fun i => Nat.lt_succ_iff.mp (j (Sum.inr i)).isLt
  obtain ⟨hsum, htail⟩ := hT g ((g + g) * n) M W (evalInProof_13 P) (m * gb) v v' hW (by omega) hvImpl hv' hF
  have h0 : cexpInProof_3 M W (evalInProof_13 P) v v' = 0 := hI g M W P hM hWs hallImpl a a'
  rw [cexpInProof_3, hsum.tsum_eq_add_tsum_ite 0] at h0
  have hlead : cexpInProof_8 M W (evalInProof_13 P) v v' 0 =
      eval (fun i => ((j i : ℕ) : ℂ)) Q * (cexpInProof W 0 v * cexpInProof W 0 v') := by
    have := hEvalIdentity_38 fun i => ((j i : ℕ) : ℝ)
    simp only [ofReal_natCast] at this
    simp [cexpInProof_8, v, v', a, a', this, mul_assoc]
  rw [hlead, add_eq_zero_iff_eq_neg] at h0
  have hθ : 0 < ‖cexpInProof W 0 v * cexpInProof W 0 v'‖ := by
    rw [norm_pos_iff, cexpInProof, cexpInProof]
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hle : m * ‖cexpInProof W 0 v * cexpInProof W 0 v'‖ ≤ m * gb * Real.exp (-M) * ‖cexpInProof W 0 v * cexpInProof W 0 v'‖ := by
    have := congrArg norm h0
    rw [norm_mul, norm_neg] at this
    rw [hm, this]
    exact htail
  have hgb : gb * Real.exp (-M) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    have h1 : (gb : ℝ) + 1 ≤ M := by
      have : MvPolynomialTotalDegreeCondition_20.arithmeticExplicitInequalities (g + g) n + 1 ≤ M := by omega
      rw [phaseInProof_13]
      exact_mod_cast this
    linarith [Real.add_one_le_exp (M : ℝ)]
  have hm0 : m = 0 := by
    have hmn : 0 ≤ m := norm_nonneg _
    by_contra hNeInProof
    have hmpos : 0 < m := lt_of_le_of_ne hmn (Ne.symm hNeInProof)
    have h2 : m ≤ m * gb * Real.exp (-M) := le_of_mul_le_mul_right hle hθ
    have h3 := mul_lt_mul_of_pos_left hgb hmpos
    linarith
  apply hP
  refine MvPolynomial.funext fun z => ?_
  have h := hbound (Sum.elim (fun i => M * (z i).re) fun i => M * (z i).im)
  rw [hm0, zero_mul, zero_mul, norm_le_zero_iff, hEvalIdentity_38] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  rw [map_zero, ← h, evalInProof_13]
  refine congrArg (fun x => eval x P) (funext fun i => ?_)
  have e1 : (M : ℝ) * (z i).re / M = (z i).re := by field_simp
  have e2 : (M : ℝ) * (z i).im / M = (z i).im := by field_simp
  rw [e1, e2, mul_comm I, Complex.re_add_im]

theorem unfoldLeOfDvd (hL : EquivPermCondition_5) (hI : MatrixMvPolynomialCondition_30) (hG : MvPolynomialTotalDegreeCondition_43) (hT : MatrixSummableCondition) :
    MvPolynomialTotalDegreeCondition_20 phaseInProof_9 := by
  intro g n _
  refine ⟨by unfold phaseInProof_9; positivity, fun M hM hdvd τ hτ L _ _ i y hy => ?_⟩
  have hle : phaseInProof_9 g n ≤ M := Nat.le_of_dvd hM hdvd
  have h4 : 4 ∣ M := (dvd_mul_right 4 _).trans hdvd
  obtain ⟨W, hWr, hchain⟩ := ExplicitAbelianVarieties.sNeFractionalIdeal hτ
  clear hy
  revert hτ
  induction hchain using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun hWs => pushNegNe hI hG hT hM hle hWs hWr
  | head st _ ih => exact fun mvPowerSeriesPderiv => detZeroPow hL hM h4 mvPowerSeriesPderiv st (ih (st.pNeEval mvPowerSeriesPderiv))

end MvPolynomialTotalDegreeCondition_20

open MvPolynomialTotalDegreeCondition_20 in
theorem phaseInProof_8 (hL : EquivPermCondition_5) : MvPolynomialTotalDegreeCondition_20 phaseInProof_9 :=
  unfoldLeOfDvd hL neSummable mvPolynomialEval_22 hvFactorialPos

end Arithmetic.AbelianHeights.ThetaNullHeight

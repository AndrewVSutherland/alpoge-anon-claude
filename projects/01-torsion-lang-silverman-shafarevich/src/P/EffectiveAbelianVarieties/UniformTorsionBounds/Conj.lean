import P.EffectiveAbelianVarieties.UniformTorsionBounds.CoreNum
import P.EffectiveAbelianVarieties.UniformTorsionBounds.Submodule
set_option autoImplicit false
noncomputable section
namespace CanonicalHeights.P.TransposeMulTraceMulCycleTheory
open Matrix TorsionPoints TorsionPoints.P.BinaryPolynomialSourceConditionSub
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity)
open Fintype (card)

theorem traceIdentity_111 {ι : Type} [Fintype ι] {g g' b E F : Matrix ι ι ℤ} (h : g * F * gᵀ = F) (h' : g'ᵀ * E * g' = E) :
    (F * ((g' * b * g)ᵀ * E * (g' * b * g))).trace = (F * (bᵀ * E * b)).trace := by
  have : F * ((g' * b * g)ᵀ * E * (g' * b * g)) = F * gᵀ * (bᵀ * (g'ᵀ * E * g') * b) * g := by
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [this, h', trace_mul_cycle, ← Matrix.mul_assoc g, h]

theorem conj {A : Type} [Monoid A] {g g' b j j' : A} (e1 : g * j = j' * g) (e2 : g' * j' = j * g') (c : b * j' = j' * b) :
    g' * b * g * j = j * (g' * b * g) := by
  rw [mul_assoc, e1, ← mul_assoc, mul_assoc g', c, ← mul_assoc, e2]
  simp only [mul_assoc]

theorem gen (leRflSubMembership : MatrixSubgroupCondition) (spanIdentity_17 : ContainsSpecialLinearMinpoly) (continuousLinearMapProj : MatrixContainsSpecialLinearCondition) (adjInlInr : MatrixAddSubgroupCondition_2) (adj : OneTraceCondition) (num : PrimrecPrimrecRelCondition_2) {h R : ℕ} {k : SiegelModularVarieties.MumfordTateBounds.snocLast} {W : Pt h}
    (sc : Sc h R) (fd : FiniteDimensional ℚ k) (pMemIdeal : Over k W) (a : matrixSymplecticGroup h ℤ) (ha : adjoinEqA ℝ a * -ofRealIdentity W = -ofRealIdentity W * adjoinEqA ℝ a) :
    a ∈ AddSubgroup.closure {b : matrixSymplecticGroup h ℤ | adjoinEqA ℝ b * -ofRealIdentity W = -ofRealIdentity W * adjoinEqA ℝ b ∧
      (J (Fin h) ℤ * (bᵀ * -J (Fin h) ℤ * b)).trace ≤ finrankEqSubmodule 99 R (Module.finrank ℚ k)} := by
  obtain ⟨γ, 𝔥, red, adm, smImpl⟩ := leRflSubMembership h R k W sc fd pMemIdeal
  obtain ⟨factorialBound, sc⟩ := sc
  obtain ⟨-, rR, hR⟩ := sc h le_rfl
  have core : Core (SiegelModularVarieties.arithmeticActionImpl γ.1 W) _ := ⟨red, spanIdentity_17 h R _ _ 𝔥 factorialBound hR adm smImpl⟩
  obtain ⟨hact, hspImpl, -, hα⟩ := SiegelModularVarieties.zmultiplesInProof h
  have h1 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have hgi : adjoinEqA ℝ (γ⁻¹).1 * adjoinEqA ℝ γ.1 = 1 := by rw [← mulIdentity_14, h1, P.SubalgebraEndMatrixCondition.singleIdentity_12]
  have hcx : ofRealIdentity (SiegelModularVarieties.arithmeticActionImpl γ.1 W) = adjoinEqA ℝ γ.1 * ofRealIdentity W * adjoinEqA ℝ (γ⁻¹).1 := by
    have := ((hα _ (hspImpl γ).1).2 W pMemIdeal.1).2.1
    rw [← hact] at this
    rw [this, P.SubalgebraEndMatrixCondition.toRCast, Matrix.inv_eq_left_inv hgi]
  clear red adm smImpl hact hspImpl hα
  generalize SiegelModularVarieties.arithmeticActionImpl γ.1 W = τ at core hcx
  generalize Module.finrank ℚ k = d at core ⊢
  have e1 : adjoinEqA ℝ γ.1 * -ofRealIdentity W = -ofRealIdentity τ * adjoinEqA ℝ γ.1 := by
    rw [hcx, Matrix.neg_mul, Matrix.mul_assoc, hgi, Matrix.mul_one, Matrix.mul_neg]
  have e2 : adjoinEqA ℝ (γ⁻¹).1 * -ofRealIdentity τ = -ofRealIdentity W * adjoinEqA ℝ (γ⁻¹).1 := by
    rw [hcx, Matrix.mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc, hgi, Matrix.one_mul, Matrix.neg_mul]
  have m := core.1.1
  have c2 : card (idealMvPowerSeries_2 h) = h + h := by simp
  have o : adjoinEqA ℝ (1 : matrixSymplecticGroup h ℤ) * -ofRealIdentity τ = -ofRealIdentity τ * adjoinEqA ℝ (1 : matrixSymplecticGroup h ℤ) := by rw [P.SubalgebraEndMatrixCondition.singleIdentity_12, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨N, hN, pr, -⟩ := (continuousLinearMapProj (idealMvPowerSeries_2 h) h R _ τ (-ofRealIdentity τ) factorialBound hR ⟨1, 1, Matrix.mul_one 1, o, o⟩ m).2 core
  have tendstoGtAtTop : (0 : ℝ) < SiegelModularVarieties.N.polynomialIdentity h := Nat.cast_pos.2 (SiegelModularVarieties.N.polynomialIdentityPos h)
  obtain ⟨c', subalgebraMatrixOfReal, c0, s4Impl⟩ := SiegelModularVarieties.cardFactorial_3 h (1 / SiegelModularVarieties.N.polynomialIdentity h) (one_div_pos.2 tendstoGtAtTop) R factorialBound (by omega)
    (by rw [one_div, inv_inv]; exact Nat.cast_le.2 rR)
  have cardGt := (s4Impl τ core.1).1
  rw [← matrixEqFromBlocks m] at cardGt
  have smImpl := adjInlInr (idealMvPowerSeries_2 h) (SiegelOptimalBounds.E 2 R) N c' _ _ _ (factorialBound.E 2) (SiegelOptimalBounds.cardLeMinpoly 2 (by omega)) c0 subalgebraMatrixOfReal cardGt
    (adj Unit (idealMvPowerSeries_2 h) (.stabInProof_5 (-ofRealIdentity τ)) 1 _ ⊥ (contDiffAtGtFderiv_2 m)).1 pr
  have y0Impl : finrankEqSubmodule 12 (SiegelOptimalBounds.E 2 R) N ≤ finrankEqSubmodule 19 R d := by
    rw [finrankEqSubmodule, SiegelOptimalBounds.addIdentity_3]
    exact num.1 14 18 19 R N d factorialBound (by omega) (by omega) (hN.trans (num.1 4 17 18 R _ d factorialBound (by omega) (by omega)
      (num.1 9 16 17 R _ d factorialBound (by omega) (by omega) le_rfl)))
  have y1Impl := bLePow_2 19 R d
  have hRLeY : finrankEqSubmodule 19 R d ^ 7 ≤ finrankEqSubmodule 99 R d := ((num.2.1 0 R _ factorialBound).2.2 7 (le_trans (by norm_num) factorialBound)).2.1.trans
    (num.1 1 19 99 R _ d factorialBound (by omega) (by omega) le_rfl)
  generalize finrankEqSubmodule 19 R d = Y at y0Impl y1Impl hRLeY
  generalize finrankEqSubmodule 99 R d = Z at hRLeY ⊢
  generalize finrankEqSubmodule 12 (SiegelOptimalBounds.E 2 R) N = X at y0Impl smImpl
  have hMap_4 : 1 ≤ Y := le_trans (by norm_num) (le_trans factorialBound y1Impl)
  have ratFunc_6 : card (idealMvPowerSeries_2 h) ≤ Y := by omega
  have measureInProof_2 := smImpl ((P.SubalgebraEndMatrixCondition.subgroupIffMul (.stabInProof_5 (-ofRealIdentity τ)) (γ.1 * a * (γ⁻¹).1)).2 (by rw [mulIdentity_14, mulIdentity_14]; exact conj e2 e1 ha))
  have singleIdentity : a = (γ⁻¹).1 * (γ.1 * a * (γ⁻¹).1) * γ.1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [singleIdentity]
  clear singleIdentity
  generalize γ.1 * a * (γ⁻¹).1 = x at measureInProof_2
  induction measureInProof_2 using AddSubgroup.closure_induction with
  | mem b hb =>
    refine AddSubgroup.subset_closure ⟨by rw [mulIdentity_14, mulIdentity_14]; exact conj e1 e2 hb.1.1, ?_⟩
    rw [traceIdentity_111 (SymplecticGroup.mem_iff.1 γ.2) (by
      rw [Matrix.mul_neg, Matrix.neg_mul, SymplecticGroup.mem_iff'.1 (γ⁻¹).2])]
    have b1Impl : ∀ i l, |b i l| ≤ Y := fun i l => (hb.2 i l).trans (Nat.cast_le.2 y0Impl)
    have b2Impl := mulLePow_61 (p := bᵀ) (fun i l => b1Impl l i) (fun i l => (oneBound_141 i l).trans (Nat.one_le_cast.2 hMap_4)) b1Impl ratFunc_6
    have b3Impl := spanLeCard_2 (p := J (Fin h) ℤ) (A := 1) (fun i l => by simpa using oneBound_141 i l) b2Impl ratFunc_6
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => (le_abs_self _).trans (b3Impl i i)).trans ?_
    have : card (idealMvPowerSeries_2 h) * (Y * (1 * Y ^ 5)) ≤ Z := (Nat.mul_le_mul_right _ ratFunc_6).trans ((show _ = Y ^ 7 by ring).trans_le hRLeY)
    rw [nsmul_eq_mul, Finset.card_univ]
    exact_mod_cast this
  | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hx hy
  | neg x _ hx => rw [Matrix.mul_neg, Matrix.neg_mul]; exact neg_mem hx

end CanonicalHeights.P.TransposeMulTraceMulCycleTheory

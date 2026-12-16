import P.EffectiveAbelianVarieties.UniformTorsionBounds.HImageDisjoint
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm
import P.SiegelSubdomainBounds.SiegelReductionTheory.KroneckerMap
import P.SiegelSubdomainBounds.SiegelReductionTheory.CardFactorial2

set_option autoImplicit false
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace TorsionPoints.P.BinaryPolynomialSourceConditionSub
open Matrix
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity submoduleInProof_3)
open Fintype (card)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem matrixCardEq {α β R : Type} [Ring R] (a : Matrix α β ℤ) (i : α) (k : β) : adjoinEqA R a i k = (a i k : R) := rfl
theorem spanLeCard_2 {α β : Type} {p : Matrix α κ ℤ} {q : Matrix κ β ℤ} {A B Y : ℕ} (hp : ∀ i j, |p i j| ≤ A) (hq : ∀ i j, |q i j| ≤ B) (hY : card κ ≤ Y) (i : α) (j : β) :
    |(p * q) i j| ≤ (Y * (A * B) : ℕ) := by
  rw [mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((A : ℤ) * B) fun k _ => ?_).trans ?_)
  · rw [abs_mul]
    exact mul_le_mul (hp i k) (hq k j) (abs_nonneg _) (Int.natCast_nonneg _)
  · rw [Finset.card_univ, nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right _ hY
theorem mulLePow_61 {p : Matrix ι κ ℤ} {q : Matrix κ κ ℤ} {r : Matrix κ ι ℤ} {Y : ℕ} (hp : ∀ i j, |p i j| ≤ Y) (hq : ∀ i j, |q i j| ≤ Y) (hr : ∀ i j, |r i j| ≤ Y)
    (hY : card κ ≤ Y) (i j : ι) : |(p * q * r) i j| ≤ (Y ^ 5 : ℕ) := (spanLeCard_2 (spanLeCard_2 hp hq hY) hr hY i j).trans_eq (by push_cast; ring)

theorem submoduleIdentity_47 (W : Submodule ℚ (Matrix ι ι ℚ)) {Y Z : ℕ} (h : W ≤ Submodule.span ℚ {x | x ∈ W ∧ ∃ z : Matrix ι ι ℤ, x = adjoinEqA ℚ z ∧ ∀ i j, |z i j| ≤ Y})
    (h1 : Y ≤ Z) (h2 : card ι * card ι * Y ≤ Z) : Small Z {a | adjoinEqA ℚ a ∈ W} := fun a m => by
  obtain ⟨f, hf, sp, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ {x | x ∈ W ∧ ∃ z : Matrix ι ι ℤ, x = adjoinEqA ℚ z ∧ ∀ i j, |z i j| ≤ Y}
  have rk := (Submodule.span ℚ {x | x ∈ W ∧ ∃ z : Matrix ι ι ℤ, x = adjoinEqA ℚ z ∧ ∀ i j, |z i j| ≤ Y}).finrank_le
  rw [Module.finrank_matrix, Module.finrank_self, mul_one] at rk
  obtain ⟨q, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (sp.ge (h m))
  have submoduleInProof_37 := fun i => (hf i).1
  choose z ez elimInProof_5 using fun i => (hf i).2
  have k : adjoinEqA ℚ (a - ∑ l, ⌊q l⌋ • z l) = ∑ l, Int.fract (q l) • f l := by
    ext i j
    have := congrFun (congrFun e i) j
    simp only [Matrix.sum_apply, Matrix.smul_apply, ez, matrixCardEq, smul_eq_mul, Matrix.sub_apply, Int.fract, sub_mul, Finset.sum_sub_distrib] at this ⊢
    push_cast
    rw [this]
  rw [← sub_add_cancel a (∑ l, ⌊q l⌋ • z l)]
  refine AddSubgroup.add_mem _ (AddSubgroup.subset_closure ?_) (AddSubgroup.sum_mem _ fun l _ => AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure ?_) _)
  swap
  · exact ⟨show adjoinEqA ℚ (z l) ∈ W from ez l ▸ submoduleInProof_37 l, fun i j => (elimInProof_5 l i j).trans (Nat.cast_le.2 h1)⟩
  refine ⟨?_, fun i j => ?_⟩
  · show adjoinEqA ℚ _ ∈ W
    rw [k]
    exact W.sum_mem fun l _ => W.smul_mem _ (submoduleInProof_37 l)
  have : |adjoinEqA ℚ (a - ∑ l, ⌊q l⌋ • z l) i j| ≤ Z := by
    rw [k, Matrix.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (Y : ℚ) fun l _ => ?_).trans ?_)
    · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, ez, matrixCardEq, abs_of_nonneg (Int.fract_nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans (by exact_mod_cast elimInProof_5 l i j)
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact_mod_cast (Nat.mul_le_mul_right Y rk).trans h2
  rw [matrixCardEq] at this
  exact_mod_cast this

theorem pull {j : Matrix ι ι ℝ} {j' : Matrix κ κ ℝ} {a : Matrix κ ι ℤ} {a' : Matrix ι κ ℤ} {δ : ℕ} {E : Matrix κ κ ℤ} (δ0 : 0 < δ) (e : a' * a = δ • 1)
    (c : adjoinEqA ℝ a * j = j' * adjoinEqA ℝ a) (h : IsAlgebraicInlIdentityCondition 1 (EvenAevalIdentityValuationData.stabInProof_5 j') E) : IsAlgebraicInlIdentityCondition 1 (EvenAevalIdentityValuationData.stabInProof_5 j) (aᵀ * E * a) := by
  obtain ⟨jjImpl, ⟨sk, pd⟩, -⟩ := h
  have d : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 δ0.ne'
  have e' : adjoinEqA ℝ a' * adjoinEqA ℝ a = (δ : ℝ) • 1 := by
    rw [← mulIdentity_14, e]
    ext i k
    rw [matrixCardEq, Matrix.smul_apply, Matrix.smul_apply, one_apply, one_apply]
    split_ifs <;> simp
  refine ⟨smul_right_injective _ d ?_, ⟨?_, ?_⟩, fun s => by simp [EvenAevalIdentityValuationData.stabInProof_5]⟩
  · have : adjoinEqA ℝ a' * adjoinEqA ℝ a * (j * j) = adjoinEqA ℝ a' * adjoinEqA ℝ a * -1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ j, c, Matrix.mul_assoc j', c, ← Matrix.mul_assoc j', show j' * j' = -1 from jjImpl]
      simp
    rw [e', Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul] at this
    exact this
  · simp only [transpose_mul, transpose_transpose, sk, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · have := pd.conjTranspose_mul_mul_same (B := adjoinEqA ℝ a) fun x y k => smul_right_injective _ d (by
      simpa only [mulVec_mulVec, e', smul_mulVec, one_mulVec] using congrArg (adjoinEqA ℝ a' *ᵥ ·) k)
    refine (congrArg PosDef ?_).mp this
    show _ * (j'ᵀ * adjoinEqA ℝ E) * _ = jᵀ * adjoinEqA ℝ (aᵀ * E * a)
    rw [mulIdentity_14, mulIdentity_14, conjTranspose_eq_transpose_of_trivial, show adjoinEqA ℝ aᵀ = (adjoinEqA ℝ a)ᵀ from rfl]
    simp only [← Matrix.mul_assoc, ← transpose_mul, c]

variable {h : ℕ} {τ : Pt h}
theorem matrixEqFromBlocks (m : τ ∈ pNeEval h) : (-ofRealIdentity τ)ᵀ * adjoinEqA ℝ (-J (Fin h) ℤ) = SiegelModularVarieties.matrixInProof_17 τ := by
  have : adjoinEqA ℝ (J (Fin h) ℤ) = J (Fin h) ℝ := by ext (i | i) (k | k) <;> simp [J, one_apply, apply_ite]
  rw [mulIdentityMatrixEq_2, this, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  exact eq_neg_of_add_eq_zero_left ((SiegelModularVarieties.coefficientNormInProof_2 h).1 τ m).2.1
theorem contDiffAtGtFderiv_2 (m : τ ∈ pNeEval h) : IsAlgebraicInlIdentityCondition 1 (EvenAevalIdentityValuationData.stabInProof_5 (-ofRealIdentity τ)) (-J (Fin h) ℤ) :=
  ⟨(neg_mul_neg (ofRealIdentity τ) (ofRealIdentity τ)).trans ((SiegelModularVarieties.coefficientNormInProof_2 h).1 τ m).1, ⟨by rw [transpose_neg, J_transpose],
    (congrArg PosDef (matrixEqFromBlocks m)).mpr ((SiegelModularVarieties.coefficientNormInProof_2 h).1 τ m).2.2.1⟩, fun s => by simp [EvenAevalIdentityValuationData.stabInProof_5]⟩
theorem subDepIdentity_8 : lieHull (-ofRealIdentity τ) = SiegelModularVarieties.subDep τ := congrArg sInf (Set.ext fun 𝔥 => Submodule.neg_mem_iff (SiegelModularVarieties.submoduleInProof_2 𝔥) (x := ofRealIdentity τ))
theorem oneBound_141 (i k : idealMvPowerSeries_2 h) : |(-J (Fin h) ℤ) i k| ≤ 1 := by
  rcases i with i | i <;> rcases k with k | k <;> simp [J, one_apply] <;> split_ifs <;> simp
theorem bLePow_2 (k R X : ℕ) : R ≤ finrankEqSubmodule k R X :=
  (SiegelOptimalBounds.rBound k R).trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_left 2 X) _))
end TorsionPoints.P.BinaryPolynomialSourceConditionSub

open Matrix TorsionPoints.P.BinaryPolynomialSourceConditionSub Fintype in
theorem TorsionPoints.P.torsionPoints (red : TorsionPoints.SubmoduleIsHomogeneousCondition) (continuousLinearMapProj : TorsionPoints.MatrixContainsSpecialLinearCondition) (cardDistinct : TorsionPoints.PlaceGenusCondition) (gen : TorsionPoints.SubfieldSubringCondition) (hpr : TorsionPoints.MatrixCondition_40) (num : TorsionPoints.PrimrecPrimrecRelCondition_2) : TorsionPoints.MatrixCoreCondition := by
  intro ι _ _ h R X τ j ⟨factorialBound, sc⟩ ⟨a, b, boundedDegreePolynomial, evalFderiv, bjImpl⟩ core
  obtain ⟨-, rR, hR⟩ := sc h le_rfl
  have m := core.1.1
  have c2 : card (SiegelModularVarieties.idealMvPowerSeries_2 h) = h + h := by simp
  have c1 : card ι ≤ card (SiegelModularVarieties.idealMvPowerSeries_2 h) := by
    rw [← rank_one (R := ℤ) (n := ι), ← boundedDegreePolynomial]
    exact (rank_mul_le_right b a).trans a.rank_le_card_height
  obtain ⟨γ, ⟨j₁, ρ₁⟩, E₁, w, g1, g2, i1Impl, wt⟩ := red Unit ι (.stabInProof_5 j) 1 ⟨_, pull one_pos (boundedDegreePolynomial.trans (one_smul _ _).symm) evalFderiv (contDiffAtGtFderiv_2 m)⟩
  obtain rfl : ρ₁ = 1 := MonoidHom.ext fun _ => ρ₁.map_one
  replace g1 : adjoinEqA ℝ γ.1 * j₁ = j * adjoinEqA ℝ γ.1 := g1.1
  replace g2 : adjoinEqA ℝ γ⁻¹.1 * j = j₁ * adjoinEqA ℝ γ⁻¹.1 := g2.1
  have hAddEqZero_2 : γ⁻¹.1 * b * (a * γ.1) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc b, boundedDegreePolynomial, Matrix.one_mul, Units.inv_mul]
  have hMulEqMatrix_16 : adjoinEqA ℝ (a * γ.1) * j₁ = -SiegelModularVarieties.ofRealIdentity τ * adjoinEqA ℝ (a * γ.1) := by rw [mulIdentity_14, Matrix.mul_assoc, g1, ← Matrix.mul_assoc, evalFderiv, Matrix.mul_assoc]
  obtain ⟨N, hN, -, pr⟩ := (continuousLinearMapProj ι h R X τ j₁ factorialBound hR ⟨_, _, hAddEqZero_2, hMulEqMatrix_16, by
    rw [mulIdentity_14, Matrix.mul_assoc, bjImpl, ← Matrix.mul_assoc, g2, Matrix.mul_assoc]⟩ m).2 core
  have tendstoGtAtTop : (0 : ℝ) < SiegelModularVarieties.N.polynomialIdentity h := Nat.cast_pos.2 (SiegelModularVarieties.N.polynomialIdentityPos h)
  obtain ⟨c', subalgebraMatrixOfReal, c0, s4Impl⟩ := SiegelModularVarieties.cardFactorial_3 h (1 / SiegelModularVarieties.N.polynomialIdentity h) (one_div_pos.2 tendstoGtAtTop) R factorialBound (by omega) (by rw [one_div, inv_inv]; exact Nat.cast_le.2 rR)
  have pairIdentity : (0 : ℝ) < 1 / (card ι + 1).factorial := one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))
  have m0 := lt_min pairIdentity c0
  have cardGt := (s4Impl τ core.1).1
  rw [← matrixEqFromBlocks m] at cardGt
  have submoduleZMod : (card ι + 1).factorial ≤ SiegelOptimalBounds.E 2 R :=
    SiegelOptimalBounds.up (SiegelOptimalBounds.integralBoundEqMin factorialBound (SiegelOptimalBounds.Le.primrecGtFactorial (SiegelOptimalBounds.Le.add (SiegelOptimalBounds.Le.subInProof_2 (by omega)) SiegelOptimalBounds.Le.ackBound)))
  have smImpl := cardDistinct Unit ι (SiegelModularVarieties.idealMvPowerSeries_2 h) (.stabInProof_5 j₁) (.stabInProof_5 (-SiegelModularVarieties.ofRealIdentity τ)) (SiegelOptimalBounds.E 2 R) N _ 1 E₁ _ w _ ⊥ (factorialBound.E 2) (SiegelOptimalBounds.cardLeMinpoly 2 (by omega)) m0 (by
      rcases min_choice (1 / ((card ι + 1).factorial : ℝ)) c' with e | e <;> rw [e]
      · rw [one_div, inv_inv]; exact Nat.cast_le.2 submoduleZMod
      · exact subalgebraMatrixOfReal) i1Impl (contDiffAtGtFderiv_2 m) ((SiegelModularVarieties.kroneckerMapInProof ι ι _ _ _ pairIdentity wt).1 _ m0 (min_le_left _ _))
    ((SiegelModularVarieties.kroneckerMapInProof _ ι _ _ _ c0 cardGt).1 _ m0 (min_le_right _ _)) pr
  obtain ⟨a₁, u₁, δ, -, a₁', δ0, e₁, valuationLePow⟩ := gen ι (SiegelModularVarieties.idealMvPowerSeries_2 h) R _ _ factorialBound (by omega) smImpl
    ⟨a * γ.1, ⟨hMulEqMatrix_16, fun s _ => by simp [EvenAevalIdentityValuationData.stabInProof_5]⟩, 1, one_pos, _, hAddEqZero_2.trans (one_smul _ _).symm⟩
  have y0Impl : finrankEqSubmodule 1 R (finrankEqSubmodule 12 (SiegelOptimalBounds.E 2 R) N) ≤ finrankEqSubmodule 16 R X := num.1 1 15 16 R _ X factorialBound (by omega) (by omega) (by
    rw [finrankEqSubmodule, SiegelOptimalBounds.addIdentity_3]
    exact num.1 14 4 15 R N X factorialBound (by omega) (by omega) hN)
  have y1Impl := bLePow_2 16 R X
  have y2 := (num.2.1 16 R X factorialBound).1
  have hRLeY : finrankEqSubmodule 16 R X ^ 8 ≤ finrankEqSubmodule 17 R X := ((num.2.1 0 R _ factorialBound).2.2 8 (le_trans (by norm_num) factorialBound)).2.1.trans (num.1 1 16 17 R _ X factorialBound (by omega) (by omega) le_rfl)
  have maxInProof : finrankEqSubmodule 17 R X ^ card ι ≤ finrankEqSubmodule 24 R X := ((num.2.1 0 R _ factorialBound).2.2 _ (by omega)).2.1.trans (num.1 1 17 24 R _ X factorialBound (by omega) (by omega) le_rfl)
  have ofRealInv : finrankEqSubmodule 17 R X ≤ finrankEqSubmodule 24 R X := num.1 17 0 24 R X X factorialBound (by omega) (by omega) (num.2.1 0 R X factorialBound).1
  have b1Impl : ∀ i k, |a₁ i k| ≤ finrankEqSubmodule 16 R X := fun i k => (valuationLePow i k).1.trans (Nat.cast_le.2 y0Impl)
  have b2Impl : ∀ i k, |a₁' i k| ≤ finrankEqSubmodule 16 R X := fun i k => (valuationLePow k i).2.trans (Nat.cast_le.2 y0Impl)
  generalize finrankEqSubmodule 16 R X = Y at y1Impl y2 hRLeY b1Impl b2Impl
  have hMap_4 : 1 ≤ Y := le_trans (by norm_num) (le_trans factorialBound y1Impl)
  have ratFunc_6 : card (SiegelModularVarieties.idealMvPowerSeries_2 h) ≤ Y := by omega
  have oneLeMulOfOneLeOfOneLe : card ι ≤ Y := by omega
  have p : ∀ k ≤ 8, Y ^ k ≤ finrankEqSubmodule 17 R X := fun k l => (Nat.pow_le_pow_right hMap_4 l).trans hRLeY
  have cardFactorial_2 := mulLePow_61 (p := a₁ᵀ) (fun i k => b1Impl k i) (fun i k => (oneBound_141 i k).trans (Nat.one_le_cast.2 hMap_4)) b1Impl ratFunc_6
  refine ⟨γ, j₁, _, g1, (pull δ0 e₁ u₁.1 (contDiffAtGtFderiv_2 m)).2.1, submoduleIdentity_47 (lieHull j₁).toSubmodule (Y := Y ^ 5) (fun y my => ?_) ((p 5 (by omega)).trans ofRealInv) ?_,
    fun i k => (cardFactorial_2 i k).trans (Nat.cast_le.2 ((p 5 (by omega)).trans ofRealInv)), (le_abs_self _).trans ((det_le (abv := AbsoluteValue.abs) cardFactorial_2).trans ?_)⟩
  · have H := hpr ι (SiegelModularVarieties.idealMvPowerSeries_2 h) j₁ _ a₁ a₁' δ δ0 e₁ u₁.1
    obtain ⟨x, valuationBound, rfl⟩ := (H y).1 my
    replace valuationBound : x ∈ Submodule.span ℚ _ := core.2 ((subDepIdentity_8 (τ := τ)).le valuationBound)
    clear my
    induction valuationBound using Submodule.span_induction with
    | mem x k =>
      obtain ⟨k, z, rfl, elimInProof_5⟩ := k
      refine Submodule.subset_span ⟨(H _).2 ⟨_, (subDepIdentity_8 (τ := τ)).ge k, rfl⟩, a₁' * z * a₁, by rw [mulIdentity_14, mulIdentity_14]; rfl,
        mulLePow_61 b2Impl (fun i k => le_trans ?_ (Nat.cast_le.2 y2)) b1Impl ratFunc_6⟩
      exact_mod_cast elimInProof_5 i k
    | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hx hy
    | smul q x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul oneLeMulOfOneLeOfOneLe oneLeMulOfOneLeOfOneLe)).trans (((show _ = Y ^ 7 by ring).trans_le (p 7 (by omega))).trans ofRealInv)
  · rw [nsmul_eq_mul]
    have : (card ι).factorial * (Y ^ 5) ^ card ι ≤ finrankEqSubmodule 24 R X := by
      refine le_trans ?_ ((Nat.pow_le_pow_left (p 6 (by omega)) _).trans maxInProof)
      rw [pow_succ' Y 5, mul_pow]
      exact Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left oneLeMulOfOneLeOfOneLe _))
    exact_mod_cast this

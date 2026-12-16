module
public import P.EffectiveVojtaInequality.RestrictionOfScalars.NumberFieldPolynomialCondition

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField

namespace AbsAbsCoeffRenameEqZeroTheory

theorem valueEqZero_439 : intLogHeight 0 = 0 := by simp [intLogHeight]

theorem arithmeticBound (x y : ℤ) : intLogHeight (x * y) ≤ intLogHeight x + intLogHeight y := by
  unfold intLogHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem unfoldLogLeLogLe_2 {x y : ℤ} (h : |x| ≤ |y|) : intLogHeight x ≤ intLogHeight y := by
  unfold intLogHeight
  refine Real.log_le_log (by positivity) (max_le_max le_rfl ?_)
  exact_mod_cast h

theorem unfoldCastAbsEq (x : ℤ) : intLogHeight |x| = intLogHeight x := by
  unfold intLogHeight
  rw [Int.cast_abs, abs_abs]

theorem powLeMul_5 (x : ℤ) (n : ℕ) : intLogHeight (x ^ n) ≤ n * intLogHeight x := by
  induction n with
  | zero => simp [intLogHeight]
  | succ n ih =>
    rw [pow_succ]
    have := arithmeticBound (x ^ n) x
    push_cast
    linarith

theorem mulIdentity_559 (b : Prop) [Decidable b] (r : ℤ) : intLogHeight ((if b then 1 else -1) * r) = intLogHeight r := by
  split_ifs
  · rw [one_mul]
  · unfold intLogHeight
    rw [neg_one_mul, Int.cast_neg, abs_neg]

theorem oneLePrimitiveElementConstant (k : ℕ) : 1 ≤ primitiveElementConstant k := Nat.succ_le_of_lt (by unfold primitiveElementConstant; positivity)

theorem primitiveElementConstantBound_3 {d k : ℕ} (h : d ≤ k) : primitiveElementConstant d ≤ primitiveElementConstant k := by
  unfold primitiveElementConstant
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem normFormConstantBound {d k : ℕ} (h : d ≤ k) : normFormConstant d ≤ normFormConstant k := by
  unfold normFormConstant
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem unfoldMulLeMulLeftLe {d k : ℕ} (h : d ≤ k) : kappa1 d k ≤ kappa1 k k := by
  unfold kappa1
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem primitiveElementConstantLeBlock (k : ℕ) : 32 * (k + 1) ^ 2 * primitiveElementConstant k ≤ blockSize k := by
  unfold blockSize
  exact Nat.mul_le_mul_left _ (by omega)

theorem primitiveElementConstantLeBlock_2 (k : ℕ) : kappa1 k k + primitiveElementConstant k ≤ blockSize k := by
  unfold blockSize
  have h1 : 1 ≤ 32 * (k + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  calc kappa1 k k + primitiveElementConstant k ≤ 1 * (kappa1 k k + normFormConstant k + primitiveElementConstant k) := by omega
    _ ≤ 32 * (k + 1) ^ 2 * (kappa1 k k + normFormConstant k + primitiveElementConstant k) := Nat.mul_le_mul_right _ h1

theorem normFormConstantLeBlockSize (k : ℕ) : normFormConstant k ≤ blockSize k := by
  unfold blockSize
  have h1 : 1 ≤ 32 * (k + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  calc normFormConstant k ≤ 1 * (kappa1 k k + normFormConstant k + primitiveElementConstant k) := by omega
    _ ≤ 32 * (k + 1) ^ 2 * (kappa1 k k + normFormConstant k + primitiveElementConstant k)    := Nat.mul_le_mul_right _ h1

theorem primitiveElementConstantLeBlock_3 {d k : ℕ} (hdk : d ≤ k) (hk : 1 ≤ k) :
    20 * k ^ 2 * primitiveElementConstant d ≤ blockSize k ∧ kappa1 d k + 1 ≤ blockSize k ∧ normFormConstant d ≤ blockSize k ∧ 20 * d * primitiveElementConstant d ≤ blockSize k ∧
      2 * k + 2 ≤ blockSize k ∧ primitiveElementConstant d ≤ blockSize k := by
  have b := primitiveElementConstantLeBlock k
  have c1 := primitiveElementConstantBound_3 hdk
  have t1 := oneLePrimitiveElementConstant k
  have kkImpl : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have e1 : 20 * k ^ 2 * primitiveElementConstant d ≤ 32 * (k + 1) ^ 2 * primitiveElementConstant k :=
    Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by omega) 2)) c1
  refine ⟨e1.trans b, ?_, (normFormConstantBound hdk).trans (normFormConstantLeBlockSize k), ?_, ?_, ?_⟩
  · have := unfoldMulLeMulLeftLe (k := k) hdk
    have := primitiveElementConstantLeBlock_2 k
    omega
  · exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20 (hdk.trans kkImpl))) (e1.trans b)
  · have e2 : 32 * (k + 1) ^ 2 * 1 ≤ 32 * (k + 1) ^ 2 * primitiveElementConstant k := Nat.mul_le_mul_left _ t1
    have e3Impl : 2 * k + 2 ≤ 32 * (k + 1) ^ 2 := by nlinarith
    omega
  · have : primitiveElementConstant d ≤ 20 * k ^ 2 * primitiveElementConstant d := Nat.le_mul_of_pos_left _ (by positivity)
    exact this.trans (e1.trans b)

theorem castRingHomEqEval {σ R : Type} [CommRing R] (g : σ → ℤ) (P : MvPolynomial σ ℤ) :
    ((eval g P : ℤ) : R) = eval (fun s => (g s : R)) (map (Int.castRingHom R) P) := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem evalIdentity_147 {σ τ R : Type} [CommRing R] (g : τ → R) (h : σ → MvPolynomial τ R)
    (P : MvPolynomial σ R) : eval g (aeval h P) = eval (fun l => eval g (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem evalDistinctEqEval_2 {σ R : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) (x : σ → R)
    (hP : P.totalDegree ≤ e) : eval (fun l => Δ * x l) (evalDistinct_2 Δ e P) = Δ ^ e * eval x P := by
  unfold evalDistinct_2
  rw [map_sum, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_monomial]
  have hdegImpl : ∑ i ∈ m.support, m i ≤ e := (le_totalDegree hm).trans hP
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : Δ ^ e = Δ ^ (e - ∑ i ∈ m.support, m i) * Δ ^ (∑ i ∈ m.support, m i) := by
    rw [← pow_add, Nat.sub_add_cancel hdegImpl]
  rw [this]
  ring

theorem normEqFinrank_3 {F : Type} [Field F] [NumberField F] (Δ : ℤ) :
    Algebra.norm ℤ ((Δ : 𝓞 F)) = Δ ^ Module.finrank ℚ F := by
  have h1 := Algebra.coe_norm_int ((Δ : 𝓞 F))
  have h2 : (((Δ : 𝓞 F)) : F) = algebraMap ℚ F (Δ : ℚ) := by simp
  rw [h2, Algebra.norm_algebraMap] at h1
  exact_mod_cast h1

end AbsAbsCoeffRenameEqZeroTheory

open AbsAbsCoeffRenameEqZeroTheory in
theorem pairIdentity_10 : NumberFieldPolynomialCondition_19 := by
  intro F _ _ d ι κ _ _ _ n s k J₀ Q θ f Δ co Nf ρ' J z ρ u g τ γ M
    hT _ _ hdk hn0Impl hnk _ hTotalDegreeLeD succLeOfLt hEvalEqNorm normInProof_3 succLeOfLt_3 succLeOfLt_2 hC hJ₀ hJImpl hz hρ hst hM hMJ
  have hk : 1 ≤ k := by omega
  obtain ⟨f1, f2, f3Impl, f4, f5, pairIdentity_2⟩ := primitiveElementConstantLeBlock_3 hdk hk
  have hD : 1 ≤ logDiscr_7 F := oneLeLogDiscr F
  have hD0 : 0 ≤ logDiscr_7 F := by linarith only [hD]
  have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hS1 : (1 : ℝ) ≤ (blockSize k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (blockSizePos k)
  have hWdef : (((Q + 1) * blockSize k : ℕ) : ℝ) = ((Q : ℝ) + 1) * (blockSize k : ℝ) := by push_cast; ring
  have hAevalGtElim : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hWD : (((Q + 1) * blockSize k : ℕ) : ℝ) * logDiscr_7 F ≤ J := hJImpl
  have numInProof_5 : (blockSize k : ℝ) * logDiscr_7 F ≤ J := by
    have : (blockSize k : ℝ) ≤ (((Q + 1) * blockSize k : ℕ) : ℝ) := by
      rw [hWdef]
      exact le_mul_of_one_le_left (by linarith only [hS1]) (by linarith only [hAevalGtElim])
    exact (mul_le_mul_of_nonneg_right this hD0).trans hWD
  have hJ0Impl : 0 < J := by nlinarith only [numInProof_5, hS1, hD]
  have hA : ∀ c : ℕ, c ≤ blockSize k → (c : ℝ) * logDiscr_7 F ≤ J := fun c hc =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hD0).trans numInProof_5
  have hQ : ∀ y : ℝ, y ≤ (blockSize k : ℝ) * logDiscr_7 F → (Q : ℝ) * y ≤ J := by
    intro y hy
    have h1 : (Q : ℝ) * y ≤ Q * ((blockSize k : ℝ) * logDiscr_7 F) := mul_le_mul_of_nonneg_left hy hAevalGtElim
    have h2 : 0 ≤ (blockSize k : ℝ) * logDiscr_7 F := mul_nonneg (by positivity) hD0
    rw [hWdef] at hWD
    linarith only [h1, h2, hWD]
  generalize hTotalDegreeLeG : (((Q + 1) * blockSize k : ℕ) : ℝ) = W at hWdef hWD succLeOfLt_3
  have aevalDerivative_7 : arithmeticInProof_66 k * J = J / (20 * (k : ℝ) ^ 2) := by unfold arithmeticInProof_66; ring
  have hByIdentity_381 : arithmeticInProof_66 k ≤ 1 / 20 := by
    unfold arithmeticInProof_66
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hValueEqZero_15]
  have hUnfoldIdentity_24 : 0 ≤ arithmeticInProof_66 k := by unfold arithmeticInProof_66; positivity
  have hzC : ∀ q : ι × Fin d, intLogHeight (co (z q.1) q.2) ≤ (τ q.1 + arithmeticInProof_66 k) * J ∧ τ q.1 + arithmeticInProof_66 k ≤ 1 / 4 := by
    intro q
    have h1 := hT.hLogBound_22 (z q.1) q.2
    have h2 := (hz q.1).1
    have h3 : (primitiveElementConstant d : ℝ) * logDiscr_7 F ≤ arithmeticInProof_66 k * J := by
      rw [aevalDerivative_7, le_div_iff₀ (by positivity)]
      have := hA _ f1
      push_cast at this
      linarith only [this]
    exact ⟨by linarith only [h1, h2, h3], by linarith only [(hz q.1).2, hByIdentity_381]⟩
  have algebraMapInProof_170 : ∀ q : κ × Fin d, CharZeroCondition (blockSize k) Q J (ρ' q) := by
    intro q
    refine ⟨(normInProof_3 q).trans (by omega), fun m => ?_⟩
    have h1 := succLeOfLt_3 q m
    have hWpos : 0 < W := by rw [hWdef]; exact mul_pos (by positivity) (by linarith only [hS1])
    have hx0 : 0 ≤ J / W := div_nonneg hJ0Impl.le hWpos.le
    have hxW : W * (J / W) = J := mul_div_cancel₀ J hWpos.ne'
    have hDx : logDiscr_7 F ≤ J / W := by rw [le_div_iff₀ hWpos]; linarith only [hWD]
    have c2 : (1 : ℝ) + kappa1 d k ≤ blockSize k := by exact_mod_cast (by omega : 1 + kappa1 d k ≤ blockSize k)
    have h2 : (kappa1 d k : ℝ) * logDiscr_7 F ≤ kappa1 d k * (J / W) :=
      mul_le_mul_of_nonneg_left hDx (Nat.cast_nonneg _)
    have h3 : ((1 : ℝ) + kappa1 d k) * (J / W) ≤ blockSize k * (J / W) := mul_le_mul_of_nonneg_right c2 hx0
    have h4 : intLogHeight ((ρ' q).coeff m) ≤ blockSize k * (J / W) := by linarith only [h1, h2, h3]
    have h5 : (Q : ℝ) * intLogHeight ((ρ' q).coeff m) ≤ Q * (blockSize k * (J / W)) := mul_le_mul_of_nonneg_left h4 hAevalGtElim
    have hBlockSizeEqHWdef : ((Q : ℝ) + 1) * blockSize k * (J / W) = J := by rw [← hWdef]; exact hxW
    have h6Impl : 0 ≤ (blockSize k : ℝ) * (J / W) := mul_nonneg (Nat.cast_nonneg _) hx0
    linarith only [h5, hBlockSizeEqHWdef, h6Impl]
  have hzeroImpl : ∀ q : κ × Fin d, eval (fun q : ι × Fin d => co (z q.1) q.2) (ρ' q) = 0 := by
    rintro ⟨i, b⟩
    have H := congrArg (eval (fun q : ι × Fin d => ((co (z q.1) q.2 : ℤ) : 𝓞 F))) (succLeOfLt_2 i)
    rw [evalIdentity_147] at H
    have hl : (fun l : ι => eval (fun q : ι × Fin d => ((co (z q.1) q.2 : ℤ) : 𝓞 F))
        (∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))) = fun l => (Δ : 𝓞 F) * z l := by
      funext l
      rw [hT.coord (z l), map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, eval_C, eval_X, zsmul_eq_mul]
      exact mul_comm _ _
    rw [hl, evalDistinctEqEval_2 _ _ _ _ (by have := (hρ i).1; omega), (hρ i).2.2, mul_zero, map_sum] at H
    have H' : ∑ c : Fin d, (eval (fun q : ι × Fin d => co (z q.1) q.2) (ρ' (i, c))) • θ ^ (c : ℕ) = 0 := by
      refine Eq.trans ?_ H
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, eval_C, zsmul_eq_mul, castRingHomEqEval]
      exact mul_comm _ _
    exact Fintype.linearIndependent_iff.1 hT.indep _ H' b
  have hnorm : ∀ x : 𝓞 F, eval (co x) Nf = Δ ^ d * Algebra.norm ℤ x := by
    intro x
    rw [hEvalEqNorm, ← hT.coord x, map_mul, normEqFinrank_3, hT.rank]
  have hUMemO : ∀ j, eval (fun q : ι × Fin d => co (z q.1) q.2) (mvPolynomialInProof_367 co Nf z u j) =
      |Δ ^ d * Algebra.norm ℤ (z (u j))| := by
    intro j
    unfold mvPolynomialInProof_367
    rw [map_mul, eval_C, eval_rename]
    have : (fun q : ι × Fin d => co (z q.1) q.2) ∘ (fun a => (u j, a)) = co (z (u j)) := by
      funext a
      rfl
    rw [this, hnorm]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]
      ring
  have hCardBoundEqBy : ∀ j < s, (∀ _f : Unit, CharZeroCondition (blockSize k) Q J (mvPolynomialInProof_367 co Nf z u j) ∧ g j ≤ blockSize k ∧
        0 < eval (fun q : ι × Fin d => co (z q.1) q.2) (mvPolynomialInProof_367 co Nf z u j) ∧
        intLogHeight (eval (fun q : ι × Fin d => co (z q.1) q.2) (mvPolynomialInProof_367 co Nf z u j)) ≤ J / 4) ∧
      Pairwise (fun _f _f' : Unit => IsCoprime (eval (fun q : ι × Fin d => co (z q.1) q.2) (mvPolynomialInProof_367 co Nf z u j))
        (eval (fun q : ι × Fin d => co (z q.1) q.2) (mvPolynomialInProof_367 co Nf z u j))) ∧
      0 ≤ γ j + arithmeticInProof_66 k * k ∧
      γ j + arithmeticInProof_66 k * k + 1 / (blockSize k : ℝ) ≤ ∑ _f : Unit, (g j : ℝ) *
        (intLogHeight (eval (fun q : ι × Fin d => co (z q.1) q.2) (mvPolynomialInProof_367 co Nf z u j)) / J) := by
    intro j hj
    obtain ⟨hgk, hNLeJ, hValueNonneg_24, hMatrixBound⟩ := hst j hj
    have inlInr : Algebra.norm ℤ (z (u j)) ≠ 0 := by
      intro h0
      rw [h0, valueEqZero_439, zero_div, mul_zero] at hMatrixBound
      have : (0 : ℝ) < 1 / k := by positivity
      linarith only [hMatrixBound, hValueNonneg_24, this]
    have hv0Impl : Δ ^ d * Algebra.norm ℤ (z (u j)) ≠ 0 := mul_ne_zero (pow_ne_zero _ hT.ne) inlInr
    have hlowImpl : intLogHeight (Algebra.norm ℤ (z (u j))) ≤ intLogHeight (Δ ^ d * Algebra.norm ℤ (z (u j))) := by
      apply unfoldLogLeLogLe_2
      rw [abs_mul, abs_pow]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (Int.one_le_abs hT.ne))
    have hupImpl : intLogHeight (Δ ^ d * Algebra.norm ℤ (z (u j))) ≤ J / 4 := by
      have e1 := arithmeticBound (Δ ^ d) (Algebra.norm ℤ (z (u j)))
      have e2 := powLeMul_5 Δ d
      have e3Impl : (d : ℝ) * intLogHeight Δ ≤ d * (primitiveElementConstant d * logDiscr_7 F) :=
        mul_le_mul_of_nonneg_left hT.hPrimitiveElementConstantBound (Nat.cast_nonneg _)
      have e4 := hA _ f4
      push_cast at e4
      linarith only [e1, e2, e3Impl, e4, hNLeJ]
    refine ⟨fun _ => ⟨⟨?_, fun m => ?_⟩, by omega, ?_, ?_⟩, fun a b h => (h (Subsingleton.elim a b)).elim,
      add_nonneg hValueNonneg_24 (mul_nonneg hUnfoldIdentity_24 (Nat.cast_nonneg _)), ?_⟩
    · unfold mvPolynomialInProof_367
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_rename_le _ _).trans (by omega)
    · apply hQ
      unfold mvPolynomialInProof_367
      rw [coeff_C_mul, mulIdentity_559]
      have hinj : Function.Injective (fun a : Fin d => (u j, a)) := fun a b h => congrArg Prod.snd h
      have hb : intLogHeight ((rename (fun a : Fin d => (u j, a)) Nf).coeff m) ≤ normFormConstant d * logDiscr_7 F := by
        by_cases h : ∃ b : Fin d →₀ ℕ, b.mapDomain (fun a : Fin d => (u j, a)) = m
        · obtain ⟨b, rfl⟩ := h
          rw [coeff_rename_mapDomain _ hinj]
          exact succLeOfLt b
        · rw [coeff_rename_eq_zero _ Nf m (fun b hb => (h ⟨b, hb⟩).elim), valueEqZero_439]
          exact mul_nonneg (Nat.cast_nonneg _) hD0
      have : (normFormConstant d : ℝ) ≤ blockSize k := by exact_mod_cast f3Impl
      exact hb.trans (mul_le_mul_of_nonneg_right this hD0)
    · rw [hUMemO]
      exact abs_pos.mpr hv0Impl
    · rw [hUMemO, unfoldCastAbsEq]
      exact hupImpl
    · rw [Fintype.sum_unique, hUMemO, unfoldCastAbsEq]
      have hk0Impl : (k : ℝ) ≠ 0 := by positivity
      have e1 : arithmeticInProof_66 k * k = 1 / 20 * (1 / k) := by
        unfold arithmeticInProof_66
        field_simp
      have hAddLePmin : (2 * k : ℝ) ≤ blockSize k := by exact_mod_cast (by omega : 2 * k ≤ blockSize k)
      have e2 : 1 / (blockSize k : ℝ) ≤ 1 / (2 * k) := one_div_le_one_div_of_le (by positivity) hAddLePmin
      have e3Impl : 1 / (2 * (k : ℝ)) = 1 / 2 * (1 / k) := by ring
      have hmono : (g j : ℝ) * (intLogHeight (Algebra.norm ℤ (z (u j))) / J) ≤
          (g j : ℝ) * (intLogHeight (Δ ^ d * Algebra.norm ℤ (z (u j))) / J) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlowImpl hJ0Impl.le) (Nat.cast_nonneg _)
      have hk1Impl : (0 : ℝ) < 1 / k := by positivity
      linarith only [hMatrixBound, e1, e2, e3Impl, hmono, hk1Impl]
  have hMC : intLogHeight (M * Δ) ≤ (blockSize k : ℝ) * J := by
    have e1 := arithmeticBound M Δ
    have e2 := hT.hPrimitiveElementConstantBound
    have e3Impl := hA _ pairIdentity_2
    have e4 : ((k : ℝ) + 1) * J ≤ blockSize k * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ blockSize k)) hJ0Impl.le
    linarith only [e1, e2, e3Impl, e4, hMJ]
  obtain ⟨p, hp, hPDvdM, hpk, hvImpl⟩ := hC J (fun q => co (z q.1) q.2) ρ' (fun j _ => mvPolynomialInProof_367 co Nf z u j)
    (fun j _ => g j) (fun q => τ q.1 + arithmeticInProof_66 k) (fun j => γ j + arithmeticInProof_66 k * k) (M * Δ) hJ₀ hzC
    (fun q => ⟨algebraMapInProof_170 q, hzeroImpl q⟩) hCardBoundEqBy (mul_ne_zero hM hT.ne) hMC
  exact ⟨p, hp, hPDvdM, hpk, fun G hG => hvImpl G hG⟩

end Arithmetic

import P.SiegelThetaBounds.IntegralClosureBounds.MvPolynomialCardCondition
import P.SiegelModularVarieties.LieNormalizers.BinaryPolynomial
import P.SiegelThetaBounds.IntegralClosureBounds.WithReducibleRepeat

set_option autoImplicit false

noncomputable section
namespace HMFractAddFloorTheory
open NumberField Module

def oneInProof (G : ℕ → ℕ) : IsLeftHeightTheory.One.NormedFieldValuationMaxPadicAlgCl := fun n F _ _ =>
  ((G n * (3 * (G n).factorial) : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| + finrank ℚ F * finrank ℚ F)

theorem logNonneg_68 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

section
open Arithmetic Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps

theorem finrankLeFactorial (B : ℕ) (F : Type) [Field F] [NumberField F] : finrank ℚ F * sizeMvPolynomial B F ≤
    ((B * (3 * B.factorial) : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| + finrank ℚ F * finrank ℚ F) := by
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have d0 : (0 : ℝ) < finrank ℚ F := by linarith
  have f1 : (1 : ℝ) ≤ B.factorial := Nat.one_le_cast.2 B.factorial_pos
  have h0 := Real.pow_div_factorial_le_exp _ (add_nonneg zero_le_one (Real.log_nonneg d1)) B
  rw [div_le_iff₀ (by linarith), Real.exp_add, Real.exp_log d0] at h0
  have h1 := mul_le_mul_of_nonneg_right (h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]) d0.le) (by linarith))) d0.le
  have h2 := mul_le_mul_of_nonneg_right f1 (logNonneg_68 F)
  have h3 : finrank ℚ F * cfInProof F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ d0.ne'
  rw [sizeMvPolynomial, mul_left_comm, Nat.cast_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  push_cast
  linarith [logNonneg_68 F]

theorem oneInProof_6 {G : ℕ → ℕ} (h : ExplicitInequalitiesImpl.MvPolynomialCardCondition_3 G) : IsLeftHeightTheory.One.MvPolynomialCardCondition_52 G (oneInProof G) :=
  fun n σ ν B _ _ _ _ _ _ β ρ h1 h2 F _ _ x v k1Impl k2Impl k3 k4 => (h n σ ν B β ρ h1 h2 F x v ⟨k1Impl, k2Impl, k3, k4⟩).imp_right
    fun e => e.trans (add_le_add le_rfl (finrankLeFactorial _ F))

end

open SiegelModularVarieties SiegelModularVarieties.N OptimalSubvarieties OptimalSubvarieties.ThetaGaloisOrbits

def constantSizeCImpl (G : ℕ → ℕ) (g M : ℕ) : ℕ :=
  finiteDimensionalLeDegree G g * (QExpansionSystems.systemInProof_2 (ExplicitAbelianVarieties.factorialInProof_20 g M (4 * (g + 1).factorial)) + 1) +
    ∑ n ∈ Finset.range (finiteDimensionalLeDegree G g), G n * (3 * (G n).factorial)

open ExplicitAbelianVarieties in
theorem heightLeConstantSizeC {G : ℕ → ℕ} (h : IsLeftHeightTheory.One.MvPolynomialCardCondition_52 G (oneInProof G)) {g M : ℕ} (M0 : M ≠ 0) (hM : factorialBound_15 G g ∣ M)
    (k : snocLast) [NumberField k] (z : MatrixRootIntermediateFieldData g M k) :
    Height.logHeight z.y / finrank ℚ k ≤ constantSizeCImpl G g M * (logDiscr_2 k + finrank ℚ k) := by
  have inlInr_2 : factorialInProof g ≠ 0 := by unfold factorialInProof; positivity
  have AlgebraicNumbersIsCMCondition_2 : 4 ∣ factorialInProof g := Dvd.dvd.mul_right (pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)) _
  have analyticAtInProof := logNonneg_68 k
  have d1 : (1 : ℝ) ≤ finrank ℚ k := Nat.one_le_cast.2 finrank_pos
  have := logHeightLeBound h leftNeZeroOfMulRightNeZeroOfMul rootInfinitePlace keyEval
    (leAddLeftFree leftNeZeroOfMulRightNeZeroOfMul rootInfinitePlace keyEval) (even_iff_two_dvd.2 (dvd_trans (by norm_num) AlgebraicNumbersIsCMCondition_2))
    ((factorialMatrix g).mulNeZeroProdNeZeroIff addCommInProof reflTail inlInr_2) M0 hM
    ((factorialMatrix g).factorialInProof_78 addCommInProof reflTail neIffEvenTwo matrixCondition_15 keyElim (by positivity) M0 AlgebraicNumbersIsCMCondition_2
      ((dvd_mul_right _ _).trans hM)) k (fun m => by unfold oneInProof; positivity) z
  rw [div_le_iff₀ (by linarith), mul_assoc, add_mul, logDiscr_2, div_mul_cancel₀ _ (by linarith), constantSizeCImpl, Nat.cast_add, add_mul,
    Nat.cast_sum, Finset.sum_mul]
  refine this.trans (add_le_add ?_ le_rfl)
  rw [← finiteDimensionalLeDegree]
  push_cast
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

def NumberFieldMvPolynomialCondition_152 (g M C : ℕ) : Prop := ∀ τ ∈ pNeEval g, ∀ (k : snocLast) [NumberField k] (y : toLexInProof g M × toLexInProof g M → k),
  ThetaGaloisOrbits.mvPolynomialInProof_7 M ∈ k → (∀ c, (y c : ℂ) = spanBound M τ c.1 / spanBound M τ c.2) → ht y ≤ C * (logDiscr_2 k + finrank ℚ k)

open SiegelModularVarieties.SchemeSettingImpl Arithmetic.AbelianHeights Complex in
theorem cardInProof_116 (h0 : submoduleField) {g M C : ℕ} (hM : 0 < M) (h : ∀ (k : snocLast) [NumberField k] (z : ExplicitAbelianVarieties.MatrixRootIntermediateFieldData g M k),
    Height.logHeight z.y / finrank ℚ k ≤ C * (logDiscr_2 k + finrank ℚ k)) : NumberFieldMvPolynomialCondition_152 g M (Fintype.card (toLexInProof g M) ^ 2 * C) := by
  haveI : NeZero M := ⟨hM.ne'⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  intro τ hτ k _ Y hζ hY
  have analyticAtInProof : 0 ≤ logDiscr_2 k := div_nonneg (logNonneg_68 k) (Nat.cast_nonneg _)
  rw [Nat.cast_mul, Nat.cast_pow]
  by_cases n0 : spanBound M τ = 0
  · have : Y = 0 := _root_.funext fun c => Subtype.ext (by simp [hY, n0])
    rw [this, ht]
    simp only [Pi.zero_apply, Height.logHeight₁_zero, Finset.sum_const_zero, zero_div]
    positivity
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 n0
  have hc₀ : spanBound M τ c₀ ≠ 0 := hc₀
  let y : toLexInProof g M → k := fun c => Y (c, c₀)
  choose n hn using fun i => spanBoundEqIntermediateField (M := M) hτ.1 i
  let ζ : k := ⟨_, hζ⟩
  have hζ1 : ζ ^ (8 * M ^ 2) = 1 := by
    refine Subtype.ext ?_
    show ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1
    rw [← zpow_natCast, ← powEqMul_4]
    refine Eq.trans ?_ (mulEqPow 1)
    congr 1
    push_cast; field_simp
  have hb := h k ⟨τ, algebraMap k ℂ, fun c => y (subMemSubmodule.symm c) / ζ ^ n (subMemSubmodule.symm c), hτ, ⟨ζ ^ 4, by
      show ex (1 / (8 * M ^ 2)) ^ 4 = _
      rw [ex, ThetaCharacteristics.K.ex, ← exp_nat_mul]
      congr 1
      push_cast; field_simp; ring⟩, spanBound M τ c₀, hc₀, _root_.funext fun c => by
      obtain ⟨i, rfl⟩ := subMemSubmodule.surjective c
      have h1 : algebraMap k ℂ (y i) = spanBound M τ i / spanBound M τ c₀ := hY (i, c₀)
      have h2 : algebraMap k ℂ ζ = ex (1 / (8 * M ^ 2)) := rfl
      have h3 := valueNeZero (1 / (8 * M ^ 2))
      simp only [Pi.smul_apply, Function.comp_apply, Equiv.symm_apply_apply, map_div₀, map_pow, h1, h2,
        smul_eq_mul]
      rw [hn i]
      generalize ex (1 / (8 * M ^ 2)) = w at h3 ⊢
      field_simp⟩
  have he : Height.logHeight (fun c : CharZeroDerivationRankGermData g M => y (subMemSubmodule.symm c) / ζ ^ n (subMemSubmodule.symm c)) =
      Height.logHeight y := by
    rw [← Height.logHeight_comp_equiv (subMemSubmodule (g := g) (M := M)).symm y]
    refine ExplicitAbelianVarieties.logHeightIdentity_2 fun v c => ?_
    have hvImpl : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (by positivity : 8 * M ^ 2 ≠ 0)).1
      (by rw [← map_pow, hζ1, map_one])
    rw [map_div₀, map_pow, hvImpl, one_pow, div_one]
    rfl
  have e : sInfAlg (spanBound M τ) = Height.logHeight y / Module.finrank ℚ k := ((h0.1 _ _).1 _ ⟨k, inferInstance, y, _, hc₀,
    fun c => by simpa [hc₀] using (hY (c₀, c₀)).symm.trans (congrArg Subtype.val (congrFun c c₀)),
    fun i => by rw [show (y i : ℂ) = _ from hY (i, c₀), mul_div_cancel₀ _ hc₀],
    (div_mul_cancel₀ _ (Nat.cast_pos.2 Module.finrank_pos).ne').symm⟩).1
  rw [mul_assoc]
  refine ((h0.1 _ _).2.2.2 k Y n0 hY).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [e, ← he]
  exact hb

theorem NumberFieldMvPolynomialCondition_152.mono {g M C C' : ℕ} (h : NumberFieldMvPolynomialCondition_152 g M C) (l : C ≤ C') : NumberFieldMvPolynomialCondition_152 g M C' := fun τ hτ k _ y h1 h2 =>
  (h τ hτ k y h1 h2).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l)
    (add_nonneg (div_nonneg (logNonneg_68 k) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))

open SiegelOptimalBounds SiegelOptimalBounds.G in
theorem cardBound_265 {c R g M : ℕ} {G : ℕ → ℕ} (h : subgroupInProof c G) (hR : ContainsSpecialLinearImpl R) (hg : g ≤ R) (hM : M ≤ R) (hc : c ≤ E 1 R) :
    Fintype.card (toLexInProof g M) ^ 2 * constantSizeCImpl G g M ≤ E 7 R := by
  have h0 := factorialBoundPolynomialIdentityLe h hR hg hc
  have h1 : ∑ n ∈ Finset.range (finiteDimensionalLeDegree G g), G n * (3 * (G n).factorial) ≤ E 6 R := up (polynomialIdentity_2 (k := 4) hR (Le.mprInProof
    (Le.subInProof_2 (by rw [Finset.card_range]; exact up h0)) fun n hn => by
      have := h.up hR ((Finset.mem_range.1 hn).le.trans h0) (up hc)
      repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial | apply Le.max | apply Le.intermediateFieldGt | apply lamDivLeSelf) | exact Le.ackBound))
  have h2 : finiteDimensionalLeDegree G g * (QExpansionSystems.systemInProof_2 (ExplicitAbelianVarieties.factorialInProof_20 g M (4 * (g + 1).factorial)) + 1) ≤ E 6 R :=
    (Nat.le_add_right _ _).trans (rangePolynomialIdentityLe h hR hg hM hc).1
  have h3 := cardLeMinpoly 6 hg
  have h4 := cardLeMinpoly 6 hM
  refine polynomialIdentity_2 (k := 6) hR ?_
  rw [constantSizeCImpl, Fintype.card_fun, Fintype.card_fin, Fintype.card_sum, Fintype.card_fin]
  repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial | apply Le.max | apply Le.intermediateFieldGt | apply lamDivLeSelf) | exact Le.ackBound

open SiegelOptimalBounds SiegelOptimalBounds.G in
theorem cardNe (h0 : submoduleField) {R g M : ℕ} (hR : ContainsSpecialLinearImpl R) (hg : g ≤ R) (hM : 0 < M) (hR' : M ≤ R) (hd : factorialBound_15 PosDefIsUnitTheory.size g ∣ M) :
    NumberFieldMvPolynomialCondition_152 g M (E 7 R) :=
  (cardInProof_116 h0 hM (heightLeConstantSizeC (oneInProof_6 PosDefIsUnitTheory.explicitInequalitiesSize) hM.ne' hd)).mono (cardBound_265 subgroupSize hR hg hR' (subalgebraBound hR))

end HMFractAddFloorTheory

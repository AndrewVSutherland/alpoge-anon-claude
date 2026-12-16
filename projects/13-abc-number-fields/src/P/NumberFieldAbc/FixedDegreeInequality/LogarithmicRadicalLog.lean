import P.NumberFieldAbc.FixedDegreeInequality.First
import P.NumberFieldAbc.FixedDegreeInequality.FinsuppLeCard
import P.NumberFieldAbc.FixedDegreeInequality.FactorialConditionCondition
import P.NumberFieldAbc.FixedDegreeInequality.MvPolynomial
import P.NumberFieldAbc.FixedDegreeInequality.KindFactorialLe
import P.NumberFieldAbc.FixedDegreeInequality.Matrix
import P.NumberFieldAbc.FixedDegreeInequality.NeZero
import P.NumberFieldAbc.FixedDegreeInequality.HbalancedSubmodule
import P.NumberFieldAbc.FixedDegreeInequality.NeZeroFinrank
import P.NumberFieldAbc.FixedDegreeInequality.InfinitePlaceFilter
import P.NumberFieldAbc.FixedDegreeInequality.HbalancedHmono
import P.NumberFieldAbc.FixedDegreeInequality.Index2

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.FixedDegree.CardConditionLenConditionCondition.primeAlgebraicNumbers
open AbcStatement (ht)

private theorem oneBound_167 {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    {K D W : ℕ} {x : ι → F} {J : ℝ} {u : Bool → F} {infinitePlaceInProof : InfinitePlace F → DepTauCardDepData ι}
    {κ₁ : FinitePlace F → DepTauCardDepData ι} {S : Finset (FinitePlace F)} (hx : ∀ l, x l ≠ 0)
    (hK : InfinitePlaceShiftConditionCondition K D W x J u infinitePlaceInProof κ₁ S) (v : InfinitePlace F) (l : ι) :
    (0 ≤ (infinitePlaceInProof v).e l → v (x l) ≤ 1) ∧ ((infinitePlaceInProof v).e l < 0 → 1 ≤ v (x l)) := by
  obtain ⟨-, -, -, hu, hb⟩ := hK.2.1 v
  have h₂ := (hb l).2
  exact oneBound_98 v.1 (hx l) (hK.1 true).1 hu (δ := 1) le_rfl (hb l).1
    (by rw [Nat.cast_one]; exact h₂)

private theorem oneBound_161 {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    {K D W : ℕ} {x : ι → F} {J : ℝ} {u : Bool → F} {infinitePlaceInProof : InfinitePlace F → DepTauCardDepData ι}
    {κ₁ : FinitePlace F → DepTauCardDepData ι} {S : Finset (FinitePlace F)} (hx : ∀ l, x l ≠ 0)
    (hK : InfinitePlaceShiftConditionCondition K D W x J u infinitePlaceInProof κ₁ S) (w : FinitePlace F) (l : ι) :
    (0 ≤ (κ₁ w).e l → w (x l) ≤ 1) ∧ ((κ₁ w).e l < 0 → 1 ≤ w (x l)) := by
  obtain ⟨-, -, -, hu, hb, -⟩ := hK.2.2.1 w
  have h₂ := (hb l).2
  by_cases h2 : (κ₁ w).kind = 2
  · simp only [h2, ↓reduceIte] at h₂
    exact oneBound_98 w.1 (hx l) (hK.1 false).1 hu (δ := 1) le_rfl (hb l).1
      (by rw [Nat.cast_one]; exact h₂)
  · simp only [h2, ↓reduceIte, add_zero] at h₂
    exact oneBound_98 w.1 (hx l) (hK.1 false).1 hu (δ := 0) zero_le_one (hb l).1
      (by rw [Nat.cast_zero, add_zero]; exact h₂)

private theorem heightEqFinrank_7 {F : Type} [Field F] [NumberField F] (y : F) :
    Height.logHeight₁ y = finrank ℚ F * ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [ht]
  field_simp

theorem infinitePlaceKey : NumberFieldInfinitePlaceCondition_7 := by
  intro F ι φ _ _ _ _ K D W x J u infinitePlaceInProof κ₁ S sh a b l₁ e t hx hK ha hb
  have key := powEqHeight (hx l₁) (fun f => 0 ≤ (sh f).e l₁) e t a b
    (fun v => by simpa [ha v, not_le] using oneBound_167 hx hK v l₁)
    (fun w => by simpa [hb w, not_le] using oneBound_161 hx hK w l₁)
  rw [key, heightEqFinrank_7]
  exact le_of_eq (by ring)

end Arithmetic.FixedDegree

end

namespace Arithmetic.FixedDegree

theorem hcardAevalElimEval : CardConditionLenConditionCondition :=
  hbalancedNeZero hcardAeval_2 infinitePlaceKind hmonoMatrix filterIdentity_11 powBoundValueNonneg
    (arithmeticFixedDegree_15 keyMatrix_2 notExistsNotLe mulNonnegCastNonneg keyFieldIdentity
        hbalancedHmono_2 neZeroUnfold
      neZeroInProof_8 hbalancedSubmodule elimEval bGtHbalanced hshapeHorder
      (fun _ => neZeroFinrank) (fun _ => infinit) hbalancedHmono infinitePlaceFilter finrankCondition_2
          infinitePlaceKey)

end Arithmetic.FixedDegree

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm modularFormCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps Arithmetic.RelativeForm Arithmetic.One
open AbcStatement (ht)

namespace AbcRelativeFixedDegreeCondition_2

theorem valueNonneg_2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem oneLeHeight {F γ : Type} [Field F] [NumberField F] [Fintype γ] (c : γ → F) : 1 ≤
    heightImpl c := by
  unfold heightImpl
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => valueNonneg_2 (c i)]

theorem boundedDegree {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem sizeBound_2 {σ : Type} {r : ℕ} {𝓛 : IsAlgClosedCharZeroCondition_2 σ r} {g g' : ℕ} (h : g ≤ g') (hL : 𝓛.CardNatAbsCondition g) :
    𝓛.CardNatAbsCondition g' :=
  ⟨hL.1.trans h, fun i => boundedDegree h (hL.2.1 i), fun i => boundedDegree h (hL.2.2 i)⟩

theorem xNeZeroTotalDegreeX_2 {F : Type} [Field F] [NumberField F] {s : ℕ} (t : Fin s → F) (i : Fin s)
    (ht0Impl : t i = 0)
    {g : ℕ} (hg : 1 ≤ g) {h : ℝ} (hh : 0 ≤ h) : MvPolynomialAevalCondition_2 g h t := by
  refine ⟨X i, X_ne_zero i, by rw [totalDegree_X]; exact hg, fun α => ?_, by simpa using ht0Impl⟩
  classical
  rw [coeff_X]
  split_ifs
  · simpa [ht, Height.logHeight₁_one] using hh
  · simpa [ht, Height.logHeight₁_zero] using hh

theorem subBound_2 {F ι : Type} [Field F] [NumberField F] (x : ι → F) (V : Matrix (Fin 1) ι F)
    {G X : ℝ} (hX : 0 ≤ X)
    (hG : FinitePlaceInfinitePlaceCondition x V G) (hfin : ∀ w, IdealAbsNormCondition w x (V 0))
    (hinf : ∀ (w : InfinitePlace F) l, w (V 0 l / x l) ≤ Real.exp X) : G ≤ X + 1 := by
  obtain ⟨S, o, o', -, hsum, hC⟩ := hG
  set N : ℕ := ⌈Real.exp X⌉₊ with hXIdentity_2
  have hWithZeroIdentity : 1 ≤ Real.exp X := Real.one_le_exp hX
  have hExpEqLeCeil_3 : Real.exp X ≤ N := Nat.le_ceil _
  have hN1 : (1 : ℝ) ≤ N := hWithZeroIdentity.trans hExpEqLeCeil_3
  have hIdealEqBy_4 : (N : ℝ) < Real.exp X + 1 := Nat.ceil_lt_add_one (by positivity)
  have hfin' : ∀ w ∈ S, o w ≤ 0 := by
    intro w _
    have := (hC 1 (by simp)).1 w (fun a => by rw [Fin.eq_zero a, Matrix.one_mul]; exact hfin w)
    simpa using this
  have hNF : (N : F) ≠ 0 := by exact_mod_cast
                                 (show N ≠ 0 by exact_mod_cast (show (0 : ℝ) < N by linarith).ne')
  have hLogEqBy_8 : ∀ w : InfinitePlace F, o' w ≤ Real.log N := by
    intro w
    have hdetImpl : (Matrix.of fun _ _ => (N : F)⁻¹ : Matrix (Fin 1) (Fin 1) F).det = (N : F)⁻¹ := by
      rw [Matrix.det_unique]; rfl
    have key := (hC (Matrix.of fun _ _ => (N : F)⁻¹) (by rw [hdetImpl]; exact inv_ne_zero hNF)).2 w
        (fun a l => by
      rw [Fin.eq_zero a, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, mul_div_assoc,
          map_mul, map_inv₀,
        InfinitePlace.map_natCast]
      calc (N : ℝ)⁻¹ * w (V 0 l / x l) ≤ (N : ℝ)⁻¹ * Real.exp X := by gcongr; exact hinf w l
        _ ≤ (N : ℝ)⁻¹ * N := by gcongr
        _ = 1 := inv_mul_cancel₀ (by linarith))
    rwa [hdetImpl, map_inv₀, InfinitePlace.map_natCast, Real.log_inv, neg_neg] at key
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hsum' : (finrank ℚ F : ℝ) * G ≤ finrank ℚ F * Real.log N := by
    calc (finrank ℚ F : ℝ) * G ≤ ∑ w ∈ S, o w + ∑ w : InfinitePlace F, w.mult * o' w := hsum
      _ ≤ 0 + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log N := by
          gcongr with w
          · exact Finset.sum_nonpos hfin'
          · exact hLogEqBy_8 w
      _ = finrank ℚ F * Real.log N := by
          rw [zero_add, ← Finset.sum_mul]; congr 1; exact_mod_cast InfinitePlace.sum_mult_eq
  have encodeInProof_9 : G ≤ Real.log N := le_of_mul_le_mul_left hsum' hpos
  have differentiableOnEqExp : Real.log N ≤ X + 1 := by
    rw [Real.log_le_iff_le_exp (by linarith), Real.exp_add]
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  linarith

theorem powLeAdd_19 (d : ℕ) : 4 * (d ^ 2 + 1) ≤ factorialInProof_3 d ∧ d + 1 ≤ factorialInProof_3 d := by
  have h1 : (d + 3) ^ 6 ≤ factorialInProof_3 d := Nat.pow_le_pow_left (Nat.self_le_factorial _) 6
  constructor
  · calc 4 * (d ^ 2 + 1) ≤ (d + 3) ^ 2 * (d + 3) ^ 4 := by
          have : 4 ≤ (d + 3) ^ 4 := le_trans (by norm_num)
              (Nat.pow_le_pow_left (show 3 ≤ d + 3 by omega) 4)
          have hd : d ^ 2 + 1 ≤ (d + 3) ^ 2 := by ring_nf; omega
          calc 4 * (d ^ 2 + 1) ≤ (d + 3) ^ 4 * (d + 3) ^ 2 := Nat.mul_le_mul this hd
            _ = _ := by ring
      _ = (d + 3) ^ 6 := by ring
      _ ≤ _ := h1
  · calc d + 1 ≤ (d + 3) ^ 1 := by rw [pow_one]; omega
      _ ≤ (d + 3) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ _ := h1

theorem powBoundInProof_591 (d L : ℕ) : factorialInProof_3 d ≤ 2 ^ 2 ^ (L + 4 * (d + 3)) := by
  have hx : d + 3 < 2 ^ (d + 3) := Nat.lt_two_pow_self
  have h1 : (d + 3).factorial ≤ 2 ^ ((d + 3) * (d + 3)) := by
    calc (d + 3).factorial ≤ (d + 3) ^ (d + 3) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (d + 3)) ^ (d + 3) := Nat.pow_le_pow_left hx.le _
      _ = _ := by rw [← pow_mul]
  have h2 : 6 * ((d + 3) * (d + 3)) ≤ 2 ^ (L + 4 * (d + 3)) := by
    have h8Impl : 8 ≤ 2 ^ (2 * (d + 3)) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsq : (d + 3) * (d + 3) ≤ 2 ^ (2 * (d + 3)) := by
      rw [two_mul, pow_add]; exact Nat.mul_le_mul hx.le hx.le
    calc 6 * ((d + 3) * (d + 3)) ≤ 2 ^ (2 * (d + 3)) * 2 ^ (2 * (d + 3)) :=
          Nat.mul_le_mul (by omega) hsq
      _ = 2 ^ (4 * (d + 3)) := by rw [← pow_add]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc factorialInProof_3 d = (d + 3).factorial ^ 6 := rfl
    _ ≤ (2 ^ ((d + 3) * (d + 3))) ^ 6 := Nat.pow_le_pow_left h1 6
    _ = 2 ^ (6 * ((d + 3) * (d + 3))) := by rw [← pow_mul]; ring_nf
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h2

theorem addBound_125 (d L : ℕ) : 2 * 2 ^ 2 ^ (L + 4 * (d + 3)) + 1 ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) := by
  set A := 2 ^ (L + 4 * (d + 3)) with hA
  have hA2 : 2 ≤ A := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ A := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle : A + 2 ≤ 2 ^ (L + 8 * (d + 3)) := by
    calc A + 2 ≤ 2 * A := by omega
      _ = 2 ^ (L + 4 * (d + 3) + 1) := by rw [hA, pow_succ]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  calc 2 * 2 ^ A + 1 ≤ 2 ^ (A + 2) := by rw [pow_add]; omega
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hle

theorem factorialBound_34 (K k L : ℕ) {s s' : ℕ} (h : s ≤ s') : factorialInProof_16 K k L s ≤
    factorialInProof_16 K k L s' := by
  unfold factorialInProof_16
  gcongr

theorem addLeFactorial_5 (K k L s : ℕ) : k * (K + 1) ≤ factorialInProof_16 (K ^ 3) k L s := by
  unfold factorialInProof_16
  have h1 : K + 1 ≤ (K ^ 3 + 1) ^ 7 := by
    calc K + 1 ≤ K ^ 3 + 1 := by
          rcases Nat.eq_zero_or_pos K with rfl | hK
          · simp
          · exact Nat.add_le_add_right (Nat.le_self_pow (by norm_num) K) 1
      _ ≤ _ := Nat.le_self_pow (by norm_num) _
  have h2 : 1 ≤ 2 ^ s * (s + 2).factorial := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc k * (K + 1) ≤ 1 * k * (K ^ 3 + 1) ^ 7 * 1 * 1 := by rw [one_mul, mul_one, mul_one]; gcongr
    _ ≤ _ := by gcongr <;> omega

theorem mulLePow_35 {S : ℕ} (hS : 4 ≤ S) : 2 * S ≤ S ^ 3 := by
  have : 2 ≤ S * S := by nlinarith
  calc 2 * S ≤ S * S * S := Nat.mul_le_mul_right S this
    _ = S ^ 3 := by ring

theorem sumLePow_12 {ι : Type} [Fintype ι] (h : ι → ℝ) {S d : ℕ} {H : ℝ} (hH : 1 ≤ H)
    (mvPolynomialInProof_11 : 4 * (d ^ 2 + 1) ≤ S)
    (hcard : Fintype.card ι ≤ 2 * S) (hl : ∀ l, h l ≤ S * d ^ 2 * (H + 1) + S) : ∑ l, h l ≤
        ((S ^ 3 : ℕ) : ℝ) * H := by
  have hS : (4 : ℝ) * ((d : ℝ) ^ 2 + 1) ≤ S := by exact_mod_cast mvPolynomialInProof_11
  have hc : (Fintype.card ι : ℝ) ≤ 2 * S := by exact_mod_cast hcard
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have hd0Impl : (0 : ℝ) ≤ (d : ℝ) ^ 2 := by positivity
  have hH0 : 0 ≤ H := by linarith
  have h1 : (S : ℝ) * d ^ 2 ≤ S * d ^ 2 * H := le_mul_of_one_le_right (by positivity) hH
  have h2 : (S : ℝ) ≤ S * H := le_mul_of_one_le_right hS0 hH
  have hT : (S : ℝ) * d ^ 2 * (H + 1) + S ≤ 2 * S * ((d : ℝ) ^ 2 + 1) * H := by linarith
  have hT0Impl : (0 : ℝ) ≤ 2 * S * ((d : ℝ) ^ 2 + 1) * H := by positivity
  calc ∑ l, h l ≤ ∑ _l : ι, ((S : ℝ) * d ^ 2 * (H + 1) + S) := Finset.sum_le_sum fun l _ => hl l
    _ = (Fintype.card ι : ℝ) * ((S : ℝ) * d ^ 2 * (H + 1) + S) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (2 * S) * (2 * S * ((d : ℝ) ^ 2 + 1) * H) :=
        mul_le_mul hc hT (by positivity) (by positivity)
    _ = (S : ℝ) * S * (4 * ((d : ℝ) ^ 2 + 1)) * H := by ring
    _ ≤ (S : ℝ) * S * S * H := by gcongr
    _ = _ := by push_cast; ring

theorem hMFieldSimp {H E : ℝ} {n S M : ℕ} (hE : H / (n + 2) ≤ E)
    (hg : ((1 : ℕ) : ℝ) * E - S ≤ H / ((2 * (n + 2) : ℕ) : ℝ) + 1) (hM : 2 * (n + 2) * (S + 1) ≤ M)
    (hH : (M : ℝ) + 1 ≤ H) : False := by
  have hM' : (2 * ((n : ℝ) + 2)) * ((S : ℝ) + 1) ≤ M := by exact_mod_cast hM
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  push_cast at hg
  have hExpBound_9 : H / (n + 2) = 2 * (H / (2 * (n + 2))) := by field_simp
  have hle : H / (2 * (n + 2)) ≤ S + 1 := by linarith
  rw [div_le_iff₀ (by positivity)] at hle
  nlinarith

end AbcRelativeFixedDegreeCondition_2

open AbcRelativeFixedDegreeCondition_2 in
theorem hsizePowBound : AbcRelativeFixedDegreeCondition_2 := by
  intro hSLImpl optionEquivLeftInProof_8 hTB supportCoeff_37 extInProof_4 hCLeH_2 withTopInProof_4 hSV k F _ _ _ _ _ d n L x₀ 𝓛 c hd hx0 hx1 hsize ofPowerSeriesInProof hs hL
      hexc M g hbig
  have hM : M = factorialInProof_16 (factorialInProof_3 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) d := rfl
  have hg : g = existsLogCard d 3 (2 ^ 2 ^ (L + 8 * (d + 3))) := rfl
  clear_value M g
  obtain ⟨mvPolynomialInProof_11, hSd⟩ := powLeAdd_19 d
  have hg1 : 1 ≤ g := hg ▸
    Nat.one_le_two_pow.trans (((optionEquivLeftInProof_8 d).2.2 (arithmeticInProof d) (optionEquivLeftInProof_8 d).1).1 0 (9 ^ 3) _ _
        (Nat.zero_le _) le_rfl)
  have hh1Impl : 1 ≤ heightImpl c := oneLeHeight c
  by_cases hz : ∃ i, lmulCharpoly k d x₀ (𝓛.e i) = 0
  · obtain ⟨i, hi⟩ := hz
    exact xNeZeroTotalDegreeX_2 (lmulCharpoly k d x₀ ∘ 𝓛.e) i hi hg1
        (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  push Not at hz
  have frameInProof_5 : 2 ^ 2 ^ L ≤ 2 ^ 2 ^ (L + 4 * (d + 3)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have zMod_269 : 2 ^ 2 ^ (L + 4 * (d + 3)) ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨v, hvImpl⟩ := hTB k d 𝓛 c (lmulCharpoly k d x₀) ofPowerSeriesInProof
  obtain ⟨N, ξ, hN, hξ, hSphereMembership⟩ := withTopInProof_4 d
  have hSLeMul := powBoundInProof_591 d L
  generalize factorialInProof_3 d = S at *
  rcases supportCoeff_37 d k d (2 ^ 2 ^ (L + 8 * (d + 3))) N 𝓛 c (lmulCharpoly k d x₀) v ξ le_rfl
    (sizeBound_2 (frameInProof_5.trans zMod_269) hsize) ofPowerSeriesInProof hvImpl
    (fun i => boundedDegree (hSLeMul.trans zMod_269) (hξ i)) with hrel | hHeightOneSpectrumAsIdeal
  · rw [hg]; exact hrel
  exfalso
  obtain ⟨r, renameInProof_8, c', x, V, A, f, hr, hsr, -, hsize', hc', isIntegralInProof_181, -, hf, hP⟩ :=
    extInProof_4 k d (2 ^ 2 ^ (L + 4 * (d + 3))) S N 𝓛 c (lmulCharpoly k d x₀) v ξ (by omega) hSLeMul
      (sizeBound_2 frameInProof_5 hsize) ofPowerSeriesInProof hvImpl hξ hz
  have hsdImpl : 𝓛.s ≤ d := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hMulEqOne_2 : factorialInProof_16 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s ≤ M :=
      hM ▸ factorialBound_34 _ _ _ hsdImpl
  have hCardEqBy_7 : ((2 ^ 2 ^ factorialInProof_16 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s : ℕ) : ℝ) *
      (heightImpl c' + logFinrank (2 ^ factorialInProof_16 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s) k) ≤
          ht x₀ := by
    rw [hc']
    refine le_trans ?_ hbig
    have h1 := ((hSLImpl k).2 (2 ^ factorialInProof_16 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s)).1
    have hpowImpl : 2 ^ 2 ^ factorialInProof_16 (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s ≤ 2 ^ 2 ^ M :=
      Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hMulEqOne_2)
    have hscImpl := ((hSLImpl k).2 _).2.2 _ (Nat.pow_le_pow_right (show 0 < 2 by norm_num) hMulEqOne_2)
    exact mul_le_mul (by exact_mod_cast hpowImpl) (by linarith) (by linarith) (Nat.cast_nonneg _)
  have hJImpl : (M : ℝ) + 1 ≤ ht x₀ := by
    have hPowIdentity_320 := ((hSLImpl k).2 (2 ^ M)).1
    have hMLtN : M + 1 ≤ 2 ^ 2 ^ M :=
      (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)
    have hc1 : ((M + 1 : ℕ) : ℝ) ≤ ((2 ^ 2 ^ M : ℕ) : ℝ) := by exact_mod_cast hMLtN
    push_cast at hc1
    have : ((2 ^ 2 ^ M : ℕ) : ℝ) * 1 ≤ ((2 ^ 2 ^ M : ℕ) : ℝ) *
        (heightImpl c + logFinrank (2 ^ M) k) := by
      gcongr; linarith
    push_cast at this hbig
    linarith
  have hSqrtEqSqSqrt : 𝓛.s + r ≤ 2 * S := by omega
  have hPowIdentity_359 : 𝓛.s + r ≤ S ^ 3 := hSqrtEqSqSqrt.trans (mulLePow_35 (by omega))
  have hsum : ∑ l, ht (x l) ≤ ((S ^ 3 : ℕ) : ℝ) * ht x₀ := by
    refine sumLePow_12 _ (by have := (M.cast_nonneg : (0 : ℝ) ≤ M); linarith) mvPolynomialInProof_11
        (by simpa using hSqrtEqSqSqrt) fun l => ?_
    obtain ⟨P, hPb, hPx⟩ := hP l
    rw [hPx]
    exact (hCLeH_2 k F d x₀ hd).2 _ P hPb
  have hk2Impl : 2 * (n + 2) ≤ 2 ^ (L + 8 * (d + 3)) := by
    have h1 : L < 2 ^ L := Nat.lt_two_pow_self
    have h2 : 2 ^ (L + 1) ≤ 2 ^ (L + 8 * (d + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at h2
    omega
  obtain ⟨u, hu0, hHsize_10, hHsize_8⟩ := hSV k (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s r renameInProof_8 c' x V A
    (ht x₀) (by omega) hk2Impl hs hr hPowIdentity_359 (sizeBound_2 (addBound_125 d L) hsize') isIntegralInProof_181 hCardEqBy_7 hsum
  set v₁ : Matrix (Fin 1) (Fin d) k := Matrix.of fun _ l => ∑ j, u j * v j l with hv₁
  have hli : LinearIndependent k v₁.row := by
    rw [linearIndependent_unique_iff]
    obtain ⟨j₀, hMulLeAdd⟩ : ∃ j, u j ≠ 0 := by
      by_contra h
      push Not at h
      exact hu0 (funext h)
    intro h0
    have h1 := congrFun h0 (𝓛.e j₀)
    simp [v₁, Matrix.row, hvImpl.1] at h1
    exact hMulLeAdd h1
  have hLmulCharpolyEqBy : PowerSeriesCoeffCondition_3 ξ (lmulCharpoly k d x₀) v₁ := by
    intro c₀
    obtain ⟨γ, hγ, linkInProof_2⟩ := hHeightOneSpectrumAsIdeal (fun j => c₀ 0 * u j)
    refine ⟨γ, fun l => ⟨(hγ l).1, ?_⟩, linkInProof_2⟩
    rw [(hγ l).2, Fin.sum_univ_one]
    simp only [v₁, Matrix.of_apply, Finset.mul_sum, mul_assoc]
  have mulLeAdd : ∀ i, Matrix.vecMul u V (f i) = ∑ l,
      aeval (lmulCharpoly k d x₀) (pderiv l (ξ i)) * v₁ 0 l := by
    intro i
    simp only [Matrix.vecMul, dotProduct, (hf i).2, v₁, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  have hX : 0 ≤ ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) := by
    have := (M.cast_nonneg : (0 : ℝ) ≤ M)
    exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  have hFromRowsEqBy := subBound_2 _ _ hX (hSphereMembership k F x₀ 1 v₁ hd hx0 hx1 hli hLmulCharpolyEqBy) (fun w => by
    obtain ⟨c₀, hc₀, hl⟩ := hHsize_10 w
    refine ⟨c₀, hc₀, fun i => ?_⟩
    have h := hl (f i)
    rw [(hf i).1, mulLeAdd i] at h
    exact h) (fun w i => by
    have h := hHsize_8 w (f i)
    rw [(hf i).1, mulLeAdd i] at h
    exact h)
  have hKLtM : 2 * (n + 2) * (S + 1) ≤ M := hM ▸ addLeFactorial_5 S (2 * (n + 2)) _ d
  exact hMFieldSimp hexc hFromRowsEqBy hKLtM hJImpl

end Arithmetic.FixedDegree

end

namespace Arithmetic.FixedDegree
open Arithmetic.V.GrowthSteps

theorem bGtZeroLe : ArithmeticFixedDegreeCondition_38 := by
  intro bGt d b
  have h := ((bGt d).2.2 (arithmeticInProof d) (bGt d).1).1 0 (9 ^ 3) b b (Nat.zero_le _) le_rfl
  exact h

end Arithmetic.FixedDegree

namespace Arithmetic.FixedDegree
open Arithmetic.V.GrowthSteps

theorem bGtIterate : ArithmeticFixedDegreeCondition_31 := by
  intro bGt d b b' h
  exact ((bGt d).1.1.iterate (9 ^ 3)) h

end Arithmetic.FixedDegree

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.AllDegreesForm Arithmetic.RelativeForm
open AbcStatement (ht logarithmicRadical)

private theorem logNonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem logarithmicRadicalLog : NumberFieldLogarithmicRadical_2 := by
  intro F _ _ n x₀ Y hY0Impl hvImpl
  have hS : 0 ≤ logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F :=
    add_nonneg (abcStatementNonneg x₀) (div_nonneg (logNonneg F) (Nat.cast_nonneg _))
  have hP : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) := by
    positivity
  refine ⟨?_, by linarith⟩
  have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
  have h1 : (n + 2) / (n + 1) * (logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) ≤ ht x₀ := by
    rw [← e]; linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
  unfold integralIdentityCoeffIdentity cfInProof
  rw [div_le_iff₀ (by positivity)]
  nlinarith [ht x₀]

end Arithmetic.FixedDegree

end

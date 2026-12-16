module
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SubmoduleRatFunc
public import P.Framework.PointHyperplaneModels.SL2Representations.StabSpecialLinearGroup
public import P.Framework.PointHyperplaneModels.SL2Representations.SubSubSubCancelRightSumSubDistrib

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.RatFuncOnePointTheory
variable {K : Type} [Field K] {k : ℕ} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}

section Entries
variable {A : Type} [CommRing A] (g g' : SpecialLinearGroup (Fin 2) A) (t : Aˣ)
theorem mulEqAdd_3 (i j : Fin 2) : (g * g') i j = g i 0 * g' 0 j + g i 1 * g' 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem specialLinearGroupSL2InvExplEq : g⁻¹ 0 0 = g 1 1 ∧ g⁻¹ 0 1 = -g 0 1 ∧ g⁻¹ 1 0 = -g 1 0 ∧ g⁻¹ 1 1 = g 0 0 := by
  simp [adjugate_fin_two]
theorem mulIdentity_653 (j : Fin 2) :
    ((specialLinearGroup_2 t)⁻¹ * g) 0 j = t * g 0 j ∧ ((specialLinearGroup_2 t)⁻¹ * g) 1 j = (t⁻¹ : Aˣ) * g 1 j := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := specialLinearGroupSL2InvExplEq (specialLinearGroup_2 t)
  rw [mulEqAdd_3, mulEqAdd_3, h₀, h₁, h₂, h₃]
  simp [specialLinearGroup_2]
theorem mulIdentity_619 (i : Fin 2) :
    (g * (specialLinearGroup_2 t)⁻¹) i 0 = t * g i 0 ∧ (g * (specialLinearGroup_2 t)⁻¹) i 1 = (t⁻¹ : Aˣ) * g i 1 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := specialLinearGroupSL2InvExplEq (specialLinearGroup_2 t)
  rw [mulEqAdd_3, mulEqAdd_3, h₀, h₁, h₂, h₃]
  simp [specialLinearGroup_2, mul_comm]
end Entries

theorem univEqMul_2 : elimSplit n Finset.univ (fun v => (b v : OnePoint K)) = monicMonicProdOfMonic b n * monicMonicProdOfMonic b n := by
  rw [elimSplit, monicMonicProdOfMonic, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => by rw [← pow_add, ← two_mul]; rfl

theorem powDvdAdd_4 {D : ℕ} {x y : K[X]} (h : NatDegreeElimVAddCondition n Finset.univ (fun v => (b v : OnePoint K)) l D x y) (v : Fin k) :
    (X - C (b v)) ^ (2 * n v) ∣ C ((specialLinearGroup_4 (l v))⁻¹ 1 0) * x + C ((specialLinearGroup_4 (l v))⁻¹ 1 1) * y := by
  obtain ⟨-, -, h⟩ := h
  have key : (X - C (b v)) ^ (2 * n v) ∣ elimVAdd (l v) x y := by
    rcases h v (Finset.mem_univ v) with h | h
    · rw [h]; exact dvd_zero _
    · exact (pow_dvd_pow _ h).trans (pow_rootMultiplicity_dvd _ _)
  obtain ⟨-, -, h₁₀, h₁₁⟩ := specialLinearGroupSL2InvExplEq (specialLinearGroup_4 (l v))
  rw [h₁₀, h₁₁]
  generalize l v = s at key
  induction s using OnePoint.rec with
  | infty =>
    convert key.neg_right using 1
    rw [show specialLinearGroup_4 (OnePoint.infty : OnePoint K) 1 0 = 1 from rfl,
      show specialLinearGroup_4 (OnePoint.infty : OnePoint K) 0 0 = 0 from rfl]
    simp [elimVAdd]
  | coe w =>
    convert key using 1
    rw [show specialLinearGroup_4 (w : OnePoint K) 1 0 = w from rfl, show specialLinearGroup_4 (w : OnePoint K) 0 0 = 1 from rfl]
    simp [elimVAdd]
    ring

private theorem rMemOnePoint {c : K} {r : RatFunc K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0)
    (h : r * mNePolynomial q = mNePolynomial p) : r ∈ idealMvPowerSeries (c : OnePoint K) := by
  rw [eq_div_of_mul_eq (iffNotIffNotNotNot fun e => hq (by simp [e])) h]
  exact presheafMemLocalRing p hq

theorem onePoint_28 (hb : Function.Injective b) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) {D : Fin 2 → ℕ}
    {x y : Fin 2 → K[X]} (h : ∀ j, NatDegreeElimVAddCondition n Finset.univ (fun v => (b v : OnePoint K)) l (D j) (x j) (y j))
    (h₀ : ∀ j, g 0 j = mNePolynomial (x j) / mNePolynomial (monicMonicProdOfMonic b n)) (h₁ : ∀ j, g 1 j = mNePolynomial (y j) / mNePolynomial (monicMonicProdOfMonic b n)) (v : Fin k) :
    SpecialLinearGroupRatFuncCondition (b v : OnePoint K) ((coeffEqSupport (specialLinearGroup_4 (l v)) * specialLinearGroup_2 (ratFunc_34 (b v) (n v)))⁻¹ * g) := by
  obtain ⟨q, hq, hP⟩ := evalNePow n hb v
  have hq0Impl : mNePolynomial q ≠ 0 := iffNotIffNotNotNot fun e => hq (by simp [e])
  have hP' : mNePolynomial (monicMonicProdOfMonic b n) = aevalIdentity (b v) ^ n v * mNePolynomial q := by rw [hP, map_mul, map_pow, subEqAevalIdentity]
  have row : ∀ i j, ((coeffEqSupport (specialLinearGroup_4 (l v)))⁻¹ * g) i j =
      mNePolynomial (C ((specialLinearGroup_4 (l v))⁻¹ i 0) * x j + C ((specialLinearGroup_4 (l v))⁻¹ i 1) * y j) /
        mNePolynomial (monicMonicProdOfMonic b n) := fun i j => by
    rw [mulEqAdd_3, h₀, h₁]
    fin_cases i <;> simp [adjugate_fin_two, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C] <;> ring
  rw [SpecialLinearGroupRatFuncCondition, _root_.mul_inv_rev, Fin.forall_fin_two]
  refine ⟨fun j => ?_, fun j => ?_⟩
  · refine rMemOnePoint (C ((specialLinearGroup_4 (l v))⁻¹ 0 0) * x j + C ((specialLinearGroup_4 (l v))⁻¹ 0 1) * y j) hq ?_
    rw [mul_assoc, (mulIdentity_653 _ _ j).1, row, hP']
    simp only [ratFunc_34, Units.val_mk0]
    field_simp [aevalIdentityNeZero]
  · obtain ⟨r, hr⟩ := powDvdAdd_4 (h j) v
    refine rMemOnePoint r hq ?_
    rw [mul_assoc, (mulIdentity_653 _ _ j).2, row, hP', hr, map_mul, map_pow, subEqAevalIdentity]
    simp only [ratFunc_34, Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp [aevalIdentityNeZero]
    ring

theorem nullConditionIdentity (hb : Function.Injective b) {G : ℕ} {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : NatDegreeElimVAddCondition n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : NatDegreeElimVAddCondition n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = elimSplit n Finset.univ fun v => (b v : OnePoint K)) :
    ∃ g, NullCondition b (fun v => specialLinearGroup_4 (l v)) n G g ∧ g 0 0 = mNePolynomial x / mNePolynomial (monicMonicProdOfMonic b n) ∧ g 1 0 = mNePolynomial y / mNePolynomial (monicMonicProdOfMonic b n) := by
  have hP := iffNotIffNotNotNot (valueNeZero_62 b n)
  have hdetImpl : mNePolynomial x * mNePolynomial y' - mNePolynomial x' * mNePolynomial y = mNePolynomial (monicMonicProdOfMonic b n) * mNePolynomial (monicMonicProdOfMonic b n) := by
    rw [← map_mul mNePolynomial (monicMonicProdOfMonic b n), ← univEqMul_2, ← hd]
    simp only [map_sub, map_mul]
    ring
  let g : SpecialLinearGroup (Fin 2) (RatFunc K) :=
    ⟨!![mNePolynomial x / mNePolynomial (monicMonicProdOfMonic b n), mNePolynomial x' / mNePolynomial (monicMonicProdOfMonic b n);
      mNePolynomial y / mNePolynomial (monicMonicProdOfMonic b n), mNePolynomial y' / mNePolynomial (monicMonicProdOfMonic b n)], by
        rw [det_fin_two_of, div_mul_div_comm, div_mul_div_comm, ← sub_div, hdetImpl,
          div_self (mul_ne_zero hP hP)]⟩
  have h₀ : ∀ j, g 0 j = mNePolynomial (![x, x'] j) / mNePolynomial (monicMonicProdOfMonic b n) := fun j => by fin_cases j <;> rfl
  have h₁ : ∀ j, g 1 j = mNePolynomial (![y, y'] j) / mNePolynomial (monicMonicProdOfMonic b n) := fun j => by fin_cases j <;> rfl
  have hs : ∀ j, NatDegreeElimVAddCondition n Finset.univ (fun v => (b v : OnePoint K)) l
      (![∑ v, n v - G, ∑ v, n v + G] j)
      (![x, x'] j) (![y, y'] j) := fun j => by fin_cases j <;> assumption
  have hN := natDegreeEqSum b n
  obtain ⟨hx, hy, -⟩ := h
  obtain ⟨hx', hy', -⟩ := h'
  refine ⟨g, ⟨fun v => ⟨_, onePoint_28 hb g hs h₀ h₁ v, (mul_inv_cancel_left _ _).symm⟩,
    fun s hs i j => ?_,
    ⟨g * (specialLinearGroup_2 (ratFunc_23 K G))⁻¹, ?_, (inv_mul_cancel_right _ _).symm⟩⟩, rfl, rfl⟩
  · fin_cases i <;> fin_cases j <;> exact presheafMemLocalRing _ (evalNeZero_13 n hs)
  · simp only [SpecialLinearGroupRatFuncCondition, Fin.forall_fin_two, mulIdentity_619, h₀, h₁, ratFunc_23, Units.val_inv_eq_inv_val,
      Units.val_mk0, ← zpow_natCast, ← _root_.zpow_neg]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> exact ratFuncMemOnePoint _ (valueNeZero_62 b n) (by simp; omega)

theorem natDegreeEqAlgebraMap {x y : K[X]} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ f f' : K[X], IsCoprime f f' ∧ f * y = f' * x := by
  classical
  refine ⟨x / gcd x y, y / gcd x y, isCoprime_div_gcd_div_gcd_of_gcd_ne_zero ?_, ?_⟩
  · rw [Ne, gcd_eq_zero_iff]; tauto
  rw [mul_comm (x / _), mul_comm (y / _), ← EuclideanDomain.mul_div_assoc _ (gcd_dvd_left x y),
    ← EuclideanDomain.mul_div_assoc _ (gcd_dvd_right x y), mul_comm]

theorem aevalAevalEqEvalEval {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {f f' : K[X]} (hf : IsCoprime f f')
    (h : mNePolynomial f * g 1 0 = mNePolynomial f' * g 0 0) (s : K) :
    ∃ (t : (RatFunc K)ˣ) (β : RatFunc K) (g₀ : SpecialLinearGroup (Fin 2) K), g₀ 0 0 = f.eval s ∧ g₀ 1 0 = f'.eval s ∧
      ∀ i j, ElimIntDegreeCondition (s : OnePoint K) ((g * (specialLinearGroup_2 t * specialLinearGroup β)) i j) ∧
        g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (specialLinearGroup_2 t * specialLinearGroup β)) i j) := by
  obtain ⟨a, c, hac⟩ := hf
  have hAddLeA : mNePolynomial a * mNePolynomial f + mNePolynomial c * mNePolynomial f' = 1 := by simpa using congrArg mNePolynomial hac
  have hdetImpl : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← det_fin_two]; exact g.det_coe
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = mNePolynomial a * g 0 0 + mNePolynomial c * g 1 0 := ⟨_, rfl⟩
  have e₀ : g 0 0 = mNePolynomial f * ℓ := by linear_combination (-g 0 0) * hAddLeA - mNePolynomial c * h - mNePolynomial f * hℓ
  have e₁ : g 1 0 = mNePolynomial f' * ℓ := by linear_combination (-g 1 0) * hAddLeA + mNePolynomial a * h - mNePolynomial f' * hℓ
  have hValueNonneg_25 : ℓ ≠ 0 := fun h0 => by simp [e₀, e₁, h0] at hdetImpl
  have hinv : ℓ⁻¹ * ℓ = 1 := inv_mul_cancel₀ hValueNonneg_25
  obtain ⟨β, hβ⟩ : ∃ β, β = -ℓ * (mNePolynomial a * g 0 1 + mNePolynomial c * g 1 1) := ⟨_, rfl⟩
  have hM : ∀ i j, (g * (specialLinearGroup_2 (Units.mk0 ℓ hValueNonneg_25) * specialLinearGroup β)) i j = mNePolynomial (!![f, -c; f', a] i j) := by
    simp only [Fin.forall_fin_two, mulEqAdd_3]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [specialLinearGroup_2, specialLinearGroup]
    · linear_combination ℓ⁻¹ * e₀ + mNePolynomial f * hinv
    · linear_combination (-(g 0 0) * (mNePolynomial a * g 0 1 + mNePolynomial c * g 1 1)) * hinv - mNePolynomial c * hdetImpl
        + g 0 1 * hℓ + g 0 0 * ℓ⁻¹ * hβ
    · linear_combination ℓ⁻¹ * e₁ + mNePolynomial f' * hinv
    · linear_combination (-(g 1 0) * (mNePolynomial a * g 0 1 + mNePolynomial c * g 1 1)) * hinv + mNePolynomial a * hdetImpl
        + g 1 1 * hℓ + g 1 0 * ℓ⁻¹ * hβ
  have hs := congrArg (eval s) hac
  simp only [eval_add, eval_mul, eval_one] at hs
  refine ⟨Units.mk0 ℓ hValueNonneg_25, β, ⟨!![f.eval s, -c.eval s; f'.eval s, a.eval s], by
    rw [det_fin_two_of]; linear_combination hs⟩, rfl, rfl, fun i j => ?_⟩
  rw [hM]
  refine ⟨genMembership_2.1 (onePointMembership s _), ?_⟩
  rw [RatFunc.eval_algebraMap]
  fin_cases i <;> fin_cases j <;> simp

end ArithmeticProofFramework.ResidueGeometry.RatFuncOnePointTheory

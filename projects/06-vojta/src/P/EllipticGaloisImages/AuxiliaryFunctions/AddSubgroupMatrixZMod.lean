module
public import P.EllipticGaloisImages.WithoutComplexMultiplication.WithoutComplexMultiplication
import all P.EllipticGaloisImages.AuxiliaryFunctions.ExpEqModularForm
import all P.EllipticGaloisImages.AuxiliaryFunctions.HahnSeriesEqZero
import all P.EllipticGaloisImages.AuxiliaryFunctions.ExistsMaxLeMaxRight
import P.EllipticGaloisImages.AuxiliaryFunctions.ZModEqModularForm
import P.EllipticGaloisImages.AuxiliaryFunctions.PowerSeriesEqMul

@[expose] public section

open Corollaries UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

namespace LargeGaloisImage.E

abbrev addSubgroupInProof (p : ℕ) := Option (ZMod p)

variable {p : ℕ} [Fact p.Prime]

def addSubgroupZMod : addSubgroupInProof p → Fin 2 → ZMod p
  | none => ![1, 0]
  | some κ => ![-κ, 1]

def uniformCondition (v : Fin 2 → ZMod p) : addSubgroupInProof p := if v 1 = 0 then none else some (-v 0 / v 1)

def addSubgroupInProof_39 (G : matrixZMod_2 p) (l : addSubgroupInProof p) : addSubgroupInProof p := uniformCondition (G *ᵥ addSubgroupZMod l)

noncomputable def addSubgroupInProof_48 : addSubgroupInProof p → ℍ → ℂ
  | none, τ => ModularForm.discriminant (ofComplex ((p : ℂ) * τ))
  | some κ, τ => ModularForm.discriminant (ofComplex (((τ : ℂ) + (κ.val : ℂ)) / p))

def qParamInProof_2 (l : addSubgroupInProof p) : ℕ := if l = none then p ^ 2 else 1

noncomputable def addSubgroupModularForm (l : addSubgroupInProof p) (τ : ℍ) : ℂ :=
  (p : ℂ) ^ (if l = none then 12 else 0) * addSubgroupInProof_48 l τ / ModularForm.discriminant τ

def addSubgroupMatrixZMod : addSubgroupInProof p → matrixZMod_2 p
  | none => !![1, 0; 0, 1]
  | some κ => !![-κ, -1; 1, 0]

theorem valueNeZero_380 (l : addSubgroupInProof p) : addSubgroupZMod l ≠ 0 := by
  cases l with
  | none => exact fun h => by simpa [addSubgroupZMod] using congrFun h 0
  | some κ => exact fun h => by simpa [addSubgroupZMod] using congrFun h 1

@[simp] theorem uniformConditionEqL (l : addSubgroupInProof p) : uniformCondition (addSubgroupZMod l) = l := by
  cases l <;> simp [uniformCondition, addSubgroupZMod]

theorem uniformConditionIdentity_2 {k : ZMod p} (hk : k ≠ 0) (v : Fin 2 → ZMod p) : uniformCondition (k • v) = uniformCondition v := by
  simp only [uniformCondition, Pi.smul_apply, smul_eq_mul, mul_eq_zero, hk, false_or]
  split_ifs with h
  · rfl
  · congr 1
    field_simp

theorem kNeUniformCondition {v : Fin 2 → ZMod p} (hvImpl : v ≠ 0) : ∃ k : ZMod p, k ≠ 0 ∧ v = k • addSubgroupZMod (uniformCondition v) := by
  unfold uniformCondition
  split_ifs with h
  · refine ⟨v 0, fun h0 => hvImpl ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [addSubgroupZMod, *]
  · refine ⟨v 1, h, ?_⟩
    ext i
    fin_cases i
    · simp [addSubgroupZMod]
      field_simp
    · simp [addSubgroupZMod]

theorem kNeAddSubgroup {G : matrixZMod_2 p} (hG : G.det ≠ 0) (l : addSubgroupInProof p) :
    ∃ k : ZMod p, k ≠ 0 ∧ G *ᵥ addSubgroupZMod l = k • addSubgroupZMod (addSubgroupInProof_39 G l) :=
  kNeUniformCondition fun h => valueNeZero_380 l (Matrix.eq_zero_of_mulVec_eq_zero hG h)

theorem addSubgroupIdentity_10 (G : matrixZMod_2 p) {G' : matrixZMod_2 p} (hG : G'.det ≠ 0) (l : addSubgroupInProof p) :
    addSubgroupInProof_39 (G * G') l = addSubgroupInProof_39 G (addSubgroupInProof_39 G' l) := by
  obtain ⟨k, hk, e⟩ := kNeAddSubgroup hG l
  rw [addSubgroupInProof_39, ← mulVec_mulVec, e, mulVec_smul, uniformConditionIdentity_2 hk]
  rfl

@[simp] theorem addSubgroupEqL (l : addSubgroupInProof p) : addSubgroupInProof_39 1 l = l := by simp [addSubgroupInProof_39]

theorem bijectiveAddSubgroup {G : matrixZMod_2 p} (hG : G.det ≠ 0) : Function.Bijective (addSubgroupInProof_39 G) := by
  refine Finite.injective_iff_bijective.1 (Function.LeftInverse.injective (g := addSubgroupInProof_39 G⁻¹) fun l => ?_)
  rw [← addSubgroupIdentity_10 _ hG, nonsing_inv_mul _ hG.isUnit, addSubgroupEqL]

theorem addSubgroupEqMul {s : ZMod p} (hs : s ≠ 0) (l : addSubgroupInProof p) : addSubgroupInProof_39 !![1, 0; 0, s⁻¹] l = l.map (s * ·) := by
  cases l <;> simp [addSubgroupInProof_39, uniformCondition, addSubgroupZMod, hs, mul_comm]

theorem detEqOne_15 (l : addSubgroupInProof p) : (addSubgroupMatrixZMod l).det = 1 := by cases l <;> simp [addSubgroupMatrixZMod, det_fin_two]

theorem finCasesGt_7 (l : addSubgroupInProof p) : (fun i => addSubgroupMatrixZMod l i 0) = addSubgroupZMod l := by
  cases l <;> ext i <;> fin_cases i <;> simp [addSubgroupMatrixZMod, addSubgroupZMod]

theorem uniformConditionIff (v : Fin 2 → ZMod p) : uniformCondition v = none ↔ v 1 = 0 := by simp [uniformCondition]

theorem addSubgroupIdentity_8 (ψ : matrixZMod_2 p) : modularFormDiscriminant_4 1 ψ = addSubgroupInProof_48 (uniformCondition fun i => ψ i 0) := by
  funext τ
  unfold modularFormDiscriminant_4 uniformCondition
  split_ifs <;> first | rfl | contradiction

theorem uniformConditionIdentity (ψ : matrixZMod_2 p) : corollariesInProof_8 ψ = qParamInProof_2 (uniformCondition fun i => ψ i 0) := by
  simp only [corollariesInProof_8, qParamInProof_2, uniformConditionIff]

theorem addSubgroupIdentity_12 (l : addSubgroupInProof p) : addSubgroupInProof_48 l = modularFormDiscriminant_4 1 (addSubgroupMatrixZMod l) := by
  rw [addSubgroupIdentity_8, finCasesGt_7, uniformConditionEqL]

theorem addSubgroupIdentity_4 (g : SL(2, ℤ)) (l : addSubgroupInProof p) (τ : ℍ) : addSubgroupModularForm (addSubgroupInProof_39 (polynomialIdentity p g.1) l) (g • τ) = addSubgroupModularForm l τ := by
  have h := zModEqModularForm (ψ := addSubgroupMatrixZMod l) (by rw [detEqOne_15]; exact one_ne_zero) g τ
  have e : (fun i => (polynomialIdentity p g.1 * addSubgroupMatrixZMod l) i 0) = polynomialIdentity p g.1 *ᵥ addSubgroupZMod l := by
    rw [← finCasesGt_7]; rfl
  have e1 : (polynomialIdentity p g.1 * addSubgroupMatrixZMod l) 1 0 = 0 ↔ addSubgroupInProof_39 (polynomialIdentity p g.1) l = none := by
    rw [addSubgroupInProof_39, uniformConditionIff, ← e]
  have e2 : addSubgroupMatrixZMod l 1 0 = 0 ↔ l = none := by cases l <;> simp [addSubgroupMatrixZMod]
  rw [addSubgroupIdentity_8, addSubgroupIdentity_8, e, finCasesGt_7, uniformConditionEqL] at h
  simp only [e1, e2] at h
  exact h

omit [Fact p.Prime] in
theorem addSubgroupNeZero_3 (l : addSubgroupInProof p) (τ : ℍ) : addSubgroupInProof_48 l τ ≠ 0 := by
  cases l <;> exact ModularForm.discriminant_ne_zero _

theorem valueNeZero_430 (l : addSubgroupInProof p) (τ : ℍ) : addSubgroupModularForm l τ ≠ 0 :=
  div_ne_zero (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (addSubgroupNeZero_3 l τ))
    (ModularForm.discriminant_ne_zero τ)

theorem mDiffAddSubgroup (l : addSubgroupInProof p) : MDiff (addSubgroupInProof_48 l) := addSubgroupIdentity_12 l ▸ mDiff_12 1 _

theorem powerSeriesEqMul_3 :
    ∃ V : addSubgroupInProof p → PowerSeries (subringInProof_6 p),
      (∀ l, IsUnit (PowerSeries.constantCoeff (V l)) ∧ ∀ τ : ℍ,
        HasSum (fun n => ((PowerSeries.coeff n (V l) : subringInProof_6 p) : ℂ) * qParam p τ ^ n)
          (qParam p τ ^ ((p : ℤ) - qParamInProof_2 l) * addSubgroupInProof_48 l τ / ModularForm.discriminant τ)) ∧
      ∀ (σ : subringInProof_6 p ≃+* subringInProof_6 p) (s : ZMod p), s ≠ 0 →
        σ (subringInProof_48 p) = subringInProof_48 p ^ s.val → ∀ l, PowerSeries.map σ.toRingHom (V l) = V (l.map (s * ·)) := by
  obtain ⟨V, h1, h2⟩ := powerSeriesEqMul (p := p)
  have d : ∀ l : addSubgroupInProof p, (addSubgroupMatrixZMod l).det ≠ 0 := fun l => by rw [detEqOne_15]; exact one_ne_zero
  have k : ∀ l (τ : ℍ), HasSum (fun n => ((PowerSeries.coeff n (V (addSubgroupMatrixZMod l) 1) : subringInProof_6 p) : ℂ) * qParam p τ ^ n)
      (qParam p τ ^ ((p : ℤ) - qParamInProof_2 l) * addSubgroupInProof_48 l τ / ModularForm.discriminant τ) := fun l τ => by
    have := (h1 _ (d l) 1).2 τ
    rwa [addSubgroupIdentity_8, uniformConditionIdentity, finCasesGt_7, uniformConditionEqL] at this
  refine ⟨fun l => V (addSubgroupMatrixZMod l) 1, fun l => ⟨(h1 _ (d l) 1).1, k l⟩, fun σ s hs hσ l => ?_⟩
  rw [h2 σ s hs hσ _ (d l)]
  have e : (uniformCondition fun i => (!![1, 0; 0, s⁻¹] * addSubgroupMatrixZMod l * !![1, 0; 0, s] : matrixZMod_2 p) i 0) = l.map (s * ·) := by
    cases l <;> simp [uniformCondition, addSubgroupMatrixZMod, hs, mul_comm]
  have d' : (!![1, 0; 0, s⁻¹] * addSubgroupMatrixZMod l * !![1, 0; 0, s] : matrixZMod_2 p).det ≠ 0 := by
    rw [det_mul, det_mul, detEqOne_15]
    simp [det_fin_two_of, hs]
  ext n
  refine sub_eq_zero.1 (valueEqZero_176 (h := p) (Nat.cast_pos.2 (Fact.out : p.Prime).pos)
    (d := fun n => ((PowerSeries.coeff n (V (!![1, 0; 0, s⁻¹] * addSubgroupMatrixZMod l * !![1, 0; 0, s]) 1) : subringInProof_6 p) : ℂ) -
      ((PowerSeries.coeff n (V (addSubgroupMatrixZMod (l.map (s * ·))) 1) : subringInProof_6 p) : ℂ)) (fun τ => ?_) n)
  have := ((h1 _ d' 1).2 τ).sub (k (l.map (s * ·)) τ)
  rw [addSubgroupIdentity_8, uniformConditionIdentity, e, sub_self] at this
  simpa only [sub_mul] using this

theorem expEqAddSubgroup (e : ℕ × ZMod p → ℤ) (w : addSubgroupInProof p → ℤ) (c₀ : ℤ) (hw : ∀ l, (p : ℤ) ∣ w l)
    (he : ∀ x, e x = if (x.1 : ZMod p) + 1 = 0 ∧ x.2 = 0 then c₀ else w (uniformCondition ![x.2, -((x.1 : ZMod p) + 1)])) (τ : ℍ) :
    Complex.exp (24 * ∑' x : ℕ × ZMod p, (e x : ℂ) * Complex.log (1 - ZMod.stdAddChar x.2 * qParam p τ ^ (x.1 + 1))) =
      (∏ l, (addSubgroupInProof_48 l τ / qParam p τ ^ qParamInProof_2 l) ^ w l) *
        (ModularForm.discriminant τ / qParam p τ ^ p) ^ (c₀ - ∑ l, w l) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hT : ‖qParam p (τ : ℂ)‖ < 1 := norm_qParam_lt_one hp0 τ.2
  have hT0Impl : qParam p (τ : ℂ) ≠ 0 := qParam_ne_zero _
  have hΔ : ModularForm.discriminant τ = qParam p (τ : ℂ) ^ p *
      (∏' n : ℕ, (1 - (qParam p (τ : ℂ) ^ p) ^ (n + 1))) ^ 24 := by
    rw [modularFormEqQParam_2, periodicIdentity (p := p)]
  have himImpl : 0 < ((p : ℂ) * τ).im := by simpa using mul_pos hp0 τ.im_pos
  have hOneBound_46 : ∀ κ : ZMod p, 0 < (((τ : ℂ) + (κ.val : ℂ)) / p).im := fun κ => by
    rw [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
    exact div_pos τ.2 hp0
  rw [(div_eq_iff (pow_ne_zero p hT0Impl)).2 (hΔ.trans (mul_comm _ _)), Fintype.prod_option, Fintype.sum_option]
  simp only [addSubgroupInProof_48, qParamInProof_2, ↓reduceIte, reduceCtorEq, modularFormEqQParam himImpl, modularFormEqQParam (hOneBound_46 _),
    qParamIdentity_4, qParamEqZMod, pow_one]
  generalize qParam p (τ : ℂ) = T at hT hT0Impl
  have hw1 : ∀ κ : ZMod p, ‖ZMod.stdAddChar κ * T‖ < 1 := fun κ => by
    rw [norm_mul, ZMod.stdAddChar_apply]
    simpa using hT
  have hw' : ‖T ^ p‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hT (Fact.out : p.Prime).ne_zero
  obtain ⟨S, hS, hPowEqBy_79⟩ := hasSumEqProd (p := p) hT
  have hs : HasSum (fun x : ℕ × ZMod p => (e x : ℂ) * Complex.log (1 - ZMod.stdAddChar x.2 * T ^ (x.1 + 1)))
      (w none * S + ∑ κ : ZMod p, w (some κ) * ∑' n : ℕ, Complex.log (1 - (ZMod.stdAddChar κ * T) ^ (n + 1)) +
        (c₀ - (w none + ∑ κ, w (some κ)) : ℤ) * ∑' n : ℕ, Complex.log (1 - (T ^ p) ^ (n + 1))) := by
    convert ((hS.mul_left (w none : ℂ)).add (hasSum_sum (s := Finset.univ) fun κ _ =>
      (hasSumGtZMod hT κ).mul_left (w (some κ) : ℂ))).add
      ((Corollaries.hasSumGtZMod_2 (p := p) hT).mul_left ((c₀ - (w none + ∑ κ, w (some κ)) : ℤ) : ℂ)) using 1
    funext x
    simp only [← mul_assoc, ← Finset.sum_mul, ← add_mul]
    congr 1
    rw [he x]
    generalize (x.1 : ZMod p) + 1 = a
    generalize x.2 = b
    by_cases ha : a = 0
    · by_cases hb : b = 0 <;> simp [ha, hb, uniformCondition]
    · have : ∀ κ, b = a * κ ↔ b / a = κ := fun κ => by rw [div_eq_iff ha, mul_comm]
      simp [ha, uniformCondition, this]
  have hz : ∀ κ : ZMod p, (ZMod.stdAddChar κ : ℂ) ^ w (some κ) = 1 := fun κ => by
    obtain ⟨k, hk⟩ := hw (some κ)
    rw [hk, _root_.zpow_mul, zpow_natCast, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self,
      zero_mul, AddChar.map_zero_eq_one, _root_.one_zpow]
  have zModCastHom_3 : ∀ (k : ℤ) (z : ℂ), Complex.exp (24 * (k * z)) = (Complex.exp z ^ 24) ^ k := fun k z => by
    rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [hs.tsum_eq, mul_add, mul_add, Finset.mul_sum, Complex.exp_add, Complex.exp_add, Complex.exp_sum, zModCastHom_3, zModCastHom_3, hPowEqBy_79,
    expEqProd hw', mul_div_cancel_left₀ _ (pow_ne_zero _ hT0Impl)]
  congr 2
  refine Finset.prod_congr rfl fun κ _ => ?_
  rw [zModCastHom_3, expEqProd (hw1 κ), mul_right_comm, mul_div_cancel_right₀ _ hT0Impl, mul_zpow, hz, one_mul]

end LargeGaloisImage.E

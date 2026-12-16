import P.EffectiveVojtaInequality.HeightBounds.SystemHomogeneous
import P.EffectiveVojtaInequality.HeightBounds.EulerQuot2
import P.EffectiveVojtaInequality.HeightBounds.MvPolynomialPolynomial
import P.EffectiveVojtaInequality.HeightBounds.LeadGcongr
import P.ArithmeticVariants.ExplicitTowerBounds.TowerCondition
import P.EffectiveVojtaInequality.HeightBounds.HzeroSingle

set_option autoImplicit false

namespace PosDefIsUnitTheory
open NumberField Module Arithmetic Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open AbcStatement (tower)

theorem sLePow_3 {G : ℕ → ℕ} (h : ValuationCondition G) (b : ℕ) : G b ≤ G^[99] b :=
  (Function.id_le_iterate_of_id_le (f := G) (fun a => ((Nat.le_add_right a 2).trans
    (Nat.le_self_pow (by omega) _)).trans (h.2 a)) 98 (G b)).trans_eq (Function.iterate_succ_apply G 98 b).symm

theorem valuationCondition_88 {G : ℕ → ℕ} (h : ValuationCondition G) : ValuationCondition G^[99] := ⟨h.1.iterate 99, fun b => (h.2 b).trans (sLePow_3 h b)⟩

theorem explicitInequalities_4 {E G : ℕ → ℕ} (h : PointsImpl.MvPolynomialCardCondition_8 E) (le : ∀ g, E g ≤ G g) : ExplicitInequalitiesImpl.MvPolynomialCardCondition_26 G :=
  fun g σ ν κ _ _ _ _ _ ρ p q h1 h2 h3 F _ _ x v u v' h4 h5 h6Impl =>
    have k : g ≤ 2 ^ 2 ^ g := Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le
    (h g σ ν κ ρ p q h1 (fun i => ⟨(h2 i).1.trans k, (h2 i).2.trans (Nat.pow_le_pow_right two_pos k)⟩) h3 F x v u v'
      h4 h5 h6Impl).imp
      (fun ⟨H, a, b, c⟩ => ⟨H, a, ⟨b.1.trans (le g), b.2.trans (Nat.pow_le_pow_right two_pos (le g))⟩, c⟩)
      fun e a b ha hb => (e a b ha hb).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ((valueNonnegUnfold_2 F).2.1 _ _ (le g)) (Nat.cast_nonneg _)))

theorem valuationInProof_8 {E G : ℕ → ℕ} (h : PointsImpl.MvPolynomialCardCondition_8 E) (hG : ValuationCondition G) (le : ∀ g, E g ≤ G g) :
    ExplicitInequalitiesImpl.MvPolynomialCardCondition_3 ((G^[99] : ℕ → ℕ)^[99] : ℕ → ℕ)^[99] :=
  ExplicitInequalitiesImpl.systemHomogeneous valueNonnegUnfold_2 _ _ ⟨valuationCondition_88 (valuationCondition_88 hG), fun _ => le_rfl⟩
    (ExplicitInequalitiesImpl.eulerQuot valueNonnegUnfold_2 valuationInProof.hzeroSingle _ _ ⟨valuationCondition_88 hG, fun _ => le_rfl⟩
      (explicitInequalities_4 h fun g => (le g).trans (sLePow_3 hG g)) (HeightBounds.leadGcongr _ _ ⟨hG, fun _ => le_rfl⟩)
      (HeightBounds.hGGLead _ _ ⟨hG, fun _ => le_rfl⟩))

def algebraMapIdentity (g : ℕ) : ℕ := tower 3 (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1 + (g + 2) ^ (g + 2)

def size : ℕ → ℕ := ((algebraMapIdentity^[99] : ℕ → ℕ)^[99] : ℕ → ℕ)^[99]

theorem monotoneTower (k : ℕ) {a b : ℕ} (h : a ≤ b) : tower k a ≤ tower k b := by
  induction k with
  | zero => exact h
  | succ k ih => exact Nat.pow_le_pow_right two_pos ih

theorem valuationConditionAck_2 : ValuationCondition algebraMapIdentity :=
  ⟨fun a b h => Nat.add_le_add (Nat.add_le_add_right (monotoneTower 3 (by gcongr)) 1)
    ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))),
    fun _ => Nat.le_add_left _ _⟩

theorem explicitInequalitiesSize : ExplicitInequalitiesImpl.MvPolynomialCardCondition_3 size :=
  valuationInProof_8 (PointsImpl.hcardHv valueNonnegUnfold _ PointsImpl.towerCondition) valuationConditionAck_2 fun _ => Nat.le_add_right _ _

theorem finrankBound_8 (B : ℕ) (F : Type) [Field F] [NumberField F] : finrank ℚ F * sizeMvPolynomial B F ≤
    ((B * finrank ℚ F ^ (B + 1) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have d0 : (0 : ℝ) < finrank ℚ F := by linarith
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg d1))
    (show 1 + Real.log (finrank ℚ F : ℝ) ≤ finrank ℚ F by linarith [Real.log_le_sub_one_of_pos d0]) B) d0.le
  have h2 := le_mul_of_one_le_left (Real.log_nonneg (show (1 : ℝ) ≤ |(discr F : ℝ)| by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (one_le_pow₀ (n := B + 1) d1)
  have h3 : finrank ℚ F * cfInProof F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ d0.ne'
  rw [sizeMvPolynomial, mul_left_comm, Nat.cast_mul, Nat.cast_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [pow_succ] at h2 ⊢
  linarith

theorem mvPolynomialIdentity_277 {G : ℕ → ℕ} (h : ExplicitInequalitiesImpl.MvPolynomialCardCondition_3 G) : IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 G fun n d => G n * d ^ (G n + 1) :=
  fun n σ ν B _ _ _ _ _ _ β ρ h1 h2 F _ _ x v k1Impl k2Impl k3 k4 => (h n σ ν B β ρ h1 h2 F x v ⟨k1Impl, k2Impl, k3, k4⟩).imp_right
    fun e => e.trans (add_le_add le_rfl (finrankBound_8 _ F))

theorem sizeGt : IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 size fun n d => size n * d ^ (size n + 1) := mvPolynomialIdentity_277 explicitInequalitiesSize

end PosDefIsUnitTheory

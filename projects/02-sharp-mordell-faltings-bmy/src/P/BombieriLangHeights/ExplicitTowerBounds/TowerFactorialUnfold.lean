import P.BombieriLangHeights.ExplicitTowerBounds.Depth
import P.BombieriLangHeights.ExplicitTowerBounds.HgHgg
import P.BombieriLangHeights.DivisorialModels.LogNonneg

noncomputable section
namespace Arithmetic.TowerFactorials
open AbcStatement NumberField Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SharpForm Arithmetic.ExplicitHeights Arithmetic.DivisorialModels

namespace ArithmeticAllDegreesFormCondition_37

theorem oneLeTower {h : ℕ} (x : ℕ) (hh : 0 < h) : 1 ≤ tower h x := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  exact Nat.one_le_two_pow

theorem logBound_449 (N : ℕ) : Real.log N ≤ Nat.log 2 N + 1 := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have h1 : (N : ℝ) < 2 ^ (Nat.log 2 N + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N
  have h2 := Real.log_lt_log (by exact_mod_cast hN) h1
  rw [Real.log_pow] at h2
  push_cast at h2
  have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have h4 : ((Nat.log 2 N : ℝ) + 1) * Real.log 2 ≤ Nat.log 2 N + 1 :=
    mul_le_of_le_one_right (by positivity) h3.le
  linarith

theorem addBound_546 {g B S C l : ℕ} (hB : 1 ≤ B) (hS : 4 * g + 2 ≤ S) :
    g * B + g + (4 * g + 2) * (l + 1) + 1 ≤ S * (C + l + 3) * B := by
  have h1 : (4 * g + 2) * (l + 3) * B ≤ S * (C + l + 3) * B :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul hS (by omega))
  have h2 : (4 * g + 2) * (l + 1) ≤ (4 * g + 2) * (l + 1) * B := Nat.le_mul_of_pos_right _ hB
  have h3 : g ≤ g * B := Nat.le_mul_of_pos_right _ hB
  nlinarith

theorem addLeE {B S C l E : ℕ} (hB : 1 ≤ B) (hS : 1 ≤ S) (hE : S * (C + l + 3) * B ≤ E) : B + C ≤ E := by
  have h1 : (C + l + 3) * B ≤ S * (C + l + 3) * B := by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hS
  have h2 : C ≤ C * B := Nat.le_mul_of_pos_right _ hB
  nlinarith

theorem sLeE {B S C l E : ℕ} (hB : 1 ≤ B) (hE : S * (C + l + 3) * B ≤ E) : S ≤ E := by
  have h1 : S ≤ S * (C + l + 3) := Nat.le_mul_of_pos_right _ (by omega)
  exact h1.trans ((Nat.le_mul_of_pos_right _ hB).trans hE)

theorem mulLeE {m g B S C l E : ℕ} (hm : m ≤ g) (hB : 1 ≤ B) (hS : 4 * g + 2 ≤ S) (hE : S * (C + l + 3) * B ≤ E) :
    m * B ≤ E := by
  have := addBound_546 (C := C) (l := l) hB hS
  exact (Nat.mul_le_mul_right B hm).trans
    ((Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_right _ _))).trans (this.trans hE))

theorem logBound_673 {m g B S C l E d : ℕ} {L ℓ : ℝ} (hm : m ≤ g) (hB : 1 ≤ B) (hS : 4 * g + 2 ≤ S)
    (hE : S * (C + l + 3) * B ≤ E) (hd : 1 ≤ d) (hL : 0 ≤ L) (hValueNonneg_25 : 0 ≤ ℓ) (hℓ : ℓ ≤ l + 1) :
    (m : ℝ) * (B * (d * (1 + Real.log d) ^ B + L) + d) / d + (4 * g + 2) * ℓ + 1 ≤
      E * (L / d + (1 + Real.log d) ^ E) := by
  have hc : 1 ≤ 1 + Real.log d := le_add_of_nonneg_right (Real.log_natCast_nonneg d)
  have hBEImpl : B ≤ E := (Nat.le_mul_of_pos_left B (Nat.mul_pos (by omega) (by omega))).trans hE
  have hDPos : (0 : ℝ) < d := by exact_mod_cast hd
  have hYX : (1 + Real.log d) ^ B ≤ (1 + Real.log d) ^ E := pow_le_pow_right₀ hc hBEImpl
  have hHahnSeriesIdentity : 1 ≤ (1 + Real.log d) ^ B := one_le_pow₀ hc
  have hX1 : 1 ≤ (1 + Real.log d) ^ E := one_le_pow₀ hc
  generalize (1 + Real.log d) ^ B = Y at hYX hHahnSeriesIdentity
  generalize (1 + Real.log d) ^ E = X at hYX hX1
  have e1 : (m : ℝ) * (B * (d * Y + L) + d) / d = m * B * Y + m * B * (L / d) + m := by
    field_simp
  rw [e1]
  have polynomialPadicAlgCl_2 : ((g * B + g + (4 * g + 2) * (l + 1) + 1 : ℕ) : ℝ) ≤ E := by exact_mod_cast (addBound_546 hB hS).trans hE
  have hmBImpl : ((m * B : ℕ) : ℝ) ≤ E := by exact_mod_cast mulLeE hm hB hS hE
  push_cast at polynomialPadicAlgCl_2 hmBImpl
  have hm' : (m : ℝ) ≤ g := by exact_mod_cast hm
  have hDifferentiableOnStrictBound : 0 ≤ L / d := div_nonneg hL hDPos.le
  have a1 : (m : ℝ) * B * Y ≤ g * B * X := by gcongr
  have a2 : (m : ℝ) * B * (L / d) ≤ E * (L / d) := mul_le_mul_of_nonneg_right hmBImpl hDifferentiableOnStrictBound
  have hK : (0 : ℝ) ≤ g + (4 * g + 2) * (l + 1) + 1 := by positivity
  have a3 : (m : ℝ) + (4 * g + 2) * ℓ + 1 ≤ (g + (4 * g + 2) * (l + 1) + 1) * X := by
    have : (4 * (g : ℝ) + 2) * ℓ ≤ (4 * g + 2) * (l + 1) := mul_le_mul_of_nonneg_left hℓ (by positivity)
    exact (by linarith : (m : ℝ) + (4 * g + 2) * ℓ + 1 ≤ g + (4 * g + 2) * (l + 1) + 1).trans
      (le_mul_of_one_le_right hK hX1)
  have a4Impl : ((g : ℝ) * B + g + (4 * g + 2) * (l + 1) + 1) * X ≤ E * X :=
    mul_le_mul_of_nonneg_right polynomialPadicAlgCl_2 (by linarith)
  nlinarith

theorem logBound_651 {B S C l E d : ℕ} {L ℓ : ℝ} (hB : 1 ≤ B) (hS : 1 ≤ S) (hC : 1 ≤ C) (hE : S * (C + l + 3) * B ≤ E)
    (hd : 1 ≤ d) (hL : 0 ≤ L) (hℓ : ℓ ≤ l + 1) :
    (S : ℝ) * ((B * (d * (1 + Real.log d) ^ B + L) + d) / d + ℓ + 1) ≤ E * (L / d + (1 + Real.log d) ^ E) := by
  have hc : 1 ≤ 1 + Real.log d := le_add_of_nonneg_right (Real.log_natCast_nonneg d)
  have h1 : S * B ≤ E := le_trans (by nlinarith [Nat.mul_le_mul_left (S * B) (show 1 ≤ C + l + 3 by omega)]) hE
  have h2 : S * (B + l + 3) ≤ E := by
    have : B + l + 3 ≤ (C + l + 3) * B := by nlinarith
    exact le_trans (by nlinarith [Nat.mul_le_mul_left S this]) hE
  have hBEImpl : B ≤ E := le_trans (Nat.le_mul_of_pos_left B hS) h1
  have hDPos : (0 : ℝ) < d := by exact_mod_cast hd
  have hYX : (1 + Real.log d) ^ B ≤ (1 + Real.log d) ^ E := pow_le_pow_right₀ hc hBEImpl
  have hHahnSeriesIdentity : 1 ≤ (1 + Real.log d) ^ B := one_le_pow₀ hc
  have hX1 : 1 ≤ (1 + Real.log d) ^ E := one_le_pow₀ hc
  generalize (1 + Real.log d) ^ B = Y at hYX hHahnSeriesIdentity
  generalize (1 + Real.log d) ^ E = X at hYX hX1
  have e1 : ((B : ℝ) * (d * Y + L) + d) / d = B * Y + B * (L / d) + 1 := by
    field_simp
  rw [e1]
  have h1Impl : (S : ℝ) * B ≤ E := by exact_mod_cast h1
  have h2' : (S : ℝ) * (B + l + 3) ≤ E := by exact_mod_cast h2
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have hDifferentiableOnStrictBound : 0 ≤ L / d := div_nonneg hL hDPos.le
  have a1 : (S : ℝ) * B * Y ≤ S * B * X := by gcongr
  have a2 : (S : ℝ) * B * (L / d) ≤ E * (L / d) := mul_le_mul_of_nonneg_right h1Impl hDifferentiableOnStrictBound
  have a3 : (S : ℝ) * (ℓ + 2) ≤ S * (l + 3) * X :=
    (mul_le_mul_of_nonneg_left (by linarith) hS0).trans (le_mul_of_one_le_right (by positivity) hX1)
  have a4Impl : (S : ℝ) * (B + l + 3) * X ≤ E * X := mul_le_mul_of_nonneg_right h2' (by linarith)
  nlinarith

theorem logLeAdd_21 {m g T S C l E d : ℕ} {L ℓ : ℝ} (hm : m ≤ g) (hT : 1 ≤ T) (hS : 4 * g + 2 ≤ S)
    (hE : S * (C + l + 3) * T ≤ E) (hd : 1 ≤ d) (hℓ : ℓ ≤ l + 1) :
    (m : ℝ) * (L + T) / d + (4 * g + 2) * ℓ + 1 ≤ m * (L / d) + E := by
  have e1 : (m : ℝ) * (L + T) / d = m * (L / d) + m * T / d := by ring
  rw [e1]
  have h1 : (m : ℝ) * T / d ≤ m * T := div_le_self (by positivity) (by exact_mod_cast hd)
  have hm' : (m : ℝ) ≤ g := by exact_mod_cast hm
  have h2 : (m : ℝ) * T ≤ g * T := mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg T)
  have polynomialPadicAlgCl_2 : ((g * T + g + (4 * g + 2) * (l + 1) + 1 : ℕ) : ℝ) ≤ E := by
    exact_mod_cast (addBound_546 (C := C) hT hS).trans hE
  push_cast at polynomialPadicAlgCl_2
  have h3 : (4 * (g : ℝ) + 2) * ℓ ≤ (4 * g + 2) * (l + 1) := mul_le_mul_of_nonneg_left hℓ (by positivity)
  have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  nlinarith

theorem logLeAddOfNonnegRightLe {B B' d : ℕ} {L : ℝ} (h : B ≤ B') (hd : 1 ≤ d) (hL : 0 ≤ L) :
    logInProof_45 B d L ≤ logInProof_45 B' d L := by
  have hc : 1 ≤ 1 + Real.log d := le_add_of_nonneg_right (Real.log_natCast_nonneg d)
  have hDPos : (0 : ℝ) < d := by exact_mod_cast hd
  unfold logInProof_45
  have : (1 + Real.log d) ^ B ≤ (1 + Real.log d) ^ B' := pow_le_pow_right₀ hc h
  have h0 : (0 : ℝ) ≤ L / d + (1 + Real.log d) ^ B := by positivity
  exact mul_le_mul (by exact_mod_cast h) (by linarith) h0 (Nat.cast_nonneg _)

variable {B S C N E E' : ℕ → ℕ}

theorem impArithmeticGt (hB : ∀ g, 1 ≤ B g) (hS : ∀ g, 4 * g + 2 ≤ S g) (hE : ∀ g, S g * (C g + Nat.log 2 (N g) + 3) * B g ≤ E g)
    (h : IsCMConditionIsAlgebraicCondition (fun g _ => B g + C g) fun g m d L =>
      m * (B g * (d * (1 + Real.log d) ^ B g + L) + d) / d + (4 * g + 2) * Real.log (N g) + 1) :
    IsCMConditionIsAlgebraicCondition (fun g _ => E g) fun g _ d L => logInProof_45 (E g) d L := by
  intro g P T m k r f p q hF hD hP hq F _ _ y hy
  refine (h g P T m k r f p q hF hD hP hq F y hy).imp (Arithmetic.ExplicitHeights.LiftLangCondition.exceptionalInProof
    (addLeE (hB g) (by have := hS g; omega) (hE g))) fun hH => hH.trans (add_le_add le_rfl ?_)
  exact logBound_673 (by have := hF.2.1; omega) (hB g) (hS g) (hE g) Module.finrank_pos (PairLiftTheory.logNonneg_2 F)
    (Real.log_natCast_nonneg _) (logBound_449 _)

theorem valuationLtOne_14 {Q : ℕ → ∀ (P : Pair) (_ : ℕ), (Fin (P.n + 1) → P.K) → Prop} (hB : ∀ g, 1 ≤ B g) (hC : ∀ g, 1 ≤ C g)
    (hS : ∀ g, 4 * g + 2 ≤ S g) (hE : ∀ g, S g * (C g + Nat.log 2 (N g) + 3) * B g ≤ E g)
    (h : PairAlgebraicIndependentCondition Q S (fun g _ => B g + C g) fun g d L =>
      S g * ((B g * (d * (1 + Real.log d) ^ B g + L) + d) / d + Real.log (N g) + 1)) :
    PairAlgebraicIndependentCondition Q E (fun g _ => E g) fun g d L => logInProof_45 (E g) d L := by
  intro g P T m f hF hQ hI F _ _ y hy
  have hS₁ : 1 ≤ S g := by have := hS g; omega
  refine (h g P T m f hF hQ hI F y hy).imp (Arithmetic.ExplicitHeights.LiftLangCondition.exceptionalInProof (addLeE (hB g) hS₁ (hE g)))
    fun hH => hH.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (sLeE (hB g) (hE g))) (PairLiftTheory.valueNonneg_40 P y)
  · exact logBound_651 (hB g) hS₁ (hC g) (hE g) Module.finrank_pos (PairLiftTheory.logNonneg_2 F)
      (logBound_449 _)

theorem addGt_47 (hE : ∀ g, E g ≤ E' g) (h : NumberFieldIdealCondition_6 (fun g _ => E g) fun g d L => logInProof_45 (E g) d L) :
    NumberFieldIdealCondition_6 (fun g _ => E' g) fun g d L => logInProof_45 (E' g) d L := by
  intro g k _ _ θ V b hb n m T f w t h1 h2 h3 h4 h5 h6Impl F _ _ _ x hx hxb
  exact (h g k θ V b hb n m T f h1 h2 h3 h4 h5 h6Impl F x hx hxb).imp (Arithmetic.ExplicitHeights.LiftLangCondition.exceptionalInProof (hE g))
    fun hH => hH.trans (logLeAddOfNonnegRightLe (hE g) Module.finrank_pos (PairLiftTheory.logNonneg_2 F))

theorem elimInProof_3 {T : ℕ → ℕ → ℕ} (hT : ∀ g d, 1 ≤ T g d) (hS : ∀ g, 4 * g + 2 ≤ S g)
    (hE : ∀ g d, S g * (C g + Nat.log 2 (N g) + 3) * T g d ≤ E (g + d))
    (h : IsCMConditionIsAlgebraicCondition (fun g d => T g d + C g) fun g m d L => m * (L + T g d) / d + (4 * g + 2) * Real.log (N g) + 1) :
    DivisorialModels.PairMvPolynomialCondition E := by
  intro g P T' m k r f p q hF hD hP hq F _ _ y hy
  refine (h g P T' m k r f p q hF hD hP hq F y hy).imp (Arithmetic.ExplicitHeights.LiftLangCondition.exceptionalInProof
    (addLeE (hT g _) (by have := hS g; omega) (hE g _))) fun hH => hH.trans (add_le_add le_rfl ?_)
  exact logLeAdd_21 (by have := hF.2.1; omega) (hT g _) (hS g) (hE g _) Module.finrank_pos (logBound_449 _)

end ArithmeticAllDegreesFormCondition_37

open ArithmeticAllDegreesFormCondition_37 in
theorem towerFactorialUnfold : TowerFactorials.ArithmeticAllDegreesFormCondition_37 := by
  intro hT
  have hB : ∀ g, 1 ≤ towerFactorial g := fun g => by unfold towerFactorial; exact oneLeTower _ (by norm_num)
  have hC : ∀ L, 1 ≤ size L := fun L => by unfold size; exact Nat.one_le_two_pow
  unfold AbcStatementPairCondition_2 TowerLogCondition TowerLogCondition_3
  dsimp only
  exact ⟨impArithmeticGt (S := fun g => size (depth g)) (C := fun g => size (countImpl g + 1)) (N := fun g => logSize g) hB
      (fun g => (hT g 0).2.2.1) fun g => (hT g 0).1,
    valuationLtOne_14 (S := fun g => size (depth g)) (C := fun g => size (countImpl g + 1)) (N := fun g => logSize g) hB
      (fun _ => hC _) (fun g => (hT g 0).2.2.1) fun g => (hT g 0).1,
    addGt_47 (E := fun g => towerInProof_3 ((g + 2) ^ 2)) fun g => (hT g 0).2.2.2⟩

end Arithmetic.TowerFactorials

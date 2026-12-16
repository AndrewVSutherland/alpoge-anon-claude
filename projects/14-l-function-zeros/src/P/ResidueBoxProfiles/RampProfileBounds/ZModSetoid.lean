module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ZModEvalIdentity
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.PowTwoNonnegLeSqrtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl
open ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

theorem coeffCondition_35 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] {y : FamImpl w Γ} {R o o' : ℝ}
    (h : CoeffCondition_3 y R o) (ho : o ≤ o') : CoeffCondition_3 y R o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu, hd.trans ho⟩

private theorem powBoundInProof_1807 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) : (2 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
  have hPowEqLeTrans_3 : (2 : ℝ) ^ (2000 : ℕ) ≤ sc.T := by
    have h1 : (2 : ℝ) ^ (2000 : ℕ) ≤ 10 ^ (2000 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h2 : (10 : ℝ) ^ (2000 : ℕ) ≤ 10 ^ (5000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact h1.trans (h2.trans hT.1)
  have h3 := Real.rpow_le_rpow (by positivity) hPowEqLeTrans_3 (by norm_num : (0 : ℝ) ≤ 1 / 2000)
  have h4 : ((2 : ℝ) ^ (2000 : ℕ)) ^ (1 / 2000 : ℝ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  linarith

theorem addLePow_92 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {a b : ℝ} (hab : a ≤ b)
    (hb : b ≤ sc.T ^ (1 / 2000 : ℝ)) : a + b ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hT0Impl : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have hNatCastNonnegIdentity : sc.T ^ (1 / 100 : ℝ) = (sc.T ^ (1 / 2000 : ℝ)) ^ (20 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl]; norm_num
  have hx2 := powBoundInProof_1807 hT
  have hx0 : (0 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg hT0Impl _
  have memComplSingletonIff_6 : (2 : ℝ) ≤ (sc.T ^ (1 / 2000 : ℝ)) ^ (19 : ℕ) :=
    le_trans hx2 (le_self_pow₀ (by linarith) (by norm_num))
  have memComplSingletonIff : 2 * sc.T ^ (1 / 2000 : ℝ) ≤ (sc.T ^ (1 / 2000 : ℝ)) ^ (20 : ℕ) := by
    have := mul_le_mul_of_nonneg_right memComplSingletonIff_6 hx0
    calc 2 * sc.T ^ (1 / 2000 : ℝ) ≤ (sc.T ^ (1 / 2000 : ℝ)) ^ (19 : ℕ) * sc.T ^ (1 / 2000 : ℝ) := this
      _ = (sc.T ^ (1 / 2000 : ℝ)) ^ (20 : ℕ) := by ring
  rw [hNatCastNonnegIdentity]; linarith

theorem mulBoundInProof_254 {c C ρ X r₁ S₁ : ℝ} (hc : 0 < c) (hcCImpl : c ≤ C) (hρ : 0 ≤ ρ) (hr : 0 ≤ r₁)
    (hS : 0 ≤ S₁) (h : C * ρ * X * r₁ ≤ S₁) : c * ρ * X * r₁ ≤ S₁ := by
  rcases le_or_gt 0 X with hX | hX
  · have h1 : 0 ≤ ρ * X * r₁ := by positivity
    have h2 : c * (ρ * X * r₁) ≤ C * (ρ * X * r₁) := mul_le_mul_of_nonneg_right hcCImpl h1
    have h3 : c * ρ * X * r₁ = c * (ρ * X * r₁) := by ring
    have h4 : C * ρ * X * r₁ = C * (ρ * X * r₁) := by ring
    linarith
  · have h1 : 0 ≤ c * ρ * r₁ := by positivity
    have h2 : c * ρ * X * r₁ = X * (c * ρ * r₁) := by ring
    have h3 : X * (c * ρ * r₁) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hX.le h1
    linarith

theorem mulBoundInProof_214 {c C a X r₁ y R₀ : ℝ} (hc : 0 < c) (hcCImpl : c ≤ C) (ha : 0 < a) (hr : 0 ≤ r₁)
    (hy : 0 ≤ y) (hR₀ : 0 ≤ R₀) (h : a * (C * X * r₁ + y) + 2 ≤ R₀) : c * X * r₁ ≤ R₀ / a := by
  rw [le_div_iff₀ ha]
  have h0 : a * (C * X * r₁ + y) = a * (C * X * r₁) + a * y := by ring
  have hay : 0 ≤ a * y := mul_nonneg ha.le hy
  rcases le_or_gt 0 X with hX | hX
  · have h1 : 0 ≤ X * r₁ := mul_nonneg hX hr
    have h2 : c * (X * r₁) ≤ C * (X * r₁) := mul_le_mul_of_nonneg_right hcCImpl h1
    have h3 : a * (c * (X * r₁)) ≤ a * (C * (X * r₁)) := mul_le_mul_of_nonneg_left h2 ha.le
    have h4 : c * X * r₁ * a = a * (c * (X * r₁)) := by ring
    have h5 : a * (C * X * r₁) = a * (C * (X * r₁)) := by ring
    linarith
  · have h1 : 0 ≤ c * r₁ * a := by positivity
    have h2 : c * X * r₁ * a = X * (c * r₁ * a) := by ring
    have h3 : X * (c * r₁ * a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hX.le h1
    linarith

theorem fullConditionLeAdd {ε e Λ κ FullCondition E6 E8 t r₁ sq o realInProof_39 m c : ℝ} (hc : 0 < c) (he : 0 ≤ e) (hΛ : 0 ≤ Λ)
    (hκ : 0 ≤ κ) (h5 : FullCondition ≤ E8) (h6Impl : E6 ≤ E8) (ht : 1 / t ≤ E8) (hPowIdentity_16 : 0 ≤ E8) (hr : 0 ≤ r₁)
    (hsq : 0 ≤ sq) (ho : 0 ≤ o) (hδ : 0 ≤ realInProof_39) (hm : 1 ≤ m) (hSqLeM : sq ≤ m) :
    ε + r₁ * e + r₁ * Λ * κ + FullCondition + 20 * (c * (sq * (o + realInProof_39)) + E6) + 100 / t ≤
      ε + ((20 * c + 200) * E8 + (20 * c + 200) * sq * o + (20 * c + 200) * realInProof_39 +
        (20 * c + 200) * r₁ * (e + Λ * κ)) * m := by
  have hf : 0 ≤ e + Λ * κ := add_nonneg he (mul_nonneg hΛ hκ)
  have hm0 : 0 ≤ m := by linarith
  have hmarkedImpl : 100 / t = 100 * (1 / t) := by ring
  have k1Impl : (20 * c) * (sq * o) ≤ (20 * c + 200) * (sq * o * m) :=
    mul_le_mul (by linarith) (le_mul_of_one_le_right (mul_nonneg hsq ho) hm) (mul_nonneg hsq ho)
      (by linarith)
  have k2Impl : (20 * c) * (sq * realInProof_39) ≤ (20 * c + 200) * (realInProof_39 * m) :=
    mul_le_mul (by linarith) (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hSqLeM hδ)
      (mul_nonneg hsq hδ) (by linarith)
  have k3 : r₁ * (e + Λ * κ) ≤ (20 * c + 200) * (r₁ * (e + Λ * κ) * m) := by
    have h1 : r₁ * (e + Λ * κ) ≤ r₁ * (e + Λ * κ) * m := le_mul_of_one_le_right (mul_nonneg hr hf) hm
    have h2 : 0 ≤ r₁ * (e + Λ * κ) * m := by positivity
    have h3 : r₁ * (e + Λ * κ) * m ≤ (20 * c + 200) * (r₁ * (e + Λ * κ) * m) :=
      le_mul_of_one_le_left h2 (by linarith)
    linarith
  have k4 : 121 * E8 ≤ (20 * c + 200) * (E8 * m) := by
    have h1 : E8 ≤ E8 * m := le_mul_of_one_le_right hPowIdentity_16 hm
    have h2 : 121 * (E8 * m) ≤ (20 * c + 200) * (E8 * m) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have valuationEqOne_5 : ε + ((20 * c + 200) * E8 + (20 * c + 200) * sq * o + (20 * c + 200) * realInProof_39 +
      (20 * c + 200) * r₁ * (e + Λ * κ)) * m = ε + (20 * c + 200) * (E8 * m) +
      (20 * c + 200) * (sq * o * m) + (20 * c + 200) * (realInProof_39 * m) +
      (20 * c + 200) * (r₁ * (e + Λ * κ) * m) := by ring
  have toFunInvFun_2 : ε + r₁ * e + r₁ * Λ * κ + FullCondition + 20 * (c * (sq * (o + realInProof_39)) + E6) + 100 / t =
      ε + r₁ * (e + Λ * κ) + FullCondition + (20 * c) * (sq * o) + (20 * c) * (sq * realInProof_39) + 20 * E6 +
      100 * (1 / t) := by rw [hmarkedImpl]; ring
  rw [valuationEqOne_5, toFunInvFun_2]
  linarith

theorem zModSetoid {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {β : ℝ} {r : ℕ} (hr : 1 ≤ r) {q q' elimInProof_9 q₁' : ℕ} [NeZero q] [NeZero q'] [NeZero elimInProof_9]
    [NeZero q₁'] (realInProof_71 : (artinLSeriesCutOutInWeight β r : ℝ) + 2 * r ≤ sc.T)
    (y : FamImpl w (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => q)) (Y : FamImpl w (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => q₁'))
    {ε S Λ e : ℝ} (h : Le zMod_2 y Y ε) (hy : distLeAdd y S Λ e)
    (hS : Real.log (∏ _x : SubringOrderExponentTestData Φ β r, (q : ℝ)) ≤ S)
    (hQ' : (elimInProof_9 : ℝ) * sc.T ^ 4 ≤ q')
    (hq : 3 ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * (elimInProof_9 : ℝ) * sc.T ^ 4 ≤ q₁')
    (differentiableOnEqExp : Real.log (∏ _x : SubringOrderExponentTestData Φ β r, (q' : ℝ)) + Real.log (∏ _x : SubringOrderExponentTestData Φ β r, (q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (v : SpecAlgebraicClosureCarrier)
    (hvImpl : ∀ u : ℤ, v = some u → |u| ≤ 2) :
    Le zMod_2 (setoidInProof v q' y) (setoidInProof v elimInProof_9 Y) (ε + e + Λ * ZeroFreeHalfPlane.toFunToLex (sc.T ^ (-3 : ℝ)) S + ResidueFamilyEstimates.oneInProof sc 5) := by
  have kInProof : (0 : ℝ) < (artinLSeriesCutOutInWeight_2 β r : ℝ) := by
    have : 0 < artinLSeriesCutOutInWeight_2 β r := by unfold artinLSeriesCutOutInWeight_2; omega
    exact_mod_cast this
  have algebraMapInProof_148 : (1 : ℝ) ≤ (artinLSeriesCutOutInWeight_2 β r : ℝ) := by
    have : 1 ≤ artinLSeriesCutOutInWeight_2 β r := by unfold artinLSeriesCutOutInWeight_2; omega
    exact_mod_cast this
  have h1 := FamilyOperations.actSmul h (artinLSeriesCutOutInWeight_2 β r : ℝ≥0)
  have h2 := FamilyOperations.smulInProof (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) hy
  have h3 := ShiftedCoefficientFamilies.zModEvalIdentity (Φ := Φ × Fin (r + 1)) (r := artinLSeriesCutOutInWeight β r) (Q := fun _ => q)
    (q := fun _ => q₁') (Q' := fun _ => q') (q' := fun _ => elimInProof_9) hscImpl v hvImpl (2 * r : ℝ≥0)
    (by push_cast; linarith) _ _ h1 h2 hS (fun _ => hQ') (fun _ _ => hq) differentiableOnEqExp hnm
  have h4 := FamilyOperations.actSmul h3 ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹)
  unfold setoidInProof
  refine FamilyOperations.actInProof h4 ?_
  have hExpIdentity_6 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := Real.rpow_nonneg (by linarith [hscImpl.1, (by positivity : (0:ℝ) < 10 ^ 5000)]) _
  push_cast
  rw [mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ kInProof.ne', one_mul, one_mul, one_mul]
  have : ((artinLSeriesCutOutInWeight_2 β r : ℝ))⁻¹ * ResidueFamilyEstimates.oneInProof sc 5 ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
    calc ((artinLSeriesCutOutInWeight_2 β r : ℝ))⁻¹ * ResidueFamilyEstimates.oneInProof sc 5 ≤ 1 * ResidueFamilyEstimates.oneInProof sc 5 :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ algebraMapInProof_148) hExpIdentity_6
      _ = ResidueFamilyEstimates.oneInProof sc 5 := one_mul _
  linarith

end ArtinLSeries.PowTwoNonnegLeSqrtTheory

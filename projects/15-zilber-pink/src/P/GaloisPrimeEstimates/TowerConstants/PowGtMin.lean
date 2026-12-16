module
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import P.GaloisPrimeEstimates.PrimeFamilies.LamMatrix
public import P.GaloisPrimeEstimates.TowerConstants.CoeNonnegPrimes
public import P.GaloisPrimeEstimates.ProfileRealization.ShapesTsubZero

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem powGtMin (w : PairMemDomUpperData) {ω : TotalDegreeRegularCondition} {S G Θ B e : ℝ} {n h q q₁ : ℕ} [NeZero q] [NeZero q₁]
    (hreg : UltrafilterFilterAtTopUniformOnData ω S G) (hh : (2 : ℝ) ^ h ≤ S ^ ((1 : ℝ) / 4)) (hΘ : 1 ≤ Θ) (hSBound_6 : Θ ≤ S)
    (hq₁ : q₁ = q * ⌈S ^ 20⌉₊ ^ (2 * h)) (elimSym_2 : MatrixPosCardBitsData ω S n fun _ : Fin (2 ^ h) => q)
    (unitInProof_3 : MatrixPosCardBitsData ω S n fun _ : Unit => q₁) {a : Nat.Primes → ℕ → ℝ → ℝ≥0}
    (ha : ∀ P ∈ ω.S, MeasurableCondition n (a P)) (realInProof_87 : ∀ P ∈ ω.S, ∀ m μ, (a P m μ : ℝ) ≤ Θ)
    (hB : B + h * S ^ 46 ≤ G) (he : (2 : ℝ) ^ h * (e + 3 * h / S) ≤ 1)
    (unitInProof_2 : w.SrcCompatAevalIffTgtData ω S n (fun P (_ : Unit) => a P) (fun _ => q₁) B e) :
    w.SrcCompatAevalIffTgtData ω S n (fun P (α : Fin (2 ^ h)) m μ => min 1 (Real.toNNReal ((2 : ℝ) ^ h * a P m μ / Θ - α)))
      (fun _ => q) ((2 : ℝ) ^ h / Θ * (B + h * S ^ 46)) ((2 : ℝ) ^ h / Θ * (e + 3 * h / S) + 1 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hFrameIdentity_4 : (0 : ℝ) ≤ Θ := by linarith
  have hPowEqLeRfl : 2 * (2 : ℝ) ^ h ≤ S := by
    set u := S ^ ((1 : ℝ) / 4) with hu
    have hu0 : 0 ≤ u := Real.rpow_nonneg hS0.le _
    have hPowIdentity_10 : u ^ 4 = S := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hS0.le]
      norm_num
    have hu2 : 2 ≤ u := by
      by_contra hc'
      have hc : u < 2 := lt_of_not_ge hc'
      have := pow_lt_pow_left₀ hc hu0 (by norm_num : (4 : ℕ) ≠ 0)
      norm_num at this
      linarith
    have hu3 : (8 : ℝ) ≤ u ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hu2 3
      norm_num at this
      linarith
    have : 2 * u ≤ u ^ 4 := by nlinarith
    linarith
  have hPowEqBy_37 : 3 * S ^ 30 ≤ S ^ 46 := by
    have expInProof_148 : S ≤ S ^ 16 := le_self_pow₀ (by linarith) (by norm_num)
    have : S ^ 46 = S ^ 30 * S ^ 16 := by ring
    rw [this]
    have : (0 : ℝ) ≤ S ^ 30 := by positivity
    nlinarith
  have hPowLeA : (0 : ℝ) ≤ S ^ 30 := by positivity
  have he1 : e + 3 * h / S ≤ 1 := by
    rcases le_or_gt (e + 3 * h / S) 0 with hx | hx
    · linarith
    · have : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
      nlinarith
  have hCardEqBy_2 : (3 * h : ℝ) * S ^ 30 ≤ h * S ^ 46 := by
    have : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    nlinarith
  set c0 : ℕ := ⌈S ^ 20⌉₊ with hc0
  have hPowEqLeCeil_5 : S ^ 20 ≤ c0 := Nat.le_ceil _
  have hCeilPosIdentity : 0 < c0 := Nat.ceil_pos.2 (by positivity)
  have hCastPosIdentity : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hQne : ∀ k, NeZero (q * c0 ^ k) := fun k => ⟨(Nat.mul_pos hCastPosIdentity (pow_pos hCeilPosIdentity k)).ne'⟩
  have hToNNReal : MatrixPosCardBitsData ω S n fun _ : Unit => q := fun _ => elimSym_2 ⟨0, by positivity⟩
  have hPowIdentity_99 : ∀ k ≤ 2 * h, MatrixPosCardBitsData ω S n fun _ : Unit => q * c0 ^ k := fun k hk =>
    qGt hToNNReal (hq₁ ▸ unitInProof_3) hCastPosIdentity (Nat.le_mul_of_pos_right _ (pow_pos hCeilPosIdentity k))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hCeilPosIdentity hk))
  have hPowIdentity_108 : ∀ k, ((q * c0 ^ k : ℕ) : ℝ) * S ^ 20 ≤ ((q * c0 ^ (k + 1) : ℕ) : ℝ) := fun k => by
    push_cast
    have : (0 : ℝ) ≤ q * c0 ^ k := by positivity
    calc (q : ℝ) * c0 ^ k * S ^ 20 ≤ q * c0 ^ k * c0 := mul_le_mul_of_nonneg_left hPowEqLeCeil_5 this
      _ = q * c0 ^ (k + 1) := by ring
  have hnPImpl : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ S := fun P hP => by
    have h1 := (hToNNReal ()).2 P hP
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ n := by
      have : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
      positivity
    have hValueNonneg_28 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    have : ((P : ℕ) : ℝ) ^ n ≤ q := by nlinarith
    calc (n : ℝ) * Real.log ((P : ℕ) : ℝ) = Real.log (((P : ℕ) : ℝ) ^ n) := by rw [Real.log_pow]
      _ ≤ Real.log q := Real.log_le_log hP0 this
      _ ≤ S := (hToNNReal ()).1
  have binaryPolynomialLam : ∀ r, r ≤ h → w.SrcCompatAevalIffTgtData ω S n (fun P (β : Fin (2 ^ r)) m μ => cardBound_2 (Θ.toNNReal / 2 ^ r) β (a P m μ))
      (fun _ => q * c0 ^ (2 * (h - r))) (B + 3 * r * S ^ 30) (e + 3 * r / S) := by
    intro r
    induction r with
    | zero =>
      intro _
      have e0 : Unit ≃ Fin (2 ^ 0) := ⟨fun _ => ⟨0, by norm_num⟩, fun _ => (), fun _ => rfl, fun k =>
        Fin.ext (by have := k.2; simp only [pow_zero, Nat.lt_one_iff] at this; simp)⟩
      have hLeMinIdentity : MeasurableConditionCardCondition ω S n fun P (_ : Unit) => a P :=
        ⟨fun P hP => ⟨fun _ => ha P hP, fun _ m μ => (realInProof_87 P hP m μ).trans hSBound_6⟩, by simp; linarith, hnPImpl⟩
      have h0 := (unitInProof_2.primesInProof_4 (q' := fun _ => q * c0 ^ (2 * (h - 0))) (by funext; simp [hq₁])).reindexImpl
        hLeMinIdentity e0 (q' := fun _ => q * c0 ^ (2 * (h - 0)))
      refine (h0.primesInProof_3 fun P hP => ?_).mono (by simp) (by simp)
      funext β m μ
      have hβ : (β : ℕ) = 0 := by
        have := β.2
        simp only [pow_zero, Nat.lt_one_iff] at this
        exact this
      have hx : a P m μ ≤ Θ.toNNReal := by
        rw [Real.le_toNNReal_iff_coe_le hFrameIdentity_4]
        exact realInProof_87 P hP m μ
      simp only [Function.comp_apply, hβ, cardBound_2, pow_zero, div_one, Nat.cast_zero, zero_mul, tsub_zero]
      exact (min_eq_right hx).symm
    | succ r ih =>
      intro hr1
      have ih' := ih (by omega)
      have ht2Impl : Θ.toNNReal / 2 ^ r = 2 * (Θ.toNNReal / 2 ^ (r + 1)) := by
        apply NNReal.eq
        push_cast
        ring
      rw [ht2Impl] at ih'
      have hLe_88 : (r : ℝ) + 1 ≤ h := by exact_mod_cast hr1
      have ht : 2 * ((Θ.toNNReal / 2 ^ (r + 1) : ℝ≥0) : ℝ) ≤ S := by
        have h1 : 2 * ((Θ.toNNReal / 2 ^ (r + 1) : ℝ≥0) : ℝ) = Θ / 2 ^ r := by
          rw [NNReal.coe_div, Real.coe_toNNReal _ hFrameIdentity_4]
          push_cast
          ring
        rw [h1]
        exact (div_le_self hFrameIdentity_4 (one_le_pow₀ (by norm_num))).trans hSBound_6
      have hr : 2 * (2 : ℝ) ^ (r + 1) ≤ S := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr1
        linarith
      have e1 : 2 * (h - r) = (2 * (h - r) - 1) + 1 := by omega
      have e2 : 2 * (h - r) - 1 = 2 * (h - (r + 1)) + 1 := by omega
      have h01Impl : ((q * c0 ^ (2 * (h - r) - 1) : ℕ) : ℝ) * S ^ 20 ≤ ((q * c0 ^ (2 * (h - r)) : ℕ) : ℝ) := by
        have := hPowIdentity_108 (2 * (h - r) - 1)
        rwa [← e1] at this
      have h12 : ((q * c0 ^ (2 * (h - (r + 1))) : ℕ) : ℝ) * S ^ 20 ≤ ((q * c0 ^ (2 * (h - r) - 1) : ℕ) : ℝ) := by
        have := hPowIdentity_108 (2 * (h - (r + 1)))
        rwa [← e2] at this
      have hB' : B + 3 * r * S ^ 30 + 2 * S ^ 30 ≤ G := by
        nlinarith [mul_le_mul_of_nonneg_right hLe_88 hPowLeA]
      have heImpl : e + 3 * r / S + 2 / S ≤ 1 := by
        have h1 : (3 * (r : ℝ) + 2) / S ≤ 3 * h / S := by
          gcongr
          linarith
        have h2 : e + 3 * r / S + 2 / S = e + (3 * r + 2) / S := by ring
        linarith
      have weierstrassCurve_31 := PairMemDomUpperData.SrcCompatAevalIffTgtData.powGtCardBound hreg ha hnPImpl ht hr (Q₀ := q * c0 ^ (2 * (h - r)))
        (Q₁ := q * c0 ^ (2 * (h - r) - 1)) (Q₂ := q * c0 ^ (2 * (h - (r + 1)))) (hPowIdentity_99 _ (by omega))
        (hPowIdentity_99 _ (by omega)) (hPowIdentity_99 _ (by omega)) h01Impl h12 hB' heImpl ih'
      refine weierstrassCurve_31.mono ?_ ?_
      · push_cast
        linarith
      · push_cast
        have : 3 * ((r : ℝ) + 1) / S = 3 * r / S + 3 / S := by ring
        linarith
  have hH : w.SrcCompatAevalIffTgtData ω S n (fun P (β : Fin (2 ^ h)) m μ => cardBound_2 (Θ.toNNReal / 2 ^ h) β (a P m μ)) (fun _ => q)
      (B + 3 * h * S ^ 30) (e + 3 * h / S) := (binaryPolynomialLam h le_rfl).primesInProof_4 (by funext; simp)
  have hZeroLtIffIdentity : 0 < Θ := by linarith
  set c : ℝ≥0 := ((2 : ℝ) ^ h / Θ).toNNReal with hCEqAdd
  have hc : (c : ℝ) = 2 ^ h / Θ := Real.coe_toNNReal _ (by positivity)
  have hcle : (c : ℝ) ≤ 2 ^ h := by
    rw [hc]
    exact div_le_self (by positivity) hΘ
  have hp0 : (0 : ℝ) < 2 ^ h := by positivity
  have hCardBoundEqBy_2 : MeasurableConditionCardCondition ω S n fun P (β : Fin (2 ^ h)) m μ => cardBound_2 (Θ.toNNReal / 2 ^ h) β (a P m μ) := by
    refine ⟨fun P hP => ⟨fun β => (ha P hP).cardBound_2 _ _, fun β m μ => ?_⟩, ?_, hnPImpl⟩
    · have h1 : ((cardBound_2 (Θ.toNNReal / 2 ^ h) β (a P m μ) : ℝ≥0) : ℝ) ≤ ((Θ.toNNReal / 2 ^ h : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.2 (stepBoundInProof_4 _ _ _)
      have h2 : ((Θ.toNNReal / 2 ^ h : ℝ≥0) : ℝ) ≤ Θ := by
        rw [NNReal.coe_div, Real.coe_toNNReal _ hFrameIdentity_4]
        push_cast
        exact div_le_self hFrameIdentity_4 (one_le_pow₀ (by norm_num))
      linarith
    · simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      linarith
  have hCardBoundEqBy : MeasurableConditionCardCondition ω S n (c • fun P (β : Fin (2 ^ h)) m μ => cardBound_2 (Θ.toNNReal / 2 ^ h) β (a P m μ)) := by
    refine ⟨fun P hP => ⟨fun β => ((ha P hP).cardBound_2 _ _).algebraMapInProof_6 c, fun β m μ => ?_⟩, hCardBoundEqBy_2.2.1, hnPImpl⟩
    show ((c * cardBound_2 (Θ.toNNReal / 2 ^ h) β (a P m μ) : ℝ≥0) : ℝ) ≤ S
    rw [hCEqAdd, toNNRealEqMin hZeroLtIffIdentity]
    have : ((min 1 (Real.toNNReal ((2 : ℝ) ^ h * a P m μ / Θ - (β : ℕ))) : ℝ≥0) : ℝ) ≤ 1 := by
      exact_mod_cast min_le_left _ _
    linarith
  have hce : (c : ℝ) * (e + 3 * h / S) ≤ 1 := by
    rw [hc]
    rcases le_or_gt (e + 3 * h / S) 0 with hx | hx
    · have : (0 : ℝ) ≤ 2 ^ h / Θ := by positivity
      nlinarith
    · have : (2 : ℝ) ^ h / Θ ≤ 2 ^ h := div_le_self (by positivity) hΘ
      nlinarith
  have hfin : w.SrcCompatAevalIffTgtData ω S n (c • fun P (β : Fin (2 ^ h)) m μ => cardBound_2 (Θ.toNNReal / 2 ^ h) β (a P m μ))
      (fun _ => q) (c * (B + 3 * h * S ^ 30)) (c * (e + 3 * h / S) + 1 / S) := by
    intro X hX
    exact (hH X hX).smul hreg (lamMatrix (by linarith) hCardBoundEqBy_2 elimSym_2 hX) (by linarith)
      (lamMatrix (by linarith) hCardBoundEqBy elimSym_2 hX) (by linarith) he1 hce
  refine (hfin.primesInProof_3 fun P _ => ?_).mono ?_ ?_
  · funext β m μ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact toNNRealEqMin hZeroLtIffIdentity h β (a P m μ)
  · rw [hc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [hc]

end ZeroFreeHalfPlane

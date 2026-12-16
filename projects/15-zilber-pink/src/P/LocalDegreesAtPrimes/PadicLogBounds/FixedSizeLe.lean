module

public import P.LocalDegreesAtPrimes.PrimeWeightedDegrees.AtTop3
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.PsiLeSupp
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.RBound
public import P.LocalDegreesAtPrimes.PadicLogBounds.SumRed
public import P.LocalDegreesAtPrimes.PadicLogBounds.PowBound

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.ModelCondition
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry RadialMetricAction

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)

theorem inlInrCastPos {y : A.M.F} {R N : ℕ} (hN : 0 < N) (h : BinaryForms.IsIntegerStepWithin y R) : StepLogCondition y (N : ℝ)⁻¹ R := by
  obtain ⟨h1, h2, h3⟩ := h
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun a => ?_, h2, fun a ha => ?_⟩
  · have e : a / (N : ℝ)⁻¹ = a * N := by rw [div_inv_eq_mul]
    rw [e]
    have c1 : a * N ≤ (⌈a * N⌉ : ℝ) := Int.le_ceil _
    have c2 : ⌈a * (N : ℝ)⌉ ≤ ⌈a⌉ * (N : ℤ) := Int.ceil_le.mpr (by
      push_cast; exact mul_le_mul_of_nonneg_right (Int.le_ceil a) hN'.le)
    have hAddEqBy : (⌈a * (N : ℝ)⌉ : ℝ) ≤ (⌈a⌉ : ℝ) * N := by exact_mod_cast c2
    have hab : a ≤ (N : ℝ)⁻¹ * ⌈a * N⌉ := by
      calc a = (N : ℝ)⁻¹ * (a * N) := by field_simp
        _ ≤ (N : ℝ)⁻¹ * ⌈a * N⌉ := mul_le_mul_of_nonneg_left c1 (inv_nonneg.mpr hN'.le)
    have hb : (N : ℝ)⁻¹ * ⌈a * N⌉ ≤ (⌈a⌉ : ℝ) := by
      calc (N : ℝ)⁻¹ * ⌈a * N⌉ ≤ (N : ℝ)⁻¹ * ((⌈a⌉ : ℝ) * N) :=
            mul_le_mul_of_nonneg_left hAddEqBy (inv_nonneg.mpr hN'.le)
        _ = ⌈a⌉ := by field_simp
    have hc : ⌈(N : ℝ)⁻¹ * ⌈a * N⌉⌉ = ⌈a⌉ :=
      le_antisymm (Int.ceil_le.mpr hb) (Int.ceil_mono hab)
    rw [h1 a, h1 ((N : ℝ)⁻¹ * ⌈a * N⌉), hc]
  · rw [h1 a]
    have hlt : (R : ℤ) < ⌈a⌉ := Int.lt_ceil.mpr (by exact_mod_cast ha)
    have hle : ((R : ℝ) + 1) ≤ (⌈a⌉ : ℝ) := by
      have : (R : ℤ) + 1 ≤ ⌈a⌉ := hlt
      exact_mod_cast this
    apply le_antisymm _ bot_le
    calc y.step (⌈a⌉ : ℝ) ≤ y.step ((R : ℝ) + 1) := y.anti hle
      _ = ⊥ := h3

theorem suppLogLeLog {B : ℕ} [NeZero B] {I : Fin B → Finset MixedAlphabetIndex}
    (hI : Pairwise fun i j => Disjoint (I i) (I j)) (ν : CharZeroInjectiveCondition A) (c : Nat.Primes → Fin B) {a : ℝ}
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ adjoinLeSubmodule (coordinatePartition (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (size_le : ∀ i, CastRingHomSeparableCondition.size ν c i ≤ a) {C : ℝ} (hC : 18 * 96 + 33 ≤ C)
    {y : A.M.F} {R : ℕ} (xEqZero : A.IsFiniteStepGenerated y) (realInProof_63 : ∀ N : ℕ, 0 < N → StepLogCondition y (N : ℝ)⁻¹ R)
    (hctr : radius y.shiftByNegFirstMoment ≤ R) :
    -d.suppLog ν y ≤ 5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * radius y.shiftByNegFirstMoment +
      C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a) := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast NeZero.pos B
  obtain ⟨hBBound_7, hPowBound_176, hAddBound_15, expInProof_153, indepInProof_46⟩ := powBoundInProof_860 hB1
  have ha0 : 0 ≤ a := le_trans (CastRingHomSeparableCondition.sizeNonneg ν c ⟨0, NeZero.pos B⟩) (size_le _)
  have hn0Impl : 0 ≤ radius y.shiftByNegFirstMoment := dist_nonneg
  have hR0Impl : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hLogIdentity_3 : Real.log 2 ≤ Real.log (2 + R * B * a) :=
    Real.log_le_log (by norm_num) (by have h0 : 0 ≤ (R : ℝ) * B * a := (by positivity); linarith)
  have hl2Impl : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hℓ : (1 / 2 : ℝ) ≤ Real.log (2 + R * B * a) := le_trans hl2Impl hLogIdentity_3
  have finsuppSingle_53 : -d.suppLog ν y ≤ B * a * radius y.shiftByNegFirstMoment := by
    have := CastRingHomSeparableCondition.suppLogLeMul d ν c size_le Finset.univ xEqZero
    rwa [CastRingHomSeparableCondition.univEqFinrankIdentity] at this
  have coefficientNormInProof : 0 ≤ 5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * radius y.shiftByNegFirstMoment := by positivity
  have hC0Impl : (0 : ℝ) ≤ C := by linarith
  by_cases hcaseImpl : a ≤ 1 ∨ R = 0
  · have h1 : (B : ℝ) * a * radius y.shiftByNegFirstMoment ≤ B * R := by
      rcases hcaseImpl with h | h
      · have : a * radius y.shiftByNegFirstMoment ≤ 1 * R := mul_le_mul h hctr hn0Impl (by norm_num)
        have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg B : (0 : ℝ) ≤ B)
        linarith
      · have : radius y.shiftByNegFirstMoment ≤ 0 := by rw [h] at hctr; simpa using hctr
        have : radius y.shiftByNegFirstMoment = 0 := le_antisymm this hn0Impl
        rw [this, h]; simp
    have h2 : (B : ℝ) * R ≤ (B : ℝ) ^ (3 / 2 : ℝ) * R := mul_le_mul_of_nonneg_right indepInProof_46 hR0Impl
    have h3 : (B : ℝ) ^ (3 / 2 : ℝ) * R ≤ C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a) := by
      have hp : 0 ≤ (B : ℝ) ^ (3 / 2 : ℝ) * R := by positivity
      have : (1 : ℝ) ≤ C * Real.log (2 + R * B * a) := by
        have := mul_le_mul (show (1761 : ℝ) ≤ C by linarith) hℓ (by norm_num) hC0Impl
        linarith
      have := mul_le_mul_of_nonneg_left this hp
      linarith
    linarith
  · push_neg at hcaseImpl
    obtain ⟨ha1Impl, hAevalDistinct_5⟩ := hcaseImpl
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hAevalDistinct_5
    have ha : 0 < a := by linarith
    set β := (B : ℝ) ^ (3 / 4 : ℝ) with hAddIdentity_9
    set N := ⌈2 * (B : ℝ) * a ^ 2⌉₊ with hXIdentity_2
    have hExpEqLeCeil_3 : 2 * (B : ℝ) * a ^ 2 ≤ N := Nat.le_ceil _
    have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    set δ := (N : ℝ)⁻¹ with hAddIdentity_8
    have hδ : 0 < δ := inv_pos.mpr hN'
    have hAevalEqNeZero : ((R * N : ℕ) : ℝ) * δ = R := by rw [hAddIdentity_8]; push_cast; field_simp
    have hr1 : (1 : ℝ) ≤ ((R * N : ℕ) : ℝ) := by
      have : 1 ≤ R * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hAevalDistinct_5 hN.ne')
      exact_mod_cast this
    have hr : δ ≤ ((R * N : ℕ) : ℝ) * δ := le_mul_of_one_le_left hδ.le hr1
    set ϱ := radius y.shiftByNegFirstMoment + 1 / a with sumUnivTwo
    have hLamBound_3 : 0 < ϱ := by positivity
    have realInProof_140 : 1 ≤ a * ϱ := by
      rw [sumUnivTwo, mul_add, mul_one_div_cancel ha.ne']
      have := mul_nonneg ha.le hn0Impl
      linarith
    set Λ := 2 * β * a / ϱ with expInProof_162
    have hΛ : 0 < Λ := by positivity
    set ε := 96 * (((R * N : ℕ) : ℝ) * δ) * Real.log (2 * (((R * N : ℕ) : ℝ) * δ) / δ) / 2 +
      3 / 2 * Λ * (((R * N : ℕ) : ℝ) * δ) * δ with univErase_21
    have hLogEqLogExp : 0 ≤ Real.log (2 * (((R * N : ℕ) : ℝ) * δ) / δ) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hδ]; linarith
    have hε : 0 < ε := by
      have : 0 < 3 / 2 * Λ * (((R * N : ℕ) : ℝ) * δ) * δ := by positivity
      have : 0 ≤ 96 * (((R * N : ℕ) : ℝ) * δ) * Real.log (2 * (((R * N : ℕ) : ℝ) * δ) / δ) / 2 := by
        positivity
      linarith
    have hz : y ∈ CastRingHomSeparableCondition.TendstoFinsetSumCondition A δ (((R * N : ℕ) : ℝ) * δ) := ⟨xEqZero, by rw [hAevalEqNeZero]; exact realInProof_63 N hN⟩
    obtain ⟨t, ht, hbdImpl⟩ := CastRingHomSeparableCondition.ptsLeEval d ν c hI fixed size_le (sumRed d le_rfl) hδ hΛ hε hr
      le_rfl hz
    have hPowIdentity_66 : β ^ 2 = (B : ℝ) * √(B : ℝ) := by rw [hBBound_7, hPowBound_176]
    have hch := powBoundInProof_484 hAddBound_15 hPowIdentity_66 (Nat.cast_nonneg B) ha hLamBound_3 hε.le rfl ht
    have hPowEqBy_760 : radius y.shiftByNegFirstMoment ^ 2 ≤ ϱ ^ 2 := by
      have : radius y.shiftByNegFirstMoment ≤ ϱ := by
        have h0 : 0 < 1 / a := (by positivity)
        rw [sumUnivTwo]; linarith
      exact pow_le_pow_left₀ hn0Impl this 2
    have hPowEqMulLeMulOfNonnegLeft_23 : Λ / 2 * radius y.shiftByNegFirstMoment ^ 2 ≤ Λ / 2 * ϱ ^ 2 := mul_le_mul_of_nonneg_left hPowEqBy_760 (by positivity)
    have hSubMemPow : ε ≤ 192 * R * Real.log (2 + R * B * a) + 3 / 2 * R := by
      have e1 : 2 * (R : ℝ) / δ = 2 * R * N := by
        rw [hAddIdentity_8, div_inv_eq_mul]
      have hm := logBound_98 hR1 hB1 ha1Impl.le
      have hAddEqDivLeIff : Λ * δ ≤ 1 := by
        rw [expInProof_162, hAddIdentity_8, div_mul_eq_mul_div, div_le_one (by positivity)]
        have h1 : 2 * β * a ≤ 2 * B * a := by
          have := mul_le_mul_of_nonneg_right expInProof_153 ha.le
          linarith
        have h2 : 2 * (B : ℝ) * a ≤ 2 * B * a ^ 2 * ϱ := by
          have : 2 * (B : ℝ) * a * 1 ≤ 2 * B * a * (a * ϱ) := mul_le_mul_of_nonneg_left realInProof_140 (by positivity)
          linarith
        have h3 : 2 * (B : ℝ) * a ^ 2 * ϱ ≤ N * ϱ := mul_le_mul_of_nonneg_right hExpEqLeCeil_3 hLamBound_3.le
        calc 2 * β * a * (N : ℝ)⁻¹ ≤ (N * ϱ) * (N : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hN'.le)
          _ = ϱ := by field_simp
      rw [univErase_21, hAevalEqNeZero, e1]
      have : 3 / 2 * Λ * R * δ ≤ 3 / 2 * R := by
        have := mul_le_mul_of_nonneg_left hAddEqDivLeIff (by positivity : (0 : ℝ) ≤ 3 / 2 * R)
        linarith
      have : 96 * (R : ℝ) * Real.log (2 * R * N) / 2 ≤ 192 * R * Real.log (2 + R * B * a) := by
        have := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 48 * R)
        linarith
      linarith
    have hsum : -d.suppLog ν y ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by linarith
    have hValueNonneg_57 : 3 * β * a * ϱ = 3 * β * a * radius y.shiftByNegFirstMoment + 3 * β := by
      rw [sumUnivTwo]; field_simp
    have hMulBound_33 : 3 * β ≤ 3 * β ^ 2 * R := by
      have e1 : β * 1 ≤ β * β := mul_le_mul_of_nonneg_left hAddBound_15 (by linarith)
      have e2 : β ^ 2 * 1 ≤ β ^ 2 * R := mul_le_mul_of_nonneg_left hR1 (sq_nonneg _)
      have e3Impl : β ^ 2 = β * β := sq β
      linarith [e1, e2, e3Impl]
    have filterInProof_54 : 0 ≤ β ^ 2 := sq_nonneg β
    have h9Impl : 9 * β ^ 2 * ε ≤ 9 * β ^ 2 * (192 * R * Real.log (2 + R * B * a) + 3 / 2 * R) :=
      mul_le_mul_of_nonneg_left hSubMemPow (by positivity)
    have hfin : -d.suppLog ν y ≤ 3 * β * a * radius y.shiftByNegFirstMoment + 1761 * β ^ 2 * R * Real.log (2 + R * B * a) := by
      have : 33 / 2 * β ^ 2 * R ≤ 33 * β ^ 2 * R * Real.log (2 + R * B * a) := by
        have hp : 0 ≤ β ^ 2 * R := by positivity
        have := mul_le_mul_of_nonneg_left hℓ hp
        linarith
      linarith
    rw [hBBound_7] at hfin
    have hp : 0 ≤ (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a) := by
      have : 0 ≤ Real.log (2 + R * B * a) := by linarith
      positivity
    have h5 : 3 * β * a * radius y.shiftByNegFirstMoment ≤ 5 * β * a * radius y.shiftByNegFirstMoment := by
      have : 0 ≤ β * a * radius y.shiftByNegFirstMoment := by positivity
      linarith
    have h6Impl : 1761 * ((B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a)) ≤
        C * ((B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a)) := mul_le_mul_of_nonneg_right (by linarith) hp
    linarith

theorem fixedSizeLe {C : ℝ} (hC : 18 * 96 + 33 ≤ C) : d.SubgroupEquivPrimesCondition C := by
  intro B I g ν c a hI hfix hsize y R xEqZero hy
  haveI : NeZero B := ⟨by rintro rfl; exact (c ⟨2, Nat.prime_two⟩).elim0⟩
  have hCastToBlocks : ∀ ℓ ∈ (CastRingHomSeparableCondition.move ν g⁻¹).supp, ∀ h ∈ adjoinLeSubmodule (coordinatePartition (I (c ℓ))),
      h • (CastRingHomSeparableCondition.move ν g⁻¹).n ℓ = (CastRingHomSeparableCondition.move ν g⁻¹).n ℓ := by
    intro ℓ hℓ h hh
    show h • (g⁻¹ • ν.n ℓ) = g⁻¹ • ν.n ℓ
    have := hfix ℓ hℓ h hh
    calc h • (g⁻¹ • ν.n ℓ) = g⁻¹ • ((g * h * g⁻¹) • ν.n ℓ) := by
          rw [smul_smul, smul_smul]; congr 1; group
      _ = g⁻¹ • ν.n ℓ := by rw [this]
  have hsize' : ∀ i, CastRingHomSeparableCondition.size (CastRingHomSeparableCondition.move ν g⁻¹) c i ≤ a := fun i => by
    rw [CastRingHomSeparableCondition.sizeIdentity_4]; exact hsize i
  have key := suppLogLeLog d hI (CastRingHomSeparableCondition.move ν g⁻¹) c hCastToBlocks hsize' hC
    (y := A.toGaussianGeometry.actFiltration g⁻¹ y) (xEqZero.valuationStrictBound g⁻¹)
    (fun N hN => CastRingHomSeparableCondition.actApp_2 g⁻¹ (inlInrCastPos hN hy))
    (by rw [CastRingHomSeparableCondition.isometryDistEqEq_3]; exact IsCoprimePadicValIntTheory.rBound_2 hy)
  rw [CastRingHomSeparableCondition.suppLogIdentity d ν g⁻¹ xEqZero, CastRingHomSeparableCondition.isometryDistEqEq_3] at key
  exact key

end ZeroFreeHalfPlane.ModelCondition

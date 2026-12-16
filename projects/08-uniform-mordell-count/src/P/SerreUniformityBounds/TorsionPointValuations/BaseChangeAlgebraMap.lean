module

public import P.SerreUniformityBounds.TorsionPointValuations.ValuationStrictBound

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical
open Corollaries.DoublingEmodEqZeroOfDvdTheory


section Main

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma valuationEqOne_201 {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 L)}
    (hvw : w.asIdeal.LiesOver v.asIdeal) {z : F} (hz : v.valuation F z = 1) :
    w.valuation L (algebraMap F L z) = 1 := by
  have hz0Impl : z ≠ 0 := by rintro rfl; simp at hz
  have h1 := (valuationStrictBound_17 hvw hz.le).1
  have h2 := (valuationStrictBound_17 hvw (z := z⁻¹) (by rw [map_inv₀, hz, inv_one])).1
  rw [map_inv₀, map_inv₀] at h2
  have hNeInProof : w.valuation L (algebraMap F L z) ≠ 0 := by simpa using hz0Impl
  exact aEqOne_5 h1 h2 (mul_inv_cancel₀ hNeInProof)

private lemma valuationLeOne_69 {v : HeightOneSpectrum (𝓞 F)} {z : F} (hz : 0 ≤ vAdd v z) :
    v.valuation F z ≤ 1 := by
  by_cases h0 : z = 0
  · simp [h0]
  have hNeInProof : v.valuation F z ≠ 0 := by simpa using h0
  have hz' : vAdd v z = -WithZero.log (v.valuation F z) := rfl
  rw [← WithZero.exp_log hNeInProof, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

private lemma vAddDivisibility {v : HeightOneSpectrum (𝓞 F)} {a b : F} {n : ℕ}
    (h : v.valuation F (a ^ n) = v.valuation F b) : (n : ℤ) ∣ vAdd v b := by
  refine ⟨-WithZero.log (v.valuation F a), ?_⟩
  show -WithZero.log (v.valuation F b) = _
  rw [← h, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma powDivisibility_51 (q : ℕ) (hq : 2 ≤ q) {n : ℤ} (hn : n ≠ 0) :
    ∃ a : ℕ, (q : ℤ) ^ a ∣ n ∧ ¬ (q : ℤ) ^ (a + 1) ∣ n := by
  induction hm : n.natAbs using Nat.strong_induction_on generalizing n with
  | _ m ih =>
    by_cases hqnImpl : (q : ℤ) ∣ n
    · obtain ⟨n', rfl⟩ := hqnImpl
      have hn' : n' ≠ 0 := by rintro rfl; simp at hn
      have hlt : n'.natAbs < m := by
        rw [← hm, Int.natAbs_mul]
        have : 0 < n'.natAbs := Int.natAbs_pos.mpr hn'
        have : (q : ℤ).natAbs = q := Int.natAbs_natCast q
        nlinarith
      obtain ⟨a, ha, ha1Impl⟩ := ih _ hlt hn' rfl
      refine ⟨a + 1, ?_, ?_⟩
      · rw [pow_succ, mul_comm]; exact mul_dvd_mul_left _ ha
      · rw [pow_succ, mul_comm (_ ^ _) (q : ℤ)]
        intro hd
        exact ha1Impl ((mul_dvd_mul_iff_left (by exact_mod_cast (show q ≠ 0 by omega))).mp hd)
    · exact ⟨0, by simp, by simpa using hqnImpl⟩

end Main

theorem baseChangeAlgebraMap : CorollariesCondition_305 := by
  intro hInt hInj initInProof_2 F L _ _ _ _ _ _ W p e S v w hΔ hp hPBound he hS hvw hValuationEqHw hj hdivImpl
  have hBaseChangeEqAlgebraMap : (W.baseChange L).Δ = algebraMap F L W.Δ := map_Δ W (algebraMap F L)
  have hBaseChangeEqAlgebraMap_4 : (W.baseChange L).c₄ = algebraMap F L W.c₄ := map_c₄ W (algebraMap F L)
  have hBaseChangeEqAlgebraMap_5 : (W.baseChange L).c₆ = algebraMap F L W.c₆ := map_c₆ W (algebraMap F L)
  have hBaseChangeEqAlgebraMap_6 : (W.baseChange L).b₂ = algebraMap F L W.b₂ := map_b₂ W (algebraMap F L)
  have hBaseChangeEqAlgebraMap_8 : (W.baseChange L).a₁ = algebraMap F L W.a₁ := rfl
  have hBaseChangeEqAlgebraMap_7 : (W.baseChange L).a₃ = algebraMap F L W.a₃ := rfl
  have hBaseChangeNeMapNeZero : (W.baseChange L).Δ ≠ 0 := by rw [hBaseChangeEqAlgebraMap]; exact (map_ne_zero _).mpr hΔ
  have valuationInProof_87 : w.valuation L (6 * p : L) = 1 := by
    have := valuationEqOne_201 hvw hValuationEqHw
    simpa [map_ofNat] using this
  have hD0 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hBaseChangeNeMapNeZero
  have hOneBound_32 : v.valuation F (W.c₄ ^ 3 / W.Δ) ≤ 1 := valuationLeOne_69 hj
  have h1728 : w.valuation L (1728 : L) = 1 := by
    obtain ⟨h2, h3⟩ := valuationIdentity_93 w valuationInProof_87
    rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3]
    simp
  have hrel := c_relation (W.baseChange L)
  have hcases : (w.valuation L ((W.baseChange L).c₆ ^ 2) < w.valuation L (W.baseChange L).Δ ∧
        w.valuation L ((W.baseChange L).c₄ ^ 3) = w.valuation L (W.baseChange L).Δ) ∨
      (w.valuation L ((W.baseChange L).c₄ ^ 3) < w.valuation L (W.baseChange L).Δ ∧
        w.valuation L ((W.baseChange L).c₆ ^ 2) = w.valuation L (W.baseChange L).Δ) := by
    have hstrict : ∀ z : F, v.valuation F z ≤ 1 → v.valuation F z ≠ 1 → ∀ a : F,
        a = z * W.Δ → w.valuation L (algebraMap F L a) < w.valuation L (W.baseChange L).Δ := by
      intro z hz1Impl hzneImpl a ha
      have hlt := (valuationStrictBound_17 hvw hz1Impl).2 (lt_of_le_of_ne hz1Impl hzneImpl)
      rw [ha, map_mul, map_mul, ← hBaseChangeEqAlgebraMap, mul_comm]
      simpa using mulStrictBound_6 hD0 hlt
    rcases he with rfl | rfl
    · left
      have hz1Impl : v.valuation F (W.c₆ ^ 2 / W.Δ) ≤ 1 := by
        have e1 : W.c₆ ^ 2 / W.Δ = W.c₄ ^ 3 / W.Δ - 1728 := by
          have := c_relation W
          field_simp
          linear_combination this
        rw [e1]
        refine Valuation.map_sub_le _ hOneBound_32 ?_
        have := valuationLeOne_12 v 1728
        exact_mod_cast this
      have hzneImpl : v.valuation F (W.c₆ ^ 2 / W.Δ) ≠ 1 := by
        intro h1
        apply hdivImpl
        have : v.valuation F (W.c₆ ^ 2) = v.valuation F W.Δ := by
          have hAevalIdentity_24 : v.valuation F W.Δ ≠ 0 := by simpa using hΔ
          rw [map_div₀, div_eq_one_iff_eq hAevalIdentity_24] at h1
          exact h1
        exact_mod_cast vAddDivisibility this
      have h6Impl := hstrict _ hz1Impl hzneImpl (W.c₆ ^ 2) (by field_simp)
      have hMulLeOne_2 : w.valuation L ((W.baseChange L).c₆ ^ 2) < w.valuation L (W.baseChange L).Δ := by
        rw [hBaseChangeEqAlgebraMap_5, ← map_pow]; exact h6Impl
      refine ⟨hMulLeOne_2, ?_⟩
      have e2 : (W.baseChange L).c₄ ^ 3 = 1728 * (W.baseChange L).Δ + (W.baseChange L).c₆ ^ 2 := by
        linear_combination -hrel
      rw [e2, Valuation.map_add_eq_of_lt_left _ (by rw [map_mul, h1728, one_mul]; exact hMulLeOne_2),
        map_mul, h1728,
        one_mul]
    · right
      have hzneImpl : v.valuation F (W.c₄ ^ 3 / W.Δ) ≠ 1 := by
        intro h1
        apply hdivImpl
        have : v.valuation F (W.c₄ ^ 3) = v.valuation F W.Δ := by
          have hAevalIdentity_24 : v.valuation F W.Δ ≠ 0 := by simpa using hΔ
          rw [map_div₀, div_eq_one_iff_eq hAevalIdentity_24] at h1
          exact h1
        exact_mod_cast vAddDivisibility this
      have h4 := hstrict _ hOneBound_32 hzneImpl (W.c₄ ^ 3) (by field_simp)
      have h4Impl : w.valuation L ((W.baseChange L).c₄ ^ 3) < w.valuation L (W.baseChange L).Δ := by
        rw [hBaseChangeEqAlgebraMap_4, ← map_pow]; exact h4
      refine ⟨h4Impl, ?_⟩
      have e2 : (W.baseChange L).c₆ ^ 2 =
          -(1728 * (W.baseChange L).Δ - (W.baseChange L).c₄ ^ 3) := by
        linear_combination hrel
      rw [e2, Valuation.map_neg,
        Valuation.map_sub_eq_of_lt_left _ (by rw [map_mul, h1728, one_mul]; exact h4Impl),
        map_mul, h1728, one_mul]
  have hValuationEqBy_49 : w.valuation L ((W.baseChange L).c₄ ^ 3) ≤ w.valuation L (W.baseChange L).Δ := by
    rcases hcases with ⟨-, h⟩ | ⟨h, -⟩
    · exact h.le
    · exact h.le

  have hordImpl : ∀ (x y : L) (h : (W.baseChange L).toAffine.Nonsingular x y),
      p • (Affine.Point.some x y h : (W.baseChange L).toAffine.Point) = 0 →
      w.valuation L ((12 * x + (W.baseChange L).b₂) ^ 6) = w.valuation L (W.baseChange L).Δ ∧
        w.valuation L ((2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) ^ 4) =
          w.valuation L (W.baseChange L).Δ :=
    fun x y h hR => ⟨valuationIdentity_81 w hInt hInj _ hBaseChangeNeMapNeZero hp hPBound valuationInProof_87 hcases h hR,
      valuationIdentity_118 w hInt hInj _ hBaseChangeNeMapNeZero hp hPBound valuationInProof_87 hValuationEqBy_49 h hR⟩
  have hpS : p • S = 0 := by rw [← hS]; exact addOrderOf_nsmul_eq_zero S
  obtain ⟨RowSubmoduleCondition, derivationGtGt_2, hAffinePoint_3, rfl⟩ : ∃ x y h, S = Affine.Point.some x y h := by
    cases S with
    | zero => rw [← Affine.Point.zero_def, addOrderOf_zero] at hS; omega
    | some x y h => exact ⟨x, y, h, rfl⟩
  set D := w.valuation L (W.baseChange L).Δ with denInProof_12
  have hTDistinct_2 : ∀ (t : L) (n : ℕ), n ≠ 0 → w.valuation L (t ^ n) = D → t ≠ 0 ∧
      (n : ℤ) * WithZero.log (w.valuation L t) = WithZero.log D := by
    intro t n hn ht
    refine ⟨fun h0 => ?_, ?_⟩
    · rw [h0, zero_pow hn, map_zero] at ht
      exact hD0 ht.symm
    · rw [← ht, map_pow, WithZero.log_pow, nsmul_eq_mul]
  obtain ⟨hPowEqPowMul, hPowStrictBound_3⟩ := hordImpl RowSubmoduleCondition derivationGtGt_2 hAffinePoint_3 hpS
  obtain ⟨-, hSumNeZero⟩ := hTDistinct_2 _ 6 (by norm_num) hPowEqPowMul
  obtain ⟨-, hLLeY⟩ := hTDistinct_2 _ 4 (by norm_num) hPowStrictBound_3
  push_cast at hSumNeZero hLLeY
  set c : ℤ := -(WithZero.log (w.valuation L (12 * RowSubmoduleCondition + (W.baseChange L).b₂)) / 2) with hCEqAdd
  have hk : WithZero.log D = -12 * c := by omega
  have hD1 : D ≠ 1 := by
    intro hD1
    have hδ : vAdd v W.Δ ≠ 0 := fun h0 => hdivImpl (h0 ▸ dvd_zero _)
    have hv1 : v.valuation F W.Δ ≠ 1 := fun h1 => hδ (by
      show -WithZero.log (v.valuation F W.Δ) = 0
      rw [h1]; rfl)
    rcases lt_or_gt_of_ne hv1 with hlt | hgt
    · have := (valuationStrictBound_17 hvw hlt.le).2 hlt
      rw [← hBaseChangeEqAlgebraMap] at this
      exact lt_irrefl _ (hD1 ▸ this)
    · have hinv : v.valuation F W.Δ⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      have := (valuationStrictBound_17 hvw hinv.le).2 hinv
      rw [map_inv₀, map_inv₀, ← hBaseChangeEqAlgebraMap] at this
      rw [← denInProof_12, hD1, inv_one] at this
      exact lt_irrefl _ this
  have hc0 : c ≠ 0 := by
    intro h0
    apply hD1
    rw [← WithZero.exp_log hD0, hk, h0]
    rfl
  obtain ⟨ϖ, hϖ⟩ := w.valuation_exists_uniformizer (K := L)
  have hValueNeZero_16 : ϖ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hϖ
    exact WithZero.zero_ne_coe hϖ
  have hVAddIdentity_11 : vAdd w ϖ = 1 := by
    show -WithZero.log (w.valuation L ϖ) = 1
    rw [hϖ, WithZero.log_exp]
    rfl
  have hpowImpl : ∀ (t : L) (m : ℤ), t ≠ 0 → WithZero.log (w.valuation L t) = -m →
      w.valuation L t = w.valuation L ϖ ^ m := by
    intro t m ht hm
    rw [hϖ, ← WithZero.exp_zsmul, ← WithZero.exp_log (show w.valuation L t ≠ 0 by simpa using ht),
      hm]
    congr 1
    simp
  have hXY : ∀ (x y : L) (h : (W.baseChange L).toAffine.Nonsingular x y),
      p • (Affine.Point.some x y h : (W.baseChange L).toAffine.Point) = 0 →
      12 * x + (W.baseChange L).b₂ ≠ 0 ∧
        w.valuation L (12 * x + (W.baseChange L).b₂) = w.valuation L ϖ ^ (2 * c) ∧
        2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃ ≠ 0 ∧
        w.valuation L (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) =
          w.valuation L ϖ ^ (3 * c) := by
    intro x y h hR
    obtain ⟨hX, hY⟩ := hordImpl x y h hR
    obtain ⟨hClosedBallMembership, hPowIdentity_391⟩ := hTDistinct_2 _ 6 (by norm_num) hX
    obtain ⟨hY0Impl, hLogEqHY⟩ := hTDistinct_2 _ 4 (by norm_num) hY
    push_cast at hPowIdentity_391 hLogEqHY
    exact ⟨hClosedBallMembership, hpowImpl _ _ hClosedBallMembership (by omega), hY0Impl, hpowImpl _ _ hY0Impl (by omega)⟩
  have he2Impl : 2 ≤ e := by rcases he with rfl | rfl <;> norm_num
  obtain ⟨a, hda, hPowDivisibility_3⟩ := powDivisibility_51 e he2Impl (show (12 * c : ℤ) ≠ 0 by omega)
  have hd0Impl : 0 < e ^ a := pow_pos (by omega) a
  have hRangeNotMem : w.valuation L ((e ^ a : ℕ) : L) = 1 := by
    obtain ⟨h2, h3⟩ := valuationIdentity_93 w valuationInProof_87
    push_cast
    rw [map_pow]
    rcases he with rfl | rfl
    · simp [h2]
    · simp [h3]
  have hdk : ((e ^ a : ℕ) : ℤ) ∣ vAdd w (algebraMap F L W.Δ) := by
    rw [← hBaseChangeEqAlgebraMap]
    show ((e ^ a : ℕ) : ℤ) ∣ -WithZero.log D
    rw [hk]
    push_cast
    simpa using hda
  have hcop : IsCoprime ((e ^ a : ℕ) : ℤ) (vAdd v W.Δ) := by
    push_cast
    apply IsCoprime.pow_left
    rcases he with rfl | rfl
    · exact (Prime.coprime_iff_not_dvd Int.prime_two).mpr (by exact_mod_cast hdivImpl)
    · exact (Prime.coprime_iff_not_dvd Int.prime_three).mpr (by exact_mod_cast hdivImpl)
  obtain ⟨σ, ζ, hσ, tgInProof, hprim, valuationInProof_98⟩ :=
    initInProof_2 F L v w (e ^ a) W.Δ ϖ hvw hd0Impl hRangeNotMem hΔ hdk hcop hVAddIdentity_11
  have hζ := (valuationIdentity_74 w hd0Impl tgInProof hprim 0).1
  have oneLeExpExp := valuationIdentity_74 w hd0Impl tgInProof hprim

  have cardinalInProof_2 : ((e ^ a : ℕ) : ℤ) = (e : ℤ) ^ a := by push_cast; rfl
  refine ⟨σ, hσ, ?_, ?_⟩
  · obtain ⟨hClosedBallMembership, hXv, -, -⟩ := hXY RowSubmoduleCondition derivationGtGt_2 hAffinePoint_3 hpS
    have key := valuationStrictBound_14 w hσ hValueNeZero_16 hζ valuationInProof_98 1 (2 * c) _ hClosedBallMembership hXv
    have hnd : ¬ ((e ^ a : ℕ) : ℤ) ∣ 2 * c := by
      rw [cardinalInProof_2]
      intro h2InProof_4
      apply hPowDivisibility_3
      rcases he with rfl | rfl
      · rw [pow_succ]
        exact dvd_trans (mul_dvd_mul h2InProof_4 (dvd_refl _)) ⟨3, by push_cast; ring⟩
      · rw [pow_succ]
        exact dvd_trans (mul_dvd_mul h2InProof_4 (dvd_refl _)) ⟨2, by push_cast; ring⟩
    have hu := (oneLeExpExp (2 * c)).2.2 hnd
    obtain ⟨hns', hmapImpl⟩ : ∃ hns' : (W.baseChange L).toAffine.Nonsingular (σ RowSubmoduleCondition) (σ derivationGtGt_2),
        Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (Affine.Point.some RowSubmoduleCondition derivationGtGt_2 hAffinePoint_3) =
          Affine.Point.some (σ RowSubmoduleCondition) (σ derivationGtGt_2) hns' := ⟨_, Affine.Point.map_some _ hAffinePoint_3⟩
    rw [hmapImpl, Affine.Point.xRep_some, Affine.Point.xRep_some]
    intro heq
    have hx : σ RowSubmoduleCondition = RowSubmoduleCondition := by simpa using congrFun heq 0
    have locInProof_67 : (σ ^ 1) (12 * RowSubmoduleCondition + (W.baseChange L).b₂) = 12 * RowSubmoduleCondition + (W.baseChange L).b₂ := by
      rw [pow_one, map_add, map_mul, hx, hBaseChangeEqAlgebraMap_6, AlgEquiv.commutes, map_ofNat]
    rw [locInProof_67, Nat.cast_one, one_mul] at key
    have e1 : 12 * RowSubmoduleCondition + (W.baseChange L).b₂ - ζ ^ (2 * c) * (12 * RowSubmoduleCondition + (W.baseChange L).b₂) =
        -(ζ ^ (2 * c) - 1) * (12 * RowSubmoduleCondition + (W.baseChange L).b₂) := by ring
    rw [e1, map_mul, Valuation.map_neg, hu, one_mul] at key
    exact lt_irrefl _ key
  · intro R hR
    cases R with
    | zero => rfl
    | some x y h =>
      obtain ⟨hClosedBallMembership, hXv, hY0Impl, topInProof_64⟩ := hXY x y h hR
      have kX := valuationStrictBound_14 w hσ hValueNeZero_16 hζ valuationInProof_98 e (2 * c) _ hClosedBallMembership hXv
      have kY := valuationStrictBound_14 w hσ hValueNeZero_16 hζ valuationInProof_98 e (3 * c) _ hY0Impl topInProof_64
      obtain ⟨hns', hmapImpl⟩ : ∃ hns' : (W.baseChange L).toAffine.Nonsingular ((σ ^ e) x) ((σ ^ e) y),
          Affine.Point.map (W' := W) ((σ ^ e : L ≃ₐ[F] L) : L →ₐ[F] L) (Affine.Point.some x y h) =
            Affine.Point.some ((σ ^ e) x) ((σ ^ e) y) hns' := ⟨_, Affine.Point.map_some _ h⟩
      have hAffinePoint_2 : p • (Affine.Point.some ((σ ^ e) x) ((σ ^ e) y) hns' :
          (W.baseChange L).toAffine.Point) = 0 := by
        rw [← hmapImpl, ← map_nsmul, hR, map_zero]
      rw [hmapImpl, Affine.Point.xRep_some, Affine.Point.xRep_some]
      suffices hInlEqBy : (σ ^ e) x = x by rw [hInlEqBy]
      have hXMembership_2 : (σ ^ e) (12 * x + (W.baseChange L).b₂) = 12 * (σ ^ e) x + (W.baseChange L).b₂ := by
        rw [map_add, map_mul, hBaseChangeEqAlgebraMap_6, AlgEquiv.commutes, map_ofNat]
      have inrInProof_39 : (σ ^ e) (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) =
          2 * (σ ^ e) y + (W.baseChange L).a₁ * (σ ^ e) x + (W.baseChange L).a₃ := by
        rw [map_add, map_add, map_mul, map_mul, hBaseChangeEqAlgebraMap_8, hBaseChangeEqAlgebraMap_7, AlgEquiv.commutes, AlgEquiv.commutes,
          map_ofNat]
      rw [hXMembership_2] at kX
      rw [inrInProof_39] at kY
      have hBaseChange_11 := (hordImpl x y h hR).1
      have hBaseChange_7 := (hordImpl x y h hR).2
      have hValuationDistinct_64 : w.valuation L (12 * x + (W.baseChange L).b₂) ≠ 0 := by simpa using hClosedBallMembership
      rcases he with rfl | rfl
      ·
        have hIsCoprimeIdentity_2 : IsCoprime ((2 : ℤ) ^ a) 3 := IsCoprime.pow_left ⟨-1, 1, by norm_num⟩
        have hPowEqBy_371 : (2 : ℤ) ^ a ∣ 4 * c * 3 := by
          have : (4 * c * 3 : ℤ) = 12 * c := by ring
          rw [this]; exact_mod_cast hda
        have distInProof_14 : (2 : ℤ) ^ a ∣ 4 * c := hIsCoprimeIdentity_2.dvd_of_dvd_mul_right hPowEqBy_371
        have hPowIdentity_253 : ¬ (2 : ℤ) ^ a ∣ 6 * c := fun h6Impl => hPowDivisibility_3 (by
          rw [pow_succ]
          exact dvd_trans (mul_dvd_mul h6Impl (dvd_refl _)) ⟨1, by push_cast; ring⟩)
        have hX1 : w.valuation L (ζ ^ ((2 : ℕ) * (2 * c) : ℤ) - 1) < 1 :=
          (oneLeExpExp _).2.1 (by rw [cardinalInProof_2]; push_cast; convert distInProof_14 using 1; ring)
        have h12 : w.valuation L (ζ ^ (12 * c) - 1) < 1 :=
          (oneLeExpExp _).2.1 (by rw [cardinalInProof_2]; exact_mod_cast hda)
        have h6Impl : w.valuation L (ζ ^ (6 * c) - 1) = 1 :=
          (oneLeExpExp _).2.2 (by rw [cardinalInProof_2]; exact_mod_cast hPowIdentity_253)
        have hHahnSeriesIdentity : w.valuation L (ζ ^ ((2 : ℕ) * (3 * c) : ℤ) - (-1)) < 1 := by
          have e2 : ζ ^ (12 * c) - 1 =
              (ζ ^ (6 * c) - 1) * (ζ ^ ((2 : ℕ) * (3 * c) : ℤ) - (-1)) := by
            have : ζ ^ (12 * c) = ζ ^ (6 * c) * ζ ^ (6 * c) := by
              rw [← zpow_add₀ (by rintro rfl; simp at hζ)]; ring_nf
            rw [this]; push_cast; ring_nf
          rw [e2, map_mul, h6Impl, one_mul] at h12
          exact h12
        have mvPolynomialBound_4 := valuationStrictBound_16 w hClosedBallMembership kX hX1
        have ratFunc_6 := valuationStrictBound_16 w hY0Impl kY hHahnSeriesIdentity
        have h' : (W.baseChange L).toAffine.Nonsingular x ((W.baseChange L).toAffine.negY x y) :=
          (Affine.nonsingular_neg x y).mpr h
        have hR' : p • (Affine.Point.some x ((W.baseChange L).toAffine.negY x y) h' :
            (W.baseChange L).toAffine.Point) = 0 := by
          rw [← Affine.Point.neg_some h, smul_neg, hR, neg_zero]
        refine (hInj L (W.baseChange L) w p _ _ _ _ hns' h' hBaseChangeNeMapNeZero hp valuationInProof_87 hValuationEqBy_49 hAffinePoint_2 hR' ?_ ?_).1
        · have e3Impl : 12 * ((σ ^ 2) x - x) = 12 * (σ ^ 2) x + (W.baseChange L).b₂ -
              1 * (12 * x + (W.baseChange L).b₂) := by ring
          have hlt := powStrictBound_31 mvPolynomialBound_4 6 (by norm_num)
          rw [← map_pow, ← map_pow, hBaseChange_11] at hlt
          rw [e3Impl]
          exact hlt
        · have e3Impl : 2 * ((σ ^ 2) y - (W.baseChange L).toAffine.negY x y) +
              (W.baseChange L).a₁ * ((σ ^ 2) x - x) =
              2 * (σ ^ 2) y + (W.baseChange L).a₁ * (σ ^ 2) x + (W.baseChange L).a₃ -
                (-1) * (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) := by
            simp only [Affine.negY]; ring
          have hlt := powStrictBound_31 ratFunc_6 4 (by norm_num)
          rw [← map_pow, ← map_pow, hBaseChange_7] at hlt
          rw [e3Impl]
          exact hlt
      ·
        have hIsCoprimeIdentity_3 : IsCoprime ((3 : ℤ) ^ a) 4 := IsCoprime.pow_left ⟨-1, 1, by norm_num⟩
        have hPowEqBy_371 : (3 : ℤ) ^ a ∣ 3 * c * 4 := by
          have : (3 * c * 4 : ℤ) = 12 * c := by ring
          rw [this]; exact_mod_cast hda
        have hD3EqAdd : (3 : ℤ) ^ a ∣ 3 * c := hIsCoprimeIdentity_3.dvd_of_dvd_mul_right hPowEqBy_371
        have hX1 : w.valuation L (ζ ^ ((3 : ℕ) * (2 * c) : ℤ) - 1) < 1 :=
          (oneLeExpExp _).2.1 (by rw [cardinalInProof_2]; push_cast; exact dvd_trans hD3EqAdd ⟨2, by ring⟩)
        have hHahnSeriesIdentity : w.valuation L (ζ ^ ((3 : ℕ) * (3 * c) : ℤ) - 1) < 1 :=
          (oneLeExpExp _).2.1 (by rw [cardinalInProof_2]; push_cast; exact dvd_trans hD3EqAdd ⟨3, by ring⟩)
        have mvPolynomialBound_4 := valuationStrictBound_16 w hClosedBallMembership kX hX1
        have ratFunc_6 := valuationStrictBound_16 w hY0Impl kY hHahnSeriesIdentity
        refine (hInj L (W.baseChange L) w p _ _ _ _ hns' h hBaseChangeNeMapNeZero hp valuationInProof_87 hValuationEqBy_49 hAffinePoint_2 hR ?_ ?_).1
        · have e3Impl : 12 * ((σ ^ 3) x - x) = 12 * (σ ^ 3) x + (W.baseChange L).b₂ -
              1 * (12 * x + (W.baseChange L).b₂) := by ring
          have hlt := powStrictBound_31 mvPolynomialBound_4 6 (by norm_num)
          rw [← map_pow, ← map_pow, hBaseChange_11] at hlt
          rw [e3Impl]
          exact hlt
        · have e3Impl : 2 * ((σ ^ 3) y - y) + (W.baseChange L).a₁ * ((σ ^ 3) x - x) =
              2 * (σ ^ 3) y + (W.baseChange L).a₁ * (σ ^ 3) x + (W.baseChange L).a₃ -
                1 * (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) := by ring
          have hlt := powStrictBound_31 ratFunc_6 4 (by norm_num)
          rw [← map_pow, ← map_pow, hBaseChange_7] at hlt
          rw [e3Impl]
          exact hlt

end Corollaries

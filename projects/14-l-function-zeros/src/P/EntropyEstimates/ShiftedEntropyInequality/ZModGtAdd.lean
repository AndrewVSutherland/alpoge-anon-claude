module
public import P.EntropyEstimates.ShiftedEntropyInequality.SqrtPolynomial
public import P.Framework.GaussianModelRealization.PartitionPaths.NegMulLogHright
import P.EntropyEstimates.ShiftedEntropyInequality.CoeffGtEqGam
import P.EntropyEstimates.ShiftedEntropyInequality.IntermediateField
import P.EntropyEstimates.ShiftedEntropyInequality.FinrankIdentity
import P.EntropyEstimates.ShiftedEntropyInequality.IntermediateFieldLeLog

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ArtinLSeries.Filter

theorem zModGtAdd : ∃ C : ℝ, 1 ≤ C ∧ ∀ (r κ : ℕ), 1 ≤ κ →
    ∃ (E : Finset (Fin κ → Fin (r + 1) → ℤ)) (realInProof_84 : ℝ), E.Nonempty ∧
      realInProof_84 ≤ (((r + 1) * κ : ℕ) : ℝ) ^ 2 * C ^ r ∧
      (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ realInProof_84) ∧
      ∀ (N : ℕ) [NeZero N],
        ∑ v, coeffGt v * ∑ i : Fin r,
            ArithmeticProofFramework.ContinuousDifferentiableCondition.H (fun ω : E × (Fin κ → Fin (r + 1) → ZMod N) =>
              fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
                toSubmoduleAlg v (artinLSeriesFilter (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
          r * ArithmeticProofFramework.ContinuousDifferentiableCondition.H (fun ω : E × (Fin κ → Fin (r + 1) → ZMod N) => ω) +
            κ * (subringInProof_13 r : ℝ) * gam + r * (Real.log (4 * (((r + 1) * κ : ℕ) : ℝ)) + 4) := by
  obtain ⟨C0, hC0Impl, hQ⟩ := matrixBound_226
  refine ⟨360 * C0 ^ 2, by nlinarith, ?_⟩
  intro r κ hκ
  rcases Nat.eq_zero_or_pos r with hr0 | hr
  · subst hr0
    refine ⟨{0}, 0, Finset.singleton_nonempty _, by positivity, ?_, ?_⟩
    · intro y hy k l
      rw [Finset.mem_singleton] at hy
      subst hy
      simp
    · intro N _
      have hN : subringInProof_13 0 = 0 := by
        unfold subringInProof_13
        exact Nat.choose_eq_zero_of_lt (by norm_num)
      simp [hN]
  have hd1Impl : (1 : ℝ) ≤ (((r + 1) * κ : ℕ) : ℝ) := by
    have : 1 ≤ (r + 1) * κ := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero r) (by omega))
    exact_mod_cast this
  have hAlgebraMapEqBy_4 : (((r + 1) * κ : ℕ) : ℝ) = ((r : ℝ) + 1) * κ := by push_cast; ring
  set d : ℝ := (((r + 1) * κ : ℕ) : ℝ) with hd
  have hPowEqOneLePow_80 : 1 ≤ C0 ^ r := one_le_pow₀ hC0Impl
  have hPowEqZeroLeOne : 0 ≤ C0 ^ r := zero_le_one.trans hPowEqOneLePow_80
  set P : ℝ := (3 * C0) ^ r with hP
  have hP1 : C0 ^ r ≤ P := pow_le_pow_left₀ (by linarith) (by linarith) r
  have hSqrt_34 : 1 ≤ P := hPowEqOneLePow_80.trans hP1
  set R : ℝ := 15 * d * P with hR
  have hIdealEqPosOfNeZero : 0 < R := by rw [hR]; exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hNNRealEqBy : (5 / 2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    calc (5 / 2 : ℝ) = Real.sqrt ((5 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_d2])
  have key : P * (1 / 3) ^ r = C0 ^ r := by rw [hP, ← mul_pow]; congr 1; ring
  have hσ : ∀ v l, 14 * d ≤ R * sd r v l * Real.sqrt (2 * Real.pi) := by
    intro v l
    have h1 := powBoundInProof_210 r v l
    have h2 : 0 ≤ 15 * d * P := mul_nonneg (by linarith) (by linarith)
    have h3 : 15 * d * P * (1 / 3) ^ r ≤ 15 * d * P * sd r v l := mul_le_mul_of_nonneg_left h1 h2
    have h4 : 0 ≤ 15 * d * P * sd r v l := mul_nonneg h2 (SpaceMvPolynomialIsCoveringMapOnData.valuePos_152 r v l).le
    have h5 : 15 * d * P * (1 / 3) ^ r = 15 * d * C0 ^ r := by rw [mul_assoc, key]
    rw [hR]
    nlinarith only [h3, h4, h5, hNNRealEqBy, hPowEqOneLePow_80, hd1Impl]
  obtain ⟨E, hAevalDistinct_2, hGt_9, hSqrt_45⟩ := SpaceMvPolynomialIsCoveringMapOnData.intermediateFieldLeLog hκ hIdealEqPosOfNeZero (fun l => hσ 2 l)
  rw [← hd] at hGt_9 hSqrt_45
  have hPowEqMulNonneg_9 : 0 ≤ R * (8 * d * C0 ^ r) := mul_nonneg hIdealEqPosOfNeZero.le (by nlinarith only [hd1Impl, hPowEqZeroLeOne])
  refine ⟨E, R * (8 * d * C0 ^ r), hAevalDistinct_2, ?_, ?_, ?_⟩
  · have e1 : R * (8 * d * C0 ^ r) = 120 * d ^ 2 * (3 * C0 ^ 2) ^ r := by
      rw [hR, hP, mul_pow, mul_pow, ← pow_mul, mul_comm 2 r, pow_mul]
      ring
    have e2 : (360 * C0 ^ 2) ^ r = 120 ^ r * (3 * C0 ^ 2) ^ r := by
      rw [← mul_pow]; congr 1; ring
    have h120 : (120 : ℝ) ≤ 120 ^ r := le_self_pow₀ (by norm_num) hr.ne'
    have hX : 0 ≤ d ^ 2 * (3 * C0 ^ 2) ^ r := by positivity
    rw [e1, e2]
    nlinarith only [mul_le_mul_of_nonneg_right h120 hX]
  · intro y hy k l
    have hq := hGt_9 y hy
    have hMatrixIdentity_107 : ∀ x : Fin (r + 1) → ℝ, 0 ≤ matrixInProof_56 r x := fun x => by
      rw [← matrixIdentity_277 r 0 x]; positivity
    have hk : matrixInProof_56 r (fun l => (y k l : ℝ)) ≤ SpaceMvPolynomialIsCoveringMapOnData.intermediateFieldInProof_8 r κ (fun k l => (y k l : ℝ)) := by
      unfold SpaceMvPolynomialIsCoveringMapOnData.intermediateFieldInProof_8
      exact Finset.single_le_sum (f := fun k => matrixInProof_56 r (fun l => (y k l : ℝ)))
        (fun k _ => hMatrixIdentity_107 _) (Finset.mem_univ k)
    have hl : (y k l : ℝ) ^ 2 ≤ ∑ l', (y k l' : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun l' => (y k l' : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ l)
    have h2 := (hQ r (fun l => (y k l : ℝ))).2
    have h8Impl : 1 ≤ 8 * d * C0 ^ r := by nlinarith only [hd1Impl, hPowEqOneLePow_80]
    have h9Impl : 8 * d * C0 ^ r ≤ (8 * d * C0 ^ r) ^ 2 := by nlinarith only [h8Impl]
    have h10Impl : (y k l : ℝ) ^ 2 ≤ C0 ^ r * (8 * d * R ^ 2) := by
      have := mul_le_mul_of_nonneg_left (hk.trans hq.le) hPowEqZeroLeOne
      linarith only [hl, h2, this]
    have hsq : (y k l : ℝ) ^ 2 ≤ (R * (8 * d * C0 ^ r)) ^ 2 := by
      calc (y k l : ℝ) ^ 2 ≤ C0 ^ r * (8 * d * R ^ 2) := h10Impl
        _ = R ^ 2 * (8 * d * C0 ^ r) := by ring
        _ ≤ R ^ 2 * (8 * d * C0 ^ r) ^ 2 := mul_le_mul_of_nonneg_left h9Impl (sq_nonneg R)
        _ = (R * (8 * d * C0 ^ r)) ^ 2 := by ring
    exact (sq_le_sq.1 hsq).trans_eq (abs_of_nonneg hPowEqMulNonneg_9)
  intro N _
  haveI : Nonempty E := hAevalDistinct_2.to_subtype
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hLeTransIdentity_12 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have inlInr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hR0Impl : R ≠ 0 := hIdealEqPosOfNeZero.ne'
  have realInProof_33 : 0 < (N : ℝ) * R := mul_pos (by linarith) hIdealEqPosOfNeZero
  have h1 := SpaceMvPolynomialIsCoveringMapOnData.coeffGtLeIntermediateField (Ω := E × (Fin κ → Fin (r + 1) → ZMod N)) (κ := κ)
    (fun ω => artinLSeriesFilter (N := N) ω.1.1 ω.2) realInProof_33
  beta_reduce at h1
  refine h1.trans ?_
  have hper : ∀ ω : E × (Fin κ → Fin (r + 1) → ZMod N),
      SpaceMvPolynomialIsCoveringMapOnData.intermediateFieldInProof_8 r κ (fun k l => (artinLSeriesFilter (N := N) ω.1.1 ω.2 k l : ℝ)) / (2 * ((N : ℝ) * R) ^ 2) ≤
        SpaceMvPolynomialIsCoveringMapOnData.intermediateFieldInProof_8 r κ (fun k l => (ω.1.1 k l : ℝ)) / (2 * R ^ 2) + 1 / 4 := by
    intro ω
    set y : Fin κ → Fin (r + 1) → ℝ := fun k l => (ω.1.1 k l : ℝ) with hy
    set u : Fin κ → Fin (r + 1) → ℝ := fun k l => ((ω.2 k l).val : ℝ) / N with hu
    have hT : (fun k l => (artinLSeriesFilter (N := N) ω.1.1 ω.2 k l : ℝ)) = (N : ℝ) • (y + u) := by
      funext k l
      have e : (N : ℝ) * (((ω.2 k l).val : ℝ) / N) = (ω.2 k l).val := by field_simp
      simp only [artinLSeriesFilter, hy, hu, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      push_cast
      rw [mul_add, e]
    have hLogLePow_11 : SpaceMvPolynomialIsCoveringMapOnData.intermediateFieldInProof_8 r κ (fun k l => (artinLSeriesFilter (N := N) ω.1.1 ω.2 k l : ℝ)) =
        (N : ℝ) ^ 2 * SpaceMvPolynomialIsCoveringMapOnData.intermediateFieldInProof_8 r κ (y + u) := by
      rw [hT, SpaceMvPolynomialIsCoveringMapOnData.intermediateFieldIdentity_24]
    obtain ⟨X, hX2, hXe⟩ := SpaceMvPolynomialIsCoveringMapOnData.intermediateFieldIdentity_31 r κ y u
    have hy0 := SpaceMvPolynomialIsCoveringMapOnData.intermediateFieldNonneg r κ y
    have hu0 := SpaceMvPolynomialIsCoveringMapOnData.intermediateFieldNonneg r κ u
    have hyb : SpaceMvPolynomialIsCoveringMapOnData.intermediateFieldInProof_8 r κ y < 8 * d * R ^ 2 := hGt_9 _ ω.1.2
    have hu1 : ∀ k l, (u k l) ^ 2 ≤ 1 := by
      intro k l
      have hInlInrDistinct : (0 : ℝ) < N := by linarith
      have h0 : (0 : ℝ) ≤ u k l := div_nonneg (Nat.cast_nonneg _) hInlInrDistinct.le
      have h1Impl : u k l ≤ 1 := by
        rw [hu]
        rw [div_le_one hInlInrDistinct]
        exact_mod_cast (ZMod.val_lt (ω.2 k l)).le
      nlinarith only [h0, h1Impl]
    have hkbImpl : ∀ k, matrixInProof_56 r (u k) ≤ C0 ^ r * (r + 1) := by
      intro k
      have h := (hQ r (u k)).1
      have hs : ∑ l, (u k l) ^ 2 ≤ ∑ _l : Fin (r + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun l _ => hu1 k l
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
      push_cast at hs
      linarith only [h, mul_le_mul_of_nonneg_left hs hPowEqZeroLeOne]
    have hubImpl : SpaceMvPolynomialIsCoveringMapOnData.intermediateFieldInProof_8 r κ u ≤ P * d := by
      calc SpaceMvPolynomialIsCoveringMapOnData.intermediateFieldInProof_8 r κ u = ∑ k, matrixInProof_56 r (u k) := rfl
        _ ≤ ∑ _k : Fin κ, C0 ^ r * (r + 1) := Finset.sum_le_sum fun k _ => hkbImpl k
        _ = C0 ^ r * d := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hAlgebraMapEqBy_4]; ring
        _ ≤ P * d := mul_le_mul_of_nonneg_right hP1 (by linarith)
    have logHeightInProof_11 : P ≤ P ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith only [hSqrt_34]) hSqrt_34
    have hR2Impl : 200 * d ^ 2 * P ≤ R ^ 2 := by
      have e : (15 * d * P) ^ 2 = 225 * (d ^ 2 * P ^ 2) := by ring
      have h0 : 0 ≤ d ^ 2 * P := mul_nonneg (sq_nonneg d) (by linarith only [hSqrt_34])
      rw [hR, e]; linarith only [mul_le_mul_of_nonneg_left logHeightInProof_11 (sq_nonneg d), h0]
    have hPowIdentity_333 : X ^ 2 ≤ 8 * d ^ 2 * R ^ 2 * P := by
      calc X ^ 2 ≤ SpaceMvPolynomialIsCoveringMapOnData.intermediateFieldInProof_8 r κ y * SpaceMvPolynomialIsCoveringMapOnData.intermediateFieldInProof_8 r κ u := hX2
        _ ≤ (8 * d * R ^ 2) * (P * d) :=
          mul_le_mul hyb.le hubImpl hu0 (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hd1Impl])) (sq_nonneg R))
        _ = 8 * d ^ 2 * R ^ 2 * P := by ring
    have hXLeMax : X ≤ R ^ 2 / 5 := by
      nlinarith only [hPowIdentity_333, mul_le_mul_of_nonneg_left hR2Impl (sq_nonneg R), sq_nonneg R, sq_nonneg X]
    have hContinuousAtDistinct : SpaceMvPolynomialIsCoveringMapOnData.intermediateFieldInProof_8 r κ u ≤ R ^ 2 / 20 := by
      have h0 : 0 ≤ P * d := mul_nonneg (by linarith only [hSqrt_34]) (by linarith only [hd1Impl])
      nlinarith only [hubImpl, hR2Impl, mul_le_mul_of_nonneg_left hd1Impl h0, sq_nonneg R]
    have hCardLeR : 0 < 2 * R ^ 2 := by positivity
    rw [hLogLePow_11, hXe]
    rw [show (N : ℝ) ^ 2 * (SpaceMvPolynomialIsCoveringMapOnData.intermediateFieldInProof_8 r κ y + 2 * X + SpaceMvPolynomialIsCoveringMapOnData.intermediateFieldInProof_8 r κ u) / (2 * ((N : ℝ) * R) ^ 2) =
        (SpaceMvPolynomialIsCoveringMapOnData.intermediateFieldInProof_8 r κ y + 2 * X + SpaceMvPolynomialIsCoveringMapOnData.intermediateFieldInProof_8 r κ u) / (2 * R ^ 2) by field_simp]
    rw [div_add' _ _ _ hCardLeR.ne', div_le_div_iff_of_pos_right hCardLeR]
    linarith only [hXLeMax, hContinuousAtDistinct, sq_nonneg R]
  have hCardEqFinrank : (0 : ℝ) < E.card := by exact_mod_cast hAevalDistinct_2.card_pos
  have hcardB : (0 : ℝ) < Fintype.card (Fin κ → Fin (r + 1) → ZMod N) := by
    exact_mod_cast Fintype.card_pos
  have hZMod_7 : (∑ ω : E × (Fin κ → Fin (r + 1) → ZMod N),
      SpaceMvPolynomialIsCoveringMapOnData.intermediateFieldInProof_8 r κ (fun k l => (artinLSeriesFilter (N := N) ω.1.1 ω.2 k l : ℝ)) / (2 * ((N : ℝ) * R) ^ 2)) /
        (Fintype.card (E × (Fin κ → Fin (r + 1) → ZMod N)) : ℝ) ≤
      (∑ y ∈ E, SpaceMvPolynomialIsCoveringMapOnData.intermediateFieldInProof_8 r κ (fun k l => (y k l : ℝ)) / (2 * R ^ 2)) / E.card + 1 / 4 := by
    have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hper ω
    have hcalc : ∑ ω : E × (Fin κ → Fin (r + 1) → ZMod N),
        (SpaceMvPolynomialIsCoveringMapOnData.intermediateFieldInProof_8 r κ (fun k l => (ω.1.1 k l : ℝ)) / (2 * R ^ 2) + 1 / 4) =
        (Fintype.card (Fin κ → Fin (r + 1) → ZMod N) : ℝ) *
          (∑ y ∈ E, SpaceMvPolynomialIsCoveringMapOnData.intermediateFieldInProof_8 r κ (fun k l => (y k l : ℝ)) / (2 * R ^ 2) + E.card / 4) := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Finset.sum_coe_sort E (fun y => SpaceMvPolynomialIsCoveringMapOnData.intermediateFieldInProof_8 r κ (fun k l => (y k l : ℝ)) /
          (2 * R ^ 2)), Fintype.card_coe]
      ring
    rw [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul, div_le_iff₀ (by positivity)]
    calc _ ≤ _ := hsum
      _ = _ := hcalc
      _ = _ := by field_simp
  have hrlImpl : ∀ l : Fin (r + 1), 0 ≤ (r : ℝ) - ((l : ℕ) : ℝ) := by
    intro l
    have : ((l : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 l.2
    linarith only [this]
  have hptImpl : ∀ v l, Real.log ((N : ℝ) * R * sd r v l * Real.sqrt (2 * Real.pi) + 1) ≤
      Real.log N + (Real.log R + Real.log (Real.sqrt (2 * Real.pi))) + 1 / (14 * d) +
        Real.log (sd r v l) := by
    intro v l
    have hsdImpl := SpaceMvPolynomialIsCoveringMapOnData.valuePos_152 r v l
    have hs2Impl : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    have hx : 0 < R * sd r v l * Real.sqrt (2 * Real.pi) := mul_pos (mul_pos hIdealEqPosOfNeZero hsdImpl) hs2Impl
    have h1 := SpaceMvPolynomialIsCoveringMapOnData.logBound_387 hN1 hx
    have h2 : Real.log (R * sd r v l * Real.sqrt (2 * Real.pi)) =
        Real.log R + Real.log (sd r v l) + Real.log (Real.sqrt (2 * Real.pi)) := by
      rw [Real.log_mul (mul_pos hIdealEqPosOfNeZero hsdImpl).ne' hs2Impl.ne', Real.log_mul hR0Impl hsdImpl.ne']
    have h3 : 1 / (R * sd r v l * Real.sqrt (2 * Real.pi)) ≤ 1 / (14 * d) :=
      one_div_le_one_div_of_le (by linarith) (hσ v l)
    rw [show (N : ℝ) * R * sd r v l * Real.sqrt (2 * Real.pi) =
      N * (R * sd r v l * Real.sqrt (2 * Real.pi)) by ring]
    linarith only [h1, h2, h3]
  set c0 : ℝ := Real.log N + (Real.log R + Real.log (Real.sqrt (2 * Real.pi))) + 1 / (14 * d)
    with hc0
  have hS1 : ∑ v, coeffGt v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) *
      Real.log ((N : ℝ) * R * sd r v l * Real.sqrt (2 * Real.pi) + 1) ≤
      r * (r + 1) * c0 + (r * ∑ l, Real.log (sd r 2 l) + (subringInProof_13 r : ℝ) * gam) := by
    calc _ ≤ ∑ v, coeffGt v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) *
          (c0 + Real.log (sd r v l)) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hptImpl v l) (hrlImpl l))
            (SpaceMvPolynomialIsCoveringMapOnData.oneLeR v).le
      _ = (∑ v, coeffGt v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ))) * c0 +
          ∑ v, coeffGt v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log (sd r v l) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [mul_assoc, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = _ := by
          rw [coeffGtEqLog r 2]
          simp only [SpaceMvPolynomialIsCoveringMapOnData.rangeEqAdd_6]
          rw [← Finset.sum_mul, SpaceMvPolynomialIsCoveringMapOnData.coeffGtIdentity_10]
          ring
  have indepInProof_39 : ∑ l, Real.log (R * sd r 2 l * Real.sqrt (2 * Real.pi)) =
      (r + 1) * (Real.log R + Real.log (Real.sqrt (2 * Real.pi))) + ∑ l, Real.log (sd r 2 l) := by
    have hs2Impl : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    have e : ∀ l : Fin (r + 1), Real.log (R * sd r 2 l * Real.sqrt (2 * Real.pi)) =
        (Real.log R + Real.log (Real.sqrt (2 * Real.pi))) + Real.log (sd r 2 l) := by
      intro l
      have hsdImpl := SpaceMvPolynomialIsCoveringMapOnData.valuePos_152 r 2 l
      rw [Real.log_mul (mul_pos hIdealEqPosOfNeZero hsdImpl).ne' hs2Impl.ne', Real.log_mul hR0Impl hsdImpl.ne']
      ring
    rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [indepInProof_39] at hSqrt_45
  have hpr : ∀ a : E × (Fin κ → Fin (r + 1) → ZMod N),
      ArithmeticProofFramework.ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun ω : E × (Fin κ → Fin (r + 1) → ZMod N) => ω = a) =
        1 / Fintype.card (E × (Fin κ → Fin (r + 1) → ZMod N)) := by
    intro a
    unfold ArithmeticProofFramework.ContinuousDifferentiableCondition.degreeOfEqMinpoly
    rw [Finset.card_eq_one.2 ⟨a, by ext; simp⟩]
    simp
  have hH : ArithmeticProofFramework.ContinuousDifferentiableCondition.H (fun ω : E × (Fin κ → Fin (r + 1) → ZMod N) => ω) =
      Real.log E.card + κ * ((r + 1) * Real.log N) := by
    rw [ArithmeticProofFramework.ContinuousDifferentiableCondition.logIdentity_4 hpr, Fintype.card_prod, Fintype.card_coe]
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    push_cast
    rw [Real.log_mul hCardEqFinrank.ne' (pow_ne_zero _ (pow_ne_zero _ inlInr)), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have realInProof_64 : (κ : ℝ) * ((r : ℝ) * (r + 1) * (1 / (14 * d))) = r / 14 := by
    have hValueNonneg_22 : (κ : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
      linarith
    have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
    rw [hAlgebraMapEqBy_4]
    field_simp
  rw [hH]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hValueNonneg_22 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have A1 := mul_le_mul_of_nonneg_left hZMod_7 hr0
  have A2 := mul_le_mul_of_nonneg_left hS1 hValueNonneg_22
  have BallEncardCondition := mul_le_mul_of_nonneg_left hSqrt_45 hr0
  rw [hc0] at A2
  linarith only [A1, A2, BallEncardCondition, realInProof_64, hr0]

end ArtinLSeries.Filter

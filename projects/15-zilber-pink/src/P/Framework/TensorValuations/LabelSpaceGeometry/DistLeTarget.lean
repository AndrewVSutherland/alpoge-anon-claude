module

public import P.Framework.TensorValuations.LabelSpaceGeometry.CutAndInteriorCoordinates
public import P.Framework.TensorValuations.LiouvilleFlats.DistNonneg
import P.Framework.TensorValuations.LabelSpaceGeometry.EvalNeTop

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace GridTensorNetworks


theorem powBoundInProof_697 {P : Type} (G : IccMaxData P) (z c p : P) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hp : G.d z p ≤ t) :
    G.d (G.aMemIntermediateField z c t) p ^ 2 ≤
      t ^ 2 * (G.d z c - 1) ^ 2 + 2 * t * G.d z c * (t - (G.d z c - G.d p c)) := by
  obtain ⟨h1, h2⟩ := G.hIccEqMul z c t ⟨ht.1.le, ht.2⟩
  have h := G.distBound_5 ⟨ht.1.le, ht.2⟩ h1 h2 p
  rw [G.orCommEq c p] at h
  have h3 := G.addBound_12 z p c
  have h4 := G.addBound_12 p z c
  rw [G.orCommEq p z] at h4
  have h5 := G.valueNonneg_14 z p
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hp)) (add_nonneg ht.1.le h5),
    mul_nonneg (mul_nonneg ht.1.le (by linarith : 0 ≤ t - (G.d z c - G.d p c)))
      (by linarith : 0 ≤ t + (G.d z c - G.d p c))]

private theorem addBound_322 {P : Type} (G : IccMaxData P) (z c p : P) {t η ρ : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hp : G.d z p ≤ t) (hη : 0 < η) (hρ : |G.d z c - 1| ≤ ρ)
    (algebraMapInProof_151 : ρ ≤ 2) :
    G.d (G.aMemIntermediateField z c t) p ≤ t * (ρ + η / 2) + 3 / η * (t - (G.d z c - G.d p c)) := by
  have hs := powBoundInProof_697 G z c p ht hp
  have ht0Impl : 0 < t := ht.1
  have hδ : 0 ≤ t - (G.d z c - G.d p c) := by linarith [G.addBound_12 z p c]
  have kInProof : 0 ≤ ρ := (abs_nonneg _).trans hρ
  have hD : G.d z c ≤ 3 := by linarith [(abs_le.1 hρ).2]
  have hsq : (G.d z c - 1) ^ 2 ≤ ρ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hρ 2
  set δ := t - (G.d z c - G.d p c)
  set u := 3 / η * δ with hu
  have hu0 : 0 ≤ u := by positivity
  have hMulEqFieldSimp_10 : u * η = 3 * δ := by rw [hu]; field_simp
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg t),
    mul_nonneg (mul_nonneg ht.1.le hδ) (sub_nonneg.2 hD),
    mul_nonneg (mul_nonneg ht.1.le kInProof) (by positivity : 0 ≤ t * η / 2 + u),
    sq_nonneg (t * η / 2 - u)]

private theorem targetLePow {P : Type} (G : IccMaxData P) {m h : ℕ} {ι : TendstoFinsetSumCondition m → P} {Φ : EuclideanPlane → P}
    {κ η : ℝ} (hm : 2 ≤ m) (hh : 0 < h) (hκ : κ ≤ 1) (hη : 0 < η) (hΦ : DivNatRevTheory.ElimExpCondition G.toTensorValuation Φ)
    (hι : DivNatRevTheory.CondSuccCondition G.toTensorValuation ι Φ κ) :
    ∑ s : LamDenseIsDenseLamData (2 * m * h), ∑ l, G.d (G.aMemIntermediateField (Φ (withLpToLp_3 s)) (ι (target (oneLeValuation s) l))
        (1 / (2 * m * h : ℕ))) (Φ (withLpToLp_2 (succCastSucc s l))) ≤
      (4 * (κ + 2 / m + η / 2) + 3 / η * (8 * m * (1 / m ^ 2 + 2 * κ))) * (2 * m * h : ℕ) := by
  have hg : (1 : ℝ) ≤ (2 * m * h : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos (by omega) hh)
  have hm' : (2 : ℝ) / m ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm) (by positivity)
  have ht : (1 / (2 * m * h : ℕ) : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨one_div_pos.2 (by linarith), div_le_one_of_le₀ hg (by positivity)⟩
  refine (sum_le_sum fun s _ => sum_le_sum fun l _ => addBound_322 G _ _ _ ht
    (hΦ.transEqFalseEqTrueLe s l) hη (hι.targetAbsSubLe s l) (by linarith)).trans ?_
  have hS := mul_le_mul_of_nonneg_left (hΦ.sumLePow_6 (h := h) hι hm) (by positivity : 0 ≤ 3 / η)
  simp only [DivNatRevTheory.evalNeTop] at hS
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_pow] at hS ⊢
  generalize ((2 * m * h : ℕ) : ℝ) = g at *
  norm_num only [Nat.cast_mul, Nat.cast_ofNat]
  have key : 1 / g * (4 * (g ^ 2 * κ) + 4 * (g ^ 2 * (2 / m)) + 4 * (g ^ 2 * (η / 2))) =
      4 * (κ + 2 / m + η / 2) * g := by field_simp
  linarith

theorem distLeTarget {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ κ > 0, ∀ h : ℕ, 0 < h →
    ∀ {P : Type} (G : IccMaxData P) (ι : TendstoFinsetSumCondition m → P) (Φ : EuclideanPlane → P),
      (∀ a a' : EuclideanPlane, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) →
        G.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|) →
      (∀ a : EuclideanPlane, (∀ i, |a i| ≤ 2) → ∀ p, |G.d (Φ a) (ι p) - dist a (withLpToLp p)| ≤ κ) →
      ∑ s : LamDenseIsDenseLamData (2 * m * h), ∑ l, G.d (G.aMemIntermediateField (Φ (withLpToLp_3 s)) (ι (target (oneLeValuation s) l))
          (1 / (2 * m * h : ℕ))) (Φ (withLpToLp_2 (succCastSucc s l))) ≤ ε * (2 * m * h : ℕ) ∧
        ∀ e : mvPolynomialMatrix (2 * m * h), G.d (Φ (withLpToLp_2 (lastInProof e))) (ι (elimCenterInvariant (existsTop e))) ≤ ε := by
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (12 + 288 / ε)).eventually
    (gt_mem_nhds (half_pos hε)), eventually_ge_atTop 2] with m hc hm
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : 1 / (m : ℝ) ^ 2 ≤ 1 / m := one_div_le_one_div_of_le (by linarith) (by nlinarith)
  have hc' : (12 + 288 / ε) / m = 12 * (1 / m) + 288 / ε * (1 / m) := by ring
  have h0 : 0 ≤ 288 / ε * (1 / (m : ℝ)) := by positivity
  have h2 : (2 : ℝ) / m = 2 * (1 / m) := by ring
  refine ⟨1 / m ^ 2, by positivity, fun h hh P G ι Φ hΦ hι => ⟨?_, fun e => ?_⟩⟩
  · refine (targetLePow G hm hh (hx.trans (by rw [div_le_one] <;> linarith))
      (by positivity : 0 < ε / 4) hΦ hι).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have : 3 / (ε / 4) * (8 * m * (1 / m ^ 2 + 2 * (1 / m ^ 2))) = 288 / ε * (1 / m) := by
      field_simp; ring
    rw [this]; linarith
  · exact (DivNatRevTheory.CondSuccCondition.existsTopLeAdd (F := G.toTensorValuation) hι e).trans (by linarith)

end GridTensorNetworks

end ArithmeticProofFramework

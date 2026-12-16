import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound
import P.MilnorWoodMethod.VolumePositivity.NormGt
import P.MilnorWoodMethod.VolumePositivity.ABound
import P.MilnorWoodMethod.VolumePositivity.Single

namespace Arithmetic.MilnorWood.VolumePositivity

open Filter Topology
open IsLittleOIffIsLittleOTheory PowLeChooseChooseLePowDivTheory NormSingleSingleZeroTheory

private theorem singleIdentity_98 (D : (Fin 3 → ℝ) →L[ℝ] ℝ) (i : Fin 3) (t : ℝ) :
    D (Pi.single i t) = t * D (Pi.single i 1) := by
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

private theorem singleInProof_35 {n c : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x k q e y : Fin 3 → ℝ}
    {D : (Fin 3 → ℝ) →L[ℝ] ℝ} {δ r l Q : ℝ}
    (hE : ∀ l' > (0 : ℝ), ∀ z : Fin 3 → ℝ, ‖z‖ ≤ r * l' →
      |v (l' • x + z) - l' ^ (n + 1) * v x - l' ^ n * D z| ≤ δ * l' ^ n * ‖z‖)
    (hδ : 0 < δ) (hl : 0 < l) (he : ‖e‖ ≤ 1) (hQ : ‖k‖ + ‖q‖ ≤ Q) (hrlImpl : 1 + c + Q ≤ r * l)
    (hyeImpl : y = l • x + e) {m : ℕ} (hm : 1 ≤ m) :
    v (k + (m : ℝ) • (y + Pi.single 0 (c : ℝ)) - q) ≤
      (m : ℝ) ^ n * m * (l * l ^ n * v x) + (m : ℝ) ^ n * l ^ n * ((m : ℝ) *
        (D e + c * D (Pi.single 0 1)) + (D k - D q)) +
      δ * ((m : ℝ) ^ n * l ^ n) * ((m : ℝ) * (1 + c + Q)) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hAevalGtElim : 0 ≤ Q := (by positivity : (0 : ℝ) ≤ ‖k‖ + ‖q‖).trans hQ
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h1 : ‖e + Pi.single 0 (c : ℝ)‖ ≤ 1 + c := by
    calc _ ≤ ‖e‖ + ‖(Pi.single 0 (c : ℝ) : Fin 3 → ℝ)‖ := norm_add_le _ _
      _ ≤ 1 + c := by rw [Pi.norm_single, Real.norm_eq_abs, abs_of_nonneg hc0]; linarith
  have hz : ‖(m : ℝ) • (e + Pi.single 0 (c : ℝ)) + (k - q)‖ ≤ (m : ℝ) * (1 + c + Q) := by
    calc _ ≤ ‖(m : ℝ) • (e + Pi.single 0 (c : ℝ))‖ + ‖k - q‖ := norm_add_le _ _
      _ ≤ (m : ℝ) * (1 + c) + Q * 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm0]
        have := mul_le_mul_of_nonneg_left h1 hm0.le
        linarith [norm_sub_le k q]
      _ ≤ (m : ℝ) * (1 + c) + Q * m := by gcongr
      _ = (m : ℝ) * (1 + c + Q) := by ring
  have hzr : ‖(m : ℝ) • (e + Pi.single 0 (c : ℝ)) + (k - q)‖ ≤ r * (m * l) := by
    refine hz.trans ?_
    calc (m : ℝ) * (1 + c + Q) ≤ m * (r * l) := mul_le_mul_of_nonneg_left hrlImpl hm0.le
      _ = r * (m * l) := by ring
  have h2 := (abs_le.1 (hE (m * l) (mul_pos hm0 hl) _ hzr)).2
  rw [show ((m : ℝ) * l) • x + ((m : ℝ) • (e + Pi.single 0 (c : ℝ)) + (k - q)) =
      k + (m : ℝ) • (y + Pi.single 0 (c : ℝ)) - q by subst hyeImpl; simp only [mul_smul, smul_add]; abel] at h2
  simp only [map_add, map_sub, map_smul, smul_eq_mul, singleIdentity_98 D 0 (c : ℝ)] at h2
  rw [mul_pow, mul_pow, pow_succ, pow_succ] at h2
  have h3 : δ * ((m : ℝ) ^ n * l ^ n) * ‖(m : ℝ) • (e + Pi.single 0 (c : ℝ)) + (k - q)‖ ≤
      δ * ((m : ℝ) ^ n * l ^ n) * ((m : ℝ) * (1 + c + Q)) :=
    mul_le_mul_of_nonneg_left hz (by positivity)
  linarith

private theorem singleInProof_36 {n : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x e y : Fin 3 → ℝ}
    {D : (Fin 3 → ℝ) →L[ℝ] ℝ} {δ r l : ℝ}
    (hNormLeMul : ∀ z : Fin 3 → ℝ, ‖z‖ ≤ r * l →
      |v (l • x + z) - l ^ (n + 1) * v x - l ^ n * D z| ≤ δ * l ^ n * ‖z‖)
    (hδ1 : δ ≤ 1) (hl1Impl : 1 ≤ l) (hrlImpl : 2 ≤ r * l) (he : ‖e‖ ≤ 1) (hyeImpl : y = l • x + e)
    (hDepEqAlgebraMap : 2 * ‖D‖ + 2 < l * v x) :
    0 < v (y - Pi.single 0 l⁻¹) := by
  have hAlgebraMapNeZero : 0 < l := by linarith
  have hz : ‖e - Pi.single 0 l⁻¹‖ ≤ 2 := by
    calc _ ≤ ‖e‖ + ‖(Pi.single 0 l⁻¹ : Fin 3 → ℝ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
        rw [Pi.norm_single, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hAlgebraMapNeZero)]
        have : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl1Impl
        linarith
      _ = 2 := by norm_num
  have h1 := (abs_le.1 (hNormLeMul _ (hz.trans hrlImpl))).1
  rw [show l • x + (e - Pi.single 0 l⁻¹) = y - Pi.single 0 l⁻¹ by rw [hyeImpl]; abel, pow_succ] at h1
  have h2 : |D (e - Pi.single 0 l⁻¹)| ≤ ‖D‖ * ‖e - Pi.single 0 l⁻¹‖ := by
    have h := D.le_opNorm (e - Pi.single 0 l⁻¹)
    rwa [Real.norm_eq_abs] at h
  have h3 : 0 ≤ ‖e - Pi.single 0 l⁻¹‖ := norm_nonneg _
  have hL : 0 < l ^ n := pow_pos hAlgebraMapNeZero n
  have hG : 0 ≤ ‖D‖ := norm_nonneg D
  have p1 : 0 ≤ l ^ n * (D (e - Pi.single 0 l⁻¹) + ‖D‖ * ‖e - Pi.single 0 l⁻¹‖) :=
    mul_nonneg hL.le (by linarith [neg_abs_le (D (e - Pi.single 0 l⁻¹))])
  have p2 : δ * ‖e - Pi.single 0 l⁻¹‖ ≤ 1 * 2 := by
    rcases le_or_gt 0 δ with hδ | hδ
    · exact mul_le_mul hδ1 hz h3 zero_le_one
    · have := mul_nonpos_iff.2 (Or.inr ⟨hδ.le, h3⟩); linarith
  have p3Impl : 0 ≤ l ^ n * (2 - δ * ‖e - Pi.single 0 l⁻¹‖) := mul_nonneg hL.le (by linarith)
  have primrecGtPair : 0 ≤ l ^ n * ‖D‖ * (2 - ‖e - Pi.single 0 l⁻¹‖) := mul_nonneg (by positivity) (by linarith)
  have primrecGt : 0 < l ^ n * (l * v x - 2 * ‖D‖ - 2) := mul_pos hL (by linarith)
  linarith

private theorem hmnCastNonneg {n c m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {F R V l L MatrixIffCondition g0Impl mvPowerSeries_7 SubalgebraEndFilterRelData h A b0Impl δ G Q C1 C2Impl : ℝ}
    (hδ1 : δ ≤ 1) (hL1Impl : 1 ≤ L) (hG0Impl : 0 ≤ G) (hAevalGtElim : 0 ≤ Q) (hAddNonneg_4 : 0 ≤ C1) (hValueNonneg_96 : 0 ≤ C2Impl)
    (hupImpl : F * R ≤ (m : ℝ) ^ n * m * (l * L * V) + (m : ℝ) ^ n * L * ((m : ℝ) * (MatrixIffCondition + c * g0Impl) + (mvPowerSeries_7 - SubalgebraEndFilterRelData)) +
      δ * ((m : ℝ) ^ n * L) * ((m : ℝ) * (1 + c + Q)) + δ)
    (hlowImpl : (m : ℝ) ^ (n + 1) * h - A * m ^ n * b0Impl ≤ F * R)
    (hlo : L * (c * g0Impl - C1 * δ) ≤ h - l * L * V - L * MatrixIffCondition)
    (hb0Impl : |b0Impl - L * g0Impl| ≤ L * (C2Impl * δ)) (hg0 : |g0Impl| ≤ G) (hAddLeB : mvPowerSeries_7 - SubalgebraEndFilterRelData ≤ G * Q) :
    |F * R - (m : ℝ) ^ (n + 1) * h| ≤ L * ((n : ℝ) ^ n * |A| * (G + C2Impl) + n ^ n * G * Q + n ^ (n + 1) * C1 +
      n ^ (n + 1) * (1 + c + Q) + 1) := by
  have hAStrictBound : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hP0 : 0 ≤ (m : ℝ) ^ n := by positivity
  have hP : (m : ℝ) ^ n ≤ (n : ℝ) ^ n := pow_le_pow_left₀ (by linarith) hmn' n
  have hSubringGtMvPolynomial : (m : ℝ) ^ n * m ≤ (n : ℝ) ^ n * n := mul_le_mul hP hmn' (by linarith) (by positivity)
  rw [pow_succ] at hlowImpl
  rw [pow_succ (m : ℝ), pow_succ (n : ℝ), abs_le]
  constructor
  · have v2 : |b0Impl| ≤ L * (G + C2Impl) := by
      have h1 : |L * g0Impl| ≤ L * G := by
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ L)]
        exact mul_le_mul_of_nonneg_left hg0 (by linarith)
      have h2 : L * (C2Impl * δ) ≤ L * C2Impl := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hValueNonneg_96 hδ1) (by linarith)
      have h3 := abs_sub_abs_le_abs_sub b0Impl (L * g0Impl)
      linarith
    have v1 : |A * (m : ℝ) ^ n * b0Impl| = |A| * (m : ℝ) ^ n * |b0Impl| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hP0]
    have v3 : |A| * (m : ℝ) ^ n * |b0Impl| ≤ |A| * (n : ℝ) ^ n * (L * (G + C2Impl)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hP (abs_nonneg A)) v2 (abs_nonneg _) (by positivity)
    have gLePow := le_abs_self (A * (m : ℝ) ^ n * b0Impl)
    have isDedekindDomainHeightOneSpectrum : 0 ≤ L * ((n : ℝ) ^ n * G * Q) := by positivity
    have v6 : 0 ≤ L * ((n : ℝ) ^ n * n * C1) := by positivity
    have hCardEqCardFin : 0 ≤ L * ((n : ℝ) ^ n * n * (1 + c + Q)) := by positivity
    linarith
  · have u1 : 0 ≤ (m : ℝ) ^ n * m * (h - l * L * V - L * MatrixIffCondition - L * (c * g0Impl - C1 * δ)) :=
      mul_nonneg (by positivity) (by linarith)
    have primrecGtUnpair : 0 ≤ (m : ℝ) ^ n * L * (G * Q - (mvPowerSeries_7 - SubalgebraEndFilterRelData)) := mul_nonneg (by positivity) (by linarith)
    have wittVector : 0 ≤ ((n : ℝ) ^ n - (m : ℝ) ^ n) * L * G * Q :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hG0Impl) hAevalGtElim
    have u4 : 0 ≤ (m : ℝ) ^ n * m * L * C1 * (1 - δ) := mul_nonneg (by positivity) (by linarith)
    have hNLeT_2 : 0 ≤ ((n : ℝ) ^ n * n - (m : ℝ) ^ n * m) * L * C1 :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hAddNonneg_4
    have hSupportEqSumLeCardNsmul : 0 ≤ (1 - δ) * ((m : ℝ) ^ n * m) * L * (1 + c + Q) := mul_nonneg (by positivity) (by positivity)
    have hAddEqProd : 0 ≤ ((n : ℝ) ^ n * n - (m : ℝ) ^ n * m) * L * (1 + c + Q) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have hEquivIdentity_8 : 0 ≤ L * ((n : ℝ) ^ n * |A| * (G + C2Impl)) := by positivity
    linarith

private theorem submoduleBound_89 {n : ℕ} {submoduleInProof_4 F subgroupEquiv_3 S submoduleInProof_31 Pm L K' A' cardFactorial mvPowerSeries_7 SubalgebraEndFilterRelData δ h R1Impl l V MatrixIffCondition g0Impl c C1 C2Impl Q : ℝ}
    (hF : F = (n + 1) * submoduleInProof_4) (hFn : 0 < submoduleInProof_4) (hCm : 0 ≤ subgroupEquiv_3) (hL1Impl : 1 ≤ L) (hδ : 0 < δ) (hSubringGtMvPolynomial : 0 ≤ Pm)
    (hMp : 0 ≤ submoduleInProof_31) (hA' : A' = L * K' / F)
    (dvdTrans_3 : subgroupEquiv_3 * ((cardFactorial / (n + 1) - δ) / 2) - 2 ^ n * A' * S ≤ R1Impl - Pm * submoduleInProof_31 * h / F)
    (hR1 : F * R1Impl ≤ Pm * submoduleInProof_31 * (l * L * V) + Pm * L * (submoduleInProof_31 * (MatrixIffCondition + c * g0Impl) + (mvPowerSeries_7 - SubalgebraEndFilterRelData)) +
      δ * (Pm * L) * (submoduleInProof_31 * (1 + c + Q)) + δ)
    (hlo : L * (c * g0Impl - C1 * δ) ≤ h - l * L * V - L * MatrixIffCondition)
    (hkbImpl : L * mvPowerSeries_7 - L * (3 * Q * C2Impl * δ) ≤ cardFactorial) :
    submoduleInProof_4 / 2 * subgroupEquiv_3 * mvPowerSeries_7 - 2 ^ n * K' * S ≤ Pm * (mvPowerSeries_7 - SubalgebraEndFilterRelData) + δ * (Pm * submoduleInProof_31 * C1 + Pm * (submoduleInProof_31 * (1 + c + Q)) + 1 +
      submoduleInProof_4 * subgroupEquiv_3 * (3 * Q * C2Impl) / 2 + F * subgroupEquiv_3 / 2) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hF0 : 0 < F := by rw [hF]; positivity
  have m1 := mul_le_mul_of_nonneg_left dvdTrans_3 hF0.le
  have e1 : F * (subgroupEquiv_3 * ((cardFactorial / (n + 1) - δ) / 2) - 2 ^ n * A' * S) =
      submoduleInProof_4 * subgroupEquiv_3 * cardFactorial / 2 - F * subgroupEquiv_3 * δ / 2 - 2 ^ n * (L * K') * S := by
    rw [hA', hF]; field_simp
  have e2 : F * (R1Impl - Pm * submoduleInProof_31 * h / F) = F * R1Impl - Pm * submoduleInProof_31 * h := by field_simp
  have w1Impl : 0 ≤ Pm * submoduleInProof_31 * (h - l * L * V - L * MatrixIffCondition - L * (c * g0Impl - C1 * δ)) :=
    mul_nonneg (mul_nonneg hSubringGtMvPolynomial hMp) (by linarith)
  have w2Impl : 0 ≤ submoduleInProof_4 * subgroupEquiv_3 / 2 * (cardFactorial - (L * mvPowerSeries_7 - L * (3 * Q * C2Impl * δ))) :=
    mul_nonneg (by positivity) (by linarith)
  have submoduleExpSym : 0 ≤ δ * (L - 1) * (1 + F * subgroupEquiv_3 / 2) := mul_nonneg (mul_nonneg hδ.le (by linarith)) (by positivity)
  have key : L * (submoduleInProof_4 / 2 * subgroupEquiv_3 * mvPowerSeries_7 - 2 ^ n * K' * S) ≤ L * (Pm * (mvPowerSeries_7 - SubalgebraEndFilterRelData) + δ * (Pm * submoduleInProof_31 * C1 +
      Pm * (submoduleInProof_31 * (1 + c + Q)) + 1 + submoduleInProof_4 * subgroupEquiv_3 * (3 * Q * C2Impl) / 2 + F * subgroupEquiv_3 / 2)) := by
    linarith only [m1, e1, e2, hR1, w1Impl, w2Impl, submoduleExpSym]
  exact le_of_mul_le_mul_left key (by linarith)

private theorem sumBound_201 {k b g : Fin 3 → ℝ} {L ε : ℝ} (hb : ∀ i, |b i - L * g i| ≤ ε) :
    L * ∑ i, k i * g i - 3 * ‖k‖ * ε ≤ k ⬝ᵥ b := by
  have htermImpl : ∀ i, L * (k i * g i) - ‖k‖ * ε ≤ k i * b i := by
    intro i
    have h2 : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm k i
    have h3 : |k i * (b i - L * g i)| ≤ ‖k‖ * ε := by
      rw [abs_mul]; exact mul_le_mul h2 (hb i) (abs_nonneg _) (norm_nonneg _)
    have h4 := neg_abs_le (k i * (b i - L * g i))
    have h5 : k i * (b i - L * g i) = k i * b i - L * (k i * g i) := by ring
    linarith
  simp only [dotProduct, Fin.sum_univ_three]
  linarith [htermImpl 0, htermImpl 1, htermImpl 2]
private theorem rangeIdentity_23 (D : (Fin 3 → ℝ) →L[ℝ] ℝ) (k : Fin 3 → ℝ) :
    D k = ∑ i, k i * D (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single k]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => singleIdentity_98 D i (k i)

private theorem factorialLeFderiv (hdiff : FwdDiffTendstoCondition) {n c : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x k q : Fin 3 → ℝ} {A : ℝ}
    (hx : 0 < v x) (hd : DifferentiableAt ℝ v x) (hom : ∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z)
    (H : ∀ (w : Fin 3 → ℤ) (ε : ℝ), 0 < ε → 0 < v ((fun i => (w i : ℝ)) - Pi.single 0 ε) →
      ∃ (h h' b' : ℝ) (b : Fin 3 → ℝ),
      v ((fun i => (w i : ℝ)) - Pi.single 0 ε) ≤ h' ∧ (∀ t, h' + t * b' ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 t)) ∧
      h' + c * b' ≤ h ∧ (∀ i t, h + t * b i ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ) + Pi.single i t)) ∧
      ∀ (M : ℕ), ∀ η > (0 : ℝ), ∃ R : ℕ → ℝ,
        (∀ m : ℕ, 1 ≤ m → m * h + (n * h + (k ⬝ᵥ b / (n + 1) - η)) / 2 ≤ (fwdDiff 1)^[n] R m) ∧
        (∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (n + 1) * h - A * m ^ n * b 0 ≤ (n + 1).factorial * R m) ∧
        ∀ m ≤ M, (n + 1).factorial * R m ≤ v (k + (m : ℝ) • ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ)) - q) + η)
    {G Q C1 C2Impl K' : ℝ} (hG : G = ‖fderiv ℝ v x‖) (hQ : Q = ‖k‖ + ‖q‖) (hcomapImpl : C1 = (1 + c) * (G + 4))
    (submoduleMatrix_8 : C2Impl = 2 + c + C1) (hK' : K' = (n : ℝ) ^ n * |A| * (G + C2Impl) + n ^ n * G * Q + n ^ (n + 1) * C1 +
      n ^ (n + 1) * (1 + c + Q) + 1) {M : ℕ} (hM : n ≤ M) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (n.factorial : ℝ) / 2 * M.choose n * fderiv ℝ v x k - 2 ^ n * K' * ∑ j ∈ Finset.range n, (M.choose j : ℝ) ≤
      ((M : ℝ) + 1) ^ n * (fderiv ℝ v x k - fderiv ℝ v x q) + δ * (((M : ℝ) + 1) ^ n * ((M : ℝ) + 1) * C1 +
        ((M : ℝ) + 1) ^ n * (((M : ℝ) + 1) * (1 + c + Q)) + 1 + n.factorial * (M.choose n : ℝ) * (3 * Q * C2Impl) / 2 +
        (n + 1).factorial * (M.choose n : ℝ) / 2) := by
  set D := fderiv ℝ v x with hD
  have hG0Impl : 0 ≤ G := hG ▸ norm_nonneg _
  have hAevalGtElim : 0 ≤ Q := by rw [hQ]; positivity
  have hAddNonneg_4 : 0 ≤ C1 := by rw [hcomapImpl]; positivity
  have hValueNonneg_96 : 0 ≤ C2Impl := by rw [submoduleMatrix_8]; positivity
  obtain ⟨r, hr, hE⟩ := normGt_7 hd hom hδ
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = min r 1 / 2 := ⟨_, rfl⟩
  have inlInProof_57 : 0 < τ := by rw [hτ]; exact half_pos (lt_min hr one_pos)
  obtain ⟨l, hl⟩ : ∃ l : ℝ,
      l = max (max 1 (1 / (τ * δ))) (max (2 * (1 + c + Q) / r) ((2 * G + 2) / v x)) + 1 := ⟨_, rfl⟩
  have hMaxEqLeTrans_2 := le_max_left (max 1 (1 / (τ * δ))) (max (2 * (1 + c + Q) / r) ((2 * G + 2) / v x))
  have memAppendLeft := le_max_right (max 1 (1 / (τ * δ))) (max (2 * (1 + c + Q) / r) ((2 * G + 2) / v x))
  have memAppendLeft_2 := le_max_left (1 : ℝ) (1 / (τ * δ))
  have hLeMaxRightIdentity_47 := le_max_right (1 : ℝ) (1 / (τ * δ))
  have hLeMaxLeftIdentity_22 := le_max_left (2 * (1 + c + Q) / r) ((2 * G + 2) / v x)
  have hLeMaxRightIdentity_27 := le_max_right (2 * (1 + c + Q) / r) ((2 * G + 2) / v x)
  have hl1Impl : 1 ≤ l := by rw [hl]; linarith only [hMaxEqLeTrans_2, memAppendLeft_2]
  have hAlgebraMapNeZero : 0 < l := by linarith
  have hOneLeMin : 1 ≤ min r 1 / 2 * l * δ := by
    rw [← hτ]
    have h1 : 1 / (τ * δ) < l := by rw [hl]; linarith only [hMaxEqLeTrans_2, hLeMaxRightIdentity_47]
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith only [h1]
  have hrlImpl : 2 * (1 + c + Q) ≤ r * l := by
    have h1 : 2 * (1 + c + Q) / r < l := by rw [hl]; linarith only [memAppendLeft, hLeMaxLeftIdentity_22]
    rw [div_lt_iff₀ hr] at h1
    linarith only [h1]
  have hDepEqAlgebraMap : 2 * ‖D‖ + 2 < l * v x := by
    have h1 : (2 * G + 2) / v x < l := by rw [hl]; linarith only [memAppendLeft, hLeMaxRightIdentity_27]
    rw [div_lt_iff₀ hx] at h1
    rw [← hG]
    linarith only [h1]
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℤ, w = fun i => ⌈l * x i⌉ := ⟨_, rfl⟩
  have hy : ‖(fun i => (w i : ℝ)) - l • x‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    rw [hw, Real.norm_eq_abs]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [abs_le]
    constructor <;> linarith [Int.le_ceil (l * x i), Int.ceil_lt_add_one (l * x i)]
  obtain ⟨e, he⟩ : ∃ e : Fin 3 → ℝ, e = (fun i => (w i : ℝ)) - l • x := ⟨_, rfl⟩
  have hyeImpl : (fun i => (w i : ℝ)) = l • x + e := by rw [he]; abel
  rw [← he] at hy
  have hMulEqCastNonneg_2 : 2 ≤ r * l := by linarith only [hrlImpl, hAevalGtElim, (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have hpos := singleInProof_36 (hE l hAlgebraMapNeZero) hδ1 hl1Impl hMulEqCastNonneg_2 hy hyeImpl hDepEqAlgebraMap
  obtain ⟨h, h', b', b, hb1, hb2, coeffInProof_53, realInProof_35, h5⟩ := H w l⁻¹ (inv_pos.2 hAlgebraMapNeZero) hpos
  obtain ⟨hlo, -, hbiImpl⟩ := singleInProof_22 (n := n) hδ hδ1 hr hl1Impl hOneLeMin (by linarith only [hrlImpl, hAevalGtElim])
    (hE l hAlgebraMapNeZero) (by rw [← he]; exact hy) hb1 hb2 coeffInProof_53 realInProof_35
  rw [← he, pow_succ', ← hG, ← hcomapImpl] at hlo
  rw [← hG, ← hcomapImpl, ← submoduleMatrix_8] at hbiImpl
  obtain ⟨R, hRLeA, hRb, houseCoeff⟩ := h5 (M + 1) δ hδ
  have hleInProof : ‖k‖ + ‖q‖ ≤ Q := hQ.ge
  have hAddEqCastNonneg_2 : 1 + c + Q ≤ r * l := by linarith only [hrlImpl, hAevalGtElim, (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have hAddLeB : D k - D q ≤ G * Q := by
    have h1 : |D (k - q)| ≤ ‖D‖ * ‖k - q‖ := by simpa [Real.norm_eq_abs] using D.le_opNorm (k - q)
    have h2 : ‖k - q‖ ≤ Q := (norm_sub_le k q).trans hleInProof
    rw [map_sub, ← hG] at h1
    have := mul_le_mul_of_nonneg_left h2 hG0Impl
    linarith [le_abs_self (D k - D q)]
  have hg0 : |D (Pi.single 0 1)| ≤ G := by
    have h1 : |D (Pi.single 0 1)| ≤ ‖D‖ * ‖(Pi.single 0 1 : Fin 3 → ℝ)‖ := by
      simpa [Real.norm_eq_abs] using D.le_opNorm (Pi.single 0 1)
    rw [Pi.norm_single, norm_one, mul_one, ← hG] at h1
    exact h1
  have hL1Impl : 1 ≤ l ^ n := one_le_pow₀ hl1Impl
  have hFn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hF : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by push_cast [Nat.factorial_succ]; ring
  have hFactorialEqFactorialPos : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = l ^ n * K' / (n + 1).factorial := ⟨_, rfl⟩
  have hinit : ∀ m ∈ Set.Icc 1 n, |R m - (m : ℝ) ^ (n + 1) * h / (n + 1).factorial| ≤ A' := by
    rintro m ⟨hm1, hmn⟩
    have hupImpl := (houseCoeff m (by omega)).trans (add_le_add (singleInProof_35 (D := D) hE hδ hAlgebraMapNeZero hy hleInProof hAddEqCastNonneg_2 hyeImpl hm1) le_rfl)
    have hb := hmnCastNonneg hm1 hmn hδ1 hL1Impl hG0Impl hAevalGtElim hAddNonneg_4 hValueNonneg_96 hupImpl (hRb m hm1) hlo (hbiImpl 0) hg0 hAddLeB
    rw [← hK'] at hb
    rw [hA', show R m - (m : ℝ) ^ (n + 1) * h / (n + 1).factorial =
      ((n + 1).factorial * R m - (m : ℝ) ^ (n + 1) * h) / (n + 1).factorial by field_simp,
      abs_div, abs_of_pos hFactorialEqFactorialPos]
    exact div_le_div_of_nonneg_right hb hFactorialEqFactorialPos.le
  have dvdTrans_3 := (hdiff n R).2 h (k ⬝ᵥ b / (n + 1) - δ) A' M hRLeA hinit
  have hR1 := (houseCoeff (M + 1) le_rfl).trans
    (add_le_add (singleInProof_35 (D := D) hE hδ hAlgebraMapNeZero hy hleInProof hAddEqCastNonneg_2 hyeImpl (Nat.le_add_left 1 M)) le_rfl)
  push_cast at hR1 dvdTrans_3
  rw [pow_succ] at dvdTrans_3
  have hkbImpl : l ^ n * D k - l ^ n * (3 * Q * C2Impl * δ) ≤ k ⬝ᵥ b := by
    have h1 := sumBound_201 (k := k) (g := fun i => D (Pi.single i 1)) hbiImpl
    rw [← rangeIdentity_23 D k] at h1
    have h2 : 3 * ‖k‖ * (l ^ n * (C2Impl * δ)) ≤ l ^ n * (3 * Q * C2Impl * δ) := by
      have : ‖k‖ ≤ Q := by linarith only [hleInProof, norm_nonneg q]
      have h3 : 0 ≤ l ^ n * (C2Impl * δ) := by positivity
      have := mul_le_mul_of_nonneg_right this h3
      linarith
    linarith
  exact submoduleBound_89 hF hFn (Nat.cast_nonneg _) hL1Impl hδ (by positivity) (by positivity) hA' dvdTrans_3 hR1 hlo hkbImpl

private theorem factorialLeFderiv_2 (hdiff : FwdDiffTendstoCondition) {n c : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x k q : Fin 3 → ℝ} {A : ℝ}
    (hx : 0 < v x) (hd : DifferentiableAt ℝ v x) (hom : ∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z)
    (H : ∀ (w : Fin 3 → ℤ) (ε : ℝ), 0 < ε → 0 < v ((fun i => (w i : ℝ)) - Pi.single 0 ε) →
      ∃ (h h' b' : ℝ) (b : Fin 3 → ℝ),
      v ((fun i => (w i : ℝ)) - Pi.single 0 ε) ≤ h' ∧ (∀ t, h' + t * b' ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 t)) ∧
      h' + c * b' ≤ h ∧ (∀ i t, h + t * b i ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ) + Pi.single i t)) ∧
      ∀ (M : ℕ), ∀ η > (0 : ℝ), ∃ R : ℕ → ℝ,
        (∀ m : ℕ, 1 ≤ m → m * h + (n * h + (k ⬝ᵥ b / (n + 1) - η)) / 2 ≤ (fwdDiff 1)^[n] R m) ∧
        (∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (n + 1) * h - A * m ^ n * b 0 ≤ (n + 1).factorial * R m) ∧
        ∀ m ≤ M, (n + 1).factorial * R m ≤ v (k + (m : ℝ) • ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ)) - q) + η) :
    ∃ K : ℝ, ∀ M : ℕ, n ≤ M → (n.factorial : ℝ) / 2 * M.choose n * fderiv ℝ v x k -
      K * ∑ j ∈ Finset.range n, (M.choose j : ℝ) ≤ ((M : ℝ) + 1) ^ n * fderiv ℝ v x (k - q) := by
  obtain ⟨G, hG⟩ : ∃ G, G = ‖fderiv ℝ v x‖ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ‖k‖ + ‖q‖ := ⟨_, rfl⟩
  obtain ⟨C1, hcomapImpl⟩ : ∃ C1 : ℝ, C1 = (1 + c) * (G + 4) := ⟨_, rfl⟩
  obtain ⟨C2Impl, submoduleMatrix_8⟩ : ∃ C2Impl : ℝ, C2Impl = 2 + c + C1 := ⟨_, rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = (n : ℝ) ^ n * |A| * (G + C2Impl) + n ^ n * G * Q + n ^ (n + 1) * C1 +
      n ^ (n + 1) * (1 + c + Q) + 1 := ⟨_, rfl⟩
  refine ⟨2 ^ n * K', fun M hM => ?_⟩
  have hstepImpl := fun (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) =>
    factorialLeFderiv hdiff hx hd hom H hG hQ hcomapImpl submoduleMatrix_8 hK' hM hδ hδ1
  have hPowNonneg : 0 ≤ (((M : ℝ) + 1) ^ n * ((M : ℝ) + 1) * C1 +
        ((M : ℝ) + 1) ^ n * (((M : ℝ) + 1) * (1 + c + Q)) + 1 + n.factorial * (M.choose n : ℝ) * (3 * Q * C2Impl) / 2 +
        (n + 1).factorial * (M.choose n : ℝ) / 2) := by rw [submoduleMatrix_8, hcomapImpl, hQ, hG]; positivity
  generalize (((M : ℝ) + 1) ^ n * ((M : ℝ) + 1) * C1 +
        ((M : ℝ) + 1) ^ n * (((M : ℝ) + 1) * (1 + c + Q)) + 1 + n.factorial * (M.choose n : ℝ) * (3 * Q * C2Impl) / 2 +
        (n + 1).factorial * (M.choose n : ℝ) / 2) = NormedFieldValuationMaxPadicAlgCl at hstepImpl hPowNonneg
  refine le_of_forall_pos_le_add fun θ hθ => ?_
  have hδ : 0 < min 1 (θ / (NormedFieldValuationMaxPadicAlgCl + 1)) := lt_min one_pos (by positivity)
  have hkeyImpl := hstepImpl _ hδ (min_le_left _ _)
  have finsuppSingle_53 : min 1 (θ / (NormedFieldValuationMaxPadicAlgCl + 1)) * NormedFieldValuationMaxPadicAlgCl ≤ θ := by
    calc min 1 (θ / (NormedFieldValuationMaxPadicAlgCl + 1)) * NormedFieldValuationMaxPadicAlgCl ≤ θ / (NormedFieldValuationMaxPadicAlgCl + 1) * (NormedFieldValuationMaxPadicAlgCl + 1) :=
          mul_le_mul (min_le_right _ _) (by linarith) hPowNonneg (by positivity)
      _ = θ := by field_simp
  rw [map_sub]
  linarith

theorem borelGerm : ArithmeticCondition_42 := by
  intro hdiff n c v x k q A _ hx hd hom H
  obtain ⟨K, hK⟩ := factorialLeFderiv_2 hdiff hx hd hom H
  have := aBound_13 hK
  simp only [map_sub, map_smul, smul_eq_mul] at this ⊢
  linarith

end Arithmetic.MilnorWood.VolumePositivity

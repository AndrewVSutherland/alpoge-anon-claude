import Mathlib
import P.SpecialClosureComplexity.Eigenspaces.GeneralPosition
import P.PureShimuraVarieties.AdicGaloisImages.MapMatrixCastSmulEqZsmul
import P.PureShimuraVarieties.AdicGaloisImages.ValuationIdentity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.SpecialClosureComplexity
open Matrix Filter Topology PureShimura.L PureShimura.E.IsRegularIsAdicCompleteCondition NormedSpace IsUltrametricDist
open scoped Nat

variable {l : ℕ} [Fact l.Prime] {n : ℕ}

def submonoidInProof_31 (l : ℕ) [Fact l.Prime] (n : ℕ) : Submonoid (FlipCondition n ℚ_[l]) where
  carrier := {x | ‖x‖ ≤ 1 ∧ ∃ x', ‖x'‖ ≤ 1 ∧ x * x' = 1 ∧ x' * x = 1}
  mul_mem' := by
    rintro a b ⟨ha, a', ha', e1, e2⟩ ⟨hb, b', hb', f1, f2⟩
    refine ⟨(normLeMul_2 a b).trans (mul_le_one₀ ha (norm_nonneg _) hb), b' * a', (normLeMul_2 b' a').trans
      (mul_le_one₀ hb' (norm_nonneg _) ha'), ?_, ?_⟩
    · rw [mul_assoc, ← mul_assoc b, f1, one_mul, e1]
    · rw [mul_assoc, ← mul_assoc a', e2, one_mul, f2]
  one_mem' := ⟨matrixEqN, 1, matrixEqN, one_mul 1, one_mul 1⟩

theorem submonoidInProof_32 : Bd (submonoidInProof_31 l n) := fun x ⟨h, x', h', e1, e2⟩ => ⟨h, x', ⟨h', x, h, e2, e1⟩, e1, e2⟩

theorem succPowSucc_24 {L : LieLattice n} {g : FlipCondition n ℚ_[l]} (h : MvPolynomialIsHomogeneousCondition L g) (k : ℕ) : MvPolynomialIsHomogeneousCondition L (g ^ k) := by
  induction k with
  | zero => intro x; simp
  | succ k ih => rw [pow_succ]; exact ih.mul h

theorem tendstoGtAtTop_61 {δ : FlipCondition n ℚ_[l]} (h : ‖δ - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) :
    ∃ X, Tendsto (fun j : ℕ => ((l : ℚ_[l]) ^ j)⁻¹ • (δ ^ (l ^ j) - 1)) atTop (𝓝 X) := by
  obtain ⟨a, X, ha, hX, -⟩ := logLeNatAbs h
  refine ⟨X, hX.congr fun j => ?_⟩
  rw [← ha j, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ analyticAtInProof), one_smul]

theorem normPos_9 {L : LieLattice n} {g : FlipCondition n ℚ_[l]} (hK : adjugateMatrix L g) :
    ∃ m : ℕ, 0 < m ∧ ‖g ^ m - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := by
  have hu : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp hK.1.1
  have mem : g ∈ submonoidInProof_31 l n := ⟨(normLeHouse zero_le_one).2 hK.2.1, g⁻¹, (normLeHouse zero_le_one).2 hK.2.2,
    Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu⟩
  have e : (0 : ℝ) < ‖(l : ℚ_[l])‖ ^ 2 := pow_pos tendstoGtAtTop 2
  obtain ⟨j, hj, d⟩ := finrankEqSubmodule submonoidInProof_32 mem e
  exact ⟨j, hj, d.le⟩

theorem existsSubmodule_39 {L : LieLattice n} {J : MatrixMvPolynomialCondition n ℝ} (hJImpl : J ∈ pts L) {g : FlipCondition n ℚ_[l]} (hK : adjugateMatrix L g) : ∃ a, submoduleInProof_23 L g a := by
  obtain ⟨m, hm, hd⟩ := normPos_9 hK
  obtain ⟨a, X, ha, hX, -⟩ := logLeNatAbs hd
  have hg : MvPolynomialIsHomogeneousCondition L g := hK.1.2
  obtain ⟨y, hy⟩ := PureShimura.E.ContinuousOnPiNormIntLeOneTheory.aevalEqPolynomial hJImpl X (fun k => (l : ℚ_[l]) ^ k) a
    (fun k => ⟨pow_ne_zero _ analyticAtInProof, by rw [ha k]; exact succPowSucc_24 (succPowSucc_24 hg m) _⟩) tendstoGtAtTop_10 hX
  refine ⟨y, m, hm, ?_⟩
  rw [← hy]
  refine hX.congr fun j => ?_
  rw [pow_mul, ← ha j, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ analyticAtInProof), one_smul]

theorem tendstoGtAtTop_74 {h Y : FlipCondition n ℚ_[l]}
    (hY : Tendsto (fun j : ℕ => ((l : ℚ_[l]) ^ j)⁻¹ • (h ^ (l ^ j) - 1)) atTop (𝓝 Y)) (k : ℕ) :
    Tendsto (fun j : ℕ => ((l : ℚ_[l]) ^ j)⁻¹ • (h ^ (k * l ^ j) - 1)) atTop (𝓝 ((k : ℚ_[l]) • Y)) := by
  set A := fun j : ℕ => ((l : ℚ_[l]) ^ j)⁻¹ • (h ^ (l ^ j) - 1) with hA
  set x := fun j : ℕ => ((l : ℚ_[l]) ^ j) • A j with hx
  have hxe : ∀ j, h ^ (l ^ j) = 1 + x j := fun j => by
    simp only [hx, hA, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ (analyticAtInProof (l := l))), one_smul, add_sub_cancel]
  have x0 : Tendsto x atTop (𝓝 0) := by simpa using (tendstoGtAtTop_10 (l := l)).smul hY
  have hTendstoEqNorm : Tendsto (fun j => ‖x j‖) atTop (𝓝 0) := by simpa using x0.norm
  have ev : ∀ᶠ j in atTop, ‖x j‖ ≤ 1 := hTendstoEqNorm.eventually (Iic_mem_nhds zero_lt_one)
  have : ∀ j, ∃ c : FlipCondition n ℚ_[l], ‖x j‖ ≤ 1 → ‖c‖ ≤ ‖x j‖ ∧ (1 + x j) ^ k = 1 + k • x j + c * x j := fun j => by
    by_cases hj : ‖x j‖ ≤ 1
    · obtain ⟨c, hc⟩ := powLeExp_5 hj k
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h' => absurd h' hj⟩
  choose c hc using this
  have c0 : Tendsto c atTop (𝓝 0) := squeeze_zero_norm' (ev.mono fun j hj => (hc j hj).1) hTendstoEqNorm
  have lim := (hY.const_smul (k : ℚ_[l])).add (c0.mul hY)
  rw [zero_mul, add_zero] at lim
  clear_value x A
  refine lim.congr' (ev.mono fun j hj => ?_)
  have e2 := (hc j hj).2
  show (k : ℚ_[l]) • A j + c j * A j = ((l : ℚ_[l]) ^ j)⁻¹ • (h ^ (k * l ^ j) - 1)
  have hl : ((l : ℚ_[l]) ^ j) ≠ 0 := pow_ne_zero _ analyticAtInProof
  have ex : x j = (l : ℚ_[l]) ^ j • A j := by rw [hx]
  rw [mul_comm k, pow_mul, hxe, e2, add_assoc, add_sub_cancel_left, ex, mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ_[l]]
  simp only [smul_add, smul_smul]
  rw [inv_mul_cancel₀ hl, one_smul, mul_left_comm, inv_mul_cancel₀ hl, mul_one]

theorem existsHmHa {L : LieLattice n} {J : MatrixMvPolynomialCondition n ℝ} (hJImpl : J ∈ pts L) {g : FlipCondition n ℚ_[l]} {a a' : MatrixMvPolynomialCondition n ℚ_[l]}
    (ha : submoduleInProof_23 L g a) (ha' : submoduleInProof_23 L g a') : ∃ q : ℚ, 0 < q ∧ a' = (q : ℚ_[l]) • a := by
  obtain ⟨m, hm, ta⟩ := ha
  obtain ⟨m', hm', hLamEqHa⟩ := ha'
  have t1 := tendstoGtAtTop_74 (h := g ^ m) (ta.congr fun j => by rw [pow_mul]) m'
  have t2 := tendstoGtAtTop_74 (h := g ^ m') (hLamEqHa.congr fun j => by rw [pow_mul]) m
  have e : (m' : ℚ_[l]) • ad L ℚ_[l] a = (m : ℚ_[l]) • ad L ℚ_[l] a' := by
    refine tendsto_nhds_unique t1 (t2.congr fun j => ?_)
    rw [← pow_mul, ← pow_mul, ← mul_assoc, ← mul_assoc, mul_comm m m']
  have hm0 : (m : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  refine ⟨(m' : ℚ) / m, by positivity, injectiveLieAlgebra hJImpl ?_⟩
  rw [matrixMapSmulEq, show ad L ℚ_[l] a' = (m : ℚ_[l])⁻¹ • ((m : ℚ_[l]) • ad L ℚ_[l] a') by
    rw [smul_smul, inv_mul_cancel₀ hm0, one_smul], ← e, smul_smul]
  congr 1
  push_cast
  rw [div_eq_mul_inv, mul_comm]

theorem adjoinMembership_34 {L : LieLattice n} {g : FlipCondition n ℚ_[l]} {a : MatrixMvPolynomialCondition n ℚ_[l]} (ha : submoduleInProof_23 L g a) :
    ad L ℚ_[l] a ∈ Algebra.adjoin ℚ_[l] {g} := by
  obtain ⟨m, -, ta⟩ := ha
  have hc : IsClosed ((Algebra.adjoin ℚ_[l] {g}).toSubmodule : Set (FlipCondition n ℚ_[l])) :=
    Submodule.closed_of_finiteDimensional _
  refine hc.mem_of_tendsto ta (Eventually.of_forall fun j => ?_)
  show _ ∈ Algebra.adjoin ℚ_[l] {g}
  exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (Subalgebra.pow_mem _
    (Algebra.self_mem_adjoin_singleton _ _) _) (Subalgebra.one_mem _)) _


theorem normBoundInProof_199 (m : ℕ) (hm : m ≠ 0) : ‖(l : ℚ_[l])‖ ^ (m - 1) ≤ ‖((m ! : ℕ) : ℚ_[l])‖ := by
  have hvImpl := padicValNat_factorial_lt_of_ne_zero (p := l) hm
  have hl1Impl : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have nd : ¬ ((l : ℤ) ^ (padicValNat l m ! + 1) ∣ (m ! : ℤ)) := fun h =>
    pow_succ_padicValNat_not_dvd (Nat.factorial_ne_zero m) (by exact_mod_cast h)
  have h1 : ¬ ‖((m ! : ℤ) : ℚ_[l])‖ ≤ (l : ℝ) ^ (-((padicValNat l m ! + 1 : ℕ) : ℤ)) := fun h =>
    nd ((Padic.norm_int_le_pow_iff_dvd _ _).1 h)
  rw [Padic.norm_le_pow_iff_norm_lt_pow_add_one] at h1
  push_neg at h1
  have e : (-((padicValNat l m ! + 1 : ℕ) : ℤ) + 1) = -((padicValNat l m ! : ℕ) : ℤ) := by push_cast; ring
  rw [e, _root_.zpow_neg, zpow_natCast] at h1
  rw [Padic.norm_p, inv_pow]
  calc ((l : ℝ) ^ (m - 1))⁻¹ ≤ ((l : ℝ) ^ (padicValNat l m !))⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ hl1Impl (by omega))
    _ ≤ _ := by simpa using h1

theorem normBoundInProof_209 {x : FlipCondition n ℚ_[l]} (m : ℕ) (hm : m ≠ 0) :
    ‖((m ! : ℚ_[l]))⁻¹ • x ^ m‖ ≤ ‖x‖ * (‖x‖ / ‖(l : ℚ_[l])‖) ^ (m - 1) := by
  have p0 := tendstoGtAtTop (l := l)
  rw [norm_smul, norm_inv]
  have f := normBoundInProof_199 (l := l) m hm
  have fpos : 0 < ‖((m ! : ℕ) : ℚ_[l])‖ := lt_of_lt_of_le (by positivity) f
  have inlInProof : ‖x ^ m‖ ≤ ‖x‖ * ‖x‖ ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm)]
    exact norm_pow_le' x (Nat.pos_of_ne_zero hm)
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm, ← mul_assoc]
  calc ‖(l : ℚ_[l])‖ ^ (m - 1) * ‖((m ! : ℕ) : ℚ_[l])‖⁻¹ * ‖x ^ m‖
      ≤ ‖((m ! : ℕ) : ℚ_[l])‖ * ‖((m ! : ℕ) : ℚ_[l])‖⁻¹ * ‖x ^ m‖ := by gcongr
    _ = ‖x ^ m‖ := by rw [mul_inv_cancel₀ fpos.ne', one_mul]
    _ ≤ _ := inlInProof


theorem normBoundInProof_260 {g : FlipCondition n ℚ_[l]} (h : E.subringInProof_13 (l : ℝ)⁻¹ g 1) : ‖g - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := by
  have p2 : (0 : ℝ) ≤ ‖(l : ℚ_[l])‖ ^ 2 := by positivity
  refine (normLeHouse p2).2 fun i j => ?_
  have hij := h i j
  rw [Padic.norm_p, inv_pow, ← zpow_natCast, ← _root_.zpow_neg, Padic.norm_le_pow_iff_norm_lt_pow_add_one]
  convert hij using 1
  rw [show (-((2 : ℕ) : ℤ) + 1) = -1 by norm_num, _root_.zpow_neg, zpow_one]

theorem normBoundInProof_113 {g : FlipCondition n ℚ_[l]} (h : ‖g - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) (k : ℕ) :
    ‖g ^ (l ^ k) - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ (k + 2) := by
  have p0 := tendstoGtAtTop (l := l)
  have p1 := residueIffSub (l := l)
  induction k with
  | zero => simpa using h
  | succ k ih =>
    obtain ⟨y, hy⟩ : ∃ y, y = g ^ l ^ k - 1 := ⟨_, rfl⟩
    have hg : g ^ l ^ k = 1 + y := by rw [hy]; abel
    rw [← hy] at ih
    have hx1 : ‖y‖ ≤ 1 := ih.trans (pow_le_one₀ p0.le p1.le)
    obtain ⟨c, hc, e⟩ := powLeExp_5 hx1 l
    have eq : g ^ l ^ (k + 1) - 1 = (l : ℚ_[l]) • y + c * y := by
      rw [pow_succ, pow_mul, hg, e, ← Nat.cast_smul_eq_nsmul ℚ_[l]]
      abel
    rw [eq]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · calc ‖(l : ℚ_[l]) • y‖ = ‖y‖ * ‖(l : ℚ_[l])‖ := by rw [norm_smul, mul_comm]
        _ ≤ ‖(l : ℚ_[l])‖ ^ (k + 2) * ‖(l : ℚ_[l])‖ := mul_le_mul_of_nonneg_right ih p0.le
        _ = _ := by ring
    · calc ‖c * y‖ ≤ ‖c‖ * ‖y‖ := norm_mul_le _ _
        _ ≤ ‖y‖ * ‖y‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
        _ ≤ ‖(l : ℚ_[l])‖ ^ (k + 2) * ‖(l : ℚ_[l])‖ ^ (k + 2) := mul_le_mul ih ih (norm_nonneg _) (by positivity)
        _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_of_le_one p0.le p1.le (by omega)

theorem normBoundInProof_150 {g X : FlipCondition n ℚ_[l]} {b : ℕ → FlipCondition n ℚ_[l]} (h : ‖g - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2)
    (hb : ∀ k, 1 + (l : ℚ_[l]) ^ k • b k = g ^ l ^ k) (hX : Tendsto b atTop (𝓝 X)) : ‖X‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := by
  have p0 := tendstoGtAtTop (l := l)
  have bkImpl : ∀ k, ‖b k‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := fun k => by
    have e : b k = ((l : ℚ_[l]) ^ k)⁻¹ • (g ^ l ^ k - 1) := by
      rw [← hb k, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ analyticAtInProof), one_smul]
    rw [e, norm_smul, norm_inv, norm_pow, inv_mul_le_iff₀ (by positivity), ← pow_add]
    exact normBoundInProof_113 h k
  exact le_of_tendsto' hX.norm bkImpl

theorem nNRealLeExpSeries {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℚ_[l] 𝔸] :
    ((‖(l : ℚ_[l])‖₊ : NNReal) : ENNReal) ≤ (expSeries ℚ_[l] 𝔸).radius :=
  (expSeries ℚ_[l] 𝔸).le_radius_of_bound (‖(l : ℚ_[l])‖⁻¹ * max 1 ‖(1 : 𝔸)‖) fun m => by
    have h : ‖expSeries ℚ_[l] 𝔸 m‖ ≤ ‖((m ! : ℚ_[l]))⁻¹‖ * max 1 ‖(1 : 𝔸)‖ :=
      (norm_smul_le _ (ContinuousMultilinearMap.mkPiAlgebraFin ℚ_[l] m 𝔸)).trans
        (mul_le_mul_of_nonneg_left ContinuousMultilinearMap.norm_mkPiAlgebraFin_le (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (cardEqAlgebraMap m) (by positivity)

theorem xMemMetric {x : FlipCondition n ℚ_[l]} (h : ‖x‖ < ‖(l : ℚ_[l])‖) :
    x ∈ Metric.eball (0 : FlipCondition n ℚ_[l]) (expSeries ℚ_[l] (FlipCondition n ℚ_[l])).radius := by
  rw [Metric.mem_eball, edist_zero_right]
  exact lt_of_lt_of_le (ENNReal.coe_lt_coe.2 (NNReal.coe_lt_coe.1 (by simpa using h))) nNRealLeExpSeries

theorem summableGtPow_13 {x : FlipCondition n ℚ_[l]} (h : ‖x‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) :
    Summable fun m : ℕ => ((m ! : ℚ_[l]))⁻¹ • x ^ m := (summableGtNorm h).of_norm

theorem expEqSum_2 (x : FlipCondition n ℚ_[l]) : exp x = ∑' m : ℕ, ((m ! : ℚ_[l]))⁻¹ • x ^ m :=
  congrFun (exp_eq_tsum (𝕂 := ℚ_[l])) x

theorem sumLeC_8 {f : ℕ → FlipCondition n ℚ_[l]} (hf : Summable f) {C : ℝ} (hC : 0 ≤ C) (h : ∀ m, ‖f m‖ ≤ C) :
    ‖∑' m, f m‖ ≤ C :=
  le_of_tendsto' hf.hasSum.tendsto_sum_nat.norm fun k =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun m _ => h m

theorem expLeNorm_10 {x : FlipCondition n ℚ_[l]} (h : ‖x‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) :
    ‖exp x - 1 - x‖ ≤ ‖x‖ * (‖x‖ / ‖(l : ℚ_[l])‖) := by
  have p0 := tendstoGtAtTop (l := l)
  have p1 := residueIffSub (l := l)
  obtain ⟨f, hf⟩ : ∃ f : ℕ → FlipCondition n ℚ_[l], f = fun m => ((m ! : ℚ_[l]))⁻¹ • x ^ m := ⟨_, rfl⟩
  have s : Summable f := by rw [hf]; exact summableGtPow_13 h
  have s1 : Summable fun m => f (m + 1) := (summable_nat_add_iff 1).2 s
  have s2 : Summable fun m => f (m + 1 + 1) := (summable_nat_add_iff 1).2 s1
  have pairIdentity : f 0 = 1 := by rw [hf]; simp
  have f1 : f (0 + 1) = x := by rw [hf]; simp
  have hOfRealEqDet : ‖x‖ / ‖(l : ℚ_[l])‖ ≤ 1 := by
    rw [div_le_one p0]
    exact h.trans (pow_le_of_le_one p0.le p1.le two_ne_zero)
  have ex : exp x = ∑' m, f m := by rw [expEqSum_2, hf]
  rw [ex, s.tsum_eq_zero_add, s1.tsum_eq_zero_add, pairIdentity, f1]
  have differentiableOnIdentity : ∀ T : FlipCondition n ℚ_[l], 1 + (x + T) - 1 - x = T := fun T => by abel
  rw [differentiableOnIdentity]
  refine sumLeC_8 s2 (by positivity) fun m => ?_
  have tm : f (m + 1 + 1) = ((((m + 1 + 1) ! : ℕ) : ℚ_[l]))⁻¹ • x ^ (m + 1 + 1) := by rw [hf]
  rw [tm]
  refine (normBoundInProof_209 (m + 1 + 1) (by omega)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [show m + 1 + 1 - 1 = m + 1 by omega]
  exact pow_le_of_le_one (by positivity) hOfRealEqDet (by omega)

theorem expLeNorm_8 {x : FlipCondition n ℚ_[l]} (h : ‖x‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) : ‖exp x - 1‖ ≤ ‖x‖ := by
  have p0 := tendstoGtAtTop (l := l)
  have p1 := residueIffSub (l := l)
  have hOfRealEqDet : ‖x‖ / ‖(l : ℚ_[l])‖ ≤ 1 := by
    rw [div_le_one p0]
    exact h.trans (pow_le_of_le_one p0.le p1.le two_ne_zero)
  have := norm_add_le_max (exp x - 1 - x) x
  rw [sub_add_cancel] at this
  exact this.trans (max_le ((expLeNorm_10 h).trans (mul_le_of_le_one_right (norm_nonneg _) hOfRealEqDet)) le_rfl)

theorem expIdentity_311 {x : FlipCondition n ℚ_[l]} (h : ‖x‖ < ‖(l : ℚ_[l])‖) (N : ℕ) : exp (N • x) = exp x ^ N := by
  induction N with
  | zero => simp [exp_zero]
  | succ N ih =>
    rw [succ_nsmul]
    have cm : Commute (N • x) x := by simp only [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm]
    refine (exp_add_of_commute_of_mem_ball (𝕂 := ℚ_[l]) cm
      (xMemMetric ((IsUltrametricDist.norm_nsmul_le x N).trans_lt h)) (xMemMetric h)).trans ?_
    exact (congrArg (· * exp x) ih).trans (pow_succ _ _).symm

theorem expMemAdjoin (y : FlipCondition n ℚ_[l]) : exp y ∈ Algebra.adjoin ℚ_[l] {y} := by
  rw [expEqSum_2]
  by_cases hs : Summable fun m : ℕ => ((m ! : ℚ_[l]))⁻¹ • y ^ m
  · have hc : IsClosed ((Algebra.adjoin ℚ_[l] {y}).toSubmodule : Set (FlipCondition n ℚ_[l])) :=
      Submodule.closed_of_finiteDimensional _
    refine hc.mem_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall fun k => ?_)
    show _ ∈ Algebra.adjoin ℚ_[l] {y}
    exact Subalgebra.sum_mem _ fun m _ => Subalgebra.smul_mem _ (Subalgebra.pow_mem _
      (Algebra.self_mem_adjoin_singleton _ _) _) _
  · rw [tsum_eq_zero_of_not_summable hs]
    exact Subalgebra.zero_mem _

theorem commuteInProof_45 {g y : FlipCondition n ℚ_[l]} (hy : y ∈ Algebra.adjoin ℚ_[l] {g}) : Commute y g := by
  have h := Algebra.adjoin_le_centralizer_centralizer ℚ_[l] ({g} : Set (FlipCondition n ℚ_[l])) hy
  rw [Subalgebra.mem_centralizer_iff] at h
  have hg : g ∈ (Subalgebra.centralizer ℚ_[l] ({g} : Set (FlipCondition n ℚ_[l])) : Set (FlipCondition n ℚ_[l])) :=
    (Subalgebra.mem_centralizer_iff _).2 fun z hz => by rw [Set.mem_singleton_iff.1 hz]
  exact (h g hg).symm

theorem gMemAdjoin_3 {L : LieLattice n} {J : MatrixMvPolynomialCondition n ℝ} {g : FlipCondition n ℚ_[l]} {a : MatrixMvPolynomialCondition n ℚ_[l]} (ha : submoduleInProof_23 L g a)
    (hN : E.subringInProof_13 (l : ℝ)⁻¹ g 1) : g ∈ Algebra.adjoin ℚ_[l] {ad L ℚ_[l] a} := by
  have p0 := tendstoGtAtTop (l := l)
  have p1 := residueIffSub (l := l)
  have hg := normBoundInProof_260 hN
  obtain ⟨b, X, hb, hX, -⟩ := logLeNatAbs hg
  have eqnsInProof_3 := normBoundInProof_150 hg hb hX
  have hl2Impl : ‖(l : ℚ_[l])‖ ^ 2 < ‖(l : ℚ_[l])‖ := by nlinarith
  have hExpLeMul_4 : ‖X‖ < ‖(l : ℚ_[l])‖ := eqnsInProof_3.trans_lt hl2Impl
  have hNLeX : ‖-X‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := by rwa [norm_neg]
  have tX : Tendsto (fun j : ℕ => ((l : ℚ_[l]) ^ j)⁻¹ • (g ^ (l ^ j) - 1)) atTop (𝓝 X) :=
    hX.congr fun j => by rw [← hb j, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ analyticAtInProof), one_smul]
  obtain ⟨m, hm, ta⟩ := ha
  have realInProof_58 : ad L ℚ_[l] a = (m : ℚ_[l]) • X := tendsto_nhds_unique ta (tendstoGtAtTop_74 tX m)
  have hOneStrictBound_4 : X ∈ Algebra.adjoin ℚ_[l] {ad L ℚ_[l] a} := by
    have hm0 : (m : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    rw [show X = (m : ℚ_[l])⁻¹ • ad L ℚ_[l] a by rw [realInProof_58, smul_smul, inv_mul_cancel₀ hm0, one_smul]]
    exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
  have sub : Algebra.adjoin ℚ_[l] {X} ≤ Algebra.adjoin ℚ_[l] {ad L ℚ_[l] a} :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hOneStrictBound_4)
  have hEE : exp X * exp (-X) = 1 := by
    have := exp_add_of_commute_of_mem_ball (𝕂 := ℚ_[l]) (Commute.neg_right (Commute.refl X)) (xMemMetric hExpLeMul_4)
      (xMemMetric (by rwa [norm_neg]))
    rw [add_neg_cancel, exp_zero] at this
    exact this.symm
  have hGDivisibility : X ∈ Algebra.adjoin ℚ_[l] {g} := by
    have hc : IsClosed ((Algebra.adjoin ℚ_[l] {g}).toSubmodule : Set (FlipCondition n ℚ_[l])) :=
      Submodule.closed_of_finiteDimensional _
    refine hc.mem_of_tendsto tX (Eventually.of_forall fun j => ?_)
    show _ ∈ Algebra.adjoin ℚ_[l] {g}
    exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (Subalgebra.pow_mem _
      (Algebra.self_mem_adjoin_singleton _ _) _) (Subalgebra.one_mem _)) _
  have hExpIdentity_23 : exp (-X) ∈ Algebra.adjoin ℚ_[l] {g} :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 (Subalgebra.neg_mem _ hGDivisibility)) (expMemAdjoin (-X))
  have hCommuteIdentity_9 : Commute (exp (-X)) g := commuteInProof_45 hExpIdentity_23
  obtain ⟨u, hu⟩ : ∃ u, u = exp (-X) * g := ⟨_, rfl⟩
  have hEncodeEqCenterInvariant : ‖exp (-X) - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := (expLeNorm_8 hNLeX).trans hNLeX
  have hExpEqBy_41 : ‖exp (-X)‖ ≤ 1 := by
    have := norm_add_le_max (exp (-X) - 1) 1
    rw [sub_add_cancel] at this
    exact this.trans (max_le (hEncodeEqCenterInvariant.trans (pow_le_one₀ p0.le p1.le)) matrixEqN)
  have hu1 : ‖u - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := by
    have e : u - 1 = exp (-X) * (g - 1) + (exp (-X) - 1) := by rw [hu]; noncomm_ring
    rw [e]
    exact (norm_add_le_max _ _).trans (max_le ((nlImpl hExpEqBy_41 _).trans hg) hEncodeEqCenterInvariant)
  have e1 : ∀ k : ℕ, u ^ (l ^ k) = exp (-((l : ℚ_[l]) ^ k • X)) * (1 + (l : ℚ_[l]) ^ k • b k) := fun k => by
    rw [hu, hCommuteIdentity_9.mul_pow, hb k, ← expIdentity_311 (by rwa [norm_neg]) (l ^ k), ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_neg]
    push_cast
    rfl
  have key : ∀ k : ℕ, ((l : ℚ_[l]) ^ k)⁻¹ • (u ^ (l ^ k) - 1) =
      ((l : ℚ_[l]) ^ k)⁻¹ • (exp (-((l : ℚ_[l]) ^ k • X)) - 1 - -((l : ℚ_[l]) ^ k • X)) + -X +
        exp (-((l : ℚ_[l]) ^ k • X)) * b k := fun k => by
    have hl : ((l : ℚ_[l]) ^ k) ≠ 0 := pow_ne_zero _ analyticAtInProof
    rw [e1 k]
    simp only [smul_sub, smul_add, smul_neg, smul_smul, inv_mul_cancel₀ hl, one_smul, mul_add, mul_one, mul_smul_comm]
    abel
  have ny : ∀ k : ℕ, ‖-((l : ℚ_[l]) ^ k • X)‖ = ‖(l : ℚ_[l])‖ ^ k * ‖X‖ := fun k => by
    rw [norm_neg, norm_smul, norm_pow]
  have hNormIdentity_35 : ∀ k : ℕ, ‖-((l : ℚ_[l]) ^ k • X)‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := fun k => by
    rw [ny]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ p0.le p1.le)).trans eqnsInProof_3
  have bMemV : Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (exp (-((l : ℚ_[l]) ^ k • X)) - 1 - -((l : ℚ_[l]) ^ k • X)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) (((rtImpl (l := l)).mul_const (‖X‖ * ‖X‖ / ‖(l : ℚ_[l])‖)).trans_eq (by simp) :
      Tendsto (fun k : ℕ => ‖(l : ℚ_[l])‖ ^ k * (‖X‖ * ‖X‖ / ‖(l : ℚ_[l])‖)) atTop (𝓝 0))
    have mulIdentity_5 : 0 < ‖(l : ℚ_[l])‖ ^ k := by positivity
    rw [norm_smul, norm_inv, norm_pow, inv_mul_le_iff₀ mulIdentity_5]
    refine (expLeNorm_10 (hNormIdentity_35 k)).trans (le_of_eq ?_)
    rw [ny]
    field_simp
  have ek1 : Tendsto (fun k : ℕ => exp (-((l : ℚ_[l]) ^ k • X))) atTop (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => (expLeNorm_8 (hNormIdentity_35 k)).trans_eq (ny k)) ?_
    simpa using (rtImpl (l := l)).mul_const ‖X‖
  have submoduleInProof_36 : Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (u ^ (l ^ k) - 1)) atTop (𝓝 0) := by
    have := (bMemV.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => -X) atTop (𝓝 (-X)))).add (ek1.mul hX)
    rw [zero_add, one_mul, neg_add_cancel] at this
    exact this.congr fun k => (key k).symm
  obtain ⟨b', X', hb', hX', hkerImpl⟩ := logLeNatAbs hu1
  have isTranscendenceBasisInProof_34 : Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (u ^ (l ^ k) - 1)) atTop (𝓝 X') :=
    hX'.congr fun k => by rw [← hb' k, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ analyticAtInProof), one_smul]
  have hTendstoNhdsUniqueIdentity : X' = 0 := tendsto_nhds_unique isTranscendenceBasisInProof_34 submoduleInProof_36
  have u1 : u = 1 := by
    have := hkerImpl 1 (by rw [hTendstoNhdsUniqueIdentity, zero_mul])
    rwa [mul_one, sub_eq_zero] at this
  have inlInProof_2 : g = exp X := by
    have : exp X * u = g := by rw [hu, ← mul_assoc, hEE, one_mul]
    rw [← this, u1, mul_one]
  rw [inlInProof_2]
  exact sub (expMemAdjoin X)
theorem haveICharZeroOfInjectiveAlgebraMap : EncArrCondition := by
  intro n L l _ g ⟨J, hJImpl⟩ hK
  refine ⟨existsSubmodule_39 hJImpl hK, fun a ha => ⟨adjoinMembership_34 ha, fun a' ha' => existsHmHa hJImpl ha ha', fun hN => gMemAdjoin_3 (J := J) ha hN⟩⟩

end PureShimura.SpecialClosureComplexity

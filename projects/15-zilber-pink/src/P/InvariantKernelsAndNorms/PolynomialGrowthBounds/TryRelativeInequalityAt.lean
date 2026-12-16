import P.InvariantKernelsAndNorms.RootOfUnityAverages.SummableOfSumLeSqrtNonneg
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe4
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel
open Matrix Complex Filter Topology
open W hiding PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open AutomorphicForms (Bd adjoinEqA StarCastGtCondition cardEqT kroneckerMapEqTrace BasisAevalIdentityCondition)
open AutomorphicForms.P (arithmeticActionIdentity arithmeticActionMembership valuationSubringValuation mulIdentity_14 castGtMembership mvPolynomialEqSum logBound_2 arithmeticActionEqEval)
open Z.idealMvPolynomial_2 (subgroupEquiv_2)
section summableOfSumLe
variable {D : Dt} {x y z : MatrixMvPolynomialCondition D.n ℝ} {c k : ℕ} {γ : memPts D.n} {ι : Type}
theorem mvPolynomialTop_35 (h : MvPolynomialTopCondition_119) : MatrixSubringCondition_21 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 17)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) MatrixZModCondition_8 := fun n => (h n).instMaxInProof fun c a => ⟨a.1, fun D l ι q δ R k s x hx d0 d1 tendstoGtAtTop toSubringInProof sep signIdentity => by
  classical
  rw [← Finset.sum_image (f := fun y => √(matrixZMod D x y ^ k)) fun i _ j _ e => by_contra fun n =>
    d0.not_ge (((sep i).2 j n).trans_eq (by rw [e, valueEqZero_521]))]
  refine a.2 D l δ R k _ x hx d0 d1 tendstoGtAtTop toSubringInProof fun y m => ?_
  obtain ⟨i, auxTerm, rfl⟩ := Finset.mem_image.1 m
  exact ⟨(sep i).1, signIdentity i auxTerm, fun y' m' n => let ⟨j, _, e⟩ := Finset.mem_image.1 m'
    e ▸ (sep i).2 j fun z => n (z ▸ e)⟩⟩
attribute [local irreducible] matrixZMod derivLogDeriv AutomorphicForms.cardEqT Dt.castGt
variable (cn : BasisAevalIdentityCondition) (normLeR : ModelClosedConditionCondition)
include cn
include normLeR
end summableOfSumLe
set_option maxHeartbeats 1000000 in
theorem tryRelativeInequalityAt_2 (cn : BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) : MvPolynomialTopCondition_146 := fun normLeR nu ta morSubalgebraEndGt n => by
  classical
  obtain ⟨c₀, p0, nu⟩ := nu n
  obtain ⟨c₂, p2, ta⟩ := mvPolynomialTop_35 ta n
  obtain ⟨continuousGtFderiv, morSubalgebraEndGt⟩ := morSubalgebraEndGt n
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * (1 + c₀) * c₂ * 2 ^ c₂ := ⟨_, rfl⟩
  try have hRelativeInequalityAtIdentity := PureShimuraBounds.SizeBounds.RelativeInequalityAt.eq hK
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 16 * 32 ^ 3 * K * (2 ^ (c₀ + 2) * c₂) ^ 4 := ⟨_, rfl⟩
  try have hRelativeInequalityAtIdentity := PureShimuraBounds.SizeBounds.RelativeInequalityAt.eq hA
  refine ⟨4 * continuousGtFderiv + A + K, fun D X hn hs hX Z k y b ℓ polynomialMvPolynomial hk hb hl => ?_⟩
  have hy : y ∈ D.X := polynomialMvPolynomial.1
  have N : MatrixZModCondition_9 c₀ D := fun x a y b => let ⟨u1, primrecGtUnpair, wittVector, u4, _⟩ := nu D hn x a y b
    ⟨u1, primrecGtUnpair, wittVector, ((normLeR D y b).2.2.1 x a).2.2.1, u4⟩
  obtain ⟨_, _, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨W, hW⟩ : ∃ W, W = X + Z + 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = W ^ continuousGtFderiv := ⟨_, rfl⟩
  rw [← hW] at hk
  have IsOpenConvexCondition : 2 ≤ W := by omega
  have T1 : 1 ≤ T := hT ▸ Nat.one_le_pow _ _ (by omega)
  have K1 : 1 ≤ K := hK ▸ Nat.one_le_iff_ne_zero.2 (by positivity)
  have CutOutInWeightContainsSpecial : c₀ * c₂ * 2 ≤ K ∧ c₂ ≤ K ∧ c₀ ≤ K := by
    have e : 1 ≤ 2 ^ c₂ := Nat.one_le_two_pow
    refine ⟨?_, ?_, ?_⟩ <;> rw [hK]
    · calc c₀ * c₂ * 2 ≤ 2 * (1 + c₀) * c₂ * 1 := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ e
    · calc c₂ ≤ 2 * (1 + c₀) * c₂ * 1 := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ e
    · calc c₀ ≤ 2 * (1 + c₀) * 1 * 1 := by omega
        _ ≤ 2 * (1 + c₀) * c₂ * 1 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p2)
        _ ≤ _ := Nat.mul_le_mul_left _ e
  have existsSingle : K ≤ A := hA ▸ le_trans (Nat.le_mul_of_pos_left K (by norm_num : 0 < 16 * 32 ^ 3))
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (by positivity) p2) 4))
  have powEqMul : A * T ^ 4 ≤ k := calc
    A * T ^ 4 ≤ W ^ A * W ^ (4 * continuousGtFderiv) := Nat.mul_le_mul ((Nat.lt_two_pow_self (n := A)).le.trans (Nat.pow_le_pow_left IsOpenConvexCondition A))
        (by rw [hT, ← pow_mul, mul_comm])
    _ ≤ W ^ A * W ^ (4 * continuousGtFderiv) * W ^ K := Nat.le_mul_of_pos_right _ (by positivity)
    _ = W ^ (4 * continuousGtFderiv + A + K) := by rw [pow_add, pow_add]; ring
    _ ≤ k := hk
  have hPowEqLeMulOfPosRight_2 : A ≤ A * T ^ 4 := Nat.le_mul_of_pos_right _ (by positivity)
  have hSummableOfSumLe : c₂ ≤ k := by omega
  have hMulIdentity_151 : c₀ * c₂ * 2 ≤ k := by omega
  have hSummableOfSumLe_2 : c₀ ≤ k := by omega
  have k1Impl : 1 ≤ k := by omega
  have traceEqMul_2 : 4 * T ≤ k := by
    have : 4 * T ≤ A * T ^ 4 := by
      have : T ≤ T ^ 4 := Nat.le_self_pow (by norm_num) T
      have : 4 ≤ A := by
        have : 4 ≤ 16 * 32 ^ 3 * K := by nlinarith
        exact this.trans (hA ▸ Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (by positivity) p2) 4))
      nlinarith
    omega
  obtain ⟨subringInProof_7, hTr⟩ : ∃ subringInProof_7 : ℝ, subringInProof_7 = ((X : ℝ) + Z + 2) ^ continuousGtFderiv := ⟨_, rfl⟩
  have hSubringIdentity_23 : (T : ℝ) = subringInProof_7 := by rw [hTr, hT, hW]; push_cast; ring
  have TotalDegreeValuationSubringCondition : 0 < subringInProof_7 := hSubringIdentity_23 ▸ (by exact_mod_cast T1 : (0 : ℝ) < T)
  have hSubringIdentity_22 : 1 ≤ subringInProof_7 := hSubringIdentity_23 ▸ (by exact_mod_cast T1 : (1 : ℝ) ≤ T)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = subringInProof_7⁻¹ := ⟨_, rfl⟩
  have d0 : 0 < δ := hδ ▸ inv_pos.2 TotalDegreeValuationSubringCondition
  have d1 : δ ≤ 1 := hδ ▸ inv_le_one_of_one_le₀ hSubringIdentity_22
  have algebraMapIdentity_137 : (1 : ℝ) ≤ k := by exact_mod_cast k1Impl
  have detBound : 1 ≤ (k : ℝ) * δ := by
    have : subringInProof_7 ≤ k := hSubringIdentity_23 ▸ (by exact_mod_cast (show T ≤ k by omega) : (T : ℝ) ≤ k)
    rw [hδ, ← div_eq_mul_inv, le_div_iff₀ TotalDegreeValuationSubringCondition, one_mul]; exact this
  have fac : (1 + 1 / (k * δ)) ^ c₂ ≤ (2 : ℝ) ^ c₂ :=
    pow_le_pow_left₀ (by positivity) (by linarith [div_le_one_of_le₀ detBound (by positivity)]) _
  have fromBlocksEqZero : ∀ γ : memPts D.n, γ ∈ D.subMembership 3 → γ ≠ 1 → δ ≤ derivLogDeriv D y (arithmeticAction γ y) := fun γ m ne => by
    have := ((morSubalgebraEndGt D X hn hs hX 3 Z y polynomialMvPolynomial).2 γ m ne (dvd_refl 3)).1
    rw [← hTr] at this
    refine le_of_mul_le_mul_left ?_ TotalDegreeValuationSubringCondition
    rw [hδ, mul_inv_cancel₀ TotalDegreeValuationSubringCondition.ne']
    exact this
  have valueEqZero_146 : ∀ γ γ' : D.subMembership 3, γ ≠ γ' → δ ≤ derivLogDeriv D (arithmeticAction γ.1⁻¹ y) (arithmeticAction γ'.1⁻¹ y) := fun γ γ' ne => by
    rw [← arithmeticActionIdentity_108 cn (subgroupEquiv_2 γ.2), ← arithmeticActionIdentity, ← arithmeticActionIdentity, mul_inv_cancel, arithmeticActionEqEval]
    exact fromBlocksEqZero _ (mul_mem γ.2 (inv_mem γ'.2)) fun e => ne (Subtype.ext (mul_inv_eq_one.1 e))
  have submoduleInProof_26 : ∀ (R : ℝ) (k' : ℕ) (s : Finset (D.subMembership 3)) (x : MatrixMvPolynomialCondition D.n ℝ), x ∈ D.X → 0 ≤ R → c₂ ≤ k' →
      (∀ γ ∈ s, R ≤ derivLogDeriv D x (arithmeticAction γ.1⁻¹ y)) →
      ∑ γ ∈ s, √(matrixZMod D x (arithmeticAction γ.1⁻¹ y) ^ k') ≤ c₂ * (1 + 1 / (k' * δ)) ^ c₂ / (1 + R / c₂) ^ (k' / 4) :=
    fun R k' s x hx tendstoGtAtTop toSubringInProof signIdentity => ta D hn (D.subMembership 3) (fun γ => arithmeticAction γ.1⁻¹ y) δ R k' s x hx d0 d1 tendstoGtAtTop toSubringInProof
      (fun γ => ⟨arithmeticActionMembership (subgroupEquiv_2 (inv_mem γ.2)) hy, fun γ' ne => valueEqZero_146 γ γ' ne⟩) signIdentity
  have c1 : (1 : ℝ) ≤ c₀ := Nat.one_le_cast.2 p0
  have lb : ∀ x ∈ D.X, ‖ℓ (D.co y x)‖ ≤ c₀ := fun x hx => by
    obtain ⟨-, -, -, -, -, h6Impl, -⟩ := nu D hn x hx y hy
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((hl _).trans (h6Impl.trans ?_))
    calc (c₀ : ℝ) * min 1 (derivLogDeriv D y x) ≤ c₀ * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ ≤ (c₀ : ℝ) ^ 2 := by nlinarith
  let ψ : MatrixMvPolynomialCondition D.n ℝ → ℂ := fun x => b + ℓ (D.co y x)
  have hNormLeB : ∀ x ∈ D.X, ‖ψ x‖ ≤ 1 + c₀ := fun x hx => (norm_add_le _ _).trans (add_le_add hb (lb x hx))
  have hψ : ψ ∈ D.castGtDet := ⟨((normLeR D y hy).1 ψ).2 ⟨fun v => b + ℓ v,
    (differentiableOn_const b).add ℓ.differentiable.differentiableOn, fun x _ => rfl⟩,
    1 + c₀, 0, fun x hx => by rw [pow_zero, mul_one]; exact hNormLeB x hx⟩
  have smImpl : Summable fun γ : D.subMembership 3 => √(matrixZMod D D.y₀ (arithmeticAction γ.1⁻¹ y) ^ (c₂ * 2)) :=
    summable_of_sum_le (fun _ => Real.sqrt_nonneg _) fun s =>
      submoduleInProof_26 0 (c₂ * 2) s _ mvPolynomialEqSum le_rfl (by omega) fun _ _ => valueNonneg_203 mvPolynomialEqSum
  have mvPolynomialInProof_10 : ∀ x ∈ D.X, 0 < √(cardEqT D x ^ k) := fun x hx => Real.sqrt_pos.2 (pow_pos (g x hx).1 _)
  have matrixInProof_26 : ∀ x ∈ D.X, ∀ γ : D.subMembership 3, ‖ψ (arithmeticAction γ.1 x) * castGtSubMembership k y γ.1 x‖ * √(cardEqT D x ^ k) ≤
      (1 + c₀) * √(matrixZMod D x (arithmeticAction γ.1⁻¹ y) ^ k) := fun x hx γ => by
    rw [norm_mul, mul_assoc, (castGtNeMatrixZMod cn normLeR γ.2 hx hy).2]
    exact mul_le_mul_of_nonneg_right (hNormLeB _ (arithmeticActionMembership (subgroupEquiv_2 γ.2) hx)) (Real.sqrt_nonneg _)
  have mvPolynomialBound_2 : ∀ x ∈ D.X, Summable fun γ : D.subMembership 3 => ψ (arithmeticAction γ.1 x) * castGtSubMembership k y γ.1 x := fun x hx =>
    Summable.of_norm_bounded (((summable_of_sum_le (fun _ => Real.sqrt_nonneg _) fun s =>
      submoduleInProof_26 0 k s x hx le_rfl hSummableOfSumLe fun _ _ => valueNonneg_203 hx).mul_left (1 + (c₀ : ℝ))).div_const (√(cardEqT D x ^ k)))
      fun γ => (le_div_iff₀ (mvPolynomialInProof_10 x hx)).2 (matrixInProof_26 x hx γ)
  refine ⟨fun x => ∑' γ : D.subMembership 3, ψ (arithmeticAction γ.1 x) * castGtSubMembership k y γ.1 x,
    arithmeticActionGt_5 cn normLeR addBound_2 N p0 le_rfl hy (e := c₂) hMulIdentity_151 smImpl hψ hNormLeB, fun x hx => ?_, fun x hc => ?_⟩
  · have hs := (mvPolynomialBound_2 x hx).hasSum.mul_right (√(cardEqT D x ^ k) : ℂ)
    have := normLeB_9 hs fun s => (Finset.sum_le_sum fun γ _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact matrixInProof_26 x hx γ).trans
      ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left
        (submoduleInProof_26 0 k s x hx le_rfl hSummableOfSumLe fun _ _ => valueNonneg_203 hx) (by positivity)))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at this
    refine this.trans ?_
    rw [zero_div, add_zero, one_pow, div_one]
    have : ((1 + c₀) * c₂ * 2 ^ c₂ : ℝ) ≤ (4 * continuousGtFderiv + A + K : ℕ) := by
      have : (1 + c₀) * c₂ * 2 ^ c₂ ≤ 4 * continuousGtFderiv + A + K := by rw [hK]; nlinarith [Nat.one_le_two_pow (n := c₂)]
      exact_mod_cast this
    calc (1 + c₀) * (c₂ * (1 + 1 / (k * δ)) ^ c₂) ≤ (1 + c₀) * (c₂ * 2 ^ c₂ : ℝ) := by gcongr
      _ ≤ _ := by linarith
  · obtain ⟨hx, hd⟩ := hc
    have hPowEqTransLe : derivLogDeriv D y x ≤ 1 / k ^ 2 := subIdentity_134.trans_le (hd.trans_eq (by rw [div_pow, one_pow]))
    have kkImpl : (1 : ℝ) / k ^ 2 ≤ δ / 4 := by
      have k4 : 4 * subringInProof_7 ≤ (k : ℝ) := by rw [← hSubringIdentity_23]; exact_mod_cast traceEqMul_2
      rw [hδ, show subringInProof_7⁻¹ / 4 = 1 / (4 * subringInProof_7) by field_simp]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hSummableOfSumLe_3 : derivLogDeriv D y x ≤ 1 := hPowEqTransLe.trans (kkImpl.trans (by linarith))
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = δ / 2 ^ (c₀ + 2) := ⟨_, rfl⟩
    have intermediateFieldFrame : 0 ≤ R := hR ▸ by positivity
    have signIdentity : ∀ γ : D.subMembership 3, γ ≠ 1 → R ≤ derivLogDeriv D x (arithmeticAction γ.1⁻¹ y) := fun γ ne => by
      have a := fromBlocksEqZero _ (inv_mem γ.2) fun e => ne (Subtype.ext (inv_eq_one.1 e))
      have t : derivLogDeriv D y (arithmeticAction γ.1⁻¹ y) ≤ 2 * derivLogDeriv D y x + 2 * (2 ^ c₀ * derivLogDeriv D x (arithmeticAction γ.1⁻¹ y)) := N.submoduleMemSupRightMem hy hx hSummableOfSumLe_3
      have p : (2 : ℝ) ^ (c₀ + 2) = 2 ^ c₀ * 4 := by rw [pow_add]; norm_num
      rw [hR, p, div_le_iff₀ (by positivity)]
      linarith
    obtain ⟨G, hG⟩ : ∃ G : ℂ, G = D.castGt (kroneckerMapEqTrace D y) x ^ k / (√(cardEqT D y ^ k) : ℂ) := ⟨_, rfl⟩
    have J0Impl := ((normLeR D y hy).2.2.1 x hx).2.1
    have s0 : (√(cardEqT D y ^ k) : ℂ) ≠ 0 := ofReal_ne_zero.2 (mvPolynomialInProof_10 y hy).ne'
    have h1 : castGtSubMembership k y 1 x * G = 1 := by
      rw [hG, castGtSubMembership, show adjoinEqA D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, mul_one]
      field_simp
    have genIdentity : ‖G‖ * √(matrixZMod D x y ^ k) = √(cardEqT D x ^ k) := by
      have t1 := (castGtNeMatrixZMod (k := k) cn normLeR (one_mem (D.subMembership 3)) hx hy).2
      rw [inv_one, AutomorphicForms.P.arithmeticActionEqEval] at t1
      rw [← t1, ← mul_assoc, mul_comm ‖G‖, ← norm_mul, h1, norm_one, one_mul]
    have rk : 1 / 3 ≤ matrixZMod D x y ^ k := by
      have e := (N x hx y hy).2.2.1
      have q1Impl : 0 ≤ derivLogDeriv D y x := valueNonneg_203 hy
      have q2Impl : (1 + derivLogDeriv D y x) ^ (c₀ * k) ≤ (1 + 1 / (k : ℝ) ^ 2) ^ (c₀ * k) :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      have q3Impl : ((c₀ * k : ℕ) : ℝ) * (1 / (k : ℝ) ^ 2) ≤ 1 := by
        rw [Nat.cast_mul, mul_one_div, div_le_one (by positivity), sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSummableOfSumLe_2) (by positivity)
      have e1 : (1 + derivLogDeriv D y x) ^ (c₀ * k) ≤ 3 := q2Impl.trans (powBoundInProof_862 (by positivity) q3Impl)
      have tendstoGtAtTop : 0 ≤ matrixZMod D x y ^ k := pow_nonneg (N x hx y hy).1.le k
      have e2 : (1 : ℝ) ≤ matrixZMod D x y ^ k * (1 + derivLogDeriv D y x) ^ (c₀ * k) := by
        have := one_le_pow₀ (n := k) e
        rwa [mul_pow, ← pow_mul] at this
      have e3Impl : matrixZMod D x y ^ k * (1 + derivLogDeriv D y x) ^ (c₀ * k) ≤ matrixZMod D x y ^ k * 3 := mul_le_mul_of_nonneg_left e1 tendstoGtAtTop
      linarith
    have sr : 1 / 2 ≤ √(matrixZMod D x y ^ k) := Real.le_sqrt_of_sq_le (by linarith)
    have tγ : ∀ γ : D.subMembership 3, ‖ψ (arithmeticAction γ.1 x) * castGtSubMembership k y γ.1 x * G‖ ≤ 2 * (1 + c₀) * √(matrixZMod D x (arithmeticAction γ.1⁻¹ y) ^ k) :=
      fun γ => by
      rw [norm_mul]
      exact mulBoundInProof_188 (norm_nonneg _) (norm_nonneg _) sr (by rw [genIdentity]; exact matrixInProof_26 x hx γ)
    have h := (mvPolynomialBound_2 x hx).hasSum.mul_right G
    have t1 : ψ (arithmeticAction (1 : D.subMembership 3).1 x) * castGtSubMembership k y (1 : D.subMembership 3).1 x * G = ψ x := by
      rw [OneMemClass.coe_one, arithmeticActionEqEval, mul_assoc, h1, mul_one]
    have key := normLeB_9 (B := 2 * (1 + c₀) * (c₂ * 2 ^ c₂ / (1 + R / c₂) ^ (k / 4))) (hasSum_ite_sub_hasSum h 1) fun s => by
      rw [← Finset.sum_erase (a := (1 : D.subMembership 3)) _ (by simp),
        Finset.sum_congr rfl fun q m => congrArg norm (if_neg (Finset.ne_of_mem_erase m))]
      refine (Finset.sum_le_sum fun γ _ => tγ γ).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((submoduleInProof_26 R k (s.erase 1) x hx intermediateFieldFrame hSummableOfSumLe fun γ m => signIdentity γ (Finset.ne_of_mem_erase m)).trans ?_)
        (by positivity)
      gcongr
    rw [t1] at key
    rw [sub_sub, mul_div_assoc, ← hG]
    refine key.trans ?_
    obtain ⟨V, hV⟩ : ∃ V : ℕ, V = T * 2 ^ (c₀ + 2) * c₂ := ⟨_, rfl⟩
    have Vleft : 1 ≤ V := hV ▸ Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) p2.ne')
    have ar := powBoundInProof_617 K V k K1 Vleft (le_of_eq_of_le (by rw [hA, hV]; ring) powEqMul)
    have hSubringIdentity_27 : R / c₂ = 1 / (V : ℝ) := by rw [hR, hδ, hV]; exact subringEqPow_4 subringInProof_7 T c₀ c₂ hSubringIdentity_23 TotalDegreeValuationSubringCondition p2
    have mvPolynomialInProof_23 : (K : ℝ) = 2 * (1 + c₀) * c₂ * 2 ^ c₂ := by rw [hK]; push_cast; ring
    exact powBoundInProof_601 K V k c₀ c₂ R hSubringIdentity_27 mvPolynomialInProof_23 ar k1Impl
end PureShimura.InvariantKernel

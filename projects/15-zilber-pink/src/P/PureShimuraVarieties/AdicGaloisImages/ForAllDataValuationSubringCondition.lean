import Mathlib
import P.SpecialClosureComplexity.Eigenspaces.GeneralPosition
import P.PureShimuraVarieties.AdicGaloisImages.NormMulLeProperSpace
import P.PureShimuraVarieties.AdicGaloisImages.NoncommRingTwoSmul
set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialClosureComplexity
open Matrix Filter Topology IsUltrametricDist
open PureShimura.E (subringInProof_13)

section Exp
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
open PureShimura.E.IsRegularIsAdicCompleteCondition

abbrev sumAddTsumNatAdd (l : ℕ) [Fact l.Prime] : ℝ := ‖(l : ℚ_[l])‖

theorem valuePos_161 : 0 < sumAddTsumNatAdd l := tendstoGtAtTop
theorem oneStrictBound_20 : sumAddTsumNatAdd l < 1 := residueIffSub

theorem powLeFactorial_9 (k : ℕ) : sumAddTsumNatAdd l ^ k ≤ ‖((k.factorial : ℕ) : ℚ_[l])‖ := by
  by_contra h
  push_neg at h
  have e : sumAddTsumNatAdd l = (l : ℝ)⁻¹ := Padic.norm_p
  have hρ : sumAddTsumNatAdd l ^ k = (l : ℝ) ^ (-(k : ℤ)) := by rw [e, _root_.zpow_neg, zpow_natCast, inv_pow]
  have h' : ‖((k.factorial : ℤ) : ℚ_[l])‖ < (l : ℝ) ^ (-(k : ℤ)) := by rw [← hρ]; exact_mod_cast h
  have h2 := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one _ _).1 h'
  have h3 : ‖((k.factorial : ℤ) : ℚ_[l])‖ ≤ (l : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
    convert h2 using 2; push_cast; ring
  have h4 := (Padic.norm_int_le_pow_iff_dvd _ _).1 h3
  have h5 : l ^ (k + 1) ∣ k.factorial := by exact_mod_cast h4
  have h6Impl := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero k)).1 h5
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at h6Impl
  · have := padicValNat_factorial_lt_of_ne_zero (p := l) hk.ne'
    omega

def factorialInProof_165 (A : FlipCondition n ℚ_[l]) (k : ℕ) : FlipCondition n ℚ_[l] := ((k.factorial : ℚ_[l]))⁻¹ • A ^ k
def factorialInProof_137 (A : FlipCondition n ℚ_[l]) : FlipCondition n ℚ_[l] := ∑' k, factorialInProof_165 A k

theorem normLeOneInProof_16 : ‖(1 : FlipCondition n ℚ_[l])‖ ≤ 1 :=
  (normLeHouse zero_le_one).2 fun i j => by
    rw [Matrix.one_apply]; split_ifs <;> simp

theorem normBoundInProof_221 (A : FlipCondition n ℚ_[l]) (k : ℕ) : ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, pow_zero]; exact normLeOneInProof_16
  · exact norm_pow_le' A hk

theorem factorialLeNorm_3 (A : FlipCondition n ℚ_[l]) (k : ℕ) : ‖factorialInProof_165 A k‖ ≤ (sumAddTsumNatAdd l)⁻¹ ^ k * ‖A‖ ^ k := by
  unfold factorialInProof_165
  rw [norm_smul, norm_inv]
  refine mul_le_mul ?_ (normBoundInProof_221 A k) (norm_nonneg _) (by positivity)
  rw [inv_pow]
  exact inv_anti₀ (pow_pos valuePos_161 k) (powLeFactorial_9 k)

theorem factorialLePow_39 {A : FlipCondition n ℚ_[l]} (h : ‖A‖ ≤ sumAddTsumNatAdd l ^ 2) (k : ℕ) : ‖factorialInProof_165 A k‖ ≤ sumAddTsumNatAdd l ^ k := by
  refine (factorialLeNorm_3 A k).trans ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  rw [inv_mul_le_iff₀ valuePos_161, ← sq]
  exact h

theorem summableGtFactorial {A : FlipCondition n ℚ_[l]} (h : ‖A‖ ≤ sumAddTsumNatAdd l ^ 2) : Summable fun k => ‖factorialInProof_165 A k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (factorialLePow_39 h) (summable_geometric_of_lt_one valuePos_161.le oneStrictBound_20)

theorem summableFactorial {A : FlipCondition n ℚ_[l]} (h : ‖A‖ ≤ sumAddTsumNatAdd l ^ 2) : Summable (factorialInProof_165 A) := (summableGtFactorial h).of_norm

theorem sumLeC_9 {f : ℕ → FlipCondition n ℚ_[l]} (hf : Summable f) {C : ℝ} (hC : 0 ≤ C) (h : ∀ k, ‖f k‖ ≤ C) :
    ‖∑' k, f k‖ ≤ C :=
  le_of_tendsto' (hf.hasSum.tendsto_sum_nat).norm fun _ =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun k _ => h k

theorem factorialEqOne_9 (A : FlipCondition n ℚ_[l]) : factorialInProof_165 A 0 = 1 := by simp [factorialInProof_165]
theorem factorialEqA_3 (A : FlipCondition n ℚ_[l]) : factorialInProof_165 A 1 = A := by simp [factorialInProof_165]

theorem factorialLeOne_2 {A : FlipCondition n ℚ_[l]} (h : ‖A‖ ≤ sumAddTsumNatAdd l ^ 2) : ‖factorialInProof_137 A‖ ≤ 1 :=
  sumLeC_9 (summableFactorial h) zero_le_one fun k => (factorialLePow_39 h k).trans (pow_le_one₀ valuePos_161.le oneStrictBound_20.le)

theorem factorialLeNorm_2 {A : FlipCondition n ℚ_[l]} (h : ‖A‖ ≤ sumAddTsumNatAdd l ^ 2) :
    ‖factorialInProof_137 A - 1 - A‖ ≤ (sumAddTsumNatAdd l)⁻¹ ^ 2 * ‖A‖ ^ 2 := by
  have s := summableFactorial h
  have e : factorialInProof_137 A - 1 - A = ∑' k, factorialInProof_165 A (k + 2) := by
    rw [factorialInProof_137, ← s.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one, factorialEqOne_9, factorialEqA_3]
    abel
  rw [e]
  have h1 : (sumAddTsumNatAdd l)⁻¹ * ‖A‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ valuePos_161, mul_one]
    exact h.trans (pow_le_of_le_one valuePos_161.le oneStrictBound_20.le two_ne_zero)
  refine sumLeC_9 ((summable_nat_add_iff 2).2 s) (by positivity) fun k => (factorialLeNorm_3 A (k + 2)).trans ?_
  calc (sumAddTsumNatAdd l)⁻¹ ^ (k + 2) * ‖A‖ ^ (k + 2) = ((sumAddTsumNatAdd l)⁻¹ * ‖A‖) ^ k * ((sumAddTsumNatAdd l)⁻¹ ^ 2 * ‖A‖ ^ 2) := by ring
    _ ≤ 1 * ((sumAddTsumNatAdd l)⁻¹ ^ 2 * ‖A‖ ^ 2) := by gcongr; exact pow_le_one₀ (by positivity) h1
    _ = _ := one_mul _

theorem factorialIdentity_35 (p q : ℕ) : (((p + q).factorial : ℚ_[l]))⁻¹ * ((p + q).choose p : ℚ_[l]) =
    ((p.factorial : ℚ_[l]))⁻¹ * ((q.factorial : ℚ_[l]))⁻¹ := by
  have e : ((p + q).choose p : ℚ_[l]) * p.factorial * q.factorial = (p + q).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p q)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  have h1 : (p.factorial : ℚ_[l]) ≠ 0 := by exact_mod_cast p.factorial_ne_zero
  have h2 : (q.factorial : ℚ_[l]) ≠ 0 := by exact_mod_cast q.factorial_ne_zero
  have h3 : ((p + q).choose p : ℚ_[l]) ≠ 0 := by exact_mod_cast (Nat.choose_pos (Nat.le_add_right p q)).ne'
  rw [← e]; field_simp

theorem hasAntidiagonalEqFactorial {A B : FlipCondition n ℚ_[l]} (c : Commute A B) (k : ℕ) :
    ∑ natDegreeEqEval ∈ Finset.HasAntidiagonal.antidiagonal k, factorialInProof_165 A natDegreeEqEval.1 * factorialInProof_165 B natDegreeEqEval.2 = factorialInProof_165 (A + B) k := by
  show _ = ((k.factorial : ℚ_[l]))⁻¹ • (A + B) ^ k
  rw [c.add_pow', Finset.smul_sum]
  refine Finset.sum_congr rfl fun natDegreeEqEval hpq => ?_
  obtain ⟨p, q⟩ := natDegreeEqEval
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
  simp only at hpq ⊢
  subst hpq
  simp only [factorialInProof_165]
  rw [smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul, factorialIdentity_35]

theorem factorialIdentity_23 {A B : FlipCondition n ℚ_[l]} (hA : ‖A‖ ≤ sumAddTsumNatAdd l ^ 2) (hB : ‖B‖ ≤ sumAddTsumNatAdd l ^ 2) (c : Commute A B) :
    factorialInProof_137 A * factorialInProof_137 B = factorialInProof_137 (A + B) := by
  show (∑' k, factorialInProof_165 A k) * (∑' k, factorialInProof_165 B k) = ∑' k, factorialInProof_165 (A + B) k
  exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summableGtFactorial hA) (summableGtFactorial hB)).trans
    (tsum_congr (hasAntidiagonalEqFactorial c))

theorem factorialEqOne_5 : factorialInProof_137 (0 : FlipCondition n ℚ_[l]) = 1 := by
  rw [factorialInProof_137, tsum_eq_single 0 fun k hk => by simp [factorialInProof_165, zero_pow hk], factorialEqOne_9]

theorem factorialEqOne_7 {A : FlipCondition n ℚ_[l]} (h : ‖A‖ ≤ sumAddTsumNatAdd l ^ 2) : factorialInProof_137 A * factorialInProof_137 (-A) = 1 := by
  rw [factorialIdentity_23 h (by rwa [norm_neg]) (Commute.refl A).neg_right, add_neg_cancel, factorialEqOne_5]

def toFunMapAdd_22 (L : LieLattice n) : MatrixMvPolynomialCondition n ℚ_[l] →ₗ[ℚ_[l]] FlipCondition n ℚ_[l] where
  toFun := ad L ℚ_[l]
  map_add' x y := by simp [ad, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [ad, Finset.smul_sum, smul_smul]

def toFunMapAdd_7 (x : MatrixMvPolynomialCondition n ℚ_[l]) : FlipCondition n ℚ_[l] →ₗ[ℚ_[l]] MatrixMvPolynomialCondition n ℚ_[l] where
  toFun M := M *ᵥ x
  map_add' M N := add_mulVec M N x
  map_smul' c M := smul_mulVec c M x

theorem normBoundInProof_103 (M : FlipCondition n ℚ_[l]) (v : MatrixMvPolynomialCondition n ℚ_[l]) : ‖M *ᵥ v‖ ≤ ‖M‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  rw [norm_mul]
  exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm M) (norm_le_pi_norm v j) (norm_nonneg _) (norm_nonneg _)

theorem normBoundInProof_93 (L : LieLattice n) (v : MatrixMvPolynomialCondition n ℚ_[l]) : ‖ad L ℚ_[l] v‖ ≤ ‖v‖ := by
  rw [ad]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  have hC : ‖(L.c i).map (Int.cast : ℤ → ℚ_[l])‖ ≤ 1 :=
    (normLeHouse zero_le_one).2 fun a b => by simpa using Padic.norm_int_le_one (p := l) (L.c i a b)
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hC).trans (norm_le_pi_norm v i)

theorem powEqHasAntidiagonal_3 (L : LieLattice n) {D : FlipCondition n ℚ_[l]}
    (hD : ∀ x, D * ad L ℚ_[l] x - ad L ℚ_[l] x * D = ad L ℚ_[l] (D *ᵥ x)) (x : MatrixMvPolynomialCondition n ℚ_[l]) (k : ℕ) :
    D ^ k * ad L ℚ_[l] x =
      ∑ natDegreeEqEval ∈ Finset.HasAntidiagonal.antidiagonal k, k.choose natDegreeEqEval.1 • (ad L ℚ_[l] (D ^ natDegreeEqEval.1 *ᵥ x) * D ^ natDegreeEqEval.2) := by
  set matrixInProof_25 := LinearMap.mulLeft ℚ_[l] D
  set ratFuncSubmodule := LinearMap.mulRight ℚ_[l] D
  set δ := matrixInProof_25 - ratFuncSubmodule
  have hc : Commute δ ratFuncSubmodule := (LinearMap.commute_mulLeft_right D D).sub_left (Commute.refl ratFuncSubmodule)
  have h1 : ∀ M, δ M = D * M - M * D := fun M => rfl
  have hδ : ∀ p y, (δ ^ p) (ad L ℚ_[l] y) = ad L ℚ_[l] (D ^ p *ᵥ y) := by
    intro p
    induction p with
    | zero => intro y; simp
    | succ p ih =>
      intro y
      rw [pow_succ', Module.End.mul_apply, ih, h1, hD, mulVec_mulVec, ← pow_succ']
  have e1 : matrixInProof_25 = δ + ratFuncSubmodule := by simp [δ]
  have e2 : D ^ k * ad L ℚ_[l] x = (matrixInProof_25 ^ k) (ad L ℚ_[l] x) := by rw [LinearMap.pow_mulLeft]; rfl
  rw [e2, e1, hc.add_pow', LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun natDegreeEqEval _ => ?_
  rw [LinearMap.smul_apply, (hc.pow_pow natDegreeEqEval.1 natDegreeEqEval.2).eq, Module.End.mul_apply, hδ, LinearMap.pow_mulRight]
  rfl

theorem factorialIdentity_36 (L : LieLattice n) {D : FlipCondition n ℚ_[l]} (h : ‖D‖ ≤ sumAddTsumNatAdd l ^ 2)
    (hD : ∀ x, D * ad L ℚ_[l] x - ad L ℚ_[l] x * D = ad L ℚ_[l] (D *ᵥ x)) (x : MatrixMvPolynomialCondition n ℚ_[l]) :
    factorialInProof_137 D * ad L ℚ_[l] x = ad L ℚ_[l] (factorialInProof_137 D *ᵥ x) * factorialInProof_137 D := by
  let ψ : FlipCondition n ℚ_[l] →ₗ[ℚ_[l]] FlipCondition n ℚ_[l] := (toFunMapAdd_22 L).comp (toFunMapAdd_7 x)
  let hPowerSeriesEqCoeff := LinearMap.toContinuousLinearMap ψ
  have hs := summableFactorial h
  have hf : Summable fun p => ‖ψ (factorialInProof_165 D p)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun p => (normBoundInProof_93 L _).trans (normBoundInProof_103 _ _)) ((summableGtFactorial h).mul_right ‖x‖)
  calc factorialInProof_137 D * ad L ℚ_[l] x = ∑' k, factorialInProof_165 D k * ad L ℚ_[l] x := (hs.tsum_mul_right _).symm
    _ = ∑' k, ∑ natDegreeEqEval ∈ Finset.HasAntidiagonal.antidiagonal k, ψ (factorialInProof_165 D natDegreeEqEval.1) * factorialInProof_165 D natDegreeEqEval.2 := tsum_congr fun k => by
      rw [factorialInProof_165, smul_mul_assoc, powEqHasAntidiagonal_3 L hD x k, Finset.smul_sum]
      refine Finset.sum_congr rfl fun natDegreeEqEval hpq => ?_
      obtain ⟨p, q⟩ := natDegreeEqEval
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
      simp only at hpq ⊢
      subst hpq
      rw [factorialInProof_165, factorialInProof_165, map_smul, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul, factorialIdentity_35]
      rfl
    _ = (∑' p, ψ (factorialInProof_165 D p)) * ∑' q, factorialInProof_165 D q :=
      (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf (summableGtFactorial h)).symm
    _ = ψ (factorialInProof_137 D) * factorialInProof_137 D := by
      rw [factorialInProof_137]
      congr 1
      exact (hPowerSeriesEqCoeff.map_tsum hs).symm
    _ = _ := rfl

theorem lieFactorial (L : LieLattice n) {D : FlipCondition n ℚ_[l]} (h : ‖D‖ ≤ sumAddTsumNatAdd l ^ 2)
    (hD : ∀ x, D * ad L ℚ_[l] x - ad L ℚ_[l] x * D = ad L ℚ_[l] (D *ᵥ x)) : PureShimura.Lie.IsUnitCondition L (factorialInProof_137 D) := by
  have h' : ‖-D‖ ≤ sumAddTsumNatAdd l ^ 2 := by rwa [norm_neg]
  have i2Impl := factorialEqOne_7 h'
  rw [neg_neg] at i2Impl
  exact ⟨⟨⟨factorialInProof_137 D, factorialInProof_137 (-D), factorialEqOne_7 h, i2Impl⟩, rfl⟩, factorialIdentity_36 L h hD⟩

theorem mulIdentity_1387 (L : LieLattice n) (c : ℚ_[l]) (y x : MatrixMvPolynomialCondition n ℚ_[l]) :
    (c • ad L ℚ_[l] y) * ad L ℚ_[l] x - ad L ℚ_[l] x * (c • ad L ℚ_[l] y) =
      ad L ℚ_[l] ((c • ad L ℚ_[l] y) *ᵥ x) := by
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mulVec, PureShimura.L.matrixMapSmulEq, PureShimura.L.mulIdentity_3]

theorem adjugateMatrixEqFactorial (L : LieLattice n) {X : FlipCondition n ℚ_[l]} (h : ‖X‖ ≤ sumAddTsumNatAdd l ^ 2)
    (hD : ∀ x, X * ad L ℚ_[l] x - ad L ℚ_[l] x * X = ad L ℚ_[l] (X *ᵥ x)) :
    adjugateMatrix L (factorialInProof_137 X) ∧ (factorialInProof_137 X)⁻¹ = factorialInProof_137 (-X) := by
  have h' : ‖-X‖ ≤ sumAddTsumNatAdd l ^ 2 := by rwa [norm_neg]
  have e : (factorialInProof_137 X)⁻¹ = factorialInProof_137 (-X) := Matrix.inv_eq_right_inv (factorialEqOne_7 h)
  refine ⟨⟨lieFactorial L h hD, (normLeHouse zero_le_one).1 (factorialLeOne_2 h), ?_⟩, e⟩
  rw [e]; exact (normLeHouse zero_le_one).1 (factorialLeOne_2 h')

theorem factorialMemV_2 {A : FlipCondition n ℚ_[l]} (h : ‖A‖ ≤ sumAddTsumNatAdd l ^ 2) (V : Submodule ℚ_[l] (MatrixMvPolynomialCondition n ℚ_[l]))
    (hV : ∀ v ∈ V, A *ᵥ v ∈ V) : ∀ v ∈ V, factorialInProof_137 A *ᵥ v ∈ V := by
  intro v hvImpl
  have hk : ∀ k, factorialInProof_165 A k *ᵥ v ∈ V := fun k => by
    rw [factorialInProof_165, smul_mulVec]
    refine V.smul_mem _ ?_
    induction k with
    | zero => simpa using hvImpl
    | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact hV _ ih
  have hs : HasSum (fun k => factorialInProof_165 A k *ᵥ v) (factorialInProof_137 A *ᵥ v) :=
    (summableFactorial h).hasSum.mapL (LinearMap.toContinuousLinearMap (toFunMapAdd_7 v))
  exact V.closed_of_finiteDimensional.mem_of_tendsto hs.tendsto_sum_nat
    (Eventually.of_forall fun N => V.sum_mem fun k _ => hk k)

theorem commuteFactorial {A T : FlipCondition n ℚ_[l]} (h : ‖A‖ ≤ sumAddTsumNatAdd l ^ 2) (c : Commute A T) : Commute (factorialInProof_137 A) T := by
  have hs := summableFactorial h
  show factorialInProof_137 A * T = T * factorialInProof_137 A
  exact (hs.tsum_mul_right T).symm.trans ((tsum_congr fun k => by
    show factorialInProof_165 A k * T = T * factorialInProof_165 A k
    rw [factorialInProof_165, smul_mul_assoc, mul_smul_comm, (c.pow_left k).eq]).trans (hs.tsum_mul_left T))

theorem powIdentity_308 (m : ℕ) : (l : ℝ) ^ (-(m : ℤ)) = sumAddTsumNatAdd l ^ m := by
  rw [sumAddTsumNatAdd, Padic.norm_p, _root_.zpow_neg, zpow_natCast, inv_pow]

theorem matrixInProof_801 (𝔥 : adjoinFiniteDimensional n ℚ_[l]) (m : ℕ) : matrixInProof_40 𝔥 m (1 : FlipCondition n ℚ_[l]) :=
  fun a ha _ => ⟨a, ha, by rw [one_mulVec, sub_self, norm_zero]; positivity⟩

theorem matrixInProof_606 (𝔥 : adjoinFiniteDimensional n ℚ_[l]) {m : ℕ} {g : FlipCondition n ℚ_[l]} (h : ‖g - 1‖ ≤ sumAddTsumNatAdd l ^ m) : matrixInProof_40 𝔥 m g :=
  fun a ha sumLeMul => ⟨a, ha, by
    rw [powIdentity_308]
    have e : g *ᵥ a - a = (g - 1) *ᵥ a := by rw [sub_mulVec, one_mulVec]
    rw [e]
    exact ((normBoundInProof_103 _ _).trans (mul_le_of_le_one_right (norm_nonneg _) sumLeMul)).trans h⟩

theorem matrixInProof_588 (𝔥 : adjoinFiniteDimensional n ℚ_[l]) (m : ℕ) {g : FlipCondition n ℚ_[l]} (h : ∀ a ∈ 𝔥, g *ᵥ a ∈ 𝔥) : matrixInProof_40 𝔥 m g :=
  fun a ha _ => ⟨g *ᵥ a, h a ha, by rw [sub_self, norm_zero]; positivity⟩

theorem matrixInProof_687 {𝔥 : adjoinFiniteDimensional n ℚ_[l]} {m : ℕ} {u v : FlipCondition n ℚ_[l]} (hu : ‖u‖ ≤ 1) (hvImpl : ‖v‖ ≤ 1)
    (pu : matrixInProof_40 𝔥 m u) (idealSpan : matrixInProof_40 𝔥 m v) : matrixInProof_40 𝔥 m (u * v) := fun a ha sumLeMul => by
  obtain ⟨b, hb, dbImpl⟩ := idealSpan a ha sumLeMul
  have nb : ‖b‖ ≤ 1 := by
    have e : b = v *ᵥ a + -(v *ᵥ a - b) := by abel
    rw [e]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (normBoundInProof_103 _ _).trans (mul_le_one₀ hvImpl (norm_nonneg _) sumLeMul)
    · rw [norm_neg]
      rw [powIdentity_308] at dbImpl
      exact dbImpl.trans (pow_le_one₀ valuePos_161.le oneStrictBound_20.le)
  obtain ⟨b', hb', hDistCommIdentity⟩ := pu b hb nb
  refine ⟨b', hb', ?_⟩
  have e : (u * v) *ᵥ a - b' = u *ᵥ (v *ᵥ a - b) + (u *ᵥ b - b') := by
    rw [← mulVec_mulVec, mulVec_sub]; abel
  rw [e]
  refine (norm_add_le_max _ _).trans (max_le ?_ hDistCommIdentity)
  exact ((normBoundInProof_103 _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hu)).trans dbImpl

theorem normBoundInProof_227 (X X' : FlipCondition n ℚ_[l]) {r : ℝ} (hr : 0 ≤ r) (hX : ‖X‖ ≤ r) (hX' : ‖X'‖ ≤ r) (k : ℕ) :
    ‖X' ^ (k + 1) - X ^ (k + 1)‖ ≤ r ^ k * ‖X' - X‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : X' ^ (k + 1 + 1) - X ^ (k + 1 + 1) =
        X' * (X' ^ (k + 1) - X ^ (k + 1)) + (X' - X) * X ^ (k + 1) := by
      rw [pow_succ' X' (k + 1), pow_succ' X (k + 1), mul_sub, sub_mul]; abel
    rw [e]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (normLeMul_2 _ _).trans ?_
      calc ‖X'‖ * ‖X' ^ (k + 1) - X ^ (k + 1)‖ ≤ r * (r ^ k * ‖X' - X‖) :=
            mul_le_mul hX' ih (norm_nonneg _) hr
        _ = r ^ (k + 1) * ‖X' - X‖ := by ring
    · refine (normLeMul_2 _ _).trans ?_
      calc ‖X' - X‖ * ‖X ^ (k + 1)‖ ≤ ‖X' - X‖ * r ^ (k + 1) :=
            mul_le_mul_of_nonneg_left ((normBoundInProof_221 X _).trans (pow_le_pow_left₀ (norm_nonneg _) hX _)) (norm_nonneg _)
        _ = r ^ (k + 1) * ‖X' - X‖ := by ring

theorem factorialLeNorm_5 {X X' : FlipCondition n ℚ_[l]} {r : ℝ} (hr : r ≤ sumAddTsumNatAdd l ^ 2) (hX : ‖X‖ ≤ r) (hX' : ‖X'‖ ≤ r) :
    ‖factorialInProof_137 X' - factorialInProof_137 X - (X' - X)‖ ≤ (sumAddTsumNatAdd l)⁻¹ ^ 2 * r * ‖X' - X‖ := by
  have tendstoGtAtTop : 0 ≤ r := (norm_nonneg _).trans hX
  have s1 := summableFactorial (hX.trans hr)
  have s2 := summableFactorial (hX'.trans hr)
  have t1 := (summable_nat_add_iff 2).2 s1
  have t2 := (summable_nat_add_iff 2).2 s2
  have e : factorialInProof_137 X' - factorialInProof_137 X - (X' - X) = ∑' k, (factorialInProof_165 X' (k + 2) - factorialInProof_165 X (k + 2)) := by
    rw [Summable.tsum_sub t2 t1]
    have a1 := s1.sum_add_tsum_nat_add 2
    have a2 := s2.sum_add_tsum_nat_add 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, factorialEqOne_9, factorialEqA_3] at a1 a2
    rw [factorialInProof_137, factorialInProof_137, ← a1, ← a2]
    abel
  rw [e]
  have hq : (sumAddTsumNatAdd l)⁻¹ * r ≤ 1 := by
    rw [inv_mul_le_iff₀ valuePos_161, mul_one]
    exact hr.trans (pow_le_of_le_one valuePos_161.le oneStrictBound_20.le two_ne_zero)
  refine sumLeC_9 (t2.sub t1) (by positivity) fun k => ?_
  have e2 : factorialInProof_165 X' (k + 2) - factorialInProof_165 X (k + 2) = (((k + 2).factorial : ℚ_[l]))⁻¹ • (X' ^ (k + 2) - X ^ (k + 2)) := by
    rw [factorialInProof_165, factorialInProof_165, smul_sub]
  rw [e2, norm_smul, norm_inv]
  have f := powLeFactorial_9 (l := l) (k + 2)
  have p := normBoundInProof_227 X X' tendstoGtAtTop hX hX' (k + 1)
  calc ‖(((k + 2).factorial : ℕ) : ℚ_[l])‖⁻¹ * ‖X' ^ (k + 2) - X ^ (k + 2)‖
      ≤ ((sumAddTsumNatAdd l) ^ (k + 2))⁻¹ * (r ^ (k + 1) * ‖X' - X‖) :=
        mul_le_mul (inv_anti₀ (pow_pos valuePos_161 _) f) p (norm_nonneg _) (by positivity)
    _ = ((sumAddTsumNatAdd l)⁻¹ * r) ^ k * ((sumAddTsumNatAdd l)⁻¹ ^ 2 * r * ‖X' - X‖) := by rw [← inv_pow]; ring
    _ ≤ 1 * ((sumAddTsumNatAdd l)⁻¹ ^ 2 * r * ‖X' - X‖) := by gcongr; exact pow_le_one₀ (by positivity) hq
    _ = _ := one_mul _

theorem factorialLeNorm {X X' : FlipCondition n ℚ_[l]} {r : ℝ} (hr : r ≤ sumAddTsumNatAdd l ^ 2) (hX : ‖X‖ ≤ r) (hX' : ‖X'‖ ≤ r) :
    ‖factorialInProof_137 (-X) * factorialInProof_137 X' - 1 - (X' - X)‖ ≤ (sumAddTsumNatAdd l)⁻¹ ^ 2 * r * ‖X' - X‖ := by
  have tendstoGtAtTop : 0 ≤ r := (norm_nonneg _).trans hX
  have h1 : ‖-X‖ ≤ sumAddTsumNatAdd l ^ 2 := by rw [norm_neg]; exact hX.trans hr
  have hinv : factorialInProof_137 (-X) * factorialInProof_137 X = 1 := by
    have := factorialEqOne_7 h1
    rwa [neg_neg] at this
  have e : factorialInProof_137 (-X) * factorialInProof_137 X' - 1 - (X' - X) =
      factorialInProof_137 (-X) * (factorialInProof_137 X' - factorialInProof_137 X - (X' - X)) + (factorialInProof_137 (-X) - 1) * (X' - X) := by
    rw [mul_sub, mul_sub, hinv, sub_mul, one_mul]; abel
  rw [e]
  have q1Impl : (sumAddTsumNatAdd l)⁻¹ ^ 2 * r ≤ 1 := by
    rw [inv_pow, inv_mul_le_iff₀ (pow_pos valuePos_161 2), mul_one]; exact hr
  have n1 : ‖factorialInProof_137 (-X) - 1‖ ≤ r := by
    have h2 := factorialLeNorm_2 h1
    have e2 : factorialInProof_137 (-X) - 1 = (factorialInProof_137 (-X) - 1 - -X) + -X := by abel
    rw [e2]
    refine (norm_add_le_max _ _).trans (max_le (h2.trans ?_) (by rw [norm_neg]; exact hX))
    rw [norm_neg]
    calc (sumAddTsumNatAdd l)⁻¹ ^ 2 * ‖X‖ ^ 2 ≤ (sumAddTsumNatAdd l)⁻¹ ^ 2 * r ^ 2 := by gcongr
      _ = ((sumAddTsumNatAdd l)⁻¹ ^ 2 * r) * r := by ring
      _ ≤ 1 * r := by gcongr
      _ = r := one_mul r
  have one_le : 1 ≤ (sumAddTsumNatAdd l)⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ valuePos_161).2 oneStrictBound_20.le)
  refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (normLeMul_2 _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (factorialLeOne_2 h1)).trans (factorialLeNorm_5 hr hX hX'))
  · refine (normLeMul_2 _ _).trans ?_
    calc ‖factorialInProof_137 (-X) - 1‖ * ‖X' - X‖ ≤ r * ‖X' - X‖ := mul_le_mul_of_nonneg_right n1 (norm_nonneg _)
      _ ≤ (sumAddTsumNatAdd l)⁻¹ ^ 2 * r * ‖X' - X‖ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_left tendstoGtAtTop one_le) (norm_nonneg _)

theorem factorialLeNorm_4 {A : FlipCondition n ℚ_[l]} (h : ‖A‖ ≤ sumAddTsumNatAdd l ^ 2) : ‖factorialInProof_137 A - 1‖ ≤ ‖A‖ := by
  have e : factorialInProof_137 A - 1 = (factorialInProof_137 A - 1 - A) + A := by abel
  rw [e]
  refine (norm_add_le_max _ _).trans (max_le ((factorialLeNorm_2 h).trans ?_) le_rfl)
  have q : (sumAddTsumNatAdd l)⁻¹ ^ 2 * ‖A‖ ≤ 1 := by
    rw [inv_pow, inv_mul_le_iff₀ (pow_pos valuePos_161 2), mul_one]; exact h
  calc (sumAddTsumNatAdd l)⁻¹ ^ 2 * ‖A‖ ^ 2 = ((sumAddTsumNatAdd l)⁻¹ ^ 2 * ‖A‖) * ‖A‖ := by ring
    _ ≤ 1 * ‖A‖ := by gcongr
    _ = ‖A‖ := one_mul _

end Exp

section sumAddTsumNatAdd_2
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
open PureShimura.E.IsRegularIsAdicCompleteCondition

theorem maxPos_13 (L : LieLattice n) (𝔥 : adjoinFiniteDimensional n ℚ_[l]) (C : Submodule ℚ_[l] (MatrixMvPolynomialCondition n ℚ_[l])) (hC : C ⊓ inlEqMvPolynomial L 𝔥 = ⊥) :
    ∃ (S : Finset (MatrixMvPolynomialCondition n ℚ_[l])) (N : ℕ) (K : ℝ), 0 < K ∧ (∀ s ∈ S, s ∈ 𝔥) ∧
      (∀ s ∈ S, ‖(l : ℚ_[l]) ^ N • s‖ ≤ 1) ∧
      ∀ y ∈ C, ∀ (F : FlipCondition n ℚ_[l]) (δ : ℝ), 0 ≤ δ →
        (∀ s ∈ S, ∃ b ∈ 𝔥, ‖(ad L ℚ_[l] y + F) *ᵥ ((l : ℚ_[l]) ^ N • s) - b‖ ≤ δ) →
          ‖y‖ ≤ K * max δ ‖F‖ := by
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian 𝔥
  have submoduleInProof_7 : ∀ s ∈ S, s ∈ 𝔥 := fun s hs => hS ▸ Submodule.subset_span hs
  obtain ⟨N, hN⟩ : ∃ N : ℕ, sumAddTsumNatAdd l ^ N * (∑ s ∈ S, ‖s‖) ≤ 1 := by
    have h0 : 0 ≤ ∑ s ∈ S, ‖s‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by positivity : (0 : ℝ) < ∑ s ∈ S, ‖s‖ + 1)) (oneStrictBound_20 (l := l))
    refine ⟨N, ?_⟩
    calc sumAddTsumNatAdd l ^ N * ∑ s ∈ S, ‖s‖ ≤ (∑ s ∈ S, ‖s‖ + 1)⁻¹ * (∑ s ∈ S, ‖s‖ + 1) := by
          gcongr
          linarith
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have submoduleInProof_106 : ∀ s ∈ S, ‖(l : ℚ_[l]) ^ N • s‖ ≤ 1 := fun s hs => by
    rw [norm_smul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun x : MatrixMvPolynomialCondition n ℚ_[l] => ‖x‖) (fun x _ => norm_nonneg x) hs) (by positivity)).trans hN
  obtain ⟨H', hc⟩ := Submodule.exists_isCompl 𝔥
  let π : MatrixMvPolynomialCondition n ℚ_[l] →ₗ[ℚ_[l]] MatrixMvPolynomialCondition n ℚ_[l] := H'.projection 𝔥 hc.symm
  have hSubmoduleIff_2 : ∀ v, π v = 0 ↔ v ∈ 𝔥 := fun v => Submodule.projection_apply_eq_zero_iff hc.symm
  let linearMapToContinuousLinearMap_6 := LinearMap.toContinuousLinearMap π
  let Φ : C →ₗ[ℚ_[l]] (↥S → MatrixMvPolynomialCondition n ℚ_[l]) :=
    LinearMap.pi fun s : ↥S => π ∘ₗ (toFunMapAdd_7 ((l : ℚ_[l]) ^ N • (s : MatrixMvPolynomialCondition n ℚ_[l]))) ∘ₗ (toFunMapAdd_22 L) ∘ₗ C.subtype
  have hPowIdentity_362 : ∀ (y : C) (s : ↥S), Φ y s = π (ad L ℚ_[l] y *ᵥ ((l : ℚ_[l]) ^ N • (s : MatrixMvPolynomialCondition n ℚ_[l]))) := fun _ _ => rfl
  have hLinearMapEqBot_2 : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    have h1 : ∀ s ∈ S, ad L ℚ_[l] y *ᵥ ((l : ℚ_[l]) ^ N • s) ∈ 𝔥 := fun s hs =>
      (hSubmoduleIff_2 _).1 ((hPowIdentity_362 y ⟨s, hs⟩).symm.trans (congrFun hy ⟨s, hs⟩))
    have h2 : ∀ s ∈ S, ad L ℚ_[l] y *ᵥ s ∈ 𝔥 := fun s hs => by
      have := 𝔥.smul_mem (((l : ℚ_[l]) ^ N)⁻¹) (h1 s hs)
      rwa [mulVec_smul, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ analyticAtInProof), one_smul] at this
    have h3 : Submodule.span ℚ_[l] (S : Set (MatrixMvPolynomialCondition n ℚ_[l])) ≤ 𝔥.comap (ad L ℚ_[l] y).mulVecLin :=
      Submodule.span_le.2 fun s hs => h2 s hs
    rw [hS] at h3
    have h4 : (y : MatrixMvPolynomialCondition n ℚ_[l]) ∈ inlEqMvPolynomial L 𝔥 := by
      simp only [inlEqMvPolynomial, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply]
      intro b hb
      rw [PureShimura.L.mulVecDotProductEq]
      exact 𝔥.neg_mem (h3 hb)
    have h5 : (y : MatrixMvPolynomialCondition n ℚ_[l]) ∈ C ⊓ inlEqMvPolynomial L 𝔥 := ⟨y.2, h4⟩
    rw [hC] at h5
    exact Subtype.ext ((Submodule.mem_bot _).1 h5)
  obtain ⟨K0, hExistsAntilipschitzWith, hK0⟩ := Φ.exists_antilipschitzWith hLinearMapEqBot_2
  refine ⟨S, N, K0 * (2 * ‖linearMapToContinuousLinearMap_6‖) + 1, by positivity, submoduleInProof_7, submoduleInProof_106, fun y hy F δ δ0 hb => ?_⟩
  have hm : 0 ≤ max δ ‖F‖ := le_max_of_le_left δ0
  have hΦ : ‖Φ ⟨y, hy⟩‖ ≤ 2 * ‖linearMapToContinuousLinearMap_6‖ * max δ ‖F‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun s => ?_
    obtain ⟨b, tendstoInProof_16, dbImpl⟩ := hb s s.2
    set w := (l : ℚ_[l]) ^ N • (s : MatrixMvPolynomialCondition n ℚ_[l])
    have e : Φ ⟨y, hy⟩ s = π ((ad L ℚ_[l] y + F) *ᵥ w - b) - π (F *ᵥ w) := by
      rw [map_sub, (hSubmoduleIff_2 b).2 tendstoInProof_16, sub_zero, add_mulVec, map_add, add_sub_cancel_right]
      rfl
    rw [e]
    have n1 : ‖π ((ad L ℚ_[l] y + F) *ᵥ w - b)‖ ≤ ‖linearMapToContinuousLinearMap_6‖ * δ :=
      (linearMapToContinuousLinearMap_6.le_opNorm _).trans (mul_le_mul_of_nonneg_left dbImpl (norm_nonneg _))
    have n2Impl : ‖π (F *ᵥ w)‖ ≤ ‖linearMapToContinuousLinearMap_6‖ * ‖F‖ :=
      (linearMapToContinuousLinearMap_6.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((normBoundInProof_103 _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (submoduleInProof_106 s s.2))) (norm_nonneg _))
    calc _ ≤ ‖linearMapToContinuousLinearMap_6‖ * δ + ‖linearMapToContinuousLinearMap_6‖ * ‖F‖ := (norm_sub_le _ _).trans (add_le_add n1 n2Impl)
      _ ≤ ‖linearMapToContinuousLinearMap_6‖ * max δ ‖F‖ + ‖linearMapToContinuousLinearMap_6‖ * max δ ‖F‖ := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
      _ = 2 * ‖linearMapToContinuousLinearMap_6‖ * max δ ‖F‖ := by ring
  have h1 := hK0.le_mul_dist ⟨y, hy⟩ 0
  rw [dist_zero_right, map_zero, dist_zero_right] at h1
  calc ‖y‖ = ‖(⟨y, hy⟩ : C)‖ := rfl
    _ ≤ K0 * ‖Φ ⟨y, hy⟩‖ := h1
    _ ≤ K0 * (2 * ‖linearMapToContinuousLinearMap_6‖ * max δ ‖F‖) := by gcongr
    _ ≤ (K0 * (2 * ‖linearMapToContinuousLinearMap_6‖) + 1) * max δ ‖F‖ := by nlinarith

end sumAddTsumNatAdd_2

section sumAddTsumNatAdd_3
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
open PureShimura.E.IsRegularIsAdicCompleteCondition

theorem normLeOneInProof_12 (a : ℕ) : ‖((a : ℕ) : ℚ_[l])‖ ≤ 1 := by
  have := Padic.norm_int_le_one (p := l) (a : ℤ)
  rwa [Int.cast_natCast] at this

theorem powLtNorm {m : ℕ} {a b : Fin (l ^ m)} (h : a ≠ b) :
    sumAddTsumNatAdd l ^ m < ‖(((b : ℕ) : ℚ_[l]) - ((a : ℕ) : ℚ_[l]))‖ := by
  by_contra hc
  push_neg at hc
  have e : (((b : ℕ) : ℚ_[l]) - ((a : ℕ) : ℚ_[l])) = ((((b : ℕ) : ℤ) - ((a : ℕ) : ℤ) : ℤ) : ℚ_[l]) := by push_cast; ring
  rw [e, ← powIdentity_308] at hc
  have hd := (Padic.norm_int_le_pow_iff_dvd _ _).1 hc
  have hlt : |(((b : ℕ) : ℤ) - ((a : ℕ) : ℤ))| < ((l : ℤ) ^ m) := by
    have ha : ((a : ℕ) : ℤ) < ((l ^ m : ℕ) : ℤ) := by exact_mod_cast a.isLt
    have hb : ((b : ℕ) : ℤ) < ((l ^ m : ℕ) : ℤ) := by exact_mod_cast b.isLt
    rw [← Nat.cast_pow, abs_lt]
    generalize ((l ^ m : ℕ) : ℤ) = Q at *
    constructor <;> omega
  have h0 := Int.eq_zero_of_abs_lt_dvd hd hlt
  exact h (Fin.ext (by omega))

theorem gIdentity_46 (L : LieLattice n) (𝔥 : adjoinFiniteDimensional n ℚ_[l]) (C : Submodule ℚ_[l] (MatrixMvPolynomialCondition n ℚ_[l])) (hC : C ⊓ inlEqMvPolynomial L 𝔥 = ⊥)
    {r : ℝ} (tendstoGtAtTop : 0 < r) : ∃ c : ℕ, ∀ m, ∃ s : Finset (FlipCondition n ℚ_[l]),
      l ^ (m * Module.finrank ℚ_[l] C) ≤ c * s.card ∧
        ∀ g ∈ s, adjugateMatrix L g ∧ subringInProof_13 r g 1 ∧ ∀ g' ∈ s, matrixInProof_40 𝔥 m (g⁻¹ * g') → g = g' := by
  classical
  obtain ⟨S, N, K, K0, submoduleInProof_7, submoduleInProof_106, hsep⟩ := maxPos_13 L 𝔥 C hC
  set d := Module.finrank ℚ_[l] C
  let boundedDegreeMvPolynomial_6 := Module.finBasis ℚ_[l] C
  let β : (Fin d → ℚ_[l]) →ₗ[ℚ_[l]] MatrixMvPolynomialCondition n ℚ_[l] := C.subtype ∘ₗ boundedDegreeMvPolynomial_6.equivFun.symm.toLinearMap
  have hEquivFunIdentity_2 : ∀ t, β t ∈ C := fun t => (boundedDegreeMvPolynomial_6.equivFun.symm t).2
  have βi : LinearMap.ker β = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact C.injective_subtype.comp boundedDegreeMvPolynomial_6.equivFun.symm.injective
  obtain ⟨subfieldInProof, hSubfieldExistsAntilipschitzWith, aevalPderiv_5⟩ := β.exists_antilipschitzWith βi
  set B := ∑ i, ‖(boundedDegreeMvPolynomial_6 i : MatrixMvPolynomialCondition n ℚ_[l])‖
  have constantZeroImpl : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hBBound_13 : ∀ t : Fin d → ℚ_[l], ‖t‖ ≤ 1 → ‖β t‖ ≤ B := fun t ht => by
    have e : β t = ∑ i, t i • (boundedDegreeMvPolynomial_6 i : MatrixMvPolynomialCondition n ℚ_[l]) := by
      show ((boundedDegreeMvPolynomial_6.equivFun.symm t : C) : MatrixMvPolynomialCondition n ℚ_[l]) = _
      rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      try rfl
    rw [e]
    refine norm_sum_le_of_forall_le_of_nonneg constantZeroImpl fun i _ => ?_
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm t i).trans ht)).trans
      (Finset.single_le_sum (f := fun j => ‖(boundedDegreeMvPolynomial_6 j : MatrixMvPolynomialCondition n ℚ_[l])‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i))
  have impCastHomEq : 0 < sumAddTsumNatAdd l ^ 2 := pow_pos valuePos_161 2
  set μ := min (sumAddTsumNatAdd l ^ 2) (min r (sumAddTsumNatAdd l ^ 2 / K))
  have valueNeZero_2 : 0 < μ := lt_min impCastHomEq (lt_min tendstoGtAtTop (div_pos impCastHomEq K0))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos valueNeZero_2 (by linarith : (0 : ℝ) < B + 1)) (oneStrictBound_20 (l := l))
  set R := sumAddTsumNatAdd l ^ k * B
  have hR : R < μ := by
    have mulIdentity_5 : 0 ≤ sumAddTsumNatAdd l ^ k := pow_nonneg valuePos_161.le k
    calc R ≤ sumAddTsumNatAdd l ^ k * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) mulIdentity_5
      _ < μ / (B + 1) * (B + 1) := mul_lt_mul_of_pos_right hk (by linarith)
      _ = μ := div_mul_cancel₀ _ (by linarith)
  have R1Impl : R ≤ sumAddTsumNatAdd l ^ 2 := (hR.trans_le (min_le_left _ _)).le
  have R2Impl : R < r := hR.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  set q := (sumAddTsumNatAdd l)⁻¹ ^ 2 * R with hNatDegreeStrictBound
  have SubmoduleEvalCondition : K * q < 1 := by
    have h1 : R < sumAddTsumNatAdd l ^ 2 / K := hR.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ K0] at h1
    calc K * q = (R * K) * (sumAddTsumNatAdd l ^ 2)⁻¹ := by rw [hNatDegreeStrictBound, inv_pow]; ring
      _ < sumAddTsumNatAdd l ^ 2 * (sumAddTsumNatAdd l ^ 2)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ impCastHomEq.ne'
  have hSubfieldEqNNReal : (0 : ℝ) < subfieldInProof := NNReal.coe_pos.2 hSubfieldExistsAntilipschitzWith
  obtain ⟨M0, hM0Impl⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by positivity : (0 : ℝ) < K * subfieldInProof + 1)) (oneStrictBound_20 (l := l))
  have hM : sumAddTsumNatAdd l ^ M0 * (K * subfieldInProof) ≤ 1 := by
    have p0 : 0 ≤ sumAddTsumNatAdd l ^ M0 := pow_nonneg valuePos_161.le M0
    calc sumAddTsumNatAdd l ^ M0 * (K * subfieldInProof) ≤ sumAddTsumNatAdd l ^ M0 * (K * subfieldInProof + 1) := by gcongr; linarith
      _ ≤ (K * subfieldInProof + 1)⁻¹ * (K * subfieldInProof + 1) := by gcongr
      _ = 1 := inv_mul_cancel₀ (by positivity)
  refine ⟨l ^ ((k + M0) * d), fun m => ?_⟩
  set m' := m - (k + M0) with hm'
  let fderivEqAdd : (Fin d → Fin (l ^ m')) → Fin d → ℚ_[l] := fun t i => ((t i : ℕ) : ℚ_[l])
  have hNormEqPiNormLeIffOfNonneg : ∀ t, ‖fderivEqAdd t‖ ≤ 1 := fun t => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => normLeOneInProof_12 _
  let X : (Fin d → Fin (l ^ m')) → FlipCondition n ℚ_[l] := fun t => ((l : ℚ_[l]) ^ k) • ad L ℚ_[l] (β (fderivEqAdd t))
  have hX : ∀ t, ‖X t‖ ≤ R := fun t => by
    show ‖((l : ℚ_[l]) ^ k) • ad L ℚ_[l] (β (fderivEqAdd t))‖ ≤ R
    rw [norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_left ((normBoundInProof_93 L _).trans (hBBound_13 _ (hNormEqPiNormLeIffOfNonneg t))) (pow_nonneg (norm_nonneg _) k)
  let g : (Fin d → Fin (l ^ m')) → FlipCondition n ℚ_[l] := fun t => factorialInProof_137 (X t)
  have matrixValuationSubring : ∀ t, adjugateMatrix L (g t) ∧ (g t)⁻¹ = factorialInProof_137 (-X t) := fun t => adjugateMatrixEqFactorial L ((hX t).trans R1Impl) (fun x => mulIdentity_1387 L _ _ x)
  have core : ∀ t t', t ≠ t' → ¬ matrixInProof_40 𝔥 m ((g t)⁻¹ * g t') := by
    intro t t' httImpl hP
    set y := (l : ℚ_[l]) ^ k • (β (fderivEqAdd t') - β (fderivEqAdd t)) with distInProof_13
    have ofApplyExtIffEq_2 : y ∈ C := C.smul_mem _ (C.sub_mem (hEquivFunIdentity_2 _) (hEquivFunIdentity_2 _))
    have eyImpl : ad L ℚ_[l] y = X t' - X t := by
      rw [distInProof_13, PureShimura.L.matrixMapSmulEq, PureShimura.L.subIdentity, smul_sub]
    set F := (g t)⁻¹ * g t' - 1 - ad L ℚ_[l] y with finiteDimensionalInProof_43
    have hF : ‖F‖ ≤ q * ‖y‖ := by
      have hb := factorialLeNorm R1Impl (hX t) (hX t')
      rw [← eyImpl] at hb
      calc ‖F‖ = ‖factorialInProof_137 (-X t) * factorialInProof_137 (X t') - 1 - ad L ℚ_[l] y‖ := by rw [finiteDimensionalInProof_43, (matrixValuationSubring t).2]
        _ ≤ q * ‖ad L ℚ_[l] y‖ := hb
        _ ≤ q * ‖y‖ := by gcongr; exact normBoundInProof_93 L y
    have hy := hsep y ofApplyExtIffEq_2 F (sumAddTsumNatAdd l ^ m) (by positivity) fun s hs => by
      obtain ⟨b, hb, dbImpl⟩ := hP ((l : ℚ_[l]) ^ N • s) (𝔥.smul_mem _ (submoduleInProof_7 s hs)) (submoduleInProof_106 s hs)
      refine ⟨b - (l : ℚ_[l]) ^ N • s, 𝔥.sub_mem hb (𝔥.smul_mem _ (submoduleInProof_7 s hs)), ?_⟩
      rw [powIdentity_308] at dbImpl
      have e : (ad L ℚ_[l] y + F) *ᵥ ((l : ℚ_[l]) ^ N • s) - (b - (l : ℚ_[l]) ^ N • s) =
          ((g t)⁻¹ * g t') *ᵥ ((l : ℚ_[l]) ^ N • s) - b := by
        rw [finiteDimensionalInProof_43, add_sub_cancel, sub_mulVec, one_mulVec]
        abel
      rwa [e]
    have up : ‖y‖ ≤ K * sumAddTsumNatAdd l ^ m := by
      rcases le_total (sumAddTsumNatAdd l ^ m) ‖F‖ with h | h
      · rw [max_eq_right h] at hy
        have h2 : ‖y‖ ≤ K * (q * ‖y‖) := hy.trans (mul_le_mul_of_nonneg_left hF K0.le)
        have h3 : ‖y‖ ≤ 0 := by nlinarith [norm_nonneg y]
        exact h3.trans (by positivity)
      · rwa [max_eq_left h] at hy
    obtain ⟨i, hi⟩ := Function.ne_iff.1 httImpl
    have m1 : 0 < m' := by
      rcases Nat.eq_zero_or_pos m' with h0 | h0
      · exfalso
        have e1 : l ^ m' = 1 := by rw [h0, pow_zero]
        have a1 : (t i).val < 1 := lt_of_lt_of_eq (t i).isLt e1
        have a2 : (t' i).val < 1 := lt_of_lt_of_eq (t' i).isLt e1
        exact hi (Fin.ext (by omega))
      · exact h0
    have mm : m = m' + k + M0 := by omega
    have signIdentity := powLtNorm hi
    have d1 : sumAddTsumNatAdd l ^ m' < ‖fderivEqAdd t' - fderivEqAdd t‖ := signIdentity.trans_le (norm_le_pi_norm (fderivEqAdd t' - fderivEqAdd t) i)
    have d2 : ‖fderivEqAdd t' - fderivEqAdd t‖ ≤ subfieldInProof * ‖β (fderivEqAdd t') - β (fderivEqAdd t)‖ := by
      have := aevalPderiv_5.le_mul_dist (fderivEqAdd t') (fderivEqAdd t)
      rwa [dist_eq_norm, dist_eq_norm] at this
    have ny : ‖y‖ = sumAddTsumNatAdd l ^ k * ‖β (fderivEqAdd t') - β (fderivEqAdd t)‖ := by
      rw [distInProof_13, norm_smul, norm_pow]
    have low : K * sumAddTsumNatAdd l ^ m < ‖y‖ := by
      rw [ny, mm, pow_add, pow_add]
      have mulIdentity_5 : 0 < sumAddTsumNatAdd l ^ k := pow_pos valuePos_161 k
      have h5 : sumAddTsumNatAdd l ^ m' < subfieldInProof * ‖β (fderivEqAdd t') - β (fderivEqAdd t)‖ := d1.trans_le d2
      calc K * (sumAddTsumNatAdd l ^ m' * sumAddTsumNatAdd l ^ k * sumAddTsumNatAdd l ^ M0)
          = sumAddTsumNatAdd l ^ k * sumAddTsumNatAdd l ^ m' * (sumAddTsumNatAdd l ^ M0 * K) := by ring
        _ ≤ sumAddTsumNatAdd l ^ k * sumAddTsumNatAdd l ^ m' * (1 / subfieldInProof) := by
          gcongr
          rw [le_div_iff₀ hSubfieldEqNNReal]
          linarith [hM]
        _ < sumAddTsumNatAdd l ^ k * (subfieldInProof * ‖β (fderivEqAdd t') - β (fderivEqAdd t)‖) * (1 / subfieldInProof) := by gcongr
        _ = sumAddTsumNatAdd l ^ k * ‖β (fderivEqAdd t') - β (fderivEqAdd t)‖ := by field_simp
    linarith
  have ginj : Function.Injective g := fun t t' e => by
    by_contra h
    apply core t t' h
    rw [← e, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (matrixValuationSubring t).1.1.1)]
    exact matrixInProof_801 𝔥 m
  refine ⟨Finset.univ.image g, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ ginj, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, ← pow_mul]
    have hm : m ≤ (k + M0) + m' := by omega
    calc l ^ (m * d) ≤ l ^ (((k + M0) + m') * d) :=
          Nat.pow_le_pow_right (Fact.out : l.Prime).pos (Nat.mul_le_mul_right d hm)
      _ = l ^ ((k + M0) * d) * l ^ (m' * d) := by rw [add_mul, pow_add]
  · intro g0Impl hg0
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hg0
    refine ⟨(matrixValuationSubring t).1, (normIff_3 tendstoGtAtTop).1 ((factorialLeNorm_4 ((hX t).trans R1Impl)).trans_lt ((hX t).trans_lt R2Impl)), ?_⟩
    intro g1 hg1 hP
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.1 hg1
    by_contra h
    exact core t t' (fun e => h (congrArg g e)) hP

end sumAddTsumNatAdd_3

def ForAllDataValuationSubringCondition_3 : Prop := ∀ n (L : LieLattice n) (l : ℕ) [Fact l.Prime] (𝔥 : adjoinFiniteDimensional n ℚ_[l]) (T : FlipCondition n ℚ_[l]), (pts L).Nonempty →
  PureShimura.Lie.IsUnitCondition L T → IsOfFinOrder T → 𝔥.map T.mulVecLin = 𝔥 → (∃ a, T *ᵥ a - a ∉ inlEqMvPolynomial L 𝔥) → ∃ c : ℕ, ∀ m,
    ∃ s : Finset (FlipCondition n ℚ_[l]), s.card ≤ c * l ^ (m * (Module.finrank ℚ_[l] (MatrixMvPolynomialCondition n ℚ_[l] ⧸ inlEqMvPolynomial L 𝔥) - 1)) ∧
      ∀ g, adjugateMatrix L g → g * T = T * g → ∃ g' ∈ s, adjugateMatrix L g' ∧ matrixInProof_40 𝔥 m (g'⁻¹ * g)

theorem InfDistCondition (h2 : ForAllDataValuationSubringCondition_3) : BinaryPolynomialTopCondition := by
  intro n L l _ 𝔥 T hp hT hfo hh ha r hr
  obtain ⟨c2, hc2Impl⟩ := h2 n L l 𝔥 T hp hT hfo hh ha
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (inlEqMvPolynomial L 𝔥)
  have modularFormDiscriminant_2 : Module.finrank ℚ_[l] C = Module.finrank ℚ_[l] (MatrixMvPolynomialCondition n ℚ_[l] ⧸ inlEqMvPolynomial L 𝔥) :=
    (Submodule.quotientEquivOfIsCompl _ _ hC).finrank_eq.symm
  have Cb : C ≠ ⊥ := fun h0 => by
    obtain ⟨a, ha⟩ := ha
    have e : inlEqMvPolynomial L 𝔥 = ⊤ := by simpa [h0] using hC.sup_eq_top
    exact ha (e ▸ Submodule.mem_top)
  have pos : 0 < Module.finrank ℚ_[l] C := Nat.pos_of_ne_zero fun h => Cb (Submodule.finrank_eq_zero.1 h)
  obtain ⟨c1, hc1⟩ := gIdentity_46 L 𝔥 C (by rw [inf_comm]; exact hC.inf_eq_bot) hr
  refine ⟨Module.finrank ℚ_[l] C - 1, max c1 c2, fun m => ⟨?_, ?_⟩⟩
  · obtain ⟨s, hs, hs'⟩ := hc1 m
    refine ⟨s, ?_, hs'⟩
    rw [Nat.sub_add_cancel pos]
    exact hs.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  · obtain ⟨s, hs, hs'⟩ := hc2Impl m
    refine ⟨s, ?_, hs'⟩
    rw [modularFormDiscriminant_2]
    exact hs.trans (Nat.mul_le_mul_right _ (le_max_right _ _))

section withTopInProof_11
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

theorem submoduleMemIInfMem (L : LieLattice n) {T : FlipCondition n ℚ_[l]} (hT : PureShimura.Lie.IsUnitCondition L T) {𝔥 : adjoinFiniteDimensional n ℚ_[l]}
    (hh : 𝔥.map T.mulVecLin = 𝔥) : ∀ x ∈ inlEqMvPolynomial L 𝔥, T *ᵥ x ∈ inlEqMvPolynomial L 𝔥 := by
  intro x hx
  simp only [inlEqMvPolynomial, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at hx ⊢
  intro b hb
  rw [← hh] at hb
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hb
  rw [Matrix.mulVecLin_apply]
  have e : ad L ℚ_[l] (T *ᵥ y) *ᵥ (T *ᵥ x) = T *ᵥ (ad L ℚ_[l] y *ᵥ x) := by
    rw [mulVec_mulVec, ← hT.2 y, ← mulVec_mulVec]
  rw [e]
  have h1 := Submodule.mem_map_of_mem (f := T.mulVecLin) (hx y hy)
  rw [hh, Matrix.mulVecLin_apply] at h1
  exact h1

theorem finrankBound_92 (L : LieLattice n) {T : FlipCondition n ℚ_[l]} (hT : PureShimura.Lie.IsUnitCondition L T) {𝔥 : adjoinFiniteDimensional n ℚ_[l]}
    (hh : 𝔥.map T.mulVecLin = 𝔥) (ha : ∃ a, T *ᵥ a - a ∉ inlEqMvPolynomial L 𝔥) :
    Module.finrank ℚ_[l] (LinearMap.ker (T.mulVecLin - LinearMap.id)) -
        Module.finrank ℚ_[l] ↥(LinearMap.ker (T.mulVecLin - LinearMap.id) ⊓ inlEqMvPolynomial L 𝔥) ≤
      Module.finrank ℚ_[l] (MatrixMvPolynomialCondition n ℚ_[l] ⧸ inlEqMvPolynomial L 𝔥) - 1 := by
  set F := LinearMap.ker (T.mulVecLin - LinearMap.id)
  set 𝔫 := inlEqMvPolynomial L 𝔥
  have hlt : F ⊔ 𝔫 < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    obtain ⟨a, ha⟩ := ha
    have hm : a ∈ F ⊔ 𝔫 := htop ▸ Submodule.mem_top
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hm
    apply ha
    have hu' : T *ᵥ u = u := by
      have := LinearMap.mem_ker.1 hu
      rw [LinearMap.sub_apply, Matrix.mulVecLin_apply, LinearMap.id_apply, sub_eq_zero] at this
      exact this
    rw [mulVec_add, hu', add_sub_add_left_eq_sub]
    exact 𝔫.sub_mem (submoduleMemIInfMem L hT hh w hw) hw
  have h1 : Module.finrank ℚ_[l] ↥(F ⊔ 𝔫) + Module.finrank ℚ_[l] ↥(F ⊓ 𝔫) =
      Module.finrank ℚ_[l] F + Module.finrank ℚ_[l] 𝔫 := Submodule.finrank_sup_add_finrank_inf_eq F 𝔫
  have h2 : Module.finrank ℚ_[l] ↥(F ⊔ 𝔫) < Module.finrank ℚ_[l] (MatrixMvPolynomialCondition n ℚ_[l]) := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    rwa [finrank_top] at this
  have h3 : Module.finrank ℚ_[l] (MatrixMvPolynomialCondition n ℚ_[l] ⧸ 𝔫) + Module.finrank ℚ_[l] 𝔫 = Module.finrank ℚ_[l] (MatrixMvPolynomialCondition n ℚ_[l]) :=
    Submodule.finrank_quotient_add_finrank 𝔫
  show Module.finrank ℚ_[l] F - Module.finrank ℚ_[l] ↥(F ⊓ 𝔫) ≤ Module.finrank ℚ_[l] (MatrixMvPolynomialCondition n ℚ_[l] ⧸ 𝔫) - 1
  omega

end withTopInProof_11

end PureShimura.SpecialClosureComplexity

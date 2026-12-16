import P.SpecialClosureComplexity.AuxiliaryModularForms.ContinuousGtOfReal
import P.InvariantKernelsAndNorms.RootOfUnityAverages.NhdsCondition
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.TendstoUniformlyOnHasSum
set_option autoImplicit false
noncomputable section

namespace PureShimura.IsAlgebraicSubringCondition_2.Q
open Matrix Complex Filter Topology PureShimura.InvariantKernel
open PureShimura.AutomorphicForms (adjoinEqA kroneckerMapEqTrace cardEqT BasisAevalIdentityCondition)
open PureShimura.AutomorphicForms.P (arithmeticActionIdentity arithmeticActionMembership valuationSubringValuation mulIdentity_14 castGtMembership mvPolynomialEqSum logBound_2)
open Z.idealMvPolynomial_2 (subgroupEquiv_2)
variable {D : Dt} {x y z : MatrixMvPolynomialCondition D.n ℝ} {c k : ℕ} {γ : memPts D.n} {ι : Type}

def matrixInProof_2 (c : ℕ) (D : Dt) : Prop := ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < matrixZMod D x y ∧ matrixZMod D x y * (1 + derivLogDeriv D y x / c) ≤ 1 ∧
  1 ≤ matrixZMod D x y * (1 + derivLogDeriv D y x) ^ c ∧ derivLogDeriv D y x = derivLogDeriv D x y ∧ ∀ v, instValuationSubringMax D x v ≤ (1 + √(derivLogDeriv D y x)) ^ c * instValuationSubringMax D y v
def periodPair_4 (c : ℕ) (D : Dt) : Prop := ∀ (ι : Type) (q : ι → MatrixMvPolynomialCondition D.n ℝ) (δ R : ℝ) (k : ℕ) (s : Finset ι), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 →
  0 ≤ R → c ≤ k → (∀ i, q i ∈ D.X ∧ ∀ j, i ≠ j → δ ≤ derivLogDeriv D (q i) (q j)) → (∀ i ∈ s, R ≤ derivLogDeriv D x (q i)) →
    ∑ i ∈ s, √(matrixZMod D x (q i) ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4)
theorem valueEqZero_433 : derivLogDeriv D x x = 0 := by simp [derivLogDeriv, instValuationSubringMax]
theorem tendstoGtCoeff (h : matrixCondition_8) : MatrixCondition_15 periodPair_4 := fun n => (h n).imp fun c a => ⟨a.1, fun D l ι q δ R k s x hx d0 d1 tendstoGtAtTop toSubringInProof sep signIdentity => by
  classical
  rw [← Finset.sum_image (f := fun y => √(matrixZMod D x y ^ k)) fun i _ j _ e => by_contra fun n =>
    d0.not_ge (((sep i).2 j n).trans_eq (by rw [e, valueEqZero_433]))]
  refine a.2 D l δ R k _ x hx d0 d1 tendstoGtAtTop toSubringInProof fun y m => ?_
  obtain ⟨i, auxTerm, rfl⟩ := Finset.mem_image.1 m
  exact ⟨(sep i).1, signIdentity i auxTerm, fun y' m' n => let ⟨j, _, e⟩ := Finset.mem_image.1 m'
    e ▸ (sep i).2 j fun z => n (z ▸ e)⟩⟩
theorem posDefInProof_18 (h : x ∈ D.X) : (D.summableGtExp x).PosDef := (connectedComponentIn_subset _ _ h).2
theorem valueNonneg_24 (h : x ∈ D.X) (v : MatrixMvPolynomialCondition D.n ℝ) : 0 ≤ instValuationSubringMax D x v := (posDefInProof_18 h).posSemidef.dotProduct_mulVec_nonneg v
theorem valueNonneg_259 (h : x ∈ D.X) : 0 ≤ derivLogDeriv D x y := valueNonneg_24 h _
theorem matrixInProof_2.triImpl (N : matrixInProof_2 c D) (hx : x ∈ D.X) (hy : y ∈ D.X) : derivLogDeriv D x z ≤ 2 * derivLogDeriv D x y + 2 * ((1 + √(derivLogDeriv D x y)) ^ c * derivLogDeriv D y z) := by
  have a := valueNonneg_24 hx ((y - x) - (z - y))
  have b := (N x hx y hy).2.2.2.2 (z - y)
  rw [(N x hx y hy).2.2.2.1] at b
  rw [derivLogDeriv.eq_1 D x z, ← sub_add_sub_cancel' y x z]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left b zero_le_two))
  rw [derivLogDeriv]
  generalize y - x = u at a ⊢
  generalize z - y = v at a ⊢
  simp only [instValuationSubringMax, mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at a ⊢
  linarith
theorem subIdentity_110 : derivLogDeriv D x y = (y - x) ⬝ᵥ D.summableGtExp x *ᵥ (y - x) := rfl
theorem valueNonneg_376 (u : MatrixMvPolynomialCondition D.n ℝ) : 0 ≤ cardEqT D u := norm_nonneg _
attribute [local irreducible] matrixZMod derivLogDeriv AutomorphicForms.cardEqT Dt.castGt
theorem matrixInProof_2.submoduleMemSupRightMem (N : matrixInProof_2 c D) (hx : x ∈ D.X) (hy : y ∈ D.X) (l : derivLogDeriv D x y ≤ 1) : derivLogDeriv D x z ≤ 2 * derivLogDeriv D x y + 2 * (2 ^ c * derivLogDeriv D y z) :=
  (N.triImpl hx hy).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by linarith [Real.sqrt_le_one.2 l]) c) (valueNonneg_259 hy)) zero_le_two))
theorem matrixInProof_2.finitePlaceLeOne (N : matrixInProof_2 c D) (hx : x ∈ D.X) (hy : y ∈ D.X) : matrixZMod D x y ≤ 1 := (le_mul_of_one_le_right (N x hx y hy).1.le
  (le_add_of_nonneg_right (div_nonneg (valueNonneg_259 hy) c.cast_nonneg))).trans (N x hx y hy).2.1
theorem matrixInProof_2.aevalIdentity_5 (N : matrixInProof_2 c D) (c0 : 0 < c) (hx : x ∈ D.X) (hy : y ∈ D.X) (hz : z ∈ D.X) :
    matrixZMod D x z ^ c ≤ (2 * (1 + √(derivLogDeriv D y x)) ^ (c + 2) * c) ^ c * matrixZMod D y z := by
  obtain ⟨a0, a1, -, a2, -⟩ := N x hx z hz
  obtain ⟨b0Impl, -, b1Impl, b2Impl, -⟩ := N y hy z hz
  have t := N.triImpl (z := z) hy hx
  have d0 := valueNonneg_259 (y := z) hx
  have d1 := valueNonneg_259 (y := z) hy
  have c1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 c0
  rw [a2, one_add_div (by positivity), ← mul_div_assoc, div_le_one (by positivity)] at a1
  rw [b2Impl] at b1Impl
  nth_rw 1 [← Real.sq_sqrt (valueNonneg_259 (y := x) hy)] at t
  have s0 := Real.sqrt_nonneg (derivLogDeriv D y x)
  generalize √(derivLogDeriv D y x) = s at t s0 ⊢
  have w1Impl := one_le_pow₀ (n := c) (le_add_of_nonneg_right s0 : 1 ≤ 1 + s)
  have e : 1 + derivLogDeriv D y z ≤ 2 * (1 + s) ^ (c + 2) * (c + derivLogDeriv D x z) := by
    rw [pow_add]
    generalize (1 + s) ^ c = w at t w1Impl ⊢
    calc _ ≤ 2 * (1 * (1 + s) ^ 2) * 1 + 2 * (w * 1) * derivLogDeriv D x z := by nlinarith
      _ ≤ 2 * (w * (1 + s) ^ 2) * c + 2 * (w * (1 + s) ^ 2) * derivLogDeriv D x z := by gcongr; nlinarith
      _ = _ := by ring
  calc _ ≤ matrixZMod D x z ^ c * (matrixZMod D y z * (2 * (1 + s) ^ (c + 2) * (c + derivLogDeriv D x z)) ^ c) := le_mul_of_one_le_right (by positivity)
        (b1Impl.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e c) b0Impl.le))
    _ = (2 * (1 + s) ^ (c + 2) * (matrixZMod D x z * (c + derivLogDeriv D x z))) ^ c * matrixZMod D y z := by
        generalize 2 * (1 + s) ^ (c + 2) = A
        generalize c + derivLogDeriv D x z = B
        ring
    _ ≤ _ := by gcongr
theorem subgroupEquivEval {t : ι → ℂ} {a : ℂ} {B : ℝ} (h : HasSum t a) (b : ∀ s : Finset ι, ∑ i ∈ s, ‖t i‖ ≤ B) : ‖a‖ ≤ B :=
  (h.norm_le_of_bounded (summable_of_sum_le (fun _ => norm_nonneg _) b).hasSum fun _ => le_rfl).trans
    (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) b)
theorem powBoundInProof_562 {g : ℝ} (g0Impl : 0 ≤ g) (g1 : g ≤ 1) : g ^ k ≤ √(g ^ k) :=
  Real.le_sqrt_of_sq_le (pow_le_of_le_one (by positivity) (pow_le_one₀ g0Impl g1) two_ne_zero)

variable (cn : BasisAevalIdentityCondition) (normLeR : ModelClosedConditionCondition)
include cn
theorem arithmeticActionIdentity_37 (h : ArithmeticActionCondition_2 D.L D.y₀ γ) : derivLogDeriv D (arithmeticAction γ x) (arithmeticAction γ y) = derivLogDeriv D x y := by
  have a := ((cn D).2.2.1 γ h).1
  rw [subIdentity_110, subIdentity_110, arithmeticAction, arithmeticAction, ← mulVec_sub, AutomorphicForms.P.matrixIdentity_77 a, mulVec_mulVec, mul_assoc, nonsing_inv_mul_cancel_right _ _ a.1,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, nonsing_inv_mul _ a.1, one_mulVec]
def matrixGtEval (k : ℕ) (p : MatrixMvPolynomialCondition D.n ℝ) (γ : memPts D.n) (x : MatrixMvPolynomialCondition D.n ℝ) : ℂ := √(cardEqT D p ^ k) / D.castGt (kroneckerMapEqTrace D p * adjoinEqA D γ) x ^ k
include normLeR
theorem castGtNeMatrixZMod_2 (h : γ ∈ D.subMembership 3) (hx : x ∈ D.X) (hy : y ∈ D.X) : D.castGt (kroneckerMapEqTrace D y * adjoinEqA D γ) x ≠ 0 ∧
    ‖matrixGtEval k y γ x‖ * √(cardEqT D x ^ k) = √(matrixZMod D x (arithmeticAction γ⁻¹ y) ^ k) := by
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ D.X, arithmeticAction γ z = y := ⟨_, arithmeticActionMembership (subgroupEquiv_2 (inv_mem h)) hy, AdelicGaloisAction.arithmeticActionIdentity_2 γ⁻¹ y⟩
  obtain ⟨-, n, -, e⟩ := (normLeR D z hz).2.2.1 x hx
  replace e := e _ ((cn D).2.2.1 γ (subgroupEquiv_2 h))
  rw [mvPolynomialInProof_22, mvPolynomialInProof_22, show (γ.1.map (Int.cast : ℤ → ℝ)).map ofReal = adjoinEqA D γ from Matrix.ext fun _ _ => ofReal_intCast _] at e
  replace e := (congrArg (· * _) ((valuationSubringValuation cn (subgroupEquiv_2 h) hx).2.1 (kroneckerMapEqTrace D (arithmeticAction γ z)))).trans e
  have n' := left_ne_zero_of_mul (e.trans_ne n)
  have g := @valueNonneg_376 D
  have := norm_ne_zero_iff.2 n'
  have := norm_ne_zero_iff.2 (valuationSubringValuation cn (subgroupEquiv_2 h) hz).1
  refine ⟨n', (Real.sqrt_sq (by positivity)).symm.trans (congrArg _ ?_)⟩
  rw [AdelicGaloisAction.arithmeticActionIdentity_2, matrixZMod, ← e, ← (valuationSubringValuation cn (subgroupEquiv_2 h) hz).2.2, matrixGtEval, norm_div, norm_mul, norm_star, norm_pow, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, Real.sq_sqrt (pow_nonneg (g _) k), Real.sq_sqrt (pow_nonneg (g _) k),
    pow_right_comm, ← div_pow, ← mul_pow]
  congr 1
  field_simp

theorem powerSeriesEqTeichmuller (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (N : matrixInProof_2 c D) (c0 : 0 < c) {Γ : Subgroup (memPts D.n)} (le : Γ ≤ D.subMembership 3) (hy : y ∈ D.X) {e : ℕ}
    (toSubringInProof : c * e * 2 ≤ k) (smImpl : Summable fun γ : Γ => √(matrixZMod D D.y₀ (arithmeticAction γ.1⁻¹ y) ^ (e * 2))) :
    SpecialClosureComplexity.ArithmeticActionCastGtCondition D Γ k fun x => ∑' γ : Γ, matrixGtEval k y γ.1 x := by
  obtain ⟨ch, -⟩ := addBound_2 D
  obtain ⟨C, n, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨A, A0Impl, hA⟩ := MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.singleIdentity_8 (toBilin' (D.summableGtExp D.y₀))
  refine ⟨(AutomorphicForms.P.summableGt ch (q := (c + 2) * c * e + n * k) (fun γ => AutomorphicForms.P.powGt ((AutomorphicForms.P.subalgebraInProof_6 D).algebraMap_mem _).1 (castGtMembership cn _).1
    (fun x q => (castGtNeMatrixZMod_2 (k := 0) cn normLeR (le γ.2) q hy).1) k) (smImpl.mul_right
      (((2 * (1 + √A * (1 + ‖D.y₀‖)) ^ (c + 2) * c) ^ c) ^ e * |C| ^ k)) fun γ => ⟨by positivity, fun x q => ?_⟩).1,
    fun δ d x q => ?_⟩
  · have m := arithmeticActionMembership (subgroupEquiv_2 (inv_mem (le γ.2))) hy
    obtain ⟨g0Impl, g1, -, g2, -⟩ := g x q
    have tendstoGtAtTop := (N x q _ m).1
    have r1 := (N _ mvPolynomialEqSum _ m).1
    have s : 1 + √(derivLogDeriv D D.y₀ x) ≤ (1 + √A * (1 + ‖D.y₀‖)) * (1 + ‖x‖) := by
      rw [add_mul, one_mul, mul_assoc]
      refine add_le_add (logBound_2 x) ((Real.sqrt_le_sqrt (((subIdentity_110.trans (toBilin'_apply' _ _ _).symm).trans_le (le_abs_self _)).trans
        (hA _ _))).trans ?_)
      rw [mul_assoc, Real.sqrt_mul A0Impl.le, Real.sqrt_mul_self (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_le x D.y₀, mul_nonneg (norm_nonneg x) (norm_nonneg D.y₀)])
        (Real.sqrt_nonneg _)
    calc ‖matrixGtEval k y γ.1 x‖ ≤ ‖matrixGtEval k y γ.1 x‖ * (√(cardEqT D x ^ k) * (|C| * (1 + ‖x‖) ^ n) ^ k) := le_mul_of_one_le_right (norm_nonneg _)
          ((one_le_pow₀ (g2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
            g0Impl.le))).trans (((mul_pow _ _ k).trans (mul_comm _ _)).trans_le
              (mul_le_mul_of_nonneg_right (powBoundInProof_562 g0Impl.le g1) (by positivity))))
      _ ≤ ((2 * ((1 + √A * (1 + ‖D.y₀‖)) * (1 + ‖x‖)) ^ (c + 2) * c) ^ c * matrixZMod D D.y₀ (arithmeticAction γ.1⁻¹ y)) ^ e *
            (|C| * (1 + ‖x‖) ^ n) ^ k := by
          rw [← mul_assoc, (castGtNeMatrixZMod_2 cn normLeR (le γ.2) q hy).2]
          refine mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt (pow_le_pow_of_le_one tendstoGtAtTop.le (N.finitePlaceLeOne q m) toSubringInProof)).trans ?_)
            (by positivity)
          rw [pow_mul, Real.sqrt_sq (by positivity), pow_mul]
          exact pow_le_pow_left₀ (by positivity) ((N.aevalIdentity_5 c0 q mvPolynomialEqSum m).trans (by gcongr)) e
      _ = _ := by
          rw [pow_mul _ e, Real.sqrt_sq (by positivity)]
          generalize 1 + √A * (1 + ‖D.y₀‖) = u
          generalize 1 + ‖x‖ = w
          ring
  · rw [← tsum_mul_left, ← (Equiv.mulRight (⟨δ, d⟩ : Γ)).tsum_eq]
    refine tsum_congr fun γ => ?_
    show matrixGtEval k y γ.1 _ = D.castGt (adjoinEqA D δ) x ^ k * matrixGtEval k y (γ.1 * δ) x
    rw [matrixGtEval, matrixGtEval, mulIdentity_14, ← mul_assoc, (valuationSubringValuation cn (subgroupEquiv_2 (le d)) q).2.1, mul_pow, ← div_div,
      mul_div_cancel₀ _ (pow_ne_zero _ (valuationSubringValuation cn (subgroupEquiv_2 (le d)) q).1)]

end PureShimura.IsAlgebraicSubringCondition_2.Q

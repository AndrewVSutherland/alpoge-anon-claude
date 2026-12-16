import Mathlib
import P.InvariantKernelsAndNorms.RootOfUnityAverages.NhdsCondition
import P.SpecialClosureComplexity.AuxiliaryModularForms.ContinuousGtOfReal
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.TendstoUniformlyOnHasSum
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

def MatrixZModCondition_9 (c : ℕ) (D : Dt) : Prop := ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < matrixZMod D x y ∧ matrixZMod D x y * (1 + derivLogDeriv D y x / c) ≤ 1 ∧
  1 ≤ matrixZMod D x y * (1 + derivLogDeriv D y x) ^ c ∧ derivLogDeriv D y x = derivLogDeriv D x y ∧ ∀ v, instValuationSubringMax D x v ≤ (1 + √(derivLogDeriv D y x)) ^ c * instValuationSubringMax D y v
def MatrixZModCondition_8 (c : ℕ) (D : Dt) : Prop := ∀ (ι : Type) (q : ι → MatrixMvPolynomialCondition D.n ℝ) (δ R : ℝ) (k : ℕ) (s : Finset ι), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 →
  0 ≤ R → c ≤ k → (∀ i, q i ∈ D.X ∧ ∀ j, i ≠ j → δ ≤ derivLogDeriv D (q i) (q j)) → (∀ i ∈ s, R ≤ derivLogDeriv D x (q i)) →
    ∑ i ∈ s, √(matrixZMod D x (q i) ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4)
theorem valueEqZero_521 : derivLogDeriv D x x = 0 := by simp [derivLogDeriv, instValuationSubringMax]
theorem matrixCondition_66 (h : matrixCondition_8) : MatrixCondition_15 MatrixZModCondition_8 := fun n => (h n).imp fun c a => ⟨a.1, fun D l ι q δ R k s x hx d0 d1 tendstoGtAtTop toSubringInProof sep signIdentity => by
  classical
  rw [← Finset.sum_image (f := fun y => √(matrixZMod D x y ^ k)) fun i _ j _ e => by_contra fun n =>
    d0.not_ge (((sep i).2 j n).trans_eq (by rw [e, valueEqZero_521]))]
  refine a.2 D l δ R k _ x hx d0 d1 tendstoGtAtTop toSubringInProof fun y m => ?_
  obtain ⟨i, auxTerm, rfl⟩ := Finset.mem_image.1 m
  exact ⟨(sep i).1, signIdentity i auxTerm, fun y' m' n => let ⟨j, _, e⟩ := Finset.mem_image.1 m'
    e ▸ (sep i).2 j fun z => n (z ▸ e)⟩⟩
theorem posDefInProof_22 (h : x ∈ D.X) : (D.summableGtExp x).PosDef := (connectedComponentIn_subset _ _ h).2
theorem valueNonneg_349 (h : x ∈ D.X) (v : MatrixMvPolynomialCondition D.n ℝ) : 0 ≤ instValuationSubringMax D x v := (posDefInProof_22 h).posSemidef.dotProduct_mulVec_nonneg v
theorem valueNonneg_203 (h : x ∈ D.X) : 0 ≤ derivLogDeriv D x y := valueNonneg_349 h _
theorem MatrixZModCondition_9.triImpl (N : MatrixZModCondition_9 c D) (hx : x ∈ D.X) (hy : y ∈ D.X) : derivLogDeriv D x z ≤ 2 * derivLogDeriv D x y + 2 * ((1 + √(derivLogDeriv D x y)) ^ c * derivLogDeriv D y z) := by
  have a := valueNonneg_349 hx ((y - x) - (z - y))
  have b := (N x hx y hy).2.2.2.2 (z - y)
  rw [(N x hx y hy).2.2.2.1] at b
  rw [derivLogDeriv.eq_1 D x z, ← sub_add_sub_cancel' y x z]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left b zero_le_two))
  rw [derivLogDeriv]
  generalize y - x = u at a ⊢
  generalize z - y = v at a ⊢
  simp only [instValuationSubringMax, mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at a ⊢
  linarith
theorem subIdentity_134 : derivLogDeriv D x y = (y - x) ⬝ᵥ D.summableGtExp x *ᵥ (y - x) := rfl
theorem valueNonneg_310 (u : MatrixMvPolynomialCondition D.n ℝ) : 0 ≤ cardEqT D u := norm_nonneg _
attribute [local irreducible] matrixZMod derivLogDeriv AutomorphicForms.cardEqT Dt.castGt
theorem MatrixZModCondition_9.submoduleMemSupRightMem (N : MatrixZModCondition_9 c D) (hx : x ∈ D.X) (hy : y ∈ D.X) (l : derivLogDeriv D x y ≤ 1) : derivLogDeriv D x z ≤ 2 * derivLogDeriv D x y + 2 * (2 ^ c * derivLogDeriv D y z) :=
  (N.triImpl hx hy).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by linarith [Real.sqrt_le_one.2 l]) c) (valueNonneg_203 hy)) zero_le_two))
theorem MatrixZModCondition_9.finitePlaceLeOne (N : MatrixZModCondition_9 c D) (hx : x ∈ D.X) (hy : y ∈ D.X) : matrixZMod D x y ≤ 1 := (le_mul_of_one_le_right (N x hx y hy).1.le
  (le_add_of_nonneg_right (div_nonneg (valueNonneg_203 hy) c.cast_nonneg))).trans (N x hx y hy).2.1
theorem MatrixZModCondition_9.aevalIdentity_5 (N : MatrixZModCondition_9 c D) (c0 : 0 < c) (hx : x ∈ D.X) (hy : y ∈ D.X) (hz : z ∈ D.X) :
    matrixZMod D x z ^ c ≤ (2 * (1 + √(derivLogDeriv D y x)) ^ (c + 2) * c) ^ c * matrixZMod D y z := by
  obtain ⟨a0, a1, -, a2, -⟩ := N x hx z hz
  obtain ⟨b0Impl, -, b1Impl, b2Impl, -⟩ := N y hy z hz
  have t := N.triImpl (z := z) hy hx
  have d0 := valueNonneg_203 (y := z) hx
  have d1 := valueNonneg_203 (y := z) hy
  have c1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 c0
  rw [a2, one_add_div (by positivity), ← mul_div_assoc, div_le_one (by positivity)] at a1
  rw [b2Impl] at b1Impl
  nth_rw 1 [← Real.sq_sqrt (valueNonneg_203 (y := x) hy)] at t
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
theorem normLeB_9 {t : ι → ℂ} {a : ℂ} {B : ℝ} (h : HasSum t a) (b : ∀ s : Finset ι, ∑ i ∈ s, ‖t i‖ ≤ B) : ‖a‖ ≤ B :=
  (h.norm_le_of_bounded (summable_of_sum_le (fun _ => norm_nonneg _) b).hasSum fun _ => le_rfl).trans
    (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) b)
theorem powBoundInProof_1290 {g : ℝ} (g0Impl : 0 ≤ g) (g1 : g ≤ 1) : g ^ k ≤ √(g ^ k) :=
  Real.le_sqrt_of_sq_le (pow_le_of_le_one (by positivity) (pow_le_one₀ g0Impl g1) two_ne_zero)

variable (cn : BasisAevalIdentityCondition) (normLeR : ModelClosedConditionCondition)
include cn
theorem arithmeticActionIdentity_108 (h : ArithmeticActionCondition_2 D.L D.y₀ γ) : derivLogDeriv D (arithmeticAction γ x) (arithmeticAction γ y) = derivLogDeriv D x y := by
  have a := ((cn D).2.2.1 γ h).1
  rw [subIdentity_134, subIdentity_134, arithmeticAction, arithmeticAction, ← mulVec_sub, AutomorphicForms.P.matrixIdentity_77 a, mulVec_mulVec, mul_assoc, nonsing_inv_mul_cancel_right _ _ a.1,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, nonsing_inv_mul _ a.1, one_mulVec]
def castGtSubMembership (k : ℕ) (p : MatrixMvPolynomialCondition D.n ℝ) (γ : memPts D.n) (x : MatrixMvPolynomialCondition D.n ℝ) : ℂ := √(cardEqT D p ^ k) / D.castGt (kroneckerMapEqTrace D p * adjoinEqA D γ) x ^ k
include normLeR
theorem castGtNeMatrixZMod (h : γ ∈ D.subMembership 3) (hx : x ∈ D.X) (hy : y ∈ D.X) : D.castGt (kroneckerMapEqTrace D y * adjoinEqA D γ) x ≠ 0 ∧
    ‖castGtSubMembership k y γ x‖ * √(cardEqT D x ^ k) = √(matrixZMod D x (arithmeticAction γ⁻¹ y) ^ k) := by
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ D.X, arithmeticAction γ z = y := ⟨_, arithmeticActionMembership (subgroupEquiv_2 (inv_mem h)) hy, AdelicGaloisAction.arithmeticActionIdentity_2 γ⁻¹ y⟩
  obtain ⟨-, n, -, e⟩ := (normLeR D z hz).2.2.1 x hx
  replace e := e _ ((cn D).2.2.1 γ (subgroupEquiv_2 h))
  rw [mvPolynomialInProof_22, mvPolynomialInProof_22, show (γ.1.map (Int.cast : ℤ → ℝ)).map ofReal = adjoinEqA D γ from Matrix.ext fun _ _ => ofReal_intCast _] at e
  replace e := (congrArg (· * _) ((valuationSubringValuation cn (subgroupEquiv_2 h) hx).2.1 (kroneckerMapEqTrace D (arithmeticAction γ z)))).trans e
  have n' := left_ne_zero_of_mul (e.trans_ne n)
  have g := @valueNonneg_310 D
  have := norm_ne_zero_iff.2 n'
  have := norm_ne_zero_iff.2 (valuationSubringValuation cn (subgroupEquiv_2 h) hz).1
  refine ⟨n', (Real.sqrt_sq (by positivity)).symm.trans (congrArg _ ?_)⟩
  rw [AdelicGaloisAction.arithmeticActionIdentity_2, matrixZMod, ← e, ← (valuationSubringValuation cn (subgroupEquiv_2 h) hz).2.2, castGtSubMembership, norm_div, norm_mul, norm_star, norm_pow, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, Real.sq_sqrt (pow_nonneg (g _) k), Real.sq_sqrt (pow_nonneg (g _) k),
    pow_right_comm, ← div_pow, ← mul_pow]
  congr 1
  field_simp


omit cn normLeR in
theorem mulGt_117 {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : D.OpensDifferentiableAtToMulData f) (hg : D.OpensDifferentiableAtToMulData g) : D.OpensDifferentiableAtToMulData fun x => f x * g x := by
  obtain ⟨φ, a, b⟩ := hf
  obtain ⟨φ', a', b'⟩ := hg
  exact ⟨fun v => φ v * φ' v, a.mul a', fun y hy => congrArg₂ (· * ·) (b y hy) (b' y hy)⟩

theorem arithmeticActionGt_5 (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (N : MatrixZModCondition_9 c D) (c0 : 0 < c) {Γ : Subgroup (memPts D.n)} (le : Γ ≤ D.subMembership 3) (hy : y ∈ D.X)
    {e : ℕ} (toSubringInProof : c * e * 2 ≤ k) (smImpl : Summable fun γ : Γ => √(matrixZMod D D.y₀ (arithmeticAction γ.1⁻¹ y) ^ (e * 2)))
    {ψ : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hψ : ψ ∈ D.castGtDet) {B : ℝ} (hNormLeB : ∀ x ∈ D.X, ‖ψ x‖ ≤ B) :
    SpecialClosureComplexity.ArithmeticActionCastGtCondition D Γ k fun x => ∑' γ : Γ, ψ (arithmeticAction γ.1 x) * castGtSubMembership k y γ.1 x := by
  obtain ⟨ch, -⟩ := addBound_2 D
  obtain ⟨C, n, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨A, A0Impl, hA⟩ := MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.singleIdentity_8 (toBilin' (D.summableGtExp D.y₀))
  have constantZeroImpl : 0 ≤ B := (norm_nonneg _).trans (hNormLeB _ mvPolynomialEqSum)
  have tb : ∀ (γ : Γ), ∀ x ∈ D.X, ‖castGtSubMembership k y γ.1 x‖ ≤ √(matrixZMod D D.y₀ (arithmeticAction γ.1⁻¹ y) ^ (e * 2)) *
      (((2 * (1 + √A * (1 + ‖D.y₀‖)) ^ (c + 2) * c) ^ c) ^ e * |C| ^ k) * (1 + ‖x‖) ^ ((c + 2) * c * e + n * k) := by
    intro γ x q
    have m := arithmeticActionMembership (subgroupEquiv_2 (inv_mem (le γ.2))) hy
    obtain ⟨g0Impl, g1, -, g2, -⟩ := g x q
    have tendstoGtAtTop := (N x q _ m).1
    have r1 := (N _ mvPolynomialEqSum _ m).1
    have s : 1 + √(derivLogDeriv D D.y₀ x) ≤ (1 + √A * (1 + ‖D.y₀‖)) * (1 + ‖x‖) := by
      rw [add_mul, one_mul, mul_assoc]
      refine add_le_add (logBound_2 x) ((Real.sqrt_le_sqrt (((subIdentity_134.trans (toBilin'_apply' _ _ _).symm).trans_le (le_abs_self _)).trans
        (hA _ _))).trans ?_)
      rw [mul_assoc, Real.sqrt_mul A0Impl.le, Real.sqrt_mul_self (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_le x D.y₀, mul_nonneg (norm_nonneg x) (norm_nonneg D.y₀)])
        (Real.sqrt_nonneg _)
    calc ‖castGtSubMembership k y γ.1 x‖ ≤ ‖castGtSubMembership k y γ.1 x‖ * (√(cardEqT D x ^ k) * (|C| * (1 + ‖x‖) ^ n) ^ k) := le_mul_of_one_le_right (norm_nonneg _)
          ((one_le_pow₀ (g2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
            g0Impl.le))).trans (((mul_pow _ _ k).trans (mul_comm _ _)).trans_le
              (mul_le_mul_of_nonneg_right (powBoundInProof_1290 g0Impl.le g1) (by positivity))))
      _ ≤ ((2 * ((1 + √A * (1 + ‖D.y₀‖)) * (1 + ‖x‖)) ^ (c + 2) * c) ^ c * matrixZMod D D.y₀ (arithmeticAction γ.1⁻¹ y)) ^ e *
            (|C| * (1 + ‖x‖) ^ n) ^ k := by
          rw [← mul_assoc, (castGtNeMatrixZMod cn normLeR (le γ.2) q hy).2]
          refine mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt (pow_le_pow_of_le_one tendstoGtAtTop.le (N.finitePlaceLeOne q m) toSubringInProof)).trans ?_)
            (by positivity)
          rw [pow_mul, Real.sqrt_sq (by positivity), pow_mul]
          exact pow_le_pow_left₀ (by positivity) ((N.aevalIdentity_5 c0 q mvPolynomialEqSum m).trans (by gcongr)) e
      _ = _ := by
          rw [pow_mul _ e, Real.sqrt_sq (by positivity)]
          generalize 1 + √A * (1 + ‖D.y₀‖) = u
          generalize 1 + ‖x‖ = w
          ring
  refine ⟨(AutomorphicForms.P.summableGt ch (F := fun (γ : Γ) x => ψ (arithmeticAction γ.1 x) * castGtSubMembership k y γ.1 x) (q := (c + 2) * c * e + n * k)
    (fun γ => mulGt_117 (AutomorphicForms.P.arithmeticActionMembership_2 ch (subgroupEquiv_2 (le γ.2)) hψ).1 (AutomorphicForms.P.powGt ((AutomorphicForms.P.subalgebraInProof_6 D).algebraMap_mem _).1
      (castGtMembership cn _).1 (fun x q => (castGtNeMatrixZMod (k := 0) cn normLeR (le γ.2) q hy).1) k))
    ((smImpl.mul_right (((2 * (1 + √A * (1 + ‖D.y₀‖)) ^ (c + 2) * c) ^ c) ^ e * |C| ^ k)).mul_left B)
    fun γ => ⟨mul_nonneg constantZeroImpl (by positivity), fun x q => ?_⟩).1, fun δ d x q => ?_⟩
  · rw [norm_mul, mul_assoc]
    exact mul_le_mul (hNormLeB _ (arithmeticActionMembership (subgroupEquiv_2 (le γ.2)) q)) (tb γ x q) (norm_nonneg _) constantZeroImpl
  · rw [← tsum_mul_left, ← (Equiv.mulRight (⟨δ, d⟩ : Γ)).tsum_eq]
    refine tsum_congr fun γ => ?_
    show ψ (arithmeticAction γ.1 (arithmeticAction δ x)) * castGtSubMembership k y γ.1 (arithmeticAction δ x) =
      D.castGt (adjoinEqA D δ) x ^ k * (ψ (arithmeticAction (γ.1 * δ) x) * castGtSubMembership k y (γ.1 * δ) x)
    rw [arithmeticActionIdentity, castGtSubMembership, castGtSubMembership, mulIdentity_14, ← mul_assoc (kroneckerMapEqTrace D y), (valuationSubringValuation cn (subgroupEquiv_2 (le d)) q).2.1, mul_pow, ← div_div,
      mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero _ (valuationSubringValuation cn (subgroupEquiv_2 (le d)) q).1)]

end summableOfSumLe

theorem powBoundInProof_617 (K V k : ℕ) (K1 : 1 ≤ K) (Vleft : 1 ≤ V) (hk : 16 * 32 ^ 3 * K * V ^ 4 ≤ k) :
    (K : ℝ) * k ^ 3 ≤ (1 + 1 / (V : ℝ)) ^ (k / 4) := by
  obtain ⟨j, hj⟩ : ∃ j, j = k / 16 := ⟨_, rfl⟩
  have a1 : 32 ^ 3 * K * V ^ 4 * 16 ≤ k := le_of_eq_of_le (by ring) hk
  have j1Impl : 32 ^ 3 * K * V ^ 4 ≤ j := hj ▸ (Nat.le_div_iff_mul_le (by norm_num)).2 a1
  have p1 : 1 ≤ 32 ^ 3 * K * V ^ 4 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have mulEqAdd : k ≤ 32 * j := by omega
  have h4 : 4 * j ≤ k / 4 := by omega
  have nat : K * k ^ 3 * V ^ 4 ≤ j ^ 4 := calc
    K * k ^ 3 * V ^ 4 ≤ K * (32 * j) ^ 3 * V ^ 4 := by gcongr
    _ = (32 ^ 3 * K * V ^ 4) * j ^ 3 := by ring
    _ ≤ j * j ^ 3 := by gcongr
    _ = j ^ 4 := by ring
  have valueEqZero_27 : (0 : ℝ) < V := by exact_mod_cast Vleft
  have h1 : (K : ℝ) * k ^ 3 ≤ ((j : ℝ) / V) ^ 4 := by
    rw [div_pow, le_div_iff₀ (by positivity)]; exact_mod_cast nat
  have lieLeNorm : (0 : ℝ) ≤ 1 / V := div_nonneg zero_le_one valueEqZero_27.le
  have h2 : (j : ℝ) / V ≤ (1 + 1 / (V : ℝ)) ^ j := by
    have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 1 / V) j
    rw [mul_one_div] at this
    linarith
  calc (K : ℝ) * k ^ 3 ≤ ((j : ℝ) / V) ^ 4 := h1
    _ ≤ ((1 + 1 / (V : ℝ)) ^ j) ^ 4 := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) valueEqZero_27.le) h2 4
    _ = (1 + 1 / (V : ℝ)) ^ (4 * j) := by rw [← pow_mul, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ (by linarith) h4

theorem mulBoundInProof_188 {a g s S B : ℝ} (a0 : 0 ≤ a) (g0Impl : 0 ≤ g) (s1 : 1 / 2 ≤ s) (e : a * (g * s) ≤ B * S) :
    a * g ≤ 2 * B * S := by
  nlinarith [mul_nonneg (mul_nonneg a0 g0Impl) (sub_nonneg.2 s1)]

theorem powBoundInProof_862 {t : ℝ} {m : ℕ} (t0 : 0 ≤ t) (h : m * t ≤ 1) : (1 + t) ^ m ≤ 3 := by
  calc (1 + t) ^ m ≤ Real.exp t ^ m := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) m
    _ = Real.exp (m * t) := (Real.exp_nat_mul t m).symm
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 h
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]

theorem subringEqPow_4 (subringInProof_7 : ℝ) (T c₀ c₂ : ℕ) (submoduleInProof_26 : (T : ℝ) = subringInProof_7) (TotalDegreeValuationSubringCondition : 0 < subringInProof_7) (c2 : 0 < c₂) :
    subringInProof_7⁻¹ / 2 ^ (c₀ + 2) / c₂ = 1 / ((T * 2 ^ (c₀ + 2) * c₂ : ℕ) : ℝ) := by
  subst submoduleInProof_26
  have : (0 : ℝ) < c₂ := by exact_mod_cast c2
  push_cast
  field_simp

theorem powBoundInProof_601 (K V k c₀ c₂ : ℕ) (R : ℝ) (hVarsSubsetV : R / c₂ = 1 / (V : ℝ)) (mvPolynomialInProof_23 : (K : ℝ) = 2 * (1 + c₀) * c₂ * 2 ^ c₂)
    (ar : (K : ℝ) * k ^ 3 ≤ (1 + 1 / (V : ℝ)) ^ (k / 4)) (k1Impl : 1 ≤ k) :
    2 * (1 + (c₀ : ℝ)) * (c₂ * 2 ^ c₂ / (1 + R / c₂) ^ (k / 4)) ≤ 1 / (k : ℝ) ^ 3 := by
  have valueEqZero_27 : (0 : ℝ) ≤ 1 / (V : ℝ) := by positivity
  have mvPolynomialInProof : (0 : ℝ) < k := by exact_mod_cast k1Impl
  rw [hVarsSubsetV, ← mul_div_assoc, ← mul_assoc, ← mvPolynomialInProof_23, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact ar

set_option maxHeartbeats 1000000 in
theorem matrixCondition_43 (cn : BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) : MatrixConditionConeCondition := fun normLeR nu ta morSubalgebraEndGt n => by
  classical
  obtain ⟨c₀, p0, nu⟩ := nu n
  obtain ⟨c₂, p2, ta⟩ := matrixCondition_66 ta n
  obtain ⟨continuousGtFderiv, morSubalgebraEndGt⟩ := morSubalgebraEndGt n
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * (1 + c₀) * c₂ * 2 ^ c₂ := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 16 * 32 ^ 3 * K * (2 ^ (c₀ + 2) * c₂) ^ 4 := ⟨_, rfl⟩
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

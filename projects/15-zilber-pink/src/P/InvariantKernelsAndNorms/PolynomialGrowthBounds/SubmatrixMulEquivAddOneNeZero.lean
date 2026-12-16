import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.DvdOfMulRightDvdDvdOfMulLeftDvdMap
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.SpanIsWeightedHomogeneous

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.R.H
export PureShimura.AevalIdentityDenseConditionCondition (PowLePowRightOneLeTwoCondition CardCondition PosDefSubmoduleCondition IntermediateFieldAevalIffCondition CastTraceCondition ContainsSpecialLinearCardCondition_2 DetSubmonoidEndCondition BtImpl matrixInProof_16)
open Matrix Complex IntermediateField
open AevalIdentityDenseConditionCondition.P hiding det star
section
variable {T : ℝ} {k k' : ℕ} {x y : ℂ} {a b c : Type}
theorem starInProof_3 {B : ℝ} (h : PowLePowRightOneLeTwoCondition B x) : PowLePowRightOneLeTwoCondition B (star x) := AevalIdentityDenseConditionCondition.P.star h
theorem cardInProof_24 [Fintype a] {B B' : ℝ} (f : a → ℂ) (h : ∀ i, PowLePowRightOneLeTwoCondition B (f i)) (hc : (Fintype.card a : ℝ) ≤ Real.exp B') :
    PowLePowRightOneLeTwoCondition (B' + B) (∑ i, f i) := by simpa using natDegreeNeEval .univ 1 f (fun i _ => h i) (by simpa using hc)
def ProjectiveVarietiesCondition_4 (T : ℝ) (k : ℕ) (M : Matrix a b ℂ) : Prop := ∀ i j, PowLePowRightOneLeTwoCondition (T ^ k) (M i j)
theorem ProjectiveVarietiesCondition_4.addBound_2 {M : Matrix a b ℂ} (h : ProjectiveVarietiesCondition_4 T k M) : ProjectiveVarietiesCondition_4 T k Mᴴ := fun _ _ => starInProof_3 (h _ _)
theorem hint (n : ℤ) (h : |(n : ℝ)| ≤ T ^ k) : PowLePowRightOneLeTwoCondition (T ^ k) n := int n (by linarith [Real.add_one_le_exp (T ^ k)])
variable (t : 2 ≤ T)
include t
theorem hupImpl (h : PowLePowRightOneLeTwoCondition (T ^ k) x) (l : k ≤ k' := by omega) : PowLePowRightOneLeTwoCondition (T ^ k') x := mono h (idealBound t l)
theorem ProjectiveVarietiesCondition_4.up {M : Matrix a b ℂ} (h : ProjectiveVarietiesCondition_4 T k M) (l : k ≤ k' := by omega) : ProjectiveVarietiesCondition_4 T k' M := fun _ _ => hupImpl t (h _ _) l
theorem houseBound_3 (h : PowLePowRightOneLeTwoCondition (T ^ k) x) (h' : PowLePowRightOneLeTwoCondition (T ^ k) y) : PowLePowRightOneLeTwoCondition (T ^ (k + 1)) (x * y) := mono (mul h h') (subInProof_7 t k)
theorem hpowImpl {p : ℕ} (l : p ≤ T) (h : PowLePowRightOneLeTwoCondition (T ^ k) x) : PowLePowRightOneLeTwoCondition (T ^ (k + 1)) (x ^ p) :=
  mono (pow h p) (by rw [pow_succ']; exact mul_le_mul_of_nonneg_right l (by positivity))
theorem scaleRootsIffEval [Fintype a] (l : Fintype.card a ≤ T) {f : a → ℂ} (h : ∀ i, PowLePowRightOneLeTwoCondition (T ^ (k + 1)) (f i)) : PowLePowRightOneLeTwoCondition (T ^ (k + 2)) (∑ i, f i) :=
  mono (cardInProof_24 (B' := T ^ (k + 1)) f h (by
    linarith [Real.add_one_le_exp (T ^ (k + 1)), le_self_pow₀ (one_le_two.trans t) (k.add_one_ne_zero)])) (subInProof_7 t _)
theorem haddImpl (h : PowLePowRightOneLeTwoCondition (T ^ (k + 1)) x) (h' : PowLePowRightOneLeTwoCondition (T ^ (k + 1)) y) : PowLePowRightOneLeTwoCondition (T ^ (k + 2)) (x + y) := by
  simpa using scaleRootsIffEval t (f := ![x, y]) (by simpa using t) (Fin.forall_fin_two.2 ⟨h, h'⟩)
theorem ProjectiveVarietiesCondition_4.mul [Fintype b] (l : Fintype.card b ≤ T) {M : Matrix a b ℂ} {N : Matrix b c ℂ} (h : ProjectiveVarietiesCondition_4 T k M) (h' : ProjectiveVarietiesCondition_4 T k N) :
    ProjectiveVarietiesCondition_4 T (k + 2) (M * N) := fun _ _ => scaleRootsIffEval t l fun _ => houseBound_3 t (h _ _) (h' _ _)
theorem ProjectiveVarietiesCondition_4.det {r : ℕ} (l : r ≤ T) {M : Matrix (Fin r) (Fin r) ℂ} (h : ProjectiveVarietiesCondition_4 T (k + 1) M) : PowLePowRightOneLeTwoCondition (T ^ (k + 3)) M.det :=
  mono (AevalIdentityDenseConditionCondition.P.det M h) (by
    rw [pow_succ' T (k + 2)]
    exact mul_le_mul l ((add_le_add le_rfl (l.trans (le_self_pow₀ (one_le_two.trans t) (k.add_one_ne_zero)))).trans (subInProof_7 t _))
      (by positivity) (by linarith))
open scoped ComplexOrder in
theorem matrixIdentity_53 [Fintype b] (l : Fintype.card b ≤ T) {v : a → b → ℂ} (h : ∀ i j, PowLePowRightOneLeTwoCondition (T ^ k) (v i j)) {x : b → ℂ}
    (hx : x ∈ Submodule.span ℂ (Set.range v)) (hi : ∀ j, IsIntegral ℤ (x j)) : ∃ d ≠ 0, PowLePowRightOneLeTwoCondition (T ^ (k + 4)) d ∧
      ∀ (w : b → ℂ), (∀ i, IsIntegral ℤ (w ⬝ᵥ v i)) → IsIntegral ℤ (d * w ⬝ᵥ x) := by
  obtain ⟨f, f1, f2, f3Impl⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range v)
  choose I hI using f1
  have m : ProjectiveVarietiesCondition_4 T k (of f) := fun i j => show PowLePowRightOneLeTwoCondition _ (f i j) from hI i ▸ h _ j
  have l' := (Submodule.span ℂ (Set.range v)).finrank_le
  rw [Module.finrank_fintype_fun_eq_card] at l'
  obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (f2.ge hx)
  refine ⟨_, (PosDef.mul_conjTranspose_self (of f) (vecMul_injective_iff.2 f3Impl)).det_pos.ne',
    (m.mul t l m.addBound_2).det t ((Nat.cast_le.2 l').trans l), fun w hw => ?_⟩
  have e : (of f * (of f)ᴴ).det • u = ((∑ i, u i • f i) ᵥ* (of f)ᴴ) ᵥ* (of f * (of f)ᴴ).adjugate := by
    rw [show ∑ i, u i • f i = u ᵥ* of f from (vecMul_eq_sum u (of f)).symm, vecMul_vecMul, vecMul_vecMul, ← Matrix.mul_assoc,
      mul_adjugate, vecMul_smul, vecMul_one]
  rw [dotProduct_sum, Finset.mul_sum]
  refine IsIntegral.sum _ fun i _ => ?_
  rw [dotProduct_smul, smul_eq_mul, ← mul_assoc, show _ * u i = _ from congrFun e i]
  refine IsIntegral.mul ?_ (hI i ▸ hw _)
  simp only [vecMul, dotProduct]
  refine IsIntegral.sum _ fun j _ => IsIntegral.mul (IsIntegral.sum _ fun s _ => (hi s).mul (m.addBound_2 _ _).1) ?_
  rw [adjugate_apply]
  refine ContinuousDifferentiableCondition.det (S := (integralClosure ℤ ℂ).toSubring) fun p q => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [one_mem _, zero_mem _, (m.mul t l m.addBound_2 _ _).1]
theorem matrixIdentity_3 {p q : ℕ} (lp : p ≤ T) (lq : q ≤ T) {c c' C α β α' β' d : ℂ} {f f' : a → ℂ} (i₀ : a) (c0 : c ≠ 0) (hValueNonneg_32 : c' ≠ 0)
    (h1 : PowLePowRightOneLeTwoCondition (T ^ k) α ∧ α ≠ 0 ∧ α ∈ comapIffValuation_2) (h2 : PowLePowRightOneLeTwoCondition (T ^ k) β ∧ β ∈ comapIffValuation_2) (h3 : PowLePowRightOneLeTwoCondition (T ^ k) α') (h4 : PowLePowRightOneLeTwoCondition (T ^ k) β' ∧ β' ≠ 0)
    (h5 : PowLePowRightOneLeTwoCondition (T ^ k) d ∧ d ≠ 0) (e1 : c * star c * α ^ p = C * β ^ q) (e2 : c' * star c' * α' ^ p = C * β' ^ q)
    (e3Impl : ∀ i, c' * star c * f i ^ p = C * f' i ^ q ∧ IsIntegral ℤ (f i)) (e4 : f i₀ ∈ comapIffValuation_2 ∧ f' i₀ ∈ comapIffValuation_2 ∧ f' i₀ ≠ 0 ∧
      matrixInProof_16 (Real.exp (T ^ k) - 1) (f i₀) ∧ matrixInProof_16 (Real.exp (T ^ k) - 1) (f' i₀))
    (e5 : ∀ s : ℂ, (∀ i, IsIntegral ℤ (s * f' i)) → IsIntegral ℤ (s * (d * β))) :
    ∃ e ≠ 0, PowLePowRightOneLeTwoCondition (T ^ (k + 3)) e ∧ PowLePowRightOneLeTwoCondition (T ^ (k + 3)) (e * (c / c')) := by
  have s0 := star_ne_zero.2 c0
  have hValueNeZero_29 := star_ne_zero.2 hValueNonneg_32
  have w1Impl : ∀ i, C / (c' * star c) * f' i ^ q = f i ^ p := fun i => by rw [div_mul_eq_mul_div, ← (e3Impl i).1]; field_simp
  have w2Impl : C / (c' * star c) * β ^ q = c / c' * α ^ p := by rw [div_mul_eq_mul_div, ← e1]; field_simp
  have submoduleExpSym : c / c' ∈ comapIffValuation_2 := by
    rw [← div_eq_iff (pow_ne_zero p h1.2.1), (eq_div_iff (pow_ne_zero q e4.2.2.1)).2 (w1Impl i₀)] at w2Impl
    exact w2Impl ▸ div_mem (mul_mem (div_mem (pow_mem e4.1 p) (pow_mem e4.2.1 q)) (pow_mem h2.2 q)) (pow_mem h1.2.2 p)
  have submoduleInProof_20 : IsIntegral ℤ (C / (c' * star c) * (d * β) ^ q) := by
    obtain rfl | q0 := q.eq_zero_or_pos
    · have := (e3Impl i₀).2.pow p
      rwa [← w1Impl, pow_zero, ← pow_zero (d * β)] at this
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (C / (c' * star c)) q0
    rw [← hs, ← mul_pow]
    exact (e5 s fun i => IsIntegral.of_pow q0 (by rw [mul_pow, hs, w1Impl]; exact (e3Impl i).2.pow p)).pow q
  have z : ∀ {x y : ℂ}, PowLePowRightOneLeTwoCondition (T ^ k) x → PowLePowRightOneLeTwoCondition (T ^ k) y → PowLePowRightOneLeTwoCondition (T ^ (k + 3)) (d ^ q * x ^ p * y ^ q) := fun a b =>
    houseBound_3 t (houseBound_3 t (hpowImpl t lq h5.1) (hpowImpl t lp a)) (hupImpl t (hpowImpl t lq b))
  refine ⟨_, by simp [h1.2.1, h4.2, h5.2], z h1.1 h4.1, ?_, fun σ => ?_, .inr ?_⟩
  · convert submoduleInProof_20.mul (h4.1.1.pow q) using 1
    linear_combination -d ^ q * β' ^ q * w2Impl
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).1 ?_
    rw [map_mul, norm_mul, mul_pow, normEqStar submoduleExpSym, sq, mul_assoc ‖_‖, ← norm_mul, ← map_mul, sq,
      show d ^ q * α ^ p * β' ^ q * (c / c' * star (c / c')) = d ^ q * α' ^ p * β ^ q by
        rw [star_div₀]
        field_simp
        linear_combination d ^ q * β' ^ q * e1 - d ^ q * β ^ q * e2]
    exact mul_le_mul ((z h1.1 h4.1).2 σ) ((z h3 h2.1).2 σ) (norm_nonneg _) (Real.exp_pos _).le
  have b1Impl := one_le_pow₀ (n := k) (one_le_two.trans t)
  have b0Impl := zero_le_one.trans b1Impl
  obtain ⟨L, l1, l2Impl⟩ := AevalIdentityDenseConditionCondition.cardMembership_13 (x := Real.exp (T ^ k) - 1) .univ (f := ![d, β', β, f i₀, f' i₀]) fun i _ => by
    fin_cases i
    exacts [h5.1.ringHomEqSupport b0Impl, h4.1.ringHomEqSupport b0Impl, h2.1.ringHomEqSupport b0Impl, e4.2.2.2.1, e4.2.2.2.2]
  replace l2Impl := fun i => l2Impl i (Finset.mem_univ i)
  refine ⟨L, l1.mono ((AevalIdentityDenseConditionCondition.expBound_7 b0Impl zero_le_four (by rw [Finset.card_fin]; push_cast; linarith [Real.add_one_le_exp 4])).trans
    (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1)), ?_⟩
  · rw [pow_add]; nlinarith [pow_le_pow_left₀ zero_le_two t 3]
  rw [(eq_div_iff (pow_ne_zero q e4.2.2.1)).2 (w1Impl i₀)] at w2Impl
  rw [show d ^ q * α ^ p * β' ^ q * (c / c') = d ^ q * β' ^ q * (c / c' * α ^ p) by ring, ← w2Impl]
  exact mul_mem (mul_mem (pow_mem (l2Impl 0) q) (pow_mem (l2Impl 1) q)) (mul_mem (div_mem (pow_mem (l2Impl 3) p) (pow_mem (l2Impl 4) q)) (pow_mem (l2Impl 2) q))
end
end PureShimura.InvariantKernel.R.H
namespace PureShimura.InvariantKernel.R.H
open Matrix Complex PureShimura.L
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity matrixInProof_36 matrixInProof_37 toR derivationInProof matrixInProof_33 SubringIsHomogeneousOneData grpOver coefficientNormInProof_2 zmultiplesInProof)
open SiegelModularVarieties.ThetaGaloisAction (matrixInProof_12)
open W (subgroupRingAut matrixInProof_6 aevalIff_2 SecNilIsNilpotentSecData IsStarProjectionCondition DenMatrixCondition)
open AutomorphicForms (cardEqT kroneckerMapEqTrace adjoinEqA)
open SiegelModularVarieties.MumfordTateBounds.T (mulIdentity_21 mulEqOne_13 toRDerivation up)
open AutomorphicForms.P (mvPolynomialEqSum detIdentity_9 ringHomEqSupport E renameEqCoeff)
open mvPolynomialInProof_2 (starIdentity_3)
open W (submoduleAddSubmonoid)
open PureShimura.InvariantKernel.T (starRingEndEqPadicAlgCl)
variable {D : Dt} {g B : ℕ} {q : ℚ} {l : FlipCondition D.n ℚ} {r : Fin D.n → matrixSymplecticGroup g ℚ} {τ : MatrixMvPolynomialCondition D.n ℝ → Pt g} {x y v : MatrixMvPolynomialCondition D.n ℝ} {ξ : MatrixMvPolynomialCondition D.n ℂ}
  {σ : Pt g} {T : ℝ} {B₀ : FrameMatrix D.L D.y₀}
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def subringInProof_5 (T : ℝ) (P P' : Matrix ι ι ℤ) (H : Matrix ι ι ℂ) : Prop := ContinuousDifferentiableCondition comapIffValuation_2.toSubring H ∧
  ∃ d : ℕ, 0 < d ∧ d ≤ T ∧ ProjectiveVarietiesCondition_4 T 1 ((d : ℂ) • (matrixInProof_49 P' * H * matrixInProof_49 P))
end
theorem aMemSubmodule_4 (sp : PosDefSubmoduleCondition) (n : ℕ) : ∃ c : ℕ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q A : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℤ))
    (P P' : Matrix ι ι ℤ) (T : ℝ), Fintype.card ι ≤ n → 2 ≤ T → P * P' = 1 → Q.PosDef → A ^ 3 = -A → A ∈ Submodule.span ℝ (matrixInProof_33 '' U) →
    (∀ u ∈ U, (∀ i j, |((P' * u * P) i j : ℝ)| ≤ T) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧ (matrixInProof_33 u)ᵀ * Q = -(Q * matrixInProof_33 u)) →
    subringInProof_5 (T ^ c) P P' (I • matrixInProof_12 A) := by
  obtain ⟨c₀, sp⟩ := valuationIdentity_2 sp n
  refine ⟨3 * c₀ + 3, fun ι _ _ Q A U P P' T n1 t e hQ hA hs hU => ?_⟩
  obtain ⟨c, c1, sp⟩ := sp _ n1
  let ε := (Fintype.equivFin ι).symm
  have e' : matrixInProof_33 P * matrixInProof_33 P' = 1 := by rw [← mulIdentity_21, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have k : ∀ u : Matrix ι ι ℤ, matrixInProof_33 ((P' * u * P).submatrix ε ε) = (matrixInProof_33 P' * matrixInProof_33 u * matrixInProof_33 P).submatrix ε ε := fun u => by
    rw [← mulIdentity_21, ← mulIdentity_21]; rfl
  have valuationSubringInProof_2 : ∀ {X Y : Matrix ι ι ℝ}, X = -Y → X.submatrix ε ε = -Y.submatrix ε ε := fun h => h ▸ rfl
  have T1 := (Nat.floor_le (zero_le_two.trans t)).trans_eq (pow_one T).symm
  obtain ⟨d, d0, d1, d2⟩ := sp (((matrixInProof_33 P)ᴴ * Q * matrixInProof_33 P).submatrix ε ε) ((matrixInProof_33 P' * A * matrixInProof_33 P).submatrix ε ε)
    ((fun u => (P' * u * P).submatrix ε ε) '' U) ⌊T⌋₊ ((hQ.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      (IsUnit.of_mul_eq_one _ e'))).submatrix ε.injective) (by
      rw [pow_three, submatrix_mul_equiv, submatrix_mul_equiv]
      refine valuationSubringInProof_2 ?_
      linear_combination (norm := noncomm_ring) matrixInProof_33 P' * (hA + A * e' * A * matrixInProof_33 P * matrixInProof_33 P' * A + A * A * e' * A) * matrixInProof_33 P)
    (Submodule.mem_comap (f := (reindexLinearEquiv ℝ ℝ ε.symm ε.symm).toLinearMap ∘ₗ LinearMap.mulRight ℝ (matrixInProof_33 P) ∘ₗ
      LinearMap.mulLeft ℝ (matrixInProof_33 P')).1 (Submodule.span_le.2 (by
        rintro _ ⟨u, m, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨u, m, rfl⟩, k u⟩) hs)) (by
      rintro _ ⟨u, m, rfl⟩
      refine ⟨fun i j => ?_, ?_, ?_⟩
      · rw [Int.natCast_floor_eq_floor (zero_le_two.trans t), Int.le_floor, Int.cast_abs]
        exact (hU u m).1 _ _
      · rintro _ ⟨u', m', rfl⟩
        rw [submatrix_mul_equiv, submatrix_mul_equiv]
        congr 1
        linear_combination (norm := noncomm_ring) P' * ((hU u m).2.1 u' m' + u * e * u' - u' * e * u) * P
      · have e2 := congrArg transpose e'
        rw [transpose_mul, transpose_one] at e2
        rw [k, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_eq_transpose_of_trivial, transpose_mul,
          transpose_mul]
        refine valuationSubringInProof_2 ?_
        linear_combination (norm := noncomm_ring) (matrixInProof_33 P)ᵀ * ((hU u m).2.2 + (matrixInProof_33 u)ᵀ * e2 * Q + Q * e' * matrixInProof_33 u) * matrixInProof_33 P)
  have k2Impl : ∀ i j, (matrixInProof_49 P' * I • matrixInProof_12 A * matrixInProof_49 P) i j = I * (matrixInProof_33 P' * A * matrixInProof_33 P).submatrix ε ε (ε.symm i) (ε.symm j) := fun i j => by
    rw [submatrix_apply, ε.apply_symm_apply, ε.apply_symm_apply, mul_smul_comm, smul_mul_assoc, ← SiegelModularVarieties.ThetaGaloisAction.matrixIdentity_55, ← SiegelModularVarieties.ThetaGaloisAction.matrixIdentity_55,
      ← map_mul, ← map_mul]
    rfl
  refine ⟨?_, d, d0, le_trans (by exact_mod_cast d1) ((up t (Nat.cast_nonneg _) T1 c).trans (idealBound t (by omega))), fun i j => ?_⟩
  · convert ((matrixInProof_284 _ P).mul (show ContinuousDifferentiableCondition comapIffValuation_2.toSubring _ from fun i j => (k2Impl i j).symm ▸ zMembership_7 (d2 _ _).2)).mul (matrixInProof_284 _ P') using 1
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (matrixInProof_49 P), ← map_mul, e, map_one, one_mul, mul_one]
  · rw [Matrix.smul_apply, k2Impl, pow_one]
    exact AevalIdentityDenseConditionCondition.P.mono (d2 _ _).1 ((mul_le_mul_of_nonneg_left ((Real.log_le_self (by positivity)).trans ((pow_one _).ge.trans
      (up t (Nat.cast_nonneg _) T1 1))) c.cast_nonneg).trans ((starRingEndEqPadicAlgCl _ _ t).trans (idealBound t (by omega))))
theorem mvPolynomialEqAeval_2 (fractionRingAlgebraMap : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) (nu : PrimrecPrimrecRelCondition_2) (morSubalgebraEndGt : MemPtsSubMembershipCondition) (mvPolynomialInProof_15 : ContainsSpecialLinearCardCondition_4) (sp : PosDefSubmoduleCondition) : ElimInrCondition_3 fun c q D _ l r τ B => ∃ m V R, Zd l r m V R ∧
    ∀ (Z : ℕ) (T : ℝ), (B + Z + 2) ^ c ≤ T → (2 ≤ T ∧ m ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), submoduleAddSubmonoid D Z y → ∃ P δ, NormedAddCommGroupNormedSpaceAddData D τ y T P δ ∧
      subringInProof_5 T P.1 P⁻¹.1 (homogeneousComponentEqBind D.L (comapIdentity y)) ∧ subringInProof_5 T δ⁻¹.1 δ.1 (I • matrixInProof_12 (ofRealIdentity (τ y))) := fun n g q => by
  obtain ⟨c, idealInProof_2⟩ := idealInProof_2 fractionRingAlgebraMap morSubalgebraEndGt n g q
  obtain ⟨c', tr⟩ := tor nu mvPolynomialInProof_15 n
  obtain ⟨c₁, sp⟩ := aMemSubmodule_4 sp (n + (g + g))
  obtain ⟨_, -, nu⟩ := nu n
  refine ⟨c * ((n + (c' + 1) * n + (c' + 2)) * c₁ + 1), fun D l r τ B n1 s1 k1Impl h => ?_⟩
  obtain ⟨m, V, R, z, idealInProof_2⟩ := idealInProof_2 D l r τ B n1 s1 k1Impl h
  refine ⟨m, V, R, z, fun Z T' l' => ?_⟩
  obtain ⟨⟨t, t1, t2, t3Impl, univPiFinset⟩, idealInProof_2⟩ := idealInProof_2 Z
  rw [pow_mul] at l'
  generalize ((B : ℝ) + Z + 2) ^ c = T at *
  have l1 := (le_self_pow₀ (one_le_two.trans t) (Nat.add_one_ne_zero _)).trans l'
  have l2Impl := (pow_mul _ _ _).ge.trans ((idealBound t (Nat.le_succ _)).trans l')
  have t' := t.trans (le_self_pow₀ (one_le_two.trans t) (n := n + (c' + 1) * n + (c' + 2)) (by omega))
  have finsuppAntidiagIffDegree : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P P' : Matrix ι ι ℤ} {H}, subringInProof_5 ((T ^ (n + (c' + 1) * n + (c' + 2))) ^ c₁) P P' H →
      subringInProof_5 T' P P' H := fun ⟨a, d, b1Impl, b2Impl, b3Impl⟩ => ⟨a, d, b1Impl, b2Impl.trans l2Impl, fun i j => AevalIdentityDenseConditionCondition.P.mono (b3Impl i j) (by rwa [pow_one, pow_one])⟩
  refine ⟨⟨t.trans l1, t2.trans l1, univPiFinset.trans l1⟩, fun y hy s => ?_⟩
  obtain ⟨P, δ, idealInProof_2⟩ := idealInProof_2 y hy s.1
  obtain ⟨U, u⟩ := tr D g l r τ B q m V R y Z _ P n1 h z hy s t t1 t2 t3Impl idealInProof_2.hP
  obtain ⟨U', u1, primrecGtUnpair⟩ := submoduleEqMatrix_2 h z hy u t t2 univPiFinset
  obtain ⟨j1Impl, -, j2Impl, -⟩ := (coefficientNormInProof_2 g).1 _ (mvPolynomialPolynomial_3 h hy)
  have cs := (nu D n1 y hy.1 y hy.1).2.2.2.2.2.2.2
  refine ⟨P, δ, idealInProof_2.mono (by linarith) l1, ?_, finsuppAntidiagIffDegree (sp _ _ _ U' _ _ _ (by simp) t' (SiegelModularVarieties.MumfordTateBounds.T.mulInvRoot δ) j2Impl
    (by rw [pow_three, j1Impl, mul_neg_one]) u1 fun A a => ⟨fun i j => ?_, (primrecGtUnpair A a).2.2.2, ?_⟩)⟩
  · rw [homogeneousComponentEqBind, comapIdentityEqOfRealHom]
    refine finsuppAntidiagIffDegree (sp _ _ _ (ad D.L ℤ '' U) _ _ _ (by simp; omega) t' P.mul_inv (matrixPosDef (yMemPts hy.1)) (yMemPts hy.1).1
      (Submodule.mem_comap (f := matrixInProof_14 D.L ℝ).1 (Submodule.span_le.2 ?_ u.1)) ?_)
    · rintro _ ⟨a, m, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨a, m, rfl⟩, (cardIdentityIdentity a).symm⟩
    rintro _ ⟨a, m, rfl⟩
    obtain ⟨-, a2, a3, a4Impl⟩ := u.2 a m
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · rw [mul_assoc]
      refine (isTranscendenceBasisEqTrdeg hy.1 (fun v w => (cs v w).2) t t1 (k := c' + 1) (fun i => (idealInProof_2.hP i).trans (le_self_pow₀ (one_le_two.trans t)
        (by omega))) (w := ad D.L ℤ a *ᵥ P.1ᵀ j) ?_ i).trans (idealBound t (by nlinarith))
      rw [cardIdentityCast, show (ad D.L ℤ a).map _ = _ from (cardIdentityIdentity a).symm]
      exact (cs _ _).1.trans (mulLePow_12 t a3 ((idealInProof_2.hP j).trans_eq (pow_one T).symm) (submoduleCardGtLe hy.1 _))
    · rintro _ ⟨a', m', rfl⟩
      exact aIdentity_20 (by rw [mulIdentity_21, mulIdentity_21, ← cardIdentityIdentity, ← cardIdentityIdentity, ← sub_eq_zero, ← mulIdentity_3, a4Impl a' m', valueEqZero])
    · have := mulIdentity_3 (L := D.L) y (cardIdentity_2 a)
      rw [a2, valueEqZero] at this
      rw [← cardIdentityIdentity, PureShimura.L.matrixInProof_17, matrixInProof_21]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • (isKillingDistinct D.L ℝ * (this * ad D.L ℝ y + ad D.L ℝ y * this)) -
        mulIdentity_13 (L := D.L) (cardIdentity_2 a) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)
  · have := idealInProof_2.hA _ (primrecGtUnpair A a).1 i j
    rw [← mulIdentity_21, ← mulIdentity_21, matrixIdentity_117 (mvPolynomialPolynomial_3 h hy) (primrecGtUnpair A a).1 (primrecGtUnpair A a).2.1] at this
    exact powBoundInProof_85 t (this.trans ((mul_le_mul_of_nonneg_left (primrecGtUnpair A a).2.2.1 (by linarith)).trans ((pow_succ' _ _).ge.trans (idealBound t (by omega)))))
  · have : _ = _ := (primrecGtUnpair A a).1
    rw [SiegelModularVarieties.matrixInProof_17]
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -this * ofRealIdentity (τ y) - J (Fin g) ℝ * (primrecGtUnpair A a).2.1
end PureShimura.InvariantKernel.R.H
namespace PureShimura.InvariantKernel.R.H
open Matrix Complex PureShimura.L
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity matrixInProof_36 matrixInProof_37 toR derivationInProof matrixInProof_33 SubringIsHomogeneousOneData grpOver coefficientNormInProof_2 zmultiplesInProof)
open SiegelModularVarieties.ThetaGaloisAction (matrixInProof_12)
open W (subgroupRingAut matrixInProof_6 aevalIff_2 SecNilIsNilpotentSecData IsStarProjectionCondition DenMatrixCondition)
open AutomorphicForms (cardEqT kroneckerMapEqTrace adjoinEqA)
open mvPolynomialInProof_2 (starIdentity_3)
open W (submoduleAddSubmonoid)
open SiegelModularVarieties.MumfordTateBounds.T (mulIdentity_21 mulEqOne_13)
variable {D : Dt} {g B : ℕ} {q : ℚ} {l : FlipCondition D.n ℚ} {r : Fin D.n → matrixSymplecticGroup g ℚ} {τ : MatrixMvPolynomialCondition D.n ℝ → Pt g} {x y : MatrixMvPolynomialCondition D.n ℝ} {B₀ : FrameMatrix D.L D.y₀}
  {T : ℝ} {σ : Pt g}
section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {P P' : Matrix ι ι ℤ} {H : Matrix ι ι ℂ}
theorem continuousLinearMapProj (s : subringInProof_5 T P P' H) (e : P * P' = 1) : ∃ d : ℕ, 0 < d ∧ ∀ T' : ℝ, T ≤ T' → 2 ≤ T' → Fintype.card ι ≤ T' →
    ProjectiveVarietiesCondition_4 T' 4 ((2 * d ^ 2 : ℂ) • (matrixInProof_49 P' * noncommRing H * matrixInProof_49 P)) ∧ ProjectiveVarietiesCondition_4 T' 4 ((2 * d ^ 2 : ℂ) • (matrixInProof_49 P' * noncommRing_2 H * matrixInProof_49 P)) := by
  obtain ⟨-, d, d0, d1, d2⟩ := s
  refine ⟨d, d0, fun T' k t c => ?_⟩
  replace d2 : ProjectiveVarietiesCondition_4 T' 1 _ := fun i j => AevalIdentityDenseConditionCondition.P.mono (d2 i j) (by rwa [pow_one, pow_one])
  have e' : matrixInProof_49 P * matrixInProof_49 P' = 1 := by rw [← map_mul, e, map_one]
  have a : ∀ n : ℤ, |(n : ℝ)| ≤ T' ^ 1 → ProjectiveVarietiesCondition_4 T' 4 (_ * _ + (n : ℂ) • _) := fun n h i j =>
    haddImpl t (d2.mul t c d2 i j) (hupImpl t (houseBound_3 t (hint n h) (d2 i j)))
  rw [← mulIdentity_119 e', ← mulIdentity_148 e']
  generalize matrixInProof_49 P' * H * matrixInProof_49 P = X at a
  constructor
  · convert a (-d) (by simpa using d1.trans k) using 1
    rw [noncommRing]; push_cast; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)
  · convert a d (by simpa using d1.trans k) using 1
    rw [noncommRing_2]; push_cast; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)
theorem vEqZero {F : Matrix ι d ℂ} {L : Matrix d ι ℂ} (h : (L * F).det ≠ 0) (p : noncommRing H = F * ((L * F)⁻¹ * L)) (s : subringInProof_5 T P P' H) (e : P * P' = 1) :
    ∃ U : Matrix d d ℂ, U.det ≠ 0 ∧ ContinuousDifferentiableCondition comapIffValuation_2.toSubring (F * U) ∧ ∀ T' : ℝ, T ≤ T' → 2 ≤ T' → Fintype.card ι ≤ T' →
      ProjectiveVarietiesCondition_4 T' 4 (matrixInProof_49 P' * (F * U)) := by
  obtain ⟨d, d0, k⟩ := continuousLinearMapProj s e
  obtain ⟨I, hI⟩ := detNeZero_2 (L := L * matrixInProof_49 P) (F := matrixInProof_49 P' * F) (by rwa [Matrix.mul_assoc, matrixEqM e])
  have a : F * ((2 * d ^ 2 : ℂ) • ((L * F)⁻¹ * (L * matrixInProof_49 P).submatrix id I)) = (2 * d ^ 2 : ℂ) • (noncommRing H * matrixInProof_49 P).submatrix id I := by
    rw [Matrix.mul_smul, p, Matrix.mul_assoc, Matrix.mul_assoc]; rfl
  refine ⟨(2 * d ^ 2 : ℂ) • ((L * F)⁻¹ * (L * matrixInProof_49 P).submatrix id I), by simp [hI, h, d0.ne'], ?_, fun T' k1Impl k2Impl k3 i j => ?_⟩ <;> rw [a]
  · exact fun i j => mul_mem (mul_mem (ofNat_mem _ 2) (pow_mem (natCast_mem _ d) 2)) ((toSubringInProof_6 s.1).mul (matrixInProof_284 _ P) _ _)
  rw [Matrix.mul_smul]
  exact (Matrix.mul_assoc (matrixInProof_49 P') (noncommRing H) (matrixInProof_49 P) ▸ (k T' k1Impl k2Impl k3).1 :) i (I j)
theorem ProjectiveVarietiesCondition_4.isIntegrallyClosedMvPolynomial {k : ℕ} {G : Matrix ι d ℂ} (h : ProjectiveVarietiesCondition_4 T k (matrixInProof_49 P' * G)) (e : P * P' = 1) : ContinuousDifferentiableCondition isIntegrallyClosedMvPolynomial G :=
  matrixEqM (M := G) e ▸ (matrixInProof_284 _ P).mul fun i j => (h i j).1
theorem evalEqZero {e : ℕ} (t : 2 ≤ T) (c : Fintype.card ι ≤ T) (c' : e ≤ T) (p : P * P' = 1) {G : Matrix ι (Fin e) ℂ}
    (h : ProjectiveVarietiesCondition_4 T 4 (matrixInProof_49 P' * G)) {M : Matrix (Fin e) ι ℂ} (m : ProjectiveVarietiesCondition_4 T 6 (M * matrixInProof_49 P)) : PowLePowRightOneLeTwoCondition (T ^ 10) (M * G).det := by
  rw [← matrixEqM (M := G) p, ← Matrix.mul_assoc]
  exact (m.mul t c (h.up t)).det t c'
theorem matrixExp_3 {e : ℕ} (t : 2 ≤ T) (c : Fintype.card ι ≤ T) (c' : e ≤ T) (p : P * P' = 1) {Q Q' : Matrix ι ι ℤ} (p' : Q * Q' = 1)
    {G G' : Matrix ι (Fin e) ℂ} (h : ProjectiveVarietiesCondition_4 T 4 (matrixInProof_49 P' * G)) (h' : ProjectiveVarietiesCondition_4 T 4 (matrixInProof_49 Q' * G')) (K : Matrix ι ι ℤ) :
    matrixInProof_16 (Real.exp (T ^ 19) - 1) (Gᴴ * matrixInProof_49 K * G').det := by
  have t0 := zero_le_two.trans t
  obtain ⟨L, l1, l2Impl⟩ := AevalIdentityDenseConditionCondition.expMembership_4 (B' := T ^ 4) .univ (f := Sum.elim (fun x : ι × Fin e => star ((matrixInProof_49 P' * G) x.1 x.2))
    fun x : ι × Fin e => (matrixInProof_49 Q' * G') x.1 x.2) (fun x _ => x.rec (fun _ => starInProof_3 (h _ _)) fun _ => h' _ _) (by positivity) (by positivity) (by
      simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul]
      linarith [mul_le_mul c c' e.cast_nonneg t0, subInProof_7 t 2, idealBound t (show 2 + 1 ≤ 4 by omega), AevalIdentityDenseConditionCondition.valueNeZero_15 (T ^ 4), sq T])
  refine ⟨L, l1.mono (sub_le_sub_right (Real.exp_le_exp.2 ((subInProof_7 t 4).trans (idealBound t (by omega)))) 1), ?_⟩
  rw [← matrixEqM (M := G) p, ← matrixEqM (M := G') p', conjTranspose_mul]
  exact ContinuousDifferentiableCondition.det (S := L.toSubring) (((ContinuousDifferentiableCondition.mul (fun i j => l2Impl (.inl (j, i)) (Finset.mem_univ _)) fun i j =>
    Set.mem_of_eq_of_mem (star_intCast (R := ℂ) (P j i)) (intCast_mem L.toSubring (P j i))).mul (matrixInProof_284 _ K)).mul
      ((matrixInProof_284 _ Q).mul fun i j => l2Impl (.inr (i, j)) (Finset.mem_univ _)))
theorem rowIdentity {e : ℕ} (t : 2 ≤ T) (c : Fintype.card ι ≤ T) (c' : e ≤ T) (p : P * P' = 1) {G : Matrix ι (Fin e) ℂ}
    (h : ProjectiveVarietiesCondition_4 T 4 (matrixInProof_49 P' * G)) {K : Matrix ι ι ℤ} (k : ∀ i j, |((Pᵀ * (K * P)) i j : ℝ)| ≤ T ^ 1) : PowLePowRightOneLeTwoCondition (T ^ 19) (Gᴴ * matrixInProof_49 K * G).det :=
  hupImpl t (evalEqZero t c c' p h (by
    convert h.addBound_2.mul t c (ProjectiveVarietiesCondition_4.up t (M := matrixInProof_49 (Pᵀ * (K * P))) fun i j => hint _ (k i j)) using 1
    rw [map_mul, map_mul, ← Matrix.mul_assoc, SiegelModularVarieties.ThetaGaloisAction.matrixIdentity_75, ← matrixIdentity_426, ← conjTranspose_mul, matrixEqM p, Matrix.mul_assoc]))
end
theorem detNeEval (h : submonoidEnd_2 D l r τ B q) {m V R} (z : Zd l r m V R) (hx : x ∈ subgroupRingAut D (matrixInProof_6 l)) {P δ} (k : NormedAddCommGroupNormedSpaceAddData D τ x T P δ)
    (s : subringInProof_5 T P.1 P⁻¹.1 (homogeneousComponentEqBind D.L (comapIdentity x))) (t : 2 ≤ T) (t1 : D.n ≤ T) (t2 : m ≤ T) (t3Impl : B + q ≤ T) : ∃ Ξ : FlipCondition D.n ℂ,
      (∀ ξ, (prodIdentity_3 l *ᵥ ξ = ξ ∧ D.pm x *ᵥ ξ = ξ) ↔ ∃ a, Ξ *ᵥ a = ξ) ∧ (∀ a : MatrixMvPolynomialCondition D.n ℕ, ContinuousDifferentiableCondition isIntegrallyClosedMvPolynomial (D.e2 (Ξ *ᵥ fun i => a i))) ∧
      ∀ i, ProjectiveVarietiesCondition_4 T 8 (matrixInProof_49 δ.1 * zMod_7 r (Ξᵀ i) * matrixInProof_49 δ⁻¹.1) := by
  obtain ⟨d, d0, a⟩ := continuousLinearMapProj s P.mul_inv
  replace a := (a T le_rfl t (by simpa using t1)).2
  have e : matrixInProof_49 V * (matrixInProof_49 P.1 * ((2 * d ^ 2 : ℂ) • (matrixInProof_49 P⁻¹.1 * noncommRing_2 (homogeneousComponentEqBind D.L (comapIdentity x)) * matrixInProof_49 P.1))) =
      (2 * d ^ 2 * m : ℂ) • ((1 + prodIdentity_3 l) * D.pm x * matrixInProof_49 P.1) := by
    rw [mul_smul_comm, mul_assoc, matrixEqM P.mul_inv, ← comapIdentityIdentity_5, ← SiegelModularVarieties.ThetaGaloisAction.matrixIdentity_55 V, show SiegelModularVarieties.ThetaGaloisAction.matrixInProof_6 V = _ from z.hV, Nat.cast_smul_eq_nsmul,
      map_nsmul, map_add, map_one, ← Nat.cast_smul_eq_nsmul ℂ, smul_mul_smul_comm, mul_comm (m : ℂ), mul_assoc (1 + prodIdentity_3 l)]
    rfl
  generalize (2 * d ^ 2 : ℂ) • (matrixInProof_49 P⁻¹.1 * noncommRing_2 (homogeneousComponentEqBind D.L (comapIdentity x)) * matrixInProof_49 P.1) = Y at a e
  have c := (secEqProd h).pm (m := D.mem) (m' := D.mem) x
  have l2Impl := (secEqProd h).polynomialEqMvPolynomial
  have i2Impl := mulIdentity_150 (yMemPts hx.1)
  rw [hx.2, A.Is.ofRealIdentity_8] at c
  refine ⟨(2 * m : ℂ) • (matrixInProof_49 V * (matrixInProof_49 P.1 * Y)), fun ξ => ⟨fun ⟨f1, f2⟩ => ⟨(2 * m * (2 * d ^ 2 * m) * 2 : ℂ)⁻¹ • matrixInProof_49 P⁻¹.1 *ᵥ ξ, ?_⟩, ?_⟩,
    fun a' => ?_, fun i => ?_⟩
  · rw [e, smul_smul, smul_mulVec, mulVec_smul, mulVec_mulVec, mul_assoc _ (matrixInProof_49 P.1), ← map_mul, P.mul_inv, map_one, mul_one,
      ← mulVec_mulVec, f2, add_mulVec, one_mulVec, f1, ← two_smul ℂ, smul_comm, smul_smul _ (2 : ℂ), inv_smul_smul₀]
    simp [d0.ne', z.m0.ne']
  · rintro ⟨a, rfl⟩
    rw [e, smul_smul, mulVec_mulVec, mulVec_mulVec, mul_smul_comm, mul_smul_comm]
    constructor <;> congr 2
    · linear_combination (norm := noncomm_ring) l2Impl * D.pm x * matrixInProof_49 P.1
    · linear_combination (norm := noncomm_ring) (i2Impl + c * prodIdentity_3 l * D.pm x + prodIdentity_3 l * D.pm x * l2Impl * D.pm x + prodIdentity_3 l * i2Impl) * matrixInProof_49 P.1
  · have y1Impl : ContinuousDifferentiableCondition isIntegrallyClosedMvPolynomial (ad D.L ℂ (((m : ℂ) • (matrixInProof_49 V * (matrixInProof_49 P.1 * Y))) *ᵥ fun i => a' i)) := fun i j => by
      rw [ad, Matrix.sum_apply]
      refine sum_mem fun k _ => mul_mem ?_ (intCast_mem _ _)
      rw [mulVec, dotProduct]
      exact sum_mem fun s _ => mul_mem (mul_mem (natCast_mem _ m) ((matrixInProof_284 isIntegrallyClosedMvPolynomial V).mul ((matrixInProof_284 _ P.1).mul
        fun i j => (a i j).1) k s)) (natCast_mem _ _)
    rw [mul_smul, smul_mulVec, Dt.e2, matrixMapSmulEq]
    generalize ad D.L ℂ _ = X at y1Impl
    rw [show 1 + (2 : ℂ) • X + (2 : ℂ)⁻¹ • ((2 : ℂ) • X) ^ 2 = matrixInProof_49 1 + (X + X) + (X * X + X * X) by rw [map_one]; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)]
    exact fun i j => add_mem (add_mem (matrixInProof_284 _ 1 i j) (add_mem (y1Impl i j) (y1Impl i j))) (add_mem (y1Impl.mul y1Impl i j) (y1Impl.mul y1Impl i j))
  · have y2 : matrixInProof_49 δ.1 * zMod_7 r (((2 * m : ℂ) • (matrixInProof_49 V * (matrixInProof_49 P.1 * Y)))ᵀ i) * matrixInProof_49 δ⁻¹.1 =
        ∑ j, (2 * Y j i) • matrixInProof_49 (δ.1 * algebraMapEqSingle R (V *ᵥ P.1ᵀ j) * δ⁻¹.1) := by
      rw [show ((2 * m : ℂ) • (matrixInProof_49 V * (matrixInProof_49 P.1 * Y)))ᵀ i = ∑ j, (2 * Y j i) • comapIdentity ((m : ℝ) • cardIdentity_2 (V *ᵥ P.1ᵀ j)) from funext fun s => by
        rw [← mul_assoc, ← map_mul, transpose_apply, Matrix.smul_apply, mul_apply, Finset.smul_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ => by
          rw [SiegelModularVarieties.ThetaGaloisAction.matrixIdentity_70, show (V * P.1) s j = (V *ᵥ P.1ᵀ j) s from rfl]
          simp only [comapIdentity, cardIdentity_2, isAdicCompleteIdeal, zeroLocusGt, Pi.smul_apply, smul_eq_mul]
          push_cast
          ring,
        map_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_smul, ← matrixEqZMod_3, map_smul, ← z.hR, map_mul, map_mul, mul_smul_comm, smul_mul_assoc, ← SiegelModularVarieties.ThetaGaloisAction.matrixIdentity_55 (algebraMapEqSingle _ _)]; rfl
    intro u v
    rw [y2, Matrix.sum_apply]
    refine hupImpl t (scaleRootsIffEval t (by simpa using t1) fun j =>
      houseBound_3 t (houseBound_3 t (hupImpl t (hint (k := 1) 2 (by simpa using t))) (a j i)) (hint _ (powBoundInProof_85 t ?_)))
    obtain ⟨f1, f2⟩ := z.aevalEqU h hx (P.1ᵀ j)
    obtain ⟨f3Impl, f4⟩ := z.dNotMemAdjoin h hx f1
    have := k.hA _ f3Impl u v
    have n0 := submoduleCardGtLe hx.1 (cardIdentity_2 (P.1ᵀ j))
    have n1 := submoduleCardGtLe hx.1 (cardIdentity_2 (V *ᵥ P.1ᵀ j))
    rw [← mulIdentity_21, ← mulIdentity_21] at this
    refine this.trans (le_trans ?_ (idealBound t (k := 9) (by omega)))
    calc _ ≤ T * (T * (T ^ 2 * (T ^ 2 * (T ^ 2 * T)))) := by
          gcongr
          refine f4.trans ?_
          gcongr
          refine f2.trans ?_
          gcongr
          exacts [by nlinarith, k.hP j]
      _ = _ := by ring
theorem inlIdentity_10 (k : ModelClosedConditionCondition) (fractionRingAlgebraMap : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) : PrimrecPrimrecRelCondition_2 → MemPtsSubMembershipCondition → ContainsSpecialLinearCardCondition_4 → SubsemiringDepMatrixCondition → SubsemiringDepAevalIffCondition_2 → PosDefSubmoduleCondition → MatrixInjOnCondition → IntermediateFieldAevalIffCondition := fun nu morSubalgebraEndGt mvPolynomialInProof_15 polynomialMvPolynomial topEquivFin sp _ p b n g q => by
  obtain ⟨c₁, sc⟩ := mvPolynomialEqAeval_2 fractionRingAlgebraMap nu morSubalgebraEndGt mvPolynomialInProof_15 sp n g q
  obtain ⟨c₂, st⟩ := commuteRefl polynomialMvPolynomial topEquivFin n g q
  obtain ⟨_, -, nu⟩ := nu n
  obtain ⟨c, e1, e2, e3Impl⟩ : ∃ c, (c₂ + 1 + 1) * c₁ ≤ c ∧ c₁ ≤ c ∧ n + (g + g) + p + b + (g + g) ^ g + 23 ≤ c :=
    ⟨_, Nat.le_add_right _ (c₁ + (n + (g + g) + p + b + (g + g) ^ g + 23)), by omega, by omega⟩
  refine ⟨c, fun D l r τ B n1 s1 k1Impl h 𝒥 B₀ hB ⟨⟨a, _⟩, ⟨C, C0, e⟩, _⟩ => ?_⟩
  obtain e | ⟨x, hx⟩ := (subgroupRingAut D (matrixInProof_6 l)).eq_empty_or_nonempty
  · exact ⟨1, one_ne_zero, fun T y f s => (e.le ⟨s.1.1, f⟩).elim⟩
  obtain ⟨C, P⟩ := existsAddSubmonoid h hB k a C0 e
  obtain ⟨x, hx, Z, SubmoduleMatrixCondition_2, mvPolynomialBound_2⟩ := st D l r τ B n1 s1 k1Impl h x hx
  obtain ⟨m, V, R, z, sc⟩ := sc D l r τ B n1 s1 k1Impl h
  have g2 := fun y hy => matrixEqZero_34 (grpOver (τ y)) (τ y) ▸ grpOverNeZero_2 (mvPolynomialPolynomial_3 h hy)
  obtain ⟨P', δ', k', s1', s2'⟩ := (sc Z _ le_rfl).2 x hx mvPolynomialBound_2
  obtain ⟨U', hHuIdentity, ofRealInv_2, hDivisors⟩ := vEqZero (starIdentityDistinct hB hx.1).1 ((comapIdentityIdentity_2 D x).symm.trans (starIdentityDistinct hB hx.1).2) s1' P'.mul_inv
  obtain ⟨W', hNormIdentity_3, hSuccIdentity, hConstMulIdentity⟩ := vEqZero (g2 x hx) (matrixIdentity_253 (mvPolynomialPolynomial_3 h hx)) s2' (SiegelModularVarieties.MumfordTateBounds.T.mulInvRoot δ')
  have c0 : ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), ∀ {u w : ℂ}, u ≠ 0 → w ≠ 0 → 𝒥 y * w ^ b / u ^ p ≠ 0 := fun y hy u w u0 finsuppStrictBound => by
    simp [(P.2 y hy).1, u0, finsuppStrictBound]
  refine ⟨(𝒥 x * W'.det ^ b / U'.det ^ p)⁻¹, inv_ne_zero (c0 x hx hHuIdentity hNormIdentity_3), fun T₀ y f s T₁ l1 => ?_⟩
  have hy : y ∈ subgroupRingAut D (matrixInProof_6 l) := ⟨s.1.1, f⟩
  have l2Impl : ((B : ℝ) + Z + 2) ^ c₁ ≤ T₁ := by
    have := Nat.le_self_pow (Nat.add_one_ne_zero c₂) (B + 2)
    have := Nat.pow_le_pow_left (show B + Z + 2 ≤ (B + 2) ^ (c₂ + 1 + 1) by
      have := SubmoduleMatrixCondition_2.trans (Nat.pow_le_pow_right (by omega) (c₂.le_add_right 1)); rw [pow_succ, mul_add]; omega) c₁
    exact_mod_cast this.trans ((pow_mul _ _ _).ge.trans ((Nat.pow_le_pow_left (by omega) _).trans
      ((Nat.pow_le_pow_right (by omega) e1).trans l1)))
  have expLeNorm : ∀ k : ℕ, k ≤ c → (k : ℝ) ≤ T₁ := fun k l => Nat.cast_le.2 (l.trans (Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left (by omega) c).trans l1)))
  obtain ⟨⟨t, t2, t3Impl⟩, sc⟩ := sc T₀ T₁ (by exact_mod_cast (Nat.pow_le_pow_right (by omega) e2).trans l1)
  obtain ⟨P₁, δ, k₁, s1, s2⟩ := sc y hy s
  obtain ⟨U, u0, u1, primrecGtUnpair⟩ := vEqZero (starIdentityDistinct hB hy.1).1 ((comapIdentityIdentity_2 D y).symm.trans (starIdentityDistinct hB hy.1).2) s1 P₁.mul_inv
  obtain ⟨W, finsuppStrictBound, w1Impl, w2Impl⟩ := vEqZero (g2 y hy) (matrixIdentity_253 (mvPolynomialPolynomial_3 h hy)) s2 (SiegelModularVarieties.MumfordTateBounds.T.mulInvRoot δ)
  have d1 := expLeNorm (Fintype.card (Fin D.n)) (by simp; omega)
  have d2 := expLeNorm (Fintype.card (idealMvPowerSeries_2 g)) (by simp; omega)
  have d3 := expLeNorm (complexDimension D.L D.y₀) ((Nat.div_le_self _ _).trans ((rank_le_width _).trans (by omega)))
  have mulLePow := expLeNorm g (by omega)
  replace primrecGtUnpair := primrecGtUnpair _ le_rfl t d1
  replace hDivisors := hDivisors _ l2Impl t d1
  replace w2Impl := w2Impl _ le_rfl t d2
  replace hConstMulIdentity := hConstMulIdentity _ l2Impl t d2
  replace k' := k'.mono (by positivity) l2Impl
  obtain ⟨Ξ, x1, x2Impl, powBoundInProof_2⟩ := detNeEval h z hx k' ⟨s1'.1, s1'.2.imp fun d ⟨b1Impl, b2Impl, b3Impl⟩ => ⟨b1Impl, b2Impl.trans l2Impl, fun i j =>
    AevalIdentityDenseConditionCondition.P.mono (b3Impl i j) (by rwa [pow_one, pow_one])⟩⟩ t (expLeNorm _ (by omega)) t2 t3Impl
  have subringInProof_22 : ∀ x ∈ subgroupRingAut D (matrixInProof_6 l), ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), ∀ ξ, prodIdentity_3 l *ᵥ ξ = ξ ∧ D.pm x *ᵥ ξ = ξ → ∀ (U : FlipCondition (complexDimension D.L D.y₀) ℂ) (W : Pt g)
      (U' : FlipCondition (complexDimension D.L D.y₀) ℂ) (W' : Pt g), U.det ≠ 0 → U'.det ≠ 0 → 𝒥 x * W'.det ^ b / U'.det ^ p * star (𝒥 y * W.det ^ b / U.det ^ p) *
        ((starIdentity_3 D B₀ y * U)ᴴ * matrixInProof_49 (isKillingDistinct D.L ℤ) * (D.e2 ξ * (starIdentity_3 D B₀ x * U'))).det ^ p =
      C * ((matrixInProof_37 (τ y) * W)ᴴ * matrixInProof_49 (J (Fin g) ℤ) * ((1 + zMod_7 r ξ) * (matrixInProof_37 (τ x) * W'))).det ^ b := fun x hx y hy ξ f U W U' W' u u' => by
    have := star_ne_zero.2 u
    rw [detEqStar, detEqStar, matrixIdentity_305, matrixIdentity_479, (inlInr_3 (mvPolynomialPolynomial_3 h hy).1).1, star_div₀, star_mul', star_pow, star_pow, mul_pow, mul_pow]
    field_simp
    linear_combination W'.det ^ b * star W.det ^ b * P.ext h hB hx hy f.1 f.2
  have e0 : D.e2 0 = 1 := by simp [Dt.e2, valueEqZero]
  have p0 := fun y hy => subringInProof_22 y hy y hy 0 ⟨mulVec_zero _, mulVec_zero _⟩
  simp only [e0, map_zero, add_zero, Matrix.one_mul] at p0
  have zeroLeInr : ∀ {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {G G' : Matrix ι d ℂ} (K : Matrix ι ι ℤ), ContinuousDifferentiableCondition comapIffValuation_2.toSubring G →
    ContinuousDifferentiableCondition comapIffValuation_2.toSubring G' → (Gᴴ * matrixInProof_49 K * G').det ∈ comapIffValuation_2 := fun K a b => ContinuousDifferentiableCondition.det ((ContinuousDifferentiableCondition.mul (fun i j => starMembership (a j i)) (matrixInProof_284 _ K)).mul b)
  have castAddNeNatAdd_2 : ∀ {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {F F' : Matrix ι d ℂ} {K : Matrix ι ι ℂ} {U U' : Matrix d d ℂ},
      (Fᴴ * K * F').det ≠ 0 → U.det ≠ 0 → U'.det ≠ 0 → ((F * U)ᴴ * K * (F' * U')).det ≠ 0 := fun {_ _ _ _ _ _ F F' K U U'} a b c => by
    have := detEqStar F F' K 1 U U'
    rw [Matrix.one_mul, Matrix.one_mul] at this
    exact this ▸ mul_ne_zero (mul_ne_zero (star_ne_zero.2 b) a) c
  have topEquivFin : ∀ x ∈ subgroupRingAut D (matrixInProof_6 l), ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), ((matrixInProof_37 (τ y))ᴴ * matrixInProof_49 (J (Fin g) ℤ) * matrixInProof_37 (τ x)).det ≠ 0 := fun x hx y hy => by
    rw [matrixIdentity_305, (inlInr_3 (mvPolynomialPolynomial_3 h hy).1).1, matrixEqZero_34]; exact grpOverNeZero h hx hy
  have cardFactorial : ∀ y ∈ D.X, ∀ u v, instValuationSubringMax D y (cardIdentity_2 u) ≤ T₁ → instValuationSubringMax D y (cardIdentity_2 v) ≤ T₁ → |((u ⬝ᵥ isKillingDistinct D.L ℤ *ᵥ v : ℤ) : ℝ)| ≤ T₁ ^ 1 := fun y hy u v a b =>
    powBoundInProof_85 t ((cardIdentityIdentity_3 u v ▸ ((nu D n1 y hy y hy).2.2.2.2.2.2.2 _ _).2 :).trans (mulLePow_12 t (a.trans_eq (pow_one _).symm)
      (b.trans_eq (pow_one _).symm) (submoduleCardGtLe hy _)))
  have finValuation : ∀ δ : SiegelModularVarieties.submoduleAddSubmonoid g, ∀ i j, |((δ.1ᵀ * (J (Fin g) ℤ * δ.1)) i j : ℝ)| ≤ T₁ ^ 1 := fun δ i j => by
    rw [← mul_assoc, SymplecticGroup.mem_iff'.1 δ.2, pow_one]
    refine le_trans ?_ (one_le_two.trans t)
    rcases i with i | i <;> rcases j with j | j <;> simp [J, one_apply] <;> split_ifs <;> simp
  have singleIdentity : ∀ a, matrixInProof_49 δ'.1 * (matrixInProof_37 (τ x) * W') + ∑ k, a k • (matrixInProof_49 δ'.1 * zMod_7 r (Ξᵀ k) * matrixInProof_49 δ'⁻¹.1 * (matrixInProof_49 δ'.1 * (matrixInProof_37 (τ x) * W'))) =
      matrixInProof_49 δ'.1 * ((1 + zMod_7 r (Ξ *ᵥ a)) * (matrixInProof_37 (τ x) * W')) := fun a => by
    rw [show Ξ *ᵥ a = ∑ k, a k • Ξᵀ k from funext fun i => by simp [mulVec, dotProduct, mul_comm], map_sum, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_add, Matrix.sum_mul, Matrix.mul_sum]
    simp only [Matrix.mul_assoc, matrixEqM (SiegelModularVarieties.MumfordTateBounds.T.mulInvRoot δ'), map_smul, Matrix.smul_mul, Matrix.mul_smul]
  obtain ⟨d, d0, valuationIdentity_8, valueEqZero_18⟩ := matrixIdentity_53 t (expLeNorm _ (by simp; omega)) (k := 15) (x := detLeVecCons (matrixInProof_49 δ'.1 * (matrixInProof_37 (τ y) * W)))
    (v := fun a : Fin D.n → Fin (Fintype.card (Fin g) + 1) => detLeVecCons (matrixInProof_49 δ'.1 * ((1 + zMod_7 r (Ξ *ᵥ fun i => (a i : ℕ))) * (matrixInProof_37 (τ x) * W'))))
    (fun a I => ProjectiveVarietiesCondition_4.det t mulLePow fun i j => by
      rw [← singleIdentity, submatrix_apply, Matrix.add_apply, Matrix.sum_apply]
      exact haddImpl t (hupImpl t (hConstMulIdentity _ _)) (scaleRootsIffEval t d1 fun k => houseBound_3 t (hupImpl t (hint (k := 1) (a k : ℕ) (by
        simpa using expLeNorm (a k) (by have := (a k).2; simp at this; omega)))) ((powBoundInProof_2 k).mul t d2 (hConstMulIdentity.up t) _ _))) (by
      obtain ⟨a, ha⟩ := (x1 _).1 (rNeAlgebraMap h hy hx)
      obtain ⟨Y, y1Impl, y2⟩ := matrixEqExp h hy hx
      have y0Impl : (Y * W').det ≠ 0 := det_mul Y W' ▸ mul_ne_zero (right_ne_zero_of_mul (by rw [← det_mul, y2]; exact grpOverNeZero_2 (mvPolynomialPolynomial_3 h hx))) hNormIdentity_3
      rw [← mul_nonsing_inv_cancel_left _ W y0Impl.isUnit, ← Matrix.mul_assoc (matrixInProof_37 _), ← Matrix.mul_assoc (matrixInProof_37 _), ← y1Impl, ← ha,
        Matrix.mul_assoc (1 + _), ← Matrix.mul_assoc (matrixInProof_49 _), mulEqDet_4]
      simp only [← singleIdentity]
      exact Submodule.smul_mem _ _ (normLePow _ _ _))
    fun I => ContinuousDifferentiableCondition.det (S := isIntegrallyClosedMvPolynomial) fun i j => (matrixInProof_284 _ _).mul (w2Impl.isIntegrallyClosedMvPolynomial (SiegelModularVarieties.MumfordTateBounds.T.mulInvRoot δ)) _ _
  obtain ⟨E, subalgebraInProof_4, E1Impl, E2⟩ := matrixIdentity_3 t (expLeNorm p (by omega)) (expLeNorm b (by omega)) (0 : Fin D.n → Fin (Fintype.card (Fin g) + 1))
    (c0 y hy u0 finsuppStrictBound) (c0 x hx hHuIdentity hNormIdentity_3)
    ⟨rowIdentity t d1 d3 P₁.mul_inv primrecGtUnpair fun i j => cardFactorial y hy.1 _ _ (k₁.hP i) (k₁.hP j), castAddNeNatAdd_2 (starIdentityDistinct hB hy.1).1 u0 u0, zeroLeInr _ u1 u1⟩
    ⟨rowIdentity t d2 mulLePow (SiegelModularVarieties.MumfordTateBounds.T.mulInvRoot δ) w2Impl (finValuation _), zeroLeInr _ w1Impl w1Impl⟩
    (rowIdentity t d1 d3 P'.mul_inv hDivisors fun i j => cardFactorial x hx.1 _ _ (k'.hP i) (k'.hP j))
    ⟨rowIdentity t d2 mulLePow (SiegelModularVarieties.MumfordTateBounds.T.mulInvRoot δ') hConstMulIdentity (finValuation _), castAddNeNatAdd_2 (topEquivFin x hx x hx) hNormIdentity_3 hNormIdentity_3⟩ ⟨valuationIdentity_8, d0⟩ (p0 y hy U W U W u0 u0) (p0 x hx U' W' U' W' hHuIdentity hHuIdentity)
    (fun a => ⟨subringInProof_22 x hx y hy (Ξ *ᵥ fun i => (a i : ℕ)) ((x1 _).2 ⟨_, rfl⟩) U W U' W' u0 hHuIdentity, ContinuousDifferentiableCondition.det (S := isIntegrallyClosedMvPolynomial) ((ContinuousDifferentiableCondition.mul (fun i j =>
      IsIntegral.map (starRingEnd ℂ).toIntAlgHom (primrecGtUnpair.isIntegrallyClosedMvPolynomial P₁.mul_inv j i)) (matrixInProof_284 _ _)).mul ((x2Impl _).mul (hDivisors.isIntegrallyClosedMvPolynomial P'.mul_inv)))⟩) (by
      simp only [Pi.zero_apply, Fin.val_zero, Nat.cast_zero, ← Pi.zero_def, mulVec_zero, e0, map_zero, add_zero, Matrix.one_mul]
      exact ⟨zeroLeInr _ u1 ofRealInv_2, zeroLeInr _ w1Impl hSuccIdentity, castAddNeNatAdd_2 (topEquivFin x hx y hy) finsuppStrictBound hNormIdentity_3, matrixExp_3 t d1 d3 P₁.mul_inv P'.mul_inv primrecGtUnpair hDivisors _,
        matrixExp_3 t d2 mulLePow (SiegelModularVarieties.MumfordTateBounds.T.mulInvRoot δ) (SiegelModularVarieties.MumfordTateBounds.T.mulInvRoot δ') w2Impl hConstMulIdentity _⟩) fun s hs => by
      have := valueEqZero_18 (s • fun I => ∏ j, ((matrixInProof_37 (τ y) * W)ᴴ * matrixInProof_49 (J (Fin g) ℤ) * matrixInProof_49 δ'⁻¹.1) j (I j))
      simp only [smul_dotProduct, ← prodGt_15, Matrix.mul_assoc _ (matrixInProof_49 δ'⁻¹.1), matrixEqM (SiegelModularVarieties.MumfordTateBounds.T.mulInvRoot δ'), smul_eq_mul] at this
      exact mul_left_comm d s _ ▸ this hs
  obtain ⟨I, hI⟩ := submatrixNeZero_3 (τ y) δ
  have fin : (T₁ : ℝ) ^ 23 ≤ (T₁ + 2) ^ c := (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (idealBound (by linarith) (by omega))
  refine ⟨Function.ne_iff.2 ⟨.inr ⟨_, fun j => (subInProof_38 (mvPolynomialPolynomial_3 h hy) δ k₁.hJImpl (I j)).1⟩, pow_ne_zero b hI⟩, E * W.det ^ b,
    mul_ne_zero subalgebraInProof_4 (pow_ne_zero _ finsuppStrictBound), ?_⟩
  rintro (S | S) <;> refine AevalIdentityDenseConditionCondition.P.mono ?_ fin
  · convert houseBound_3 t E2 (hupImpl t (hpowImpl t (expLeNorm p (by omega)) (evalEqZero t d1 d3 P₁.mul_inv primrecGtUnpair (M := (S.1.map (Int.cast : ℤ → ℂ))ᵀ * isKillingDistinct D.L ℂ)
      fun i j => hupImpl t (k := 1) ?_))) using 1
    · rw [Sum.elim_inl, mulIdentity_5, ← Matrix.mul_assoc, det_mul _ U, mul_pow]
      field_simp
    · convert hint _ (cardFactorial y hy.1 _ _ (S.2 i) (k₁.hP j)) using 1
      rw [Matrix.mul_assoc]
      simp [mul_apply, dotProduct, mulVec, isKillingDistinct, SiegelModularVarieties.ThetaGaloisAction.matrixIdentity_70]
  · convert houseBound_3 t E1Impl (hupImpl t (hpowImpl t (expLeNorm b (by omega)) (evalEqZero t d2 mulLePow (SiegelModularVarieties.MumfordTateBounds.T.mulInvRoot δ) w2Impl
      (M := (S.1.map (Int.cast : ℤ → ℂ))ᵀ * (J (Fin g) ℂ)ᵀ) fun i j => hupImpl t (k := 1) ?_))) using 1
    · rw [Sum.elim_inr, psImpl, ← Matrix.mul_assoc, det_mul _ W, ← (inlInr_3 (mvPolynomialPolynomial_3 h hy).1).2, ← det_transpose (_ * _ * _), transpose_mul,
        transpose_mul, transpose_transpose, Matrix.mul_assoc]
      ring
    · convert hint (-(S.1ᵀ i ⬝ᵥ J (Fin g) ℤ *ᵥ δ⁻¹.1ᵀ j)) (by
        convert (subInProof_38 (mvPolynomialPolynomial_3 h hy) δ k₁.hJImpl j).2 _ (S.2 i) using 1
        · generalize S.1 = S
          rw [Int.cast_neg, abs_neg, ← Matrix.map_J _ (Int.castRingHom ℝ)]
          simp [dotProduct, mulVec, matrixInProof_33, -Fintype.sum_sum_type, -Matrix.map_J]
        · exact pow_one _) using 1
      rw [J_transpose, ← matrixIdentity_305, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      simp [mul_apply, dotProduct, mulVec, SiegelModularVarieties.ThetaGaloisAction.matrixIdentity_70, -Fintype.sum_sum_type]
end PureShimura.InvariantKernel.R.H
namespace PureShimura.InvariantKernel.R.H
open Matrix Complex PureShimura.L
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity matrixInProof_36 matrixInProof_37 toR derivationInProof matrixInProof_33 SubringIsHomogeneousOneData grpOver coefficientNormInProof_2 zmultiplesInProof)
open SiegelModularVarieties.ThetaGaloisAction (matrixInProof_12)
open W (subgroupRingAut matrixInProof_6 aevalIff_2 SecNilIsNilpotentSecData IsStarProjectionCondition DenMatrixCondition)
open AutomorphicForms (cardEqT kroneckerMapEqTrace adjoinEqA)
open mvPolynomialInProof_2 (starIdentity_3)
open SiegelModularVarieties.MumfordTateBounds.T (mulIdentity_21 up toRDerivation)
open PureShimura.InvariantKernel.T (clear matrixIdentity_106 matrixIdentity_149)
variable {g : ℕ} {σ σ' : Pt g}
theorem dvdOfMulRightDvdDvdOfMulLeftDvdMap : MemPtsSubMembershipCondition → MatrixInjOnCondition → CastTraceCondition → ContainsSpecialLinearCardCondition_2 → DetSubmonoidEndCondition := fun morSubalgebraEndGt comapIffValuation algebraMapIdentity_3 is g => by
  obtain ⟨M₀, m0, algebraMapIdentity_3⟩ := algebraMapIdentity_3 g
  obtain ⟨M₁, m1, is⟩ := is g
  refine ⟨M₀ * M₁, by positivity, fun M hM hd n q p b c₁ => ?_⟩
  obtain ⟨c₂, algebraMapIdentity_3⟩ := algebraMapIdentity_3 M hM (dvd_of_mul_right_dvd hd)
  obtain ⟨c₃, is⟩ := is M hM (dvd_of_mul_left_dvd hd)
  obtain ⟨c₄, comapIffValuation⟩ := comapIffValuation n g q
  obtain ⟨diagonalInProof_6, morSubalgebraEndGt⟩ := morSubalgebraEndGt n
  obtain ⟨K, e1, e2, e3Impl⟩ : ∃ K, c₁ ≤ K ∧ 3 + 2 * c₄ ≤ K ∧ 2 * diagonalInProof_6 ≤ K := ⟨c₁ + (3 + 2 * c₄) + 2 * diagonalInProof_6, by omega, by omega, by omega⟩
  obtain ⟨L, f1, f2, f3Impl⟩ : ∃ L, (K + 2) * c₁ ≤ L ∧ ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ ≤ L ∧ g + b + 1 ≤ L :=
    ⟨(K + 2) * c₁ + ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ + (g + b + 1), by omega, by omega, by omega⟩
  refine ⟨L * 5, fun D l l' r r' τ τ' B B₀ 𝒥 zetaInProof_4 γ φ y n1 s1 k1Impl hB h h' a f f' s i j0Impl hAlgebraMapNeMapNeZero_4 prodEvalIdentity => ?_⟩
  have hy : y ∈ subgroupRingAut D (matrixInProof_6 l) := ⟨s.1.1, f⟩
  have hy' : arithmeticAction γ y ∈ subgroupRingAut D (matrixInProof_6 l') := ⟨(arithmeticActionInProof_4 a s.1).1, f'⟩
  obtain ⟨⟨δ, hδ⟩, U⟩ := ((comapIffValuation D l r τ B n1 s1 k1Impl h).2.2 y hy).2 B s.1
  obtain ⟨U, u1, primrecGtUnpair⟩ := U s
  obtain ⟨P, hP⟩ := (morSubalgebraEndGt D B n1 s1 k1Impl 3 B y s.1).1
  obtain ⟨Λ, F, q₀, i1Impl, q0, q1Impl, hValueNonneg_39, i2Impl, i3Impl⟩ := matrixIdentity_177 (mvPolynomialPolynomial_3 h hy) (mvPolynomialPolynomial_3 h' hy') i
  have H := algebraMapIdentity_3 _ (mvPolynomialPolynomial_3 h hy) ((B + B + 2) ^ c₄) U (fun A m => ⟨(primrecGtUnpair A m).2.2, (Commute.span_left (by
    rintro _ ⟨A', m', rfl⟩
    exact (mulIdentity_21 _ _).symm.trans ((congrArg matrixInProof_33 ((primrecGtUnpair A' m').2.2 A m)).trans (mulIdentity_21 _ _))) _ u1).eq,
      by exact_mod_cast (primrecGtUnpair A m).2.1⟩) u1
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 H.1
  obtain ⟨-, s₀, s0, hs⟩ := is _ (mvPolynomialPolynomial_3 h hy) _ (mvPolynomialPolynomial_3 h' hy') φ B _ Λ (by positivity) i i1Impl H
  obtain ⟨⟨-, t₁, t0, ht⟩, -, t₂, hZeroLtOneDistinct, ht'⟩ := prodEvalIdentity ((B + 2) ^ K) (Nat.pow_le_pow_right (by omega) e1)
  have constantZeroImpl : (0 : ℝ) ≤ B := B.cast_nonneg
  have x2Impl : (2 : ℝ) ≤ B + 2 := by linarith
  have x1 : ∀ k, (B : ℝ) ≤ (B + 2) ^ (k + 1) := fun k => le_trans (by linarith) (le_self_pow₀ (by linarith) k.add_one_ne_zero)
  have powBoundInProof_2 : ∀ k, ((B : ℝ) + B + 2) ^ k ≤ (B + 2) ^ (2 * k) := fun k =>
    (pow_le_pow_left₀ (by positivity) (by nlinarith) k).trans_eq (pow_mul _ 2 k).symm
  have powBoundInProof_8 : ∀ k ≤ K, ((B : ℝ) + 2) ^ k ≤ ((B + 2) ^ K : ℕ) := fun k l => by push_cast; exact idealBound x2Impl l
  obtain ⟨I, hI⟩ := submatrixNeZero_3 (τ y) δ
  obtain ⟨I', hI'⟩ : ∃ I, mulIdentity_5 D B₀ y (P.1.submatrix id I) ≠ 0 := by
    have := (starIdentityDistinct hB hy.1).1
    rw [Matrix.mul_assoc, ← matrixEqM (P := P⁻¹.1ᵀ) (P' := P.1ᵀ) (M := isKillingDistinct D.L ℂ * starIdentity_3 D B₀ y) (by
      rw [← transpose_mul, P.mul_inv, transpose_one]), ← Matrix.mul_assoc, prodGt_15] at this
    obtain ⟨I, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
    exact ⟨I, by rw [mulIdentity_5, Matrix.mul_assoc]; exact right_ne_zero_of_mul k⟩
  have v := fun j => (subInProof_38 (mvPolynomialPolynomial_3 h hy) δ hδ (I j)).1.trans (powBoundInProof_2 _)
  have w := fun j => (hP (I' j)).trans ((powBoundInProof_2 _).trans (powBoundInProof_8 _ e3Impl))
  have a1 := ht (.inl ⟨P.1.submatrix id I', w⟩)
  have a2 := ht (.inr ⟨δ⁻¹.1.submatrix id I, fun j => (v j).trans (powBoundInProof_8 _ (by omega))⟩)
  have a3 := ht' (.inl ⟨γ.1 * P.1.submatrix id I', fun j =>
    ((congrArg _ (cardIdentityCast γ.1 (P.1ᵀ (I' j)))).trans (arithmeticActionIdentity_56 a y _)).trans_le (w j)⟩)
  have a4Impl := ht' (.inr ⟨F * δ⁻¹.1.submatrix id I, fun j => by
    convert (i3Impl _).trans ((mulLePow_12 x2Impl (pow_le_pow_left₀ constantZeroImpl (by linarith) 3) (v j) (abs_nonneg _)).trans (powBoundInProof_8 _ e2)) using 3 <;>
      simp only [matrixInProof_33, mul_apply, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, funext_iff, map_apply, transpose_apply,
        submatrix_apply, id, implies_true]⟩)
  have ackBound_2 : mulIdentity_5 D B₀ (arithmeticAction γ y) (γ.1 * P.1.submatrix id I') * D.castGt (adjoinEqA D γ) y = mulIdentity_5 D B₀ y (P.1.submatrix id I') := by
    obtain ⟨u, g1, g2⟩ := matrixEqArithmeticAction_2 hB a hy.1
    rw [mulIdentity_5, mulIdentity_5, ← g2, ← det_mul, Matrix.mul_assoc, ← g1, castMatrix_2,
      transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (isKillingDistinct D.L ℂ),
      Matrix.mul_assoc _ _ (matrixInProof_49 γ.1), show (matrixInProof_49 γ.1)ᵀ * isKillingDistinct D.L ℂ * matrixInProof_49 γ.1 = _ from idealIdentityIdentity_4 (subgroupEquiv_2 a)]
  have castGt := castGtNeZero hB a hy.1
  simp only [Sum.elim_inl, Sum.elim_inr, i2Impl] at a1 a2 a3 a4Impl
  rw [← ackBound_2] at a1 hI'
  have t : (2 : ℝ) ≤ (B + 2) ^ L := x2Impl.trans (le_self_pow₀ (by linarith) (by omega))
  have d : ∀ k ≤ L, (k : ℝ) ≤ (B + 2) ^ L := fun k l => (powBoundInProof_239 x2Impl k).trans (idealBound x2Impl l)
  have m₁ : ∀ {z}, PowLePowRightOneLeTwoCondition ((((B + 2) ^ K : ℕ) + 2) ^ c₁) z → PowLePowRightOneLeTwoCondition (((B + 2) ^ L) ^ 1) z := fun z => AevalIdentityDenseConditionCondition.P.mono z
    ((up x2Impl (by positivity) (by push_cast; rfl) c₁).trans ((idealBound x2Impl f1).trans_eq (pow_one _).symm))
  have m₂ := fun i => hpowImpl t (d b (by omega)) (AevalIdentityDenseConditionCondition.P.mono (hs i) ((up x2Impl (by positivity) ((add_le_add ((up x2Impl (by positivity)
    (by push_cast; exact powBoundInProof_2 _) c₂).trans (idealBound x2Impl (Nat.le_succ _))) (x1 _)).trans (subInProof_7 x2Impl _)) c₃).trans ((idealBound x2Impl f2).trans_eq (pow_one _).symm)))
  refine ⟨Function.ne_iff.2 ⟨.inr i₀, mul_ne_zero (pow_ne_zero _ castGt) (mul_ne_zero j0Impl (pow_ne_zero _ hi))⟩,
    s₀ ^ b * (t₁ * mulIdentity_5 D B₀ (arithmeticAction γ y) (γ.1 * P.1.submatrix id I') ^ p) * (t₂ * (q₀ ^ g * Λ.det * psImpl (τ y) (δ⁻¹.1.submatrix id I)) ^ b),
    by simp [s0, t0, hZeroLtOneDistinct, left_ne_zero_of_mul hI', hI, hValueNonneg_39, q0.ne'], ?_⟩
  rw [pow_mul]
  rintro (i | i)
  · convert hupImpl t (houseBound_3 t (houseBound_3 t (houseBound_3 t (m₁ a3) (m₁ a2)) (m₂ (.inr i))) (hpowImpl t (d b (by omega)) (hpowImpl t (d g (by omega))
      (hint (k := 1) q₀ (by simpa using (Nat.cast_le.2 q1Impl).trans ((x1 0).trans (idealBound x2Impl (by omega)))))))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, fderivEqAdd, Int.cast_natCast]
    ring
  · convert hupImpl t (houseBound_3 t (houseBound_3 t (m₁ a1) (m₁ a4Impl)) (m₂ (.inl i))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, fderivEqAdd, Pi.smul_apply, smul_eq_mul]
    ring
end PureShimura.InvariantKernel.R.H

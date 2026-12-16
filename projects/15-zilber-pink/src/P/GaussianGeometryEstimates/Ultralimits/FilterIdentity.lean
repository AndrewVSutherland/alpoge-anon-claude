module
public import P.GaussianGeometryEstimates.Ultralimits.Isomorphic
public import P.GaussianGeometryEstimates.Ultralimits.TendstoGtFilterPrimes
public import P.ResidueGeometry.PrimeErrorTerms.Only
import P.GaussianGeometryEstimates.Ultralimits.LamIdentity
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.MapPosPart

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.IsBigOReflAsymptoticsTheory
open RadialMetricAction
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem tendstoGtDist_6 {w w' : S.TorCondition} {e : ℕ × Nat.Primes →
    ℝ} (he : e =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ))
    (h : ∀ᶠ p in R.filterPrimes, dist (w p) (w' p) ≤ e p) : S.CondSuccCondition w w' := by
  refine isLittleO_iff.2 fun c hc => ?_
  filter_upwards [h, isLittleO_iff.1 he hc] with p hp hp'
  rw [Real.norm_of_nonneg dist_nonneg]
  exact hp.trans ((Real.le_norm_self _).trans hp')

theorem matrixInProof_149 {w₁ w₂ v₁ v₂ : S.TorCondition} (h : S.CondSuccCondition w₁ w₂) (h' : S.CondSuccCondition v₁ v₂) :
    S.CondSuccCondition (fun p => w₁ p ⊞₂ v₁ p) fun p => w₂ p ⊞₂ v₂ p :=
  tendstoGtDist_6 (IsLittleO.add h h') (.of_forall fun _ => distBound _ _ _ _)

theorem rootFilterPrimesGt {Z : Unit → submoduleProjectiveVarieties} {E E'} (h : R.FilterPrimesPrimesCondition Z E) (h' : R.FilterPrimesPrimesCondition Z E') (a) :
    S.CondSuccCondition (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have lim := ((tendstoGtFilterPrimes h h').sqrt.const_mul (4 * ∑ j, (a ((), j) : ℝ)))
  rw [Real.sqrt_zero, mul_zero] at lim
  refine tendstoGtDist_6 (((isLittleO_one_iff ℝ).2 lim).mul_isBigO (isBigO_refl (fun p => (S.lam p.1 :
      ℝ)) _)
    |>.congr_right fun _ => one_mul _) ?_
  filter_upwards [S.lamInProof_3, h.1, h'.1] with p hz u u'
  refine (hz.mod (E p ()) (E' p ()) a (singleSumEqSingleGt u) (singleSumEqSingleGt u')).trans_eq ?_
  push_cast
  ring

variable {E : ∀ p : ℕ × Nat.Primes, σ → MixedSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)}

theorem tendstoGtMatrix_12 (hE : ∀ᶠ p in R.filterPrimes, IsUniformLocal fun ω α => E p α ω) (a b) :
    Tendsto (fun p => RadialMetricAction.conePairing (S.ζ p (E p) a) (S.ζ p (E p) b) / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes
      (𝓝 (∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n S.κ x y * b y)) := by
  have sum (κ : ℝ) : ∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n κ x y * b y =
      (∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n 1 x y * b y) * κ := by
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [ofApplyEqRange σ R.n κ x y]
    ring
  rw [sum S.κ]
  refine ((S.hTendstoGtLam.comp R.tendstoFilterPrimes).const_mul _).congr' ?_
  filter_upwards [S.lamInProof_3, hE] with p hz u
  rw [Function.comp_apply, hz.gram _ a b u, sum (S.mvPolynomialIff p.1), mul_div_assoc]

theorem lamStrictBound : ∀ᶠ p in R.filterPrimes, (0 : ℝ) < S.lam p.1 :=
  ((TransIsBigOCeilLtAddOneTheory.tendstoGtLam_2 S).comp R.tendstoFilterPrimes).eventually_gt_atTop 0

theorem filterPrimesLeLam (hE : ∀ᶠ p in R.filterPrimes, IsUniformLocal fun ω α => E p α ω) (a) :
    ∃ c : ℝ, ∀ᶠ p in R.filterPrimes, RadialMetricAction.radius (S.ζ p (E p) a) ≤ c * S.lam p.1 := by
  set L := ∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n S.κ x y * a y
  refine ⟨√(L + 1), ?_⟩
  filter_upwards [(tendstoGtMatrix_12 hE a a).eventually (gt_mem_nhds (lt_add_one L)), lamStrictBound (S :=
      S)]
    with p hp pos
  rw [div_lt_iff₀ (pow_pos pos 2), RadialMetricAction.conePairing, dist_self] at hp
  have one : 0 ≤ L + 1 := by nlinarith [sq_nonneg (RadialMetricAction.radius (S.ζ p (E p) a)), pow_pos pos 2]
  refine (pow_le_pow_iff_left₀ (RadialMetricAction.valueNonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt one]
  linarith

theorem filterIdentity_2 {y : ℕ → S.A.M.F} (adm : S.IntegralIdentityLogCondition y) (hE : ∀ᶠ p in R.filterPrimes,
    IsUniformLocal fun ω α => E p α ω) {a}
    (isOpenMemTarget : S.CondSuccCondition (fun p => S.A.reduceFiltration p.2 (y p.1)) fun p => S.ζ p (E p) a) : ∃ x : S.X,
        S.InlCondition y x.1 := by
  obtain ⟨c, hc⟩ := filterPrimesLeLam (S := S) hE a
  have close (ε : ℝ) (hε : 0 < ε) := primeLtOne (hc.and ((isLittleO_iff.1 isOpenMemTarget hε).and
    ((lamStrictBound (S := S)).and (S.lamInProof_3.and hE))))
  obtain ⟨x, rep⟩ := adm.idealBound_2 ⟨c + 1, (close 1 one_pos).mono fun i ⟨P, hn, hd, _⟩ => by
    rw [← ArithmeticGaussianGeometry.resIdentity_3 P, add_mul, one_mul]
    rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul] at hd
    exact (dist_triangle _ (S.ζ (i, P) (E (i, P)) a) 0).trans (by unfold RadialMetricAction.radius at hn; linarith)⟩
  refine ⟨⟨x, rep.powDvdIdeal fun ε hε => ?_⟩, rep⟩
  set A : ℝ≥0 := (4 * c ^ 2 / ε).toNNReal + 1
  have hA : (0 : ℝ) < A := by positivity
  have factorialBound : 2 * c ^ 2 / A ≤ ε / 2 := by
    have : 4 * c ^ 2 / ε ≤ A := by
      simp only [A, NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal']
      linarith [le_max_left (4 * c ^ 2 / ε) 0]
    rw [div_le_iff₀ hε] at this
    rw [div_le_iff₀ hA]
    linarith
  refine ⟨A, (close (ε / 4) (by positivity)).mono fun i ⟨P, hn, hd, pos, hz, u⟩ => ?_⟩
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg pos.le] at hd
  rw [L2Filtration.distIdentity_58 (ArithmeticGaussianGeometry.resIdentity_20 P (y i)).symm]
  have tail := distLePow_20 hz u a (A := A) (t :=
      S.lam i) (by exact_mod_cast hA) (by exact_mod_cast pos)
    (by rw [NNReal.coe_natCast]; exact hn)
  rw [NNReal.coe_natCast] at tail
  have := mul_le_mul_of_nonneg_right factorialBound pos.le
  linarith [distBound_109 (S.A.reduceFiltration P (y i)) (S.ζ (i, P) (E (i, P)) a) (A * S.lam i)]

end ArithmeticProofFramework.Ultralimits.IsBigOReflAsymptoticsTheory

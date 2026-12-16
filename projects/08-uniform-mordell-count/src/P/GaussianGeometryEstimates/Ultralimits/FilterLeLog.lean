module

public import P.GaussianGeometryEstimates.Ultralimits.SubLeDist
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.ValuationBound
public import P.GaussianGeometryEstimates.Ultralimits.ZeroSmulLast
import P.GaussianGeometryEstimates.Ultralimits.TendstoGtLam2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits

open RadialMetricAction
namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)
theorem resGtEvalIdentity {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.IntegralIdentityLogCondition (y v)) :
    S.CondSuccCondition (fun p => S.A.reduceFiltration p.2 (S.triImpl (y 0 p.1) (y 1 p.1) (y 2 p.1))) fun p =>
      evalIdentity_7 (K := AlgebraicClosure (ZMod p.2)) p.2 (onePoint_2 _) (fun v => S.A.reduceFiltration p.2 (y v p.1))
        (0 : AlgebraicClosure (ZMod p.2)) := by
  refine isBigOOfBound ((filterLeOne one_le_two fun v => submoduleCondition_7 (h v)).2.mono fun p hp => ?_)
  rwa [← triIdentity] at hp
theorem filterNeFilterPrimes {Z : Fin 2 → submoduleProjectiveVarieties} {z} (hZImpl : R.LocMeasureCondition_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) :
    ∃ (q l₁ l₂ : ℕ → ℕ) (E : _), R.FilterPrimesPrimesCondition Z E ∧
      (∀ᶠ i in (R.U : Filter ℕ), l₁ i ≠ l₂ i ∧ R.J i * (2 * R.P₀ i) ^ R.n ≤ q i ∧
        (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) ∧
      (∀ᶠ p in R.filterPrimes, Indep (fun ω α => E p α ω) (ResidueGeometry.pairVariables (sigmaInProof (q p.1) (l₁ p.1)) (sigmaInProof (q p.1) (l₂ p.1)))) ∧
      S.CondSuccCondition (fun p => evalIdentity_7 (K := AlgebraicClosure (ZMod p.2)) p.2 (onePoint_2 _)
          (fun v => isHomogeneousDvdCastRingHom (S.ζ p) (E p) v ⊞₂ filterInProof_4 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)
          (0 : AlgebraicClosure (ZMod p.2)))
        (fun p => evalIdentity_7 (K := AlgebraicClosure (ZMod p.2)) p.2 (onePoint_2 _) (isHomogeneousDvdCastRingHom (S.ζ p) (E p))
          (0 : AlgebraicClosure (ZMod p.2)) ⊞₂ labSigma (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)) := by
  obtain ⟨E, hE⟩ := UltrafilterFilterAtTopUniformOnData.zModLePow hZImpl.1 hZImpl.cardCompTendsto
  obtain ⟨I, hI⟩ := hE.pairwiseGtDisjoint
  have adm : ∀ v, S.IntegralIdentityLogCondition (S.rep (S.adjoinEqA Z v)) := fun v => (S.inlConditionRep _).1
  choose I' hI' using fun v i => ((adm v).fin i).existsElimInrSubring
  choose q odd hq using fun i => addBound_174 (R.J i * (2 * R.P₀ i) ^ R.n)
  choose l₁ l₂ hl hd using fun i => pairwiseGtDisjoint (q i) (I i ∪ Finset.univ.biUnion fun v => I' v i)
  replace hq : ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ R.J i * (2 * R.P₀ i) ^ R.n ≤ q i ∧
      (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3 := by
    filter_upwards [UltrafilterFilterAtTopUniformOnData.tendstoFilter.eventually_gt_atTop 0] with i h
    have : 0 < R.P₀ i := Nat.ceil_pos.2 (by positivity)
    exact hq i (by positivity)
  have minpolyIdentity : S.distLeAdd q l₁ l₂ (11 * R.n + 2) := by
    refine ⟨by positivity, ?_⟩
    filter_upwards [hq, UltrafilterFilterAtTopUniformOnData.logBound_14 (hq.mono fun i h => h.2.2), S.logLeLam_2] with i h lq ⟨hJImpl, _⟩
    exact ⟨h.1, odd i, hl i, lq.trans (by gcongr)⟩
  refine ⟨q, l₁, l₂, E, hE, hq.mono fun i h => ⟨hl i, h.2⟩, hI.mono fun p hp => ?_,
    minpolyIdentity.aevalIdentity_8 adm hd (fun i v => hI' v i _ ?_) (S.resGt_2 hZImpl hz hE)⟩
  · exact ResidueGeometry.indepInProof hp dependsOnInProof ((hd p.1).mono_left Finset.subset_union_left)
  · exact (Finset.subset_biUnion_of_mem (fun v => I' v i) (Finset.mem_univ v)).trans Finset.subset_union_right

theorem tendstoGtEvalIdentity {Z : Fin 2 → submoduleProjectiveVarieties} {z} (hZImpl : R.LocMeasureCondition_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E} (hE : R.FilterPrimesPrimesCondition Z E) :
    Tendsto (fun p : ℕ × Nat.Primes => RadialMetricAction.radius (evalIdentity_7 (K := AlgebraicClosure (ZMod p.2)) p.2 (onePoint_2 _)
        (isHomogeneousDvdCastRingHom (S.ζ p) (E p)) (0 : AlgebraicClosure (ZMod p.2))) / S.lam p.1) R.filterPrimes
      (𝓝 (S.SSImpl (S.valuationLePow_3.ζ 1 (Z 0)) (S.valuationLePow_3.ζ 1 (Z 0 + Z 1)) (S.valuationLePow_3.ζ 1 (Z 1)))) := by
  have rep := fun v => S.inlConditionRep (S.adjoinEqA Z v)
  have lim := (S.tendstoGtTri (rep 0) (rep 1) (rep 2)).comp R.tendstoFilterPrimes
  have evalBoundInProof : S.CondSuccCondition (fun p => resInProof_9 S.A p.2 fun v => S.A.reduceFiltration p.2 (S.rep (S.adjoinEqA Z v) p.1))
      fun p => resInProof_9 S.A p.2 (isHomogeneousDvdCastRingHom (S.ζ p) (E p)) :=
    IsBigO.trans_isLittleO (IsBigO.of_bound 1 (.of_forall fun p => by
      rw [one_mul, Real.norm_of_nonneg dist_nonneg]
      exact (distBound_22 (S.A.res p.2).mass p.2 injectiveOnePoint _ _ _).1.trans (le_abs_self _)))
      (IsLittleO.fun_sum (s := Finset.univ) fun v _ => S.resGt_2 hZImpl hz hE v)
  refine ((S.resGtEvalIdentity fun v => (rep v).1).trans evalBoundInProof).tendstoGtLam ?_
  simp only [ArithmeticGaussianGeometry.resIdentity_3]
  exact lim

theorem filterLeLog (hn : 0 < R.n) : ∀ (Z : Fin 2 → submoduleProjectiveVarieties) z, R.LocMeasureCondition_2 Z z → (∀ α, 0 < R.logHeightLeFinrank_2 (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * S.κ - 3 / 2 * S.κ₁) * R.n ≤ √(R.n * S.κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * S.κ) -
      S.SSImpl (S.valuationLePow_3.ζ 1 (Z 0)) (S.valuationLePow_3.ζ 1 (Z 0 + Z 1)) (S.valuationLePow_3.ζ 1 (Z 1)) ^ 2)) := by
  intro Z z hZImpl _ hz
  obtain ⟨q, l₁, l₂, E, hE, hq, hi, isOpenMemTarget⟩ := S.filterNeFilterPrimes hZImpl hz
  have e := IsLittleO.tendsto_div_nhds_zero isOpenMemTarget
  have N := S.tendstoGtEvalIdentity hZImpl hz hE
  have k := S.hTendstoGtLam.comp R.tendstoFilterPrimes
  have k₁ := S.hTendstoGtLam_2.comp R.tendstoFilterPrimes
  have g := R.tendstoGtFilter_3.comp R.tendstoFilterPrimes
  have a := (k.const_mul (R.n : ℝ)).sqrt
  have left := ((k.const_mul 2).sub (k₁.const_mul (3 / 2))).mul_const (R.n : ℝ)
  have right := (a.mul ((((e.add (((k.const_mul (R.n : ℝ)).const_mul 5).sub (N.pow 2)).sqrt)).const_mul 2).const_add
    (2 * √(Real.log 2)))).add (((g.mul a).add g).const_mul 30)
  simp only [zero_add, zero_mul, mul_zero, add_zero] at right
  refine le_of_tendsto_of_tendsto left right ?_
  have binEntropyBound := S.binEntropyBound_3 (by positivity) (UltrafilterFilterAtTopUniformOnData.logBound_14 (hq.mono fun i h => h.2.2))
  filter_upwards [S.lamInProof_3, hE.1, hi, tendsto_comap.eventually R.aMembershipEventuallyMem, R.tendstoFilterPrimes.eventually
    (hq.and (binEntropyBound.and ((UltrafilterFilterAtTopUniformOnData.tendstoFilter.eventually_ge_atTop 2).and (S.tendstoGtLam_11.eventually_gt_atTop 0))))] with
    p hζ hu hi hw ⟨⟨hl, q₁, _⟩, ⟨f₁, f₂⟩, NumberFieldIsCMCondition, analyticAtInProof⟩
  have J0Impl : 0 < R.J p.1 := by linarith
  have P : ((p.2 : ℕ) : ℝ) ^ R.n ≤ (2 * R.P₀ p.1) ^ R.n := by
    gcongr
    exact_mod_cast (R.primeLePow hw (by linarith)).2.2.2
  have colIdentityMemValuationSubring : (1 : ℝ) ≤ ((p.2 : ℕ) : ℝ) ^ R.n := one_le_pow₀ (by exact_mod_cast p.2.2.one_le)
  have q2Impl : 2 ≤ q p.1 := by
    have : (2 : ℝ) ≤ q p.1 := le_trans (by nlinarith) q₁
    exact_mod_cast this
  have hε : ((p.2 : ℕ) : ℝ) ^ R.n ≤ 1 / R.J p.1 * q p.1 := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀' J0Impl]
    exact le_trans (by gcongr) q₁
  have one := Real.le_sqrt_of_sq_le (evalIdentityOnePoint_2 hζ hu)
  refine powLeLog_7 analyticAtInProof f₁ f₂ (mulLeLog_6 hζ hu q2Impl hl hi hε (one_div_le_one_div_of_le two_pos NumberFieldIsCMCondition) ?_)
  refine (dist_triangle _ _ _).trans (add_le_add le_rfl ((distBound _ _ _ _).trans ?_))
  rwa [dist_self, add_zero]
end IndepCondition

end ArithmeticProofFramework.Ultralimits

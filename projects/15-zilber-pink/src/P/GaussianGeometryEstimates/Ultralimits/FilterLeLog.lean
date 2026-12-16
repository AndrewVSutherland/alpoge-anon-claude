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
private theorem resGt_3 {w w' : Fin 3 → S.TorCondition} (h : ∀ v, S.CondSuccCondition (w v) (w' v)) :
    S.CondSuccCondition (fun p => resInProof_9 S.A p.2 (w · p)) fun p => resInProof_9 S.A p.2 (w' · p) := by
  refine IsBigO.trans_isLittleO (g := fun p => ∑ v, dist (w v p) (w' v p)) (.of_bound' (.of_forall fun p => ?_))
    (IsLittleO.sum (s := Finset.univ) fun v _ => h v)
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg)]
  exact (distBound_22 (S.A.res p.2).mass p.2 injectiveOnePoint (w · p) (w' · p) _).1

theorem resGtEvalIdentity {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.IntegralIdentityLogCondition (y v)) :
    S.CondSuccCondition (fun p => S.A.reduceFiltration p.2 (S.triImpl (y 0 p.1) (y 1 p.1) (y 2 p.1))) fun p =>
      evalIdentity_7 (K := AlgebraicClosure (ZMod p.2)) p.2 (onePoint_2 _) (fun v => S.A.reduceFiltration p.2 (y v p.1))
        (0 : AlgebraicClosure (ZMod p.2)) := by
  refine isBigOOfBound (((filterLeOne (k := 1) (by norm_num) fun v => submoduleCondition_7 (h v)).2).mono fun p hp => ?_)
  convert hp using 3
  exact triIdentity fun v => y v p.1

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
  obtain ⟨MaxSynthPendingDepthLatticeTheory, hIE⟩ := hE.pairwiseGtDisjoint
  choose q odd hq using fun i => addBound_174 (R.J i * (2 * R.P₀ i) ^ R.n)
  choose Iy toExtInProof_21 using fun v i => ((S.inlConditionRep (S.adjoinEqA Z v)).1.fin i).existsElimInrSubring
  let I i := MaxSynthPendingDepthLatticeTheory i ∪ Finset.univ.biUnion fun v => Iy v i
  choose l₁ l₂ hNeInProof hd using fun i => pairwiseGtDisjoint (q i) (I i)
  have pos : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i * (2 * R.P₀ i) ^ R.n :=
    (R.tendstoFilter.eventually_gt_atTop 0).mono fun i h =>
      mul_pos h (pow_pos (mul_pos two_pos (Nat.cast_pos.2 (Nat.ceil_pos.2 (pow_pos h 10)))) _)
  have hq' := pos.mono fun i h => hq i h
  have mod : S.distLeAdd q l₁ l₂ (11 * R.n + 2) := ⟨by positivity, by
    filter_upwards [hq', UltrafilterFilterAtTopUniformOnData.logBound_14 (hq'.mono fun i h => h.2.2), S.logLeLam_2] with i h hl hlam
    exact ⟨h.1, odd i, hNeInProof i, hl.trans (mul_le_mul_of_nonneg_left hlam.1 (by positivity))⟩⟩
  refine ⟨q, l₁, l₂, E, hE, hq'.mono fun i h => ⟨hNeInProof i, h.2⟩, ?_, ?_⟩
  · filter_upwards [hIE] with p hp
    exact ResidueGeometry.indepInProof hp dependsOnInProof
      ((hd p.1).mono_left Finset.subset_union_left)
  · exact mod.aevalIdentity_8 (y := fun v => S.rep (S.adjoinEqA Z v)) (fun v => (S.inlConditionRep _).1) hd
      (fun i v => toExtInProof_21 v i (I i) ((Finset.subset_biUnion_of_mem (fun v => Iy v i) (Finset.mem_univ v)).trans
        Finset.subset_union_right))
      fun v => S.resGt_2 hZImpl hz hE v

theorem tendstoGtEvalIdentity {Z : Fin 2 → submoduleProjectiveVarieties} {z} (hZImpl : R.LocMeasureCondition_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E} (hE : R.FilterPrimesPrimesCondition Z E) :
    Tendsto (fun p : ℕ × Nat.Primes => RadialMetricAction.radius (evalIdentity_7 (K := AlgebraicClosure (ZMod p.2)) p.2 (onePoint_2 _)
        (isHomogeneousDvdCastRingHom (S.ζ p) (E p)) (0 : AlgebraicClosure (ZMod p.2))) / S.lam p.1) R.filterPrimes
      (𝓝 (S.SSImpl (S.valuationLePow_3.ζ 1 (Z 0)) (S.valuationLePow_3.ζ 1 (Z 0 + Z 1)) (S.valuationLePow_3.ζ 1 (Z 1)))) := by
  have rep := fun v => S.inlConditionRep (S.adjoinEqA Z v)
  have lim : Tendsto (fun p : ℕ × Nat.Primes => RadialMetricAction.radius (S.A.reduceFiltration p.2 (S.triImpl (S.rep (S.adjoinEqA Z 0) p.1)
      (S.rep (S.adjoinEqA Z 1) p.1) (S.rep (S.adjoinEqA Z 2) p.1))) / S.lam p.1) R.filterPrimes
      (𝓝 (S.SSImpl (S.adjoinEqA Z 0) (S.adjoinEqA Z 1) (S.adjoinEqA Z 2))) :=
    ((S.tendstoGtTri (rep 0) (rep 1) (rep 2)).comp R.tendstoFilterPrimes).congr fun p => by
      simp only [Function.comp_apply, ArithmeticGaussianGeometry.resIdentity_3]
  exact ((S.resGtEvalIdentity (y := fun v => S.rep (S.adjoinEqA Z v)) fun v => (rep v).1).trans
    (S.resGt_3 fun v => S.resGt_2 hZImpl hz hE v)).tendstoGtLam lim

theorem filterLeLog (hn : 0 < R.n) : ∀ (Z : Fin 2 → submoduleProjectiveVarieties) z, R.LocMeasureCondition_2 Z z → (∀ α, 0 < R.logHeightLeFinrank_2 (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * S.κ - 3 / 2 * S.κ₁) * R.n ≤ √(R.n * S.κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * S.κ) -
      S.SSImpl (S.valuationLePow_3.ζ 1 (Z 0)) (S.valuationLePow_3.ζ 1 (Z 0 + Z 1)) (S.valuationLePow_3.ζ 1 (Z 1)) ^ 2)) := by
  intro Z z hZImpl _ hz
  obtain ⟨q, l₁, l₂, E, hE, hq, hi, isOpenMemTarget⟩ := S.filterNeFilterPrimes hZImpl hz
  set h0 : S.TorCondition := fun p => evalIdentity_7 (K := AlgebraicClosure (ZMod p.2)) p.2 (onePoint_2 _) (isHomogeneousDvdCastRingHom (S.ζ p) (E p))
    (0 : AlgebraicClosure (ZMod p.2))
  set fs : S.TorCondition := fun p => labSigma (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)
  set e : ℕ × Nat.Primes → ℝ := fun p => dist (evalIdentity_7 (K := AlgebraicClosure (ZMod p.2)) p.2 (onePoint_2 _)
    (fun v => isHomogeneousDvdCastRingHom (S.ζ p) (E p) v ⊞₂ filterInProof_4 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)
    (0 : AlgebraicClosure (ZMod p.2))) (h0 p ⊞₂ fs p)
  set N : ℕ × Nat.Primes → ℝ := fun p => RadialMetricAction.radius (h0 p)
  set g : ℕ × Nat.Primes → ℝ := fun p => √(1 / R.sumIffAeval p.1)
  set k : ℕ × Nat.Primes → ℝ := fun p => S.mvPolynomialIff p.1 / (S.lam p.1 : ℝ) ^ 2
  have factorialBound := R.tendstoFilterPrimes.eventually ((hq.and (R.tendstoFilter.eventually_ge_atTop 2)).and
    ((S.binEntropyBound_3 (by positivity) (UltrafilterFilterAtTopUniformOnData.logBound_14 (hq.mono fun i h => h.2.2))).and
      (S.tendstoGtLam_11.eventually_gt_atTop 0)))
  have ev : ∀ᶠ p in R.filterPrimes, (2 * k p - 3 / 2 * (S.naturalInProof_20 p.1 / S.lam p.1)) * R.n ≤ √(R.n * k p) *
      (2 * √(Real.log 2) + 2 * (e p / S.lam p.1 + √(5 * (R.n * k p) - (N p / S.lam p.1) ^ 2))) +
      30 * (g p * √(R.n * k p) + g p) := by
    filter_upwards [S.lamInProof_3, hE.1, hi, factorialBound, tendsto_comap.eventually R.aMembershipEventuallyMem]
      with p hζ hu hind ⟨⟨⟨hNeInProof, primeInProof_39, _⟩, j2Impl⟩, ⟨primeInProof, fL⟩, lp⟩ subInProof
    have finrankEqSubmodule := (R.primeLePow subInProof (by linarith)).2.2.2
    have pow : ((p.2 : ℕ) : ℝ) ^ R.n ≤ (2 * R.P₀ p.1) ^ R.n := by gcongr; exact_mod_cast finrankEqSubmodule
    have one : (1 : ℝ) ≤ (2 * R.P₀ p.1) ^ R.n :=
      one_le_pow₀ (by exact_mod_cast (p.2.2.two_le.trans finrankEqSubmodule).trans' (by norm_num))
    have hq2Impl : 2 ≤ q p.1 := by exact_mod_cast j2Impl.trans ((le_mul_of_one_le_right (by linarith) one).trans primeInProof_39)
    have hε : ((p.2 : ℕ) : ℝ) ^ R.n ≤ 1 / R.J p.1 * q p.1 := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)]
      nlinarith
    have key := mulLeLog_6 hζ hu hq2Impl hNeInProof hind hε (one_div_le_one_div_of_le (by norm_num) j2Impl) le_rfl
    have hP := evalIdentityOnePoint_2 hζ hu
    dsimp only at hP
    have elimInProof_3 := powLeLog_7 (l := ((S.lam p.1 : ℝ≥0) : ℝ)) (e := e p) (N := N p) (by exact_mod_cast lp) primeInProof fL
      (key.trans (by
        gcongr
        calc _ ≤ e p + dist (h0 p ⊞₂ fs p) (valuationBound_7 (S.ζ p) (E p) ⊞₂ fs p) := dist_triangle _ _ _
          _ ≤ e p + dist (h0 p) (valuationBound_7 (S.ζ p) (E p)) := by
            gcongr
            exact (distBound _ _ _ _).trans_eq (by rw [dist_self, add_zero])
          _ ≤ _ := by gcongr; exact (le_abs_self _).trans (Real.abs_le_sqrt hP)))
    simpa only [NNReal.coe_natCast] using elimInProof_3
  have kl : Tendsto k R.filterPrimes (𝓝 S.κ) := S.hTendstoGtLam.comp R.tendstoFilterPrimes
  have existsCastSubmatrix : Tendsto g R.filterPrimes (𝓝 0) := R.tendstoGtFilter_3.comp R.tendstoFilterPrimes
  have sq := (kl.const_mul (R.n : ℝ)).sqrt
  have lhs := ((kl.const_mul 2).sub ((S.hTendstoGtLam_2.comp R.tendstoFilterPrimes).const_mul (3 / 2))).mul_const (R.n : ℝ)
  have rhs := (sq.mul ((tendsto_const_nhds (x := 2 * √(Real.log 2))).add ((isOpenMemTarget.tendsto_div_nhds_zero.add
    ((((kl.const_mul (R.n : ℝ)).const_mul 5).sub ((S.tendstoGtEvalIdentity hZImpl hz hE).pow 2)).sqrt)).const_mul 2))).add
    (((existsCastSubmatrix.mul sq).add existsCastSubmatrix).const_mul 30)
  simpa only [zero_add, zero_mul, add_zero, mul_zero] using le_of_tendsto_of_tendsto lhs rhs ev
end IndepCondition

end ArithmeticProofFramework.Ultralimits

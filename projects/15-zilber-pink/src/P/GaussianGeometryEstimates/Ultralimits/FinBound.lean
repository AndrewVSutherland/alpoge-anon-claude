module

public import P.GaussianGeometryEstimates.Ultralimits.EvalIff
import P.GaussianGeometryEstimates.Ultralimits.TendstoGtAtTop
import P.LocalDegreesAtPrimes.LipschitzStepBounds.RelGrpOver

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.Ultralimits
open RadialMetricAction RealValuedLattice

namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.subalgebraInProof_3}
variable {u : ℕ → ℕ} {g : ℝ}

section Index
variable {m : ℕ} {φ : ℝ} {U U' hGt_10 : S.A.M.Sub Unit}

private theorem logIdentity_13 (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ valueEqZero_7 m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, Finset.sum_mul,
    Finset.sum_mul]
  exact Finset.sum_bij' (fun p hp => ⟨p, Nat.prime_of_mem_primeFactors hp⟩) (fun ℓ _ => ℓ.1)
    (fun _ hp => Finset.mem_subtype.2 hp) (fun _ hℓ => Finset.mem_subtype.1 hℓ)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => by ring

private theorem infinitePlaceLeC {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

private theorem factorizationNonneg (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

theorem valueNonneg_193 : 0 ≤ S.logRel m φ U U' :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

theorem logBound_177 (hφ : 0 ≤ φ) : S.logRel m φ U U' ≤ Real.log m * φ * rel U U' := by
  rw [logIdentity_13]
  exact infinitePlaceLeC fun ℓ => AddNeTopToRealLeAddTheory.relBound_20 ℓ (factorizationNonneg hφ ℓ) U U'

theorem addBound_390 (hφ : 0 ≤ φ) :
    S.logRel m φ U hGt_10 ≤ S.logRel m φ U U' + S.logRel m φ U' hGt_10 := by
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infinitePlaceLeC fun ℓ => AddNeTopToRealLeAddTheory.addBound_55 ℓ (factorizationNonneg hφ ℓ) U U' hGt_10

theorem logBound_314 (hφ : 0 ≤ φ) (h : S.A.IsStepGenerated U) (h' : S.A.IsStepGenerated U') : S.logRel m φ (U ⊔ U') hGt_10 ≤
    S.logRel m φ U hGt_10 + S.logRel m φ U' hGt_10 + ∑ ℓ ∈ valueEqZero_7 m, Real.log ℓ * S.A.localJoinDefect ℓ U U' := by
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infinitePlaceLeC fun ℓ => AddNeTopToRealLeAddTheory.addBound_76 ℓ S.d (factorizationNonneg hφ ℓ) h h' hGt_10

theorem logBound_276 (hφ : 0 ≤ φ) (h : S.A.IsStepGenerated U) (h' : S.A.IsStepGenerated U') : S.logRel m φ hGt_10 (U ⊓ U') ≤
    S.logRel m φ hGt_10 U + S.logRel m φ hGt_10 U' + ∑ ℓ ∈ valueEqZero_7 m, Real.log ℓ * S.A.localJoinDefect ℓ U U' := by
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infinitePlaceLeC fun ℓ => AddNeTopToRealLeAddTheory.addBound_75 ℓ S.d (factorizationNonneg hφ ℓ) h h' hGt_10

theorem logBound_330 (hφ : 0 ≤ φ) (h : S.A.IsStepGenerated U) (h' : S.A.IsStepGenerated U') :
    Real.log m * φ * rel U U' - S.logRel m φ U U' ≤
      ∑ ℓ ∈ valueEqZero_7 m, Real.log ℓ * S.A.localJoinDefect ℓ U U' := by
  rw [logIdentity_13, logRel, sub_le_iff_le_add, ← Finset.sum_add_distrib]
  simp only [← mul_add]
  exact infinitePlaceLeC fun ℓ =>
    (AddNeTopToRealLeAddTheory.relLeAdd ℓ S.d (factorizationNonneg hφ ℓ) h h').trans_eq (add_comm _ _)

theorem logLePrimes_2 (h : S.A.IsStepGenerated U) (h' : S.A.IsStepGenerated U') (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * S.A.localJoinDefect ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.localJoinDefect ℓ U U' :=
  (AddNeTopToRealLeAddTheory.summableGtLog_3 S.d h h').sum_le_tsum s fun _ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem logLePrimes_4 (h : S.A.IsStepGenerated U) (h' : S.A.IsStepGenerated U') {ι : Type} [Fintype ι]
    {m : ι → ℕ} {φ : ι → ℝ} (hφ : ∀ f, 0 ≤ φ f)
    (hm : Pairwise fun f f' => Nat.Coprime (m f) (m f')) :
    ∑ f, (Real.log (m f) * φ f * rel U U' - S.logRel (m f) (φ f) U U') ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.localJoinDefect ℓ U U' := by
  classical
  have disjointSpan : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) fun f => valueEqZero_7 (m f) :=
    fun f _ f' _ ne => Finset.disjoint_left.2 fun _ hf hf' => Finset.disjoint_left.1
      (hm ne).disjoint_primeFactors (Finset.mem_subtype.1 hf) (Finset.mem_subtype.1 hf')
  refine (Finset.sum_le_sum fun f _ => logBound_330 (hφ f) h h').trans ?_
  rw [← Finset.sum_biUnion disjointSpan]
  exact logLePrimes_2 h h' _

end Index

private theorem lamPos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) * R.J i :=
  S.lamBound_22.mono fun _ h => by nlinarith [h.1, h.2]

private theorem lamNonneg_7 (hg : 0 ≤ g) (i : ℕ) : 0 ≤ g * S.lam i :=
  mul_nonneg hg (Nat.cast_nonneg _)

private theorem aBound_8 {f f' : ℕ → ℝ} {a a' : ℝ}
    (h : Tendsto (fun i => f i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a))
    (h' : Tendsto (fun i => f' i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a'))
    (le : ∀ᶠ i in (R.U : Filter ℕ), f i ≤ f' i) : a ≤ a' :=
  le_of_tendsto_of_tendsto h h' ((le.and (lamPos (S := S))).mono fun _ hi =>
    div_le_div_of_nonneg_right hi.1 hi.2.le)

private theorem tendstoGtLog_3 (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (g : ℝ) (T T' : S.subalgebraInProof_3) :
    Tendsto (fun i => Real.log (u i) * (g * S.lam i) * rel (T i) (T' i) / (S.lam i * R.J i))
      (R.U : Filter ℕ) (𝓝 ((valuationSubringInProof.fin u).depth R * g * rel (S.idealInclusion T) (S.idealInclusion T'))) := by
  refine ((hu.tendstoGtLog.mul_const g).mul (S.hyperfilterNeMul.tendstoGtRel T T')).congr' ?_
  filter_upwards [lamPos (S := S)] with i hi
  have : (S.lam i : ℝ) ≠ 0 := fun e => by simp [e] at hi
  have : R.J i ≠ 0 := fun e => by simp [e] at hi
  simp only [valuationSubringInProof.u]
  field_simp

theorem tendstoGtLam_21 (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hg : 0 ≤ g) (T T' : S.subalgebraInProof_3) : Tendsto
    (fun i => S.logRel (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.lengthInProof u g T T')) := by
  set b := (valuationSubringInProof.fin u).depth R * g * rel (S.idealInclusion T) (S.idealInclusion T')
  refine tendstoTendstoGt R.U (C := |b| + 1) ?_
  filter_upwards [lamPos (S := S), (tendstoGtLog_3 hu g T T').eventually (gt_mem_nhds
    (show b < |b| + 1 by linarith [le_abs_self b]))] with i hi hb
  rw [abs_of_nonneg (div_nonneg valueNonneg_193 hi.le)]
  exact (div_le_div_of_nonneg_right (logBound_177 (lamNonneg_7 hg i)) hi.le).trans hb.le

theorem finBound (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hg : 0 ≤ g) (T T' : S.subalgebraInProof_3) :
    S.lengthInProof u g T T' ≤ (valuationSubringInProof.fin u).depth R * g * rel (S.idealInclusion T) (S.idealInclusion T') :=
  aBound_8 (tendstoGtLam_21 hu hg T T') (tendstoGtLog_3 hu g T T')
    (.of_forall fun i => logBound_177 (lamNonneg_7 hg i))

theorem tBound_2 (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hg : 0 ≤ g) (T T' T'' : S.subalgebraInProof_3) :
    S.lengthInProof u g T T'' ≤ S.lengthInProof u g T T' + S.lengthInProof u g T' T'' :=
  aBound_8 (tendstoGtLam_21 hu hg T T'') (by
    simpa only [add_div] using (tendstoGtLam_21 hu hg T T').add (tendstoGtLam_21 hu hg T' T''))
    (.of_forall fun i => addBound_390 (lamNonneg_7 hg i))

theorem keyFinBoundEq (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hg : 0 ≤ g) {V V' : S.subalgebraInProof_3} (e : S.idealInclusion T = S.idealInclusion V)
    (e' : S.idealInclusion T' = S.idealInclusion V') : S.lengthInProof u g T T' = S.lengthInProof u g V V' := by
  have zero : ∀ {W W'}, S.idealInclusion W = S.idealInclusion W' → S.lengthInProof u g W W' = 0 := fun e =>
    le_antisymm ((finBound hu hg _ _).trans_eq (by simp [e, rel])) <| ge_of_tendsto
      (tendstoGtLam_21 hu hg _ _) ((lamPos (S := S)).mono fun _ hi => div_nonneg valueNonneg_193 hi.le)
  have := tBound_2 hu hg T V T'; have := tBound_2 hu hg V V' T'
  have := tBound_2 hu hg V T V'; have := tBound_2 hu hg T T' V'
  linarith [zero e, zero e', zero e.symm, zero e'.symm]

theorem matrixInProof_24.addBound_115 (h : S.matrixInProof_24 T) (h' : S.matrixInProof_24 T') (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hg : 0 ≤ g) (V : S.subalgebraInProof_3) :
    S.lengthInProof u g (T ⊔ T') V ≤ S.lengthInProof u g T V + S.lengthInProof u g T' V + S.withZeroMultiplicative T T' :=
  aBound_8 (tendstoGtLam_21 hu hg (T ⊔ T') V) (by simpa only [add_div] using
    ((tendstoGtLam_21 hu hg T V).add (tendstoGtLam_21 hu hg T' V)).add (h.tendstoGtPrimes h'))
    (.of_forall fun i => (logBound_314 (lamNonneg_7 hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (logLePrimes_2 (h.word i) (h'.word i) _)))

theorem matrixInProof_24.addBound_124 (h : S.matrixInProof_24 T) (h' : S.matrixInProof_24 T') (hu : (valuationSubringInProof.fin u).SubringLamCondition R) (hg : 0 ≤ g) (V : S.subalgebraInProof_3) :
    S.lengthInProof u g V (T ⊓ T') ≤ S.lengthInProof u g V T + S.lengthInProof u g V T' + S.withZeroMultiplicative T T' :=
  aBound_8 (tendstoGtLam_21 hu hg V (T ⊓ T')) (by simpa only [add_div] using
    ((tendstoGtLam_21 hu hg V T).add (tendstoGtLam_21 hu hg V T')).add (h.tendstoGtPrimes h'))
    (.of_forall fun i => (logBound_276 (lamNonneg_7 hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (logLePrimes_2 (h.word i) (h'.word i) _)))

theorem matrixInProof_24.finBound_3 (h : S.matrixInProof_24 T) (h' : S.matrixInProof_24 T') {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ}
    {g : ι → ℝ} (hu : ∀ f, (valuationSubringInProof.fin (u f)).SubringLamCondition R ∧ 0 ≤ g f)
    (hd : Pairwise fun f f' => (valuationSubringInProof.fin (u f)).LinearIndependentCondition_2 R (.fin (u f'))) :
    ∑ f, ((valuationSubringInProof.fin (u f)).depth R * g f * rel (S.idealInclusion T) (S.idealInclusion T') - S.lengthInProof (u f) (g f) T T') ≤
      S.withZeroMultiplicative T T' := by
  have isRelPrimeBind : ∀ᶠ i in (R.U : Filter ℕ), ∀ f f', f ≠ f' → Nat.Coprime (u f i) (u f' i) :=
    eventually_all.2 fun f => eventually_all.2 fun f' => by
      by_cases e : f = f'
      · exact .of_forall fun _ ne => absurd e ne
      · exact (hd e : ∀ᶠ i in (R.U : Filter ℕ), _).mono fun _ hi _ => hi
  exact aBound_8 (S := S) (by
      simpa only [Finset.sum_div, sub_div] using tendsto_finsetSum _ fun f _ =>
        (tendstoGtLog_3 (hu f).1 (g f) T T').sub (tendstoGtLam_21 (hu f).1 (hu f).2 T T'))
    (h.tendstoGtPrimes h') (isRelPrimeBind.mono fun i hi => logLePrimes_4 (h.word i) (h'.word i)
      (fun f => lamNonneg_7 (hu f).2 i) fun _ _ ne => hi _ _ ne)

end IndepCondition
end ArithmeticProofFramework.Ultralimits

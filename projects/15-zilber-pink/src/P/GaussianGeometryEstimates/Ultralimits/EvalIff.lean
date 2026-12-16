module

public import P.GaussianGeometryEstimates.Ultralimits.SupIdentityBoxEq
import P.GaussianGeometryEstimates.IndependenceAndRenaming.StepCondition
import P.GaussianGeometryEstimates.Ultralimits.LamIdentity
import P.GaussianGeometryEstimates.Ultralimits.XIdentity
import P.GaussianGeometryEstimates.Ultralimits.FinInf

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.Ultralimits
open RadialMetricAction RealValuedLattice

namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.subalgebraInProof_3}

theorem iocIdentity_10 {y y' : S.A.M.F} {ρ ρ' : ℕ} (h : BinaryForms.IsIntegerStepWithin y ρ) (h' : BinaryForms.IsIntegerStepWithin y' ρ')
    (hc : StepCondition_4 y y') (φ : S.A.M.Sub Unit → ℝ) :
    BinaryForms.IsIntegerStepWithin (y ⊞₂ y') (ρ + ρ') ∧ ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂
        y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i)
          := by
  exact ⟨h.box h', InfLeSupIsModularLatticeTheory.iocIdentity_11 h h' hc φ⟩

theorem InlCondition.addIdentity_210 (h : S.InlCondition y x.1) (h' : S.InlCondition y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepCondition_4 (y i) (y' i)) : S.ht (fun i => y i ⊞₂ y' i) = S.ht y +
        S.ht y' := by
  obtain ⟨ρ, hρ, -⟩ := h.1.range
  obtain ⟨ρ', hLamBound_4, -⟩ := h'.1.range
  refine subEqZeroAbsNonposIffGt (((IntegralIdentityLogCondition.tendstoBound_3 h.1).1.add (IntegralIdentityLogCondition.tendstoBound_3 h'.1).1).congr' ?_)
  filter_upwards [hc] with i hi
  rw [InfLeSupIsModularLatticeTheory.addBound_47 S.d (h.1.fin i) (h'.1.fin i) (hρ i) (hLamBound_4 i) hi, add_div]

private theorem InlCondition.distBound_29 (h : S.InlCondition y x.1) (a : ℕ) : ∃ w, S.InlCondition w (S.inlConditionLeDist a x).1 ∧
    (∀ i, BinaryForms.IsIntegerStepWithin (w i) (2 * a * S.lam i)) ∧ ∀ i, InfLeSupIsModularLatticeTheory.StepCondition_5 (w i) (y i) := by
  obtain ⟨ρ, hρ, -⟩ := h.1.range
  choose w submoduleInProof_37 hD hd hI hs using fun i =>
    InfLeSupIsModularLatticeTheory.distBound_29 S.d (h.1.fin i) (hρ i) ((a : ℝ≥0) * S.lam i)
  have hI' : ∀ i, BinaryForms.IsIntegerStepWithin (w i) (2 * a * S.lam i) := fun i => by
    simpa [mul_assoc, ← Nat.cast_mul] using hI i
  obtain ⟨y', hy', -, hdist, -⟩ := InlCondition.inlConditionLeDist (S := S) h (a : ℝ≥0)
  have h5 : ∀ i, dist (y' i) (w i) ≤ 5 := fun i => by
    linarith [(dist_triangle_right _ _ _).trans (add_le_add (hdist i) (hd i))]
  have hm : ArithmeticProofFramework.totalRank (S.A.M.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.subEqCard_3, S.A.mass]; simp
  have spanUniv_33 : ∀ i, |(w i).firstMoment - (y' i).firstMoment| ≤ 5 := fun i => abs_le_of_sq_le_sq (by
    nlinarith [L2Filtration.distIdentity_12 hm (w i) (y' i), dist_comm (w i) (y' i), h5 i,
      dist_nonneg (x := w i) (y := y' i)]) (by norm_num)
  have adm : S.IntegralIdentityLogCondition w :=
    { fin := submoduleInProof_37
      range := ⟨fun i => 2 * a * S.lam i, hI',
        ((TransIsBigOCeilLtAddOneTheory.lamEqFilter S).const_mul_left (2 * a : ℝ)).congr_left
          fun i => by push_cast; ring⟩
      mean := TransIsBigOCeilLtAddOneTheory.fEqFilter S (by simpa [sub_div] using
        (TransIsBigOCeilLtAddOneTheory.tendstoGtLam_5 S (.of_forall spanUniv_33)).add hy'.1.mean.tendsto_div_nhds_zero)
      height := (Asymptotics.isBigO_of_le _ fun i => by
        simpa [abs_of_nonneg, S.d.valueNonneg_4, submoduleInProof_37 i, h.1.fin i] using hD i).trans h.1.height }
  exact ⟨w, InlCondition.rootFilter hy' adm (TransIsBigOCeilLtAddOneTheory.tendstoGtLam_5 S
    (.of_forall fun i => by rw [abs_of_nonneg dist_nonneg]; exact h5 i)), hI', hs⟩

private theorem tendstoGtLam_30 {w : ℕ → S.A.M.F} (h : S.InlCondition y x.1) (hw : S.InlCondition w z.1) {ρ r : ℕ →
    ℕ} {c : ℕ}
    (int : ∀ i, BinaryForms.IsIntegerStepWithin (y i) (ρ i)) (isIntegralIff : ∀ i, BinaryForms.IsIntegerStepWithin (w i) (r i)) (hρ : ∀ i, ρ i ≤ c *
        S.lam i)
    (hr : ∀ i, r i ≤ c * S.lam i) :
    Tendsto (fun i => S.d.logBound_16 (y i) (w i) (ρ i) (r i) (u₀ R i) / ((S.lam i : ℝ) ^ 2 * Real.log
        (u₀ R i)))
      (R.U : Filter ℕ) (𝓝 (S.indepCondition x z)) := by
  have key := (S.infInProof_3 valuationSubringEqOne.1).logBound_16 x z y w ρ r c (fun i => (u₀ R i : ℚ)) 1 h hw
    (.of_forall fun i => ⟨int i, isIntegralIff i, by exact_mod_cast hρ i, by exact_mod_cast hr i, by
      rw [Nat.abs_cast]
      exact_mod_cast (Nat.one_le_ceil_iff.mpr (Real.exp_pos _) : 1 ≤ u₀ R i)⟩)
          (tendsto_const_nhds.congr' ?_)
  · simpa [indepCondition] using key
  filter_upwards [TransIsBigOCeilLtAddOneTheory.oneBound_6 R] with i hJImpl
  simp [div_self (Real.log_pos (show (1 : ℝ) < u₀ R i from
    (Real.one_lt_exp_iff.mpr (by linarith)).trans_le (Nat.le_ceil _))).ne']

private theorem addIdentity_452 (h : S.InlCondition y x.1) (h' : S.InlCondition y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepCondition_4 (y i) (y' i)) (z : S.X) (a : ℕ) :
    S.indepCondition (S.inlConditionLeDist a x ⊞ S.inlConditionLeDist a x') (S.inlConditionLeDist a z) =
      S.indepCondition (S.inlConditionLeDist a x) (S.inlConditionLeDist a z) + S.indepCondition (S.inlConditionLeDist a x') (S.inlConditionLeDist a z) := by
  obtain ⟨w, hw, submoduleInProof_59, equivPerm⟩ := InlCondition.distBound_29 h a
  obtain ⟨w', hw', hHwInlCondition, hTopIdentity_5⟩ := InlCondition.distBound_29 h' a
  obtain ⟨v, hvImpl, lieLeNorm, -⟩ := InlCondition.distBound_29 (S.inlConditionRep z) a
  have t := fun i => le_refl (2 * a * S.lam i)
  refine tendsto_nhds_unique (tendstoGtLam_30 (hw.box hw').1 hvImpl (fun i => (submoduleInProof_59 i).box (hHwInlCondition i)) lieLeNorm
    (c := 4 * a) (by intro; ring_nf; rfl) (by intro; nlinarith))
    (((tendstoGtLam_30 hw hvImpl submoduleInProof_59 lieLeNorm t t).add (tendstoGtLam_30 hw' hvImpl hHwInlCondition lieLeNorm t t)).congr' ?_)
  filter_upwards [hc] with i hi
  rw [InfLeSupIsModularLatticeTheory.logBoundIdentity_4 S.d (submoduleInProof_59 i) (hHwInlCondition i) ((equivPerm i).stepCondition_7 (hTopIdentity_5 i) hi), add_div]

theorem InlCondition.addIdentity_196 (h : S.InlCondition y x.1) (h' : S.InlCondition y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepCondition_4 (y i) (y' i)) (z : S.X) : S.indepCondition (x ⊞ x') z = S.indepCondition x z +
        S.indepCondition x' z := by
  have hl := S.bGt (valuationSubringEqOne (R := R)).1
  have algebraMapIdentity_3 : ∀ u : S.X, Tendsto (fun a : ℕ => S.inlConditionLeDist a u) atTop (𝓝 u) :=
    fun u => (S.tendstoGtAtTop_11 u).comp tendsto_natCast_atTop_atTop
  have tendstoGtAtTop_2 := (hl.continuousInProof_24.tendsto z).comp (algebraMapIdentity_3 z)
  have L := hl.tendstoGtLam_9 ((MetricSpaceZeroMulActionCombClass.continuousGt.tendsto _).comp ((algebraMapIdentity_3 x).prodMk_nhds (algebraMapIdentity_3 x'))) tendstoGtAtTop_2
  exact tendsto_nhds_unique L (((hl.tendstoGtLam_9 (algebraMapIdentity_3 x) tendstoGtAtTop_2).add (hl.tendstoGtLam_9 (algebraMapIdentity_3 x') tendstoGtAtTop_2)).congr
    fun a => (addIdentity_452 h h' hc z a).symm)

private theorem primesNonneg (U U' : S.A.M.Sub Unit) :
    0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.localJoinDefect ℓ U U' :=
  tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
    ENNReal.toReal_nonneg

private theorem oneLeLam_4 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ S.lam i * R.J i := by
  filter_upwards [R.hU (S.tendstoGtLam_2.eventually_ge_atTop 1), R.hU (R.hJImpl.eventually_ge_atTop 1)]
    with i h₁ h₂
  have : (1 : ℝ) ≤ S.lam i := by exact_mod_cast h₁
  nlinarith

theorem matrixInProof_24.tendstoGtPrimes (h : S.matrixInProof_24 T) (h' : S.matrixInProof_24 T') : Tendsto (fun i =>
    (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.localJoinDefect ℓ (T i) (T' i)) / (S.lam i * R.J i)) (R.U : Filter
        ℕ)
    (𝓝 (S.withZeroMultiplicative T T')) := by
  have e := ((h.submoduleEqTop h').tendstoGtDeg.add (h.degreeOfLeN h').tendstoGtDeg).sub (h.tendstoGtDeg.add h'.tendstoGtDeg)
  refine tendstoTendstoGt _ (C := S.ringHomEqSupport (T ⊔ T') + S.ringHomEqSupport (T ⊓ T') - (S.ringHomEqSupport T + S.ringHomEqSupport T') + 5) ?_
  filter_upwards [e.eventually (gt_mem_nhds (lt_add_one _)), S.oneLeLam_4] with i hi h1
  have hp : (0 : ℝ) < S.lam i * R.J i := by linarith
  have hs := S.d.degBoundInProof (h.word i) (h'.word i)
  simp only [Pi.sup_apply, Pi.inf_apply, Fintype.card_unit, ← add_div, ← sub_div,
    div_lt_iff₀ hp] at hi hs
  rw [abs_of_nonneg (div_nonneg (primesNonneg _ _) hp.le), div_le_iff₀ hp]
  push_cast at hs
  linarith

theorem matrixInProof_24.valueNonneg_75 (h : S.matrixInProof_24 T) (h' : S.matrixInProof_24 T') : 0 ≤ S.withZeroMultiplicative T T' :=
  ge_of_tendsto (h.tendstoGtPrimes h') (S.oneLeLam_4.mono fun _ hi =>
    div_nonneg (primesNonneg _ _) (by linarith))

private theorem matrixInProof_24.tendstoGtLam_26 (h : S.matrixInProof_24 T) (h' : S.matrixInProof_24 T') :
    Tendsto (fun i => S.d.primesLog (S.lamNatAbs T i) (S.lamNatAbs T' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U :
        Filter ℕ)
      (𝓝 (S.ringHomEqSupport (T ⊔ T') + S.ringHomEqSupport (T ⊓ T') - S.ringHomEqSupport T - S.ringHomEqSupport T' - S.withZeroMultiplicative T T')) := by
  refine Tendsto.congr' ?_ (((((h.submoduleEqTop h').tendstoGtDeg.add (h.degreeOfLeN h').tendstoGtDeg).sub
    h.tendstoGtDeg).sub h'.tendstoGtDeg).sub (h.tendstoGtPrimes h'))
  filter_upwards [oneLeLam_4 (S := S)] with i hi
  rw [lamNatAbs, lamNatAbs, InfLeSupIsModularLatticeTheory.primesLogEqDeg S.d (h.word i) (h'.word i)]
  simp only [Pi.sup_apply, Pi.inf_apply, NNReal.coe_natCast]
  field_simp

private theorem natAbsInProof_12 (le : T' ≤ T) (i : ℕ) : StepCondition_4 (S.lamNatAbs T i) (S.lamNatAbs T' i) :=
  ((InfLeSupIsModularLatticeTheory.stepCondition_11 _ _).natAbsInProof _).stepCondition_7 ((InfLeSupIsModularLatticeTheory.stepCondition_11 _ _).natAbsInProof _)
    (InfLeSupIsModularLatticeTheory.stepCondition_14 (le i))

theorem matrixInProof_24.addBound_204 (h : S.matrixInProof_24 T) (h' : S.matrixInProof_24 T') (z : S.X) :
    S.matrixPowerSeries z T + S.matrixPowerSeries z T' + S.withZeroMultiplicative T T' ≤ S.matrixPowerSeries z (T ⊔ T') + S.matrixPowerSeries z (T ⊓ T') := by
  have key := depthLeE (S := S) (c := 1) (valuationSubringEqOne (R := R)).1 rfl (S.valuationLePow_3.ν (P₀ R) z)
    h.inlCondition_3 h'.inlCondition_3 (by simpa using supportMonomialLam T) (by simpa using supportMonomialLam T')
    (.of_forall fun _ => le_rfl) (h.tendstoGtLam_26 h')
  have := (h.submoduleEqTop h').inlCondition_3.addIdentity_196 (h.degreeOfLeN h').inlCondition_3 (.of_forall (natAbsInProof_12 inf_le_sup)) z
  rw [(valuationSubringEqOne (R := R)).2, one_mul] at key
  rw [← h.supIdentityBoxEq h'] at this
  change S.indepCondition _ z + S.indepCondition _ z - S.indepCondition _ z ≤ _ at key
  simp only [matrixPowerSeries]
  linarith

theorem evalIff (S : IndepCondition R) : S.valuationLePow_3.UltrafilterTendstoAtTopRepData := by
  intro u u' ξ finiteIndexInProof x z hu hu' e
  set t : ℝ := ξ * (valuationSubringInProof.inf u).depth R
  have t0 : 0 ≤ t := mul_nonneg ξ.2 (hu.2.2 u rfl).le
  set c : ℕ → ℕ := fun i => ⌈Real.exp (t * R.J i)⌉₊
  have hac : ∀ i, 0 < 1 ∧ 1 ≤ c i := fun i => ⟨one_pos, Nat.one_le_ceil_iff.2 (Real.exp_pos _)⟩
  have b : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ t * R.J i ≤ Real.log (c i) ∧
      Real.log (c i) ≤ t * R.J i + Real.log 2 := (TransIsBigOCeilLtAddOneTheory.oneBound_6 R).mono fun i h => by
    have := Real.one_le_exp (mul_nonneg t0 (by linarith) : 0 ≤ t * R.J i)
    have : (c i : ℝ) < Real.exp (t * R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h3 : Real.exp (t * R.J i) ≤ c i := Nat.le_ceil _
    refine ⟨h, (Real.le_log_iff_exp_le (by linarith)).2 h3, ?_⟩
    rw [← Real.log_exp (t * R.J i), ← Real.log_mul (Real.exp_pos _).ne' two_ne_zero]
    exact Real.log_le_log (by linarith) (by linarith)
  have hc : R.FilterExpCondition_2 (coeffEqSupport c) := ⟨t + 1, b.mono fun i hi => by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), ← Real.exp_log (Nat.cast_pos.2 (hac
        i).2)]
    exact Real.exp_le_exp.2 (by nlinarith [Real.log_two_lt_d9, hi.1, hi.2.2])⟩
  have hs : R.logHeightLeFinrank_2 (fun i => Real.log (c i / ((1 : ℕ) : ℝ))) = t := R.limsupENNRealIdentity <| by
    simp only [Nat.cast_one, div_one]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ((tendsto_const_nhds (x := Real.log 2)).div_atTop
          UltrafilterFilterAtTopUniformOnData.tendstoFilter).const_add t)
      (b.mono fun i hi => by rw [le_div_iff₀ (by linarith)]; exact hi.2.1)
      (b.mono fun i hi => ?_)
    rw [div_le_iff₀ (by linarith [hi.1]), add_mul, div_mul_cancel₀ _ (by linarith [hi.1])]
    linarith [hi.2.2]
  exact (S.valuationSubringIdentity_3 hac hc u ξ x z hu hs).symm.trans (S.valuationSubringIdentity_3 hac hc u' finiteIndexInProof x z hu' (hs.trans e))

end IndepCondition
end ArithmeticProofFramework.Ultralimits

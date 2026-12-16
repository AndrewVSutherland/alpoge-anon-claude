module

public import P.BoxTileEstimates.ShearedBoxEstimates.ExistsNeZeroSubmodule2
public import P.LogMeasureWeights.ConePointApproximation.CardLeMatrix3
public import P.ResidueConePoints.ProjectiveLinePoints.OnePoint
public import P.GaloisPrimeEstimates.ScaleParameters.DistLeAdd
public import P.LogMeasureWeights.WeightFamilyBounds.SubmoduleZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.MemOfIndicatorNeZeroMeasureTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Cone ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

theorem unfoldIndicatorApplyEq {p : ℕ} (hW : IooCondition) {hi : ℝ} (hhi : hi < p) {γ : ℝ → ℝ≥0}
    (hγ : ∀ μ, γ μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi) (μ : ℝ) (hμ : μ ≠ 1) : ZeroFreeHalfPlane.aevalEqRange p γ μ = γ μ := by
  unfold ZeroFreeHalfPlane.aevalEqRange
  rw [hW.1 p]
  by_cases h : γ μ = 0
  · simp [Set.indicator_apply, h]
  · obtain ⟨h1, h2⟩ := hγ μ h
    exact Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) p from ⟨lt_of_le_of_ne h1 (Ne.symm hμ), by linarith⟩) γ

theorem oneStrictBound_66 {p : ℕ} (hW : IooCondition) {γ : ℝ → ℝ≥0} {μ : ℝ} (h : ZeroFreeHalfPlane.aevalEqRange p γ μ ≠ 0) :
    1 < μ ∧ μ < p := by
  unfold ZeroFreeHalfPlane.aevalEqRange at h
  rw [hW.1 p] at h
  exact (Set.mem_of_indicator_ne_zero h : μ ∈ Set.Ioo (1 : ℝ) p)

theorem oneDistinct_2 : ∀ᵐ μ : ℝ ∂volume, μ ≠ 1 := by
  simpa [ae_iff] using (measure_singleton (μ := (volume : Measure ℝ)) (1 : ℝ))

theorem coneEqRangeIoi_2 {p : ℕ} [Fact p.Prime] (hW : IooCondition) {hi : ℝ} {n : ℕ} (hhi : n = 0 ∨ hi < p)
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi) (hb : ∀ m μ, b m μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi) :
    ZeroFreeHalfPlane.Cone.cardEqT p n a b = rangeIoi n a b := by
  rcases hhi with rfl | hhi
  · simp [ZeroFreeHalfPlane.Cone.cardEqT, rangeIoi]
  unfold ZeroFreeHalfPlane.Cone.cardEqT rangeIoi
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold ArithmeticProofFramework.PrimePowerModules.weightInner
  rw [measureEqIoi_2 (fun μ hμ => ?_)]
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae oneDistinct_2] with μ hμ
    rw [unfoldIndicatorApplyEq hW hhi (ha m) μ hμ, unfoldIndicatorApplyEq hW hhi (hb m) μ hμ]
  · have h1 : ZeroFreeHalfPlane.aevalEqRange p (a m) μ ≠ 0 := by
      intro h
      simp [h] at hμ
    exact oneStrictBound_66 hW h1

theorem coneEqRangeIoi_3 {p : ℕ} [Fact p.Prime] (hW : IooCondition) {hi : ℝ} {n : ℕ} (hhi : n = 0 ∨ hi < p)
    {a : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi) :
    ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n a = rangeIoi_2 n a := by
  rcases hhi with rfl | hhi
  · simp [ZeroFreeHalfPlane.Cone.eNNRealLeMetric, rangeIoi_2]
  unfold ZeroFreeHalfPlane.Cone.eNNRealLeMetric rangeIoi_2
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold ArithmeticProofFramework.PrimePowerModules.weightMass
  rw [measureEqIoi_2 (fun μ hμ => ?_)]
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae oneDistinct_2] with μ hμ
    rw [unfoldIndicatorApplyEq hW hhi (ha m) μ hμ]
  · exact oneStrictBound_66 hW (p := p) (γ := a m) (by exact_mod_cast hμ)

theorem measurableConditionGt_11 (n : ℕ) (r : ℝ≥0) : MeasurableCondition n (coneInProof_2 n fun _ => r) := by
  refine ⟨fun m => ?_, ⟨r, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold coneInProof_2; split_ifs
    · exact measurable_const
    · exact measurable_const
  · unfold coneInProof_2; split_ifs
    · exact le_rfl
    · simp
  · unfold coneInProof_2; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp
  · unfold coneInProof_2; simp [show ¬ m < n by omega]

theorem smulApplyGe (n : ℕ) (t : ℝ≥0) : (t • coneInProof_2 n fun _ => (1 : ℝ≥0)) = coneInProof_2 n fun _ => t := by
  funext j μ
  simp only [coneInProof_2, Pi.smul_apply]
  split_ifs <;> simp

open Classical in
theorem cardLeMatrix_9 (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ]
    [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ) (st : σ → ℕ → ℝ → ℝ≥0)
    (hst : ∀ α, MeasurableCondition sc.n (st α)) (hle : ∀ α j μ, st α j μ ≤ 1) (hplImpl : ArtinLSeriesCondition_5 e st)
    (lo hi : ℝ) (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ) (hhi : hi ≤ 19 / 10 * lo) (hlh : lo ≤ hi)
    (σ' : ℝ≥0) (hσ1 : 1 ≤ σ') (realInProof_65 : (σ' : ℝ) ≤ lo)
    (P : Nat.Primes) (naturalInProof_35 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime]
    (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n)) (hE : IsUniformLocal fun o α => E α o)
    (N : Finset (OnePoint (ZMod (P : ℕ)))) (hOnePointNotMemN : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F)
    (hz : ∀ v ∈ N, ∃ euImpl : (w.core P).W'.M.F, SubmoduleMatrixSubmoduleSize euImpl ∧
      zc v = σ' • (boxSum Finset.univ (Sum.elim
        (fun π => labSpanRange (w.sys P naturalInProof_35) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => spanRange (w.sys P naturalInProof_35) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ euImpl))
    (hzi : ∃ condInr : (w.core P).W'.M.F, SubmoduleMatrixSubmoduleSize condInr ∧
      zc OnePoint.infty = hi.toNNReal • (boxSum Finset.univ (Sum.elim
        (fun π => spanRange (w.sys P naturalInProof_35) sc.n (coneInProof_2 sc.n fun _ => 1) (E (e.lo π)))
        (fun i => spanRange (w.sys P naturalInProof_35) sc.n (coneInProof_2 sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ condInr))
    (s : OnePoint (ZMod (P : ℕ))) (hs : s ∉ insert OnePoint.infty N)
    {subringInProof_16 : ℝ} (insertOnePoint : ∀ v ∈ insert OnePoint.infty N, radius (zc v) ≤ subringInProof_16)
    (hp : 16 * (sc.n : ℝ) ^ 2 * (N.card + 2) * hi ≤ (P : ℕ))
    (realInProof_45 : 8 * √(sc.n : ℝ) * ((N.card + 1) * subringInProof_16) ≤ (P : ℕ)) :
    N.card * σ' * rangeIoi_4 sc.n st + hi * rangeIoiInr_2 e sc.n st - 2 * Fintype.card Pl ≤
      conePairing (fibZMod (P : ℕ) (insert OnePoint.infty N) zc s)
        (boxSum Finset.univ (Sum.elim
          (fun π => labSpanRange (w.sys P naturalInProof_35) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) s)
          (fun i => spanRange (w.sys P naturalInProof_35) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i)))))) := by
  have hOneLeLo : 1 ≤ lo := le_trans (by exact_mod_cast hσ1) realInProof_65
  have hLoNonneg_2 : 0 ≤ lo := by linarith
  have hHiNonneg : 0 ≤ hi := by linarith
  have hSubringMembershipIdentity : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hLoNonneg_2
  have hToNNRealEqCoeToNNReal_3 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ hHiNonneg
  have hSys : sc.n = 0 ∨ hi < ((P : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos sc.n with h | h
    · exact Or.inl h
    · right
      have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast h
      have hn2 : (1 : ℝ) ≤ (sc.n : ℝ) ^ 2 := by nlinarith
      have hc3 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
      have h5 : (16 : ℝ) * 1 * 5 * hi ≤ 16 * (sc.n : ℝ) ^ 2 * (N.card + 2) * hi := by
        gcongr
        linarith
      linarith
  have hSupportGt : ∀ α j μ, st α j μ ≠ 0 → 1 ≤ μ ∧ μ ≤ hi := fun α j μ h =>
    ⟨le_trans hOneLeLo (hsupp α j μ h).1, (hsupp α j μ h).2⟩
  have hHyx : ∀ α, IsUniformLocal (E α) := fun α =>
    hE.comp (cardEqFintypeCardCardSubtype (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ sc.n)) α) fun x => ⟨fun _ => x, rfl⟩)
  have hud : ∀ π, e.up π ≠ e.lo π := fun π h => by
    have h' := e.injective h
    simp at h'
  have hMaxEqBy : ∀ π, IsUniformLocal (pairVariables (E (e.up π)) (E (e.lo π))) := fun π =>
    hE.comp (cardEqFintypeCardCardSubtype ((Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ sc.n)) (e.up π)).prod
      (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ sc.n)) (e.lo π)))
      fun y => ⟨fun α => if α = e.up π then y.1 else y.2, by simp [(hud π).symm]⟩)
  let f : (σ → ZMod ((P : ℕ) ^ sc.n)) →
      (Pl → ZMod ((P : ℕ) ^ sc.n)) × (Pl → ZMod ((P : ℕ) ^ sc.n)) × (rInProof_4 → ZMod ((P : ℕ) ^ sc.n)) :=
    fun x => (fun π => x (e.up π), fun π => x (e.lo π), fun i => x (e (Sum.inr i)))
  have hfb : Function.Bijective f := by
    constructor
    · intro x y hxy
      simp only [f, Prod.mk.injEq] at hxy
      obtain ⟨h1, h2, h3⟩ := hxy
      funext α
      obtain ⟨t, rfl⟩ := e.surjective α
      rcases t with ⟨π, i⟩ | j
      · fin_cases i
        · exact congrFun h1 π
        · exact congrFun h2 π
      · exact congrFun h3 j
    · rintro ⟨A, B, C⟩
      refine ⟨fun α => match e.symm α with
        | Sum.inl (π, i) => if i = 0 then A π else B π
        | Sum.inr j => C j, ?_⟩
      simp [f, InjectiveElimCondition.up, InjectiveElimCondition.lo]
  have hMap_3 : IsUniformLocal fun o =>
      ((fun π => E (e.up π) o), (fun π => E (e.lo π) o), (fun i => E (e (Sum.inr i)) o)) :=
    hE.comp (uniqueApplySymmApply (Equiv.ofBijective f hfb))
  have hz' : ∀ v ∈ N, ∃ euImpl : (w.core P).W'.M.F, SubmoduleMatrixSubmoduleSize euImpl ∧
      zc v = boxSum Finset.univ (Sum.elim
        (fun π => labSpanRange (w.sys P naturalInProof_35) sc.n (σ' • st (e.up π)) (σ' • st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => spanRange (w.sys P naturalInProof_35) sc.n (σ' • st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ euImpl := by
    intro v hvImpl
    obtain ⟨euImpl, ⟨I, hI⟩, hzvImpl⟩ := hz v hvImpl
    refine ⟨σ' • euImpl, ⟨I, InjInjectivePadicValNatData.submoduleMatrix_7 hI σ'⟩, ?_⟩
    rw [hzvImpl, boxIdentity, ArithmeticProofFramework.ResidueGeometry.spanIdentity_3]
    congr 2
    funext x
    rcases x with π | i
    · exact (MvPolynomialPolynomialConstBallData.labComputableGtEq (w.sys P naturalInProof_35) (hst _) (hst _) σ' (hMaxEqBy π) v).symm
    · exact (matrixMatrixMembershipMem (w.sys P naturalInProof_35) (hst _) σ' (hHyx _)).symm
  have hzi' : ∃ condInr : (w.core P).W'.M.F, SubmoduleMatrixSubmoduleSize condInr ∧
      zc OnePoint.infty = boxSum Finset.univ (Sum.elim
        (fun π => spanRange (w.sys P naturalInProof_35) sc.n (coneInProof_2 sc.n fun _ => hi.toNNReal) (E (e.lo π)))
        (fun i => spanRange (w.sys P naturalInProof_35) sc.n (coneInProof_2 sc.n fun _ => hi.toNNReal) (E (e (Sum.inr i))))) ⊞₂ condInr := by
    obtain ⟨condInr, ⟨I, hI⟩, hzvImpl⟩ := hzi
    refine ⟨hi.toNNReal • condInr, ⟨I, InjInjectivePadicValNatData.submoduleMatrix_7 hI _⟩, ?_⟩
    rw [hzvImpl, boxIdentity, ArithmeticProofFramework.ResidueGeometry.spanIdentity_3]
    congr 2
    funext x
    rcases x with π | i
    · simp only [Sum.elim_inl]
      rw [← matrixMatrixMembershipMem (w.sys P naturalInProof_35) (measurableConditionGt_11 sc.n 1) _ (hHyx _), smulApplyGe]
    · simp only [Sum.elim_inr]
      rw [← matrixMatrixMembershipMem (w.sys P naturalInProof_35) (measurableConditionGt_11 sc.n 1) _ (hHyx _), smulApplyGe]
  have hhs : 8 * √(sc.n : ℝ) * radius (fibZMod (P : ℕ) (insert OnePoint.infty N) zc s) ≤ (P : ℕ) := by
    have h1 := WiExistsFinSuccTheory.sumBound_15 (insert OnePoint.infty N) zc s
    have h2 : ∑ v ∈ insert OnePoint.infty N, radius (zc v) ≤ (N.card + 1) * subringInProof_16 := by
      have h := Finset.sum_le_card_nsmul (insert OnePoint.infty N) (fun v => radius (zc v)) subringInProof_16 insertOnePoint
      rw [Finset.card_insert_of_notMem hOnePointNotMemN, nsmul_eq_mul] at h
      exact_mod_cast h
    have h3 : 0 ≤ 8 * √(sc.n : ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_left (h1.trans h2) h3).trans realInProof_45
  have key := InftyHsuppTheory.cardLeMatrix_11 (w.sys P naturalInProof_35) w.fueterPolyaConjectureStatement (n := sc.n) (a := fun π => st (e.up π))
    (c := fun π => st (e.lo π)) (d := fun i => st (e (Sum.inr i))) (fun π => hst _) (fun π => hst _)
    (fun i => hst _) (fun π m μ _ => ⟨(hplImpl π m μ).1, (hplImpl π m μ).2.1⟩) (fun π m μ => (hplImpl π m μ).2.2.1)
    (fun i m μ => hle _ m μ)
    (lo := lo.toNNReal) (hi := hi.toNNReal) (by rw [← NNReal.coe_le_coe, hSubringMembershipIdentity]; simpa using hOneLeLo)
    (Real.toNNReal_le_toNNReal hlh) (by rw [hSubringMembershipIdentity, hToNNRealEqCoeToNNReal_3]; exact hhi)
    (fun π m μ h => by rw [hSubringMembershipIdentity, hToNNRealEqCoeToNNReal_3]; exact hsupp _ m μ h)
    (fun i m μ h => by rw [hSubringMembershipIdentity, hToNNRealEqCoeToNNReal_3]; exact hsupp _ m μ h)
    (fun π => E (e.up π)) (fun π => E (e.lo π)) (fun i => E (e (Sum.inr i))) hMap_3 N hOnePointNotMemN hk
    (σ := σ') (by rw [← NNReal.coe_le_coe, hSubringMembershipIdentity]; exact realInProof_65) (by rw [hToNNRealEqCoeToNNReal_3]; exact hp) zc
    hz' hzi' s hs hhs
  have hg : ∀ α, cardEqT (P : ℕ) sc.n (st α) (st α) = rangeIoi sc.n (st α) (st α) :=
    fun α => coneEqRangeIoi_2 w.fueterPolyaConjectureStatement hSys (hSupportGt α) (hSupportGt α)
  have hm : ∀ α, ZeroFreeHalfPlane.Cone.eNNRealLeMetric (P : ℕ) sc.n (st α) = rangeIoi_2 sc.n (st α) :=
    fun α => coneEqRangeIoi_3 w.fueterPolyaConjectureStatement hSys (hSupportGt α)
  have transvectionInProof_6 : ∑ π, artinLSeries_11 (P : ℕ) sc.n (st (e.up π)) (st (e.lo π)) +
      ∑ i, cardEqT (P : ℕ) sc.n (st (e (Sum.inr i))) (st (e (Sum.inr i))) = rangeIoi_4 sc.n st := by
    unfold rangeIoi_4 artinLSeries_11
    simp only [hg]
    rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, InjectiveElimCondition.up, InjectiveElimCondition.lo]
  have hENNRealGt : ∑ π, ZeroFreeHalfPlane.Cone.eNNRealLeMetric (P : ℕ) sc.n (st (e.lo π)) +
      ∑ i, ZeroFreeHalfPlane.Cone.eNNRealLeMetric (P : ℕ) sc.n (st (e (Sum.inr i))) = rangeIoiInr_2 e sc.n st := by
    unfold rangeIoiInr_2
    simp only [hm]
  beta_reduce at key
  rw [transvectionInProof_6, hENNRealGt, hToNNRealEqCoeToNNReal_3] at key
  exact key

end ArtinLSeries.BoxTileEstimates.MemOfIndicatorNeZeroMeasureTheory


module

public import P.LogMeasureWeights.ConePointApproximation.CardLeMatrix2
public import P.BoxTileEstimates.ShearedBoxEstimates.RangeIoiLeMatrix
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.ZModBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.CoeNeInftyIntegrableIndicatorIffTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Cone ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ArtinLSeries.BoxTileEstimates ArtinLSeries.BoxShearEstimates

theorem integrableOnGtIoi_7 {f : ℝ → ℝ≥0} (hf : Measurable f) (h1 : ∀ μ, f μ ≤ 1) {Lp : ℝ}
    (hs : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < Lp) :
    IntegrableOn (fun μ => (f μ : ℝ)) (Set.Ioi (0 : ℝ)) := by
  have hI : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 1 Lp) := integrableOn_const (by simp)
  have hg : Integrable ((Set.Ioo 1 Lp).indicator fun _ : ℝ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Ioo).2 hI
  refine (hg.mono' (by fun_prop) (Filter.Eventually.of_forall fun μ => ?_)).integrableOn
  by_cases h0 : f μ = 0
  · simp [h0, Set.indicator_nonneg]
  · have hμ := hs μ h0
    rw [Set.indicator_of_mem (Set.mem_Ioo.2 hμ)]
    simpa [abs_of_nonneg (NNReal.coe_nonneg _)] using h1 μ

theorem subIdentity_87 (hW : IooCondition) {p : ℕ} [Fact p.Prime] {n : ℕ} {Lp : ℝ} (hLp : Lp ≤ p)
    {a c : ℕ → ℝ → ℝ≥0} (ham : ∀ m, Measurable (a m)) (hcmImpl : ∀ m, Measurable (c m))
    (ha1Impl : ∀ m μ, a m μ ≤ 1) (hc1 : ∀ m μ, c m μ ≤ 1)
    (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < Lp) (hc : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < Lp) :
    rangeMeasure_2 p n a c = rangeIoi_8 n a - rangeIoi_8 n c := by
  unfold rangeMeasure_2 rangeIoi_8
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hW.1 p, ← integral_indicator measurableSet_Ioo]
  rw [ZeroFreeHalfPlane.measureEqIoi (fun μ hμ => ?_)]
  · rw [← integral_sub (integrableOnGtIoi_7 (ham m) (ha1Impl m) (ha m))
      (integrableOnGtIoi_7 (hcmImpl m) (hc1 m) (hc m))]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    have hμ0 : μ ≠ 0 := ne_of_gt hμ
    by_cases hinImpl : μ ∈ Set.Ioo (1 : ℝ) p
    · rw [Set.indicator_of_mem hinImpl]
      field_simp
    · rw [Set.indicator_of_notMem hinImpl, zero_div]
      have h1 : a m μ = 0 := by
        by_contra h
        obtain ⟨h2, h3⟩ := ha m μ h
        exact hinImpl ⟨h2, lt_of_lt_of_le h3 hLp⟩
      have h2 : c m μ = 0 := by
        by_contra h
        obtain ⟨h4, h5⟩ := hc m μ h
        exact hinImpl ⟨h4, lt_of_lt_of_le h5 hLp⟩
      simp [h1, h2]
  · by_contra hout
    exact hμ (Set.indicator_of_notMem (show μ ∉ Set.Ioo (1 : ℝ) p from hout) _)

variable {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ]

open Classical in
theorem cardLeMatrix_16 (w : ZeroFreeHalfPlane.PairMemDomUpperData) (e : InjectiveElimCondition Pl rInProof_4 σ) (st : σ → ℕ → ℝ → ℝ≥0) (n : ℕ)
    (hst : ∀ α, MeasurableCondition n (st α)) (onePoint_33 : ArtinLSeriesCondition_5 e st) (hle : ∀ α j μ, st α j μ ≤ 1)
    {lo hi Lp : ℝ} (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hlo : 1 ≤ lo) (hlh : lo ≤ hi)
    (hhi : hi ≤ 19 / 10 * lo) (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ ∧ μ < Lp)
    (P : Nat.Primes) [Fact (P : ℕ).Prime] (naturalInProof_35 : 7 ≤ (P : ℕ)) (hLp : Lp ≤ P)
    (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : IsUniformLocal fun o α => E α o)
    {k : ℕ} (hk : 3 ≤ k) (ν : Fin k → ℤ) (hinj : Function.Injective fun v => ((ν v : ℤ) : ZMod (P : ℕ)))
    (σ' : ℝ≥0) (realInProof_65 : (σ' : ℝ) ≤ lo)
    (zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F)
    (hz : ∀ v, ∃ euImpl : (w.core P).W'.M.F, SubmoduleMatrixSubmoduleSize euImpl ∧
      zc ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) = boxSum Finset.univ (Sum.elim
        (fun π => labSpanRange (w.sys P naturalInProof_35) n (σ' • st (e.up π)) (σ' • st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => spanRange (w.sys P naturalInProof_35) n (σ' • st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ euImpl)
    (v₀ : ℤ) (hv₀ : ∀ u, ((v₀ : ℤ) : ZMod (P : ℕ)) ≠ ((ν u : ℤ) : ZMod (P : ℕ)))
    (hz₀ : ∃ e₀ : (w.core P).W'.M.F, SubmoduleMatrixSubmoduleSize e₀ ∧
      zc (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = boxSum Finset.univ
        (fun π => labSpanRange (w.sys P naturalInProof_35) n (coneInProof_2 n fun _ => lo.toNNReal) 0 (E (e.up π)) (E (e.lo π))
          (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ⊞₂ e₀)
    (s : ℤ) (hsvImpl : ((s : ℤ) : ZMod (P : ℕ)) ≠ ((v₀ : ℤ) : ZMod (P : ℕ)))
    (zMod_271 : ∀ u, ((s : ℤ) : ZMod (P : ℕ)) ≠ ((ν u : ℤ) : ZMod (P : ℕ)))
    (hp : 16 * (n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ))
    (hhs : 8 * √(n : ℝ) * radius (fibZMod (P : ℕ) (insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
        (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) zc
        (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ≤ (P : ℕ)) :
    k * σ' * rangeIoi_4 n st - rangeIoi_10 e n st + lo * rangeIoi_13 e n st - 2 * Fintype.card Pl ≤
      conePairing (fibZMod (P : ℕ) (insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
               (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) zc
               (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (boxSum Finset.univ (Sum.elim
          (fun π => labSpanRange (w.sys P naturalInProof_35) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
            (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
          (fun i => spanRange (w.sys P naturalInProof_35) n (st (e (Sum.inr i))) (E (e (Sum.inr i)))))) := by
  set N : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with hN
  have hcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ (fun a b h => hinj (OnePoint.coe_injective h))]
    simp
  have hLoNonneg_2 : 0 ≤ lo := by linarith
  have hHiNonneg : 0 ≤ hi := by linarith
  have hSubringMembershipIdentity : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hLoNonneg_2
  have hToNNRealEqCoeToNNReal_3 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ hHiNonneg
  have hOnePointNotMemN : OnePoint.infty ∉ N := by
    rw [hN, Finset.mem_image]
    rintro ⟨u, -, hu⟩
    exact OnePoint.coe_ne_infty _ hu
  have hZModEqBy_14 : (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ∉ N := by
    rw [hN, Finset.mem_image]
    rintro ⟨u, -, hu⟩
    exact hv₀ u (OnePoint.coe_injective hu).symm
  have hsN : (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ∉
      insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) N := by
    rw [Finset.mem_insert, hN, Finset.mem_image]
    rintro (h | ⟨u, -, hu⟩)
    · exact hsvImpl (OnePoint.coe_injective h)
    · exact zMod_271 u (OnePoint.coe_injective hu).symm
  let f : (σ → ZMod ((P : ℕ) ^ n)) →
      (Pl → ZMod ((P : ℕ) ^ n)) × (Pl → ZMod ((P : ℕ) ^ n)) × (rInProof_4 → ZMod ((P : ℕ) ^ n)) :=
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
  have hMap_3 : IsUniformLocal fun o => ((fun π => E (e.up π) o), (fun π => E (e.lo π) o), (fun i => E (e (Sum.inr i)) o)) :=
    hE.comp (uniqueApplySymmApply (Equiv.ofBijective f hfb))
  have key := IdleNotMemNilTheory.cardLeMatrix_15 (w.sys P naturalInProof_35) w.fueterPolyaConjectureStatement (n := n) (a := fun π => st (e.up π))
    (c := fun π => st (e.lo π)) (d := fun i => st (e (Sum.inr i))) (fun π => hst _) (fun π => hst _)
    (fun i => hst _) (fun π m μ _ => ⟨(onePoint_33 π m μ).1, (onePoint_33 π m μ).2.1⟩) (fun π m μ => (onePoint_33 π m μ).2.2.1)
    (fun i m μ => hle _ m μ)
    (lo := lo.toNNReal) (hi := hi.toNNReal) (by rw [← NNReal.coe_le_coe, hSubringMembershipIdentity]; simpa using hlo)
    (Real.toNNReal_le_toNNReal hlh) (by rw [hSubringMembershipIdentity, hToNNRealEqCoeToNNReal_3]; exact hhi)
    (fun π m μ h => by rw [hSubringMembershipIdentity, hToNNRealEqCoeToNNReal_3]; exact hsupp _ m μ h)
    (fun i m μ h => by rw [hSubringMembershipIdentity, hToNNRealEqCoeToNNReal_3]; exact hsupp _ m μ h)
    (fun π => E (e.up π)) (fun π => E (e.lo π)) (fun i => E (e (Sum.inr i))) hMap_3 N hOnePointNotMemN (by rw [hcard]; exact hk)
    (σ := σ') (by rw [← NNReal.coe_le_coe, hSubringMembershipIdentity]; exact realInProof_65) (by rw [hcard, hToNNRealEqCoeToNNReal_3]; exact_mod_cast hp) zc
    (fun v hvImpl => by
      rw [hN, Finset.mem_image] at hvImpl
      obtain ⟨u, -, rfl⟩ := hvImpl
      exact hz u) _ hZModEqBy_14 hz₀ _ hsN hhs
  have hg : ∀ α, cardEqT (P : ℕ) n (st α) (st α) = rangeIoi n (st α) (st α) :=
    fun α => coneIdentity_8 w.fueterPolyaConjectureStatement hLp (hs1 α) (hs1 α)
  have transvectionInProof_6 : ∑ π, artinLSeries_11 (P : ℕ) n (st (e.up π)) (st (e.lo π)) +
      ∑ i, cardEqT (P : ℕ) n (st (e (Sum.inr i))) (st (e (Sum.inr i))) = rangeIoi_4 n st := by
    unfold rangeIoi_4 artinLSeries_11
    simp only [hg]
    rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, InjectiveElimCondition.up, InjectiveElimCondition.lo]
  have torsionPoints : ∑ π, rangeMeasure_2 (P : ℕ) n (st (e.up π)) (st (e.lo π)) = rangeIoi_10 e n st := by
    unfold rangeIoi_10
    refine Finset.sum_congr rfl fun π _ => ?_
    exact subIdentity_87 w.fueterPolyaConjectureStatement hLp (hst _).1 (hst _).1 (hle _) (hle _) (hs1 _) (hs1 _)
  have hms : ∑ π, ZeroFreeHalfPlane.Cone.eNNRealLeMetric (P : ℕ) n (st (e.up π)) = rangeIoi_13 e n st := by
    unfold rangeIoi_13
    refine Finset.sum_congr rfl fun π _ => ?_
    exact coneEqRangeIoi w.fueterPolyaConjectureStatement P (hst _).1 (hs1 _) hLp
  rw [hcard, transvectionInProof_6, torsionPoints, hms, hSubringMembershipIdentity] at key
  exact key

end ArtinLSeries.BoxTileEstimates.CoeNeInftyIntegrableIndicatorIffTheory

import Mathlib
import P.EllipticTranscendence.MultiplicityEstimates.GeneralPosition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.CastAddNatAddTheory

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.Z Filter Topology

theorem latticeCountable_2 (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := Countable.of_equiv (ℤ × ℤ) L.latticeEquivProd.toEquiv.symm
  exact Set.countable_coe_iff.mp this

theorem valueNeZero_13 (L : PeriodPair) (c : ℂ) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), L.weierstrassP z ≠ c := by
  have h1 := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have hc : ContinuousAt (fun z : ℂ => z ^ 2 * L.weierstrassPExcept 0 z + 1 - z ^ 2 * c) 0 :=
    (((continuous_pow 2).continuousAt.mul h1).add continuousAt_const).sub
      ((continuous_pow 2).continuousAt.mul continuousAt_const)
  have ht : Tendsto (fun z : ℂ => z ^ 2 * L.weierstrassPExcept 0 z + 1 - z ^ 2 * c) (𝓝 0)
      (𝓝 1) := by
    have := hc.tendsto
    simpa using this
  have logHeightLeFinrank := (ht.eventually_ne one_ne_zero).filter_mono (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
  filter_upwards [logHeightLeFinrank, self_mem_nhdsWithin] with z hz hz0Impl heq
  apply hz
  have h := L.ite_eq_one_sub_sq_mul_weierstrassP 0 L.lattice.zero_mem z
  rw [if_neg (show z ≠ 0 from hz0Impl)] at h
  have h2 : (z - 0) ^ 2 / (0 : ℂ) ^ 2 = 0 := by simp
  rw [h2] at h
  linear_combination -h + z ^ 2 * heq

theorem weierstrassPDistinct_3 (L : PeriodPair) (c : ℂ) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), L.weierstrassP z ≠ c ∧ L.weierstrassP (2 * z) ≠ c := by
  have ht2Impl : Tendsto (fun z : ℂ => 2 * z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun z : ℂ => 2 * z) (𝓝 0) (𝓝 (2 * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa using hz
  exact (valueNeZero_13 L c).and (ht2Impl.eventually (valueNeZero_13 L c))

end IsogenyEstimates.TranscendenceMethod.CastAddNatAddTheory

namespace IsogenyEstimates.TranscendenceMethod

open IsogenyEstimates.TranscendenceMethod.Z IsogenyEstimates.TranscendenceMethod.CastAddNatAddTheory

theorem keyLattice : Z.IdealAddSubmonoidCondition_5 := by
  intro l Λ p hp J Γ
  classical
  have key : ∀ i : Fin 4, ∃ t : ℂ, (∀ γ ∈ Γ, 2 * (t + γ i) ∉ (Λ.detEqFromCols i).lattice) ∧
      ∀ c : ℂ, nodeInProof i - MvPolynomial.C c ∈ p →
        2 * t ∉ (Λ.detEqFromCols i).lattice ∧ Λ.inlEqValueNonpos i t ≠ c ∧ Λ.inlEqValueNonpos i (2 * t) ≠ c := by
    intro i
    obtain ⟨c', hc'⟩ : ∃ c' : ℂ, ∀ c, nodeInProof i - MvPolynomial.C c ∈ p → c = c' := by
      by_cases hex : ∃ c0, nodeInProof i - MvPolynomial.C c0 ∈ p
      · obtain ⟨c0, hc0⟩ := hex
        refine ⟨c0, fun c hc => ?_⟩
        by_contra hNeInProof
        have hd : MvPolynomial.C (c0 - c) ∈ p := by
          have := p.sub_mem hc hc0
          rwa [show (nodeInProof i - MvPolynomial.C c) - (nodeInProof i - MvPolynomial.C c0) =
            MvPolynomial.C (c0 - c) by rw [map_sub]; ring] at this
        have hu : IsUnit (MvPolynomial.C (c0 - c) : addSubmonoidInProof) :=
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hNeInProof))).map MvPolynomial.C
        exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hd hu)
      · exact ⟨0, fun c hc => absurd ⟨c, hc⟩ hex⟩
    have logHeightLeFinrank := weierstrassPDistinct_3 (Λ.detEqFromCols i) (c' + arrIdentity l / 3)
    obtain ⟨U, hUo, hMetricIdentity_5, hUsubImpl⟩ := mem_nhdsWithin.mp logHeightLeFinrank
    let notInPrime : Set ℂ := ({0} ∪ {t | 2 * t ∈ (Λ.detEqFromCols i).lattice}) ∪
      ⋃ γ ∈ Γ, {t | 2 * (t + γ i) ∈ (Λ.detEqFromCols i).lattice}
    have hBad : notInPrime.Countable := by
      have hL := latticeCountable_2 (Λ.detEqFromCols i)
      refine ((Set.countable_singleton 0).union ?_).union ?_
      · refine (hL.image fun s => s / 2).mono ?_
        intro t ht
        exact ⟨2 * t, ht, by ring⟩
      · refine Set.Countable.biUnion Γ.countable_toSet fun γ _ => ?_
        refine (hL.image fun s => s / 2 - γ i).mono ?_
        intro t ht
        exact ⟨2 * (t + γ i), ht, by ring⟩
    obtain ⟨t, htBImpl, htU⟩ := (hBad.dense_compl ℂ).exists_mem_open hUo ⟨0, hMetricIdentity_5⟩
    have ht0Impl : t ≠ 0 := fun h => htBImpl (Or.inl (Or.inl (Set.mem_singleton_iff.mpr h)))
    have hP := hUsubImpl ⟨htU, ht0Impl⟩
    refine ⟨t, fun γ hγ hmem => htBImpl (Or.inr (Set.mem_iUnion₂.mpr ⟨γ, hγ, hmem⟩)),
      fun c hc => ⟨fun hm => htBImpl (Or.inl (Or.inr hm)), ?_, ?_⟩⟩
    · rw [hc' c hc]
      intro h
      apply hP.1
      simp only [PeriodPairMatrixPrimData.inlEqValueNonpos] at h
      linear_combination h
    · rw [hc' c hc]
      intro h
      apply hP.2
      simp only [PeriodPairMatrixPrimData.inlEqValueNonpos] at h
      linear_combination h
  choose t ht using key
  refine ⟨fun i => if i ∈ J then t i else 0, ?_, fun i hi => ?_⟩
  · intro i hi
    simp [hi]
  · simp only [if_pos hi]
    exact ht i

end IsogenyEstimates.TranscendenceMethod

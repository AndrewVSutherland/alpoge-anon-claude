module
public import P.GaloisReductionEstimates.FiltrationReduction.MonotoneGt

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

theorem pairwiseNeMatrix {K : Type} [Field K] (V : Finset (OnePoint K)) : Pairwise fun v w : Fin V.card =>
    toZeroMatrix (V.equivFin.symm v).1 0 0 * toZeroMatrix (V.equivFin.symm w).1 0 1 ≠
      toZeroMatrix (V.equivFin.symm v).1 0 1 * toZeroMatrix (V.equivFin.symm w).1 0 0 := by
  intro v w hvw
  have hNeInProof : (V.equivFin.symm v).1 ≠ (V.equivFin.symm w).1 := fun h =>
    hvw (V.equivFin.symm.injective (Subtype.ext h))
  generalize (V.equivFin.symm v).1 = s at hNeInProof ⊢
  generalize (V.equivFin.symm w).1 = t at hNeInProof ⊢
  induction s using OnePoint.rec <;> induction t using OnePoint.rec <;> simp_all [toZeroMatrix, eq_comm]

theorem integrableGtStep_15 {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} (c : SaturatedFiltration M) (f : SaturatedFamily M → ℝ)
    (htop : f (SaturatedFamily.const ⊤) = 0) (hbot : f (SaturatedFamily.const ⊥) = 0) : MeasureTheory.Integrable fun a => f (c.step a) := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have hTopEqBy_2 : ∀ 𝔟 : SaturatedFamily M, 𝔟 ≤ SaturatedFamily.const ⊤ := fun 𝔟 =>
    SaturatedFamily.iffIffConst.2 fun e => by rw [SaturatedFamily.constEqTop]; exact le_top
  have hConstIdentity_2 : ∀ 𝔟 : SaturatedFamily M, SaturatedFamily.const ⊥ ≤ 𝔟 := fun 𝔟 =>
    SaturatedFamily.iffIffConst.2 fun e => by rw [SaturatedFamily.constEqBot_2]; exact bot_le
  have hzeroImpl : ∀ a, a ∉ Set.Icc lo hi → f (c.step a) = 0 := by
    intro a ha
    rcases not_and_or.1 ha with h | h
    · have : c.step a = SaturatedFamily.const ⊤ :=
        le_antisymm (hTopEqBy_2 _) (hlo ▸ c.anti (le_of_lt (not_le.1 h)))
      rw [this, htop]
    · have : c.step a = SaturatedFamily.const ⊥ :=
        le_antisymm (hhi ▸ c.anti (le_of_lt (not_le.1 h))) (hConstIdentity_2 _)
      rw [this, hbot]
  have hmeas : Measurable fun a => f (c.step a) := by
    intro s _
    have hpre : (fun a => f (c.step a)) ⁻¹' s =
        ⋃ 𝔟 ∈ Set.range c.step ∩ f ⁻¹' s, c.step ⁻¹' {𝔟} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff,
        exists_prop]
      exact ⟨fun h => ⟨c.step a, ⟨⟨a, rfl⟩, h⟩, rfl⟩, fun ⟨_, ⟨_, h⟩, rfl⟩ => h⟩
    rw [hpre]
    refine Set.Finite.measurableSet_biUnion (c.fin.subset Set.inter_subset_left) fun 𝔟 _ => ?_
    refine Set.OrdConnected.measurableSet ⟨fun x hx y hy z hz => ?_⟩
    exact le_antisymm (hx ▸ c.anti hz.1) (hy ▸ c.anti hz.2)
  obtain ⟨C, hC⟩ := ((c.fin.image fun 𝔟 => |f 𝔟|).bddAbove)
  have hbound : ∀ a, |f (c.step a)| ≤ C := fun a => hC ⟨c.step a, ⟨a, rfl⟩, rfl⟩
  have hg : MeasureTheory.Integrable ((Set.Icc lo hi).indicator fun _ => C) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine hg.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun a => ?_)
  by_cases ha : a ∈ Set.Icc lo hi
  · rw [Set.indicator_of_mem ha, Real.norm_eq_abs]
    exact hbound a
  · rw [Set.indicator_of_notMem ha, hzeroImpl a ha, norm_zero]

namespace DepSubalgebraEndDegreeDepData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}
  (Z : DepSubalgebraEndDegreeDepData B ι R)

theorem sqrtLeAdd {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (V : Finset (OnePoint (AlgebraicClosureZMod P))) (q : ℕ) :
    (Z.resInProof_4 𝔟).degree + ∑ x ∈ V, Z.valuationIdentity 𝔟 x q ≤ 𝔟.degree := by
  classical
  obtain ⟨hfd, hrk, -, hsub⟩ := Z.resIdentity_11 h
  have hdetImpl : ∀ s : OnePoint (AlgebraicClosureZMod P), (toZeroMatrix s).det ≠ 0 := fun s => by
    rw [matrixEqOne_2]; exact one_ne_zero
  set Q : ℕ := ∑ _i : Fin V.card, q with hQ
  have hK := (Z.resInProof_4 𝔟).tendstoGt_5 (fun i : Fin V.card => toZeroMatrix (V.equivFin.symm i).1)
    (fun _ => hdetImpl _) (pairwiseNeMatrix V) (fun _ => q)
    (fun i => Z.resSub_2 𝔟 (V.equivFin.symm i).1 q)
  have hL : ∑ i : Fin V.card, FiniteMassSubmoduleSystem.rank (M := R) ((Z.resInProof_4 𝔟).supportMemIdeal (toZeroMatrix (V.equivFin.symm i).1) q ⊓
      Z.resSub_2 𝔟 (V.equivFin.symm i).1 q) = Q * 𝔟.rank - ∑ x ∈ V, Z.valuationIdentity 𝔟 x q := by
    have hs : ∑ i : Fin V.card, Z.valuationIdentity 𝔟 (V.equivFin.symm i).1 q = ∑ x ∈ V, Z.valuationIdentity 𝔟 x q := by
      rw [← Finset.sum_coe_sort V (fun x => Z.valuationIdentity 𝔟 x q)]
      exact Equiv.sum_comp V.equivFin.symm (fun x => Z.valuationIdentity 𝔟 x.1 q)
    rw [← hs, hQ, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inf_eq_right.2 (Z.resSubLeRes h _ q), valuationIdentity]
    ring
  rw [hL] at hK
  have hle : ∀ e : ℕ, FiniteMassSubmoduleSystem.rank (M := M) (𝔟.b (e + Q)) ≤ FiniteMassSubmoduleSystem.rank (M := R) ((Z.resInProof_4 𝔟).b (e + Q) ⊓
      ⨅ i : Fin V.card, (Z.resSub_2 𝔟 (V.equivFin.symm i).1 q).comap
        (matrixInProof_66 (toZeroMatrix (V.equivFin.symm i).1) q (e + Q))) := by
    intro e
    refine (Z.finrankBoundPolynomialIdentity _).symm.le.trans (FiniteMassSubmoduleSystem.strictMono_rank.monotone (le_inf (hsub (e + Q)) (le_iInf fun i => ?_)))
    rw [← SubmoduleSystem.Sub.comapSubmoduleIff]
    exact le_iSup (fun m => (Z.famRes 𝔟 m).map (matrixInProof_66 (toZeroMatrix (V.equivFin.symm i).1) q m)) (e + Q)
  have hX := h.tendstoGtAtTop_5.comp (Filter.tendsto_add_atTop_nat Q)
  have hY : Filter.Tendsto (fun e : ℕ => e * 𝔟.rank - FiniteMassSubmoduleSystem.rank (M := R) ((Z.resInProof_4 𝔟).b e)) Filter.atTop
      (nhds (Z.resInProof_4 𝔟).degree) := by
    have := hfd.tendstoGtAtTop_5
    rwa [hrk] at this
  have hlim := le_of_tendsto_of_tendsto' (hY.sub hX) (hK.sub_const ((Q : ℝ) * 𝔟.rank)) fun e => by
    have := hle e
    simp only [Function.comp]
    push_cast
    linarith
  linarith

theorem FlatCondition (c : SaturatedFiltration M) (V : Finset (OnePoint (AlgebraicClosureZMod P))) (q : ℕ) :
    (Z.stepRes c).ringHomEqSupport + ∑ x ∈ V, Z.ValuationLamCondition c x q ≤ c.ringHomEqSupport := by
  have hred : MeasureTheory.Integrable fun a => (Z.resInProof_4 (c.step a)).degree :=
    integrableGtStep_15 (Z.stepRes c) SaturatedFamily.degree (SaturatedFamily.constEqZero _).2 (SaturatedFamily.constEqZero _).2
  have hc : MeasureTheory.Integrable fun a => (c.step a).degree :=
    integrableGtStep_15 c SaturatedFamily.degree (SaturatedFamily.constEqZero _).2 (SaturatedFamily.constEqZero _).2
  have hs : MeasureTheory.Integrable fun a => ∑ x ∈ V, Z.valuationIdentity (c.step a) x q :=
    MeasureTheory.integrable_finsetSum V fun x _ => Z.integrableGtValuationIdentity c x q
  unfold SaturatedFiltration.ringHomEqSupport ValuationLamCondition
  change (∫ a, (Z.resInProof_4 (c.step a)).degree) + _ ≤ _
  rw [← MeasureTheory.integral_finsetSum V fun x _ => Z.integrableGtValuationIdentity c x q,
    ← MeasureTheory.integral_add hred hs]
  exact MeasureTheory.integral_mono (hred.add hs) hc fun a => Z.sqrtLeAdd (c.deg a) V q

end DepSubalgebraEndDegreeDepData

end ZeroFreeHalfPlane.Field

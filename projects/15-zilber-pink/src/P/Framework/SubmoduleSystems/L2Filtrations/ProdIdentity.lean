module

public import P.Framework.SubmoduleSystems.L2Filtrations.StepEqIndicator
public import P.Framework.SubmoduleSystems.L2Filtrations.FramePre
public import P.Framework.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory
variable {L : Type*} [CompleteRankLattice L]

def prodIdentity_2 (x y : L2Filtration L) : ℝ := ∫ p, p.1 * p.2 ∂jointRankMeasure x y

private theorem integrableGt_2 (x y : L2Filtration L) : Integrable (fun p : ℝ × ℝ => p.1) (jointRankMeasure x y) :=
  (memLpGtMeasure x y).integrable one_le_two

private theorem integrableGtGaussianReal (x y : L2Filtration L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (jointRankMeasure x y) :=
  (memLpGtMeasure x y).integrable_mul (memLpGtMeasure_2 x y)

theorem prodIdentityEqIndicator (z x : L2Filtration L) {U : Set ℝ} (hU : IsUpperSet U) :
    prodIdentity_2 z (ofLatticeElement (⨆ b ∈ U, x.step b)) = ∫ p, p.1 * U.indicator 1 p.2 ∂jointRankMeasure z x := by
  have h := measureIdentity_10 id (U.indicator 1) monotoneId (indicatorInProof_4 hU) z x
  rw [monotoneIdEqX] at h
  rw [stepEqIndicator x hU, prodIdentity_2, h, integral_map]
  · rfl
  · exact (measurable_fst.prodMk
      ((indicatorInProof_4 hU).mono.measurable.comp measurable_snd)).aemeasurable
  · fun_prop

theorem prodIdentityEqIntegral (z x : L2Filtration L) (a : ℝ) :
    prodIdentity_2 z (ofLatticeElement (x.step a)) = ∫ p, p.1 * (if a ≤ p.2 then 1 else 0) ∂jointRankMeasure z x := by
  rw [← iciEqStep_2, prodIdentityEqIndicator z x (isUpperSet_Ici a)]
  simp [indicator_apply]

theorem prodIdentityEqIntegral_2 (z x : L2Filtration L) : prodIdentity_2 z (ofLatticeElement ⊤) = ∫ p, p.1 ∂jointRankMeasure z x := by
  simpa [x.top] using prodIdentityEqIndicator z x isUpperSet_univ

theorem prodIdentityIdentity_4 (z x : L2Filtration L) : prodIdentity_2 z x = integratedDegree (fun S => prodIdentity_2 z (ofLatticeElement S)) x := by
  simp only [integratedDegree, prodIdentityEqIntegral]
  rw [prodIdentityEqIntegral_2 z x, ioiEqIntegral (integrableGtStep_2 measurable_snd measurable_fst
      (integrableGt_2 z x) (integrableGtGaussianReal z x)),
    integralIdentity_16 measurable_snd measurable_fst (integrableGt_2 z x) (integrableGtGaussianReal z x)]
  rfl

theorem integrableEqStep_5 (z : L2Filtration L) (S : L) :
    Integrable (fun a => val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) ∧
      prodIdentity_2 z (ofLatticeElement S) = ∫ a, (val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) := by
  have hs : MeasurableSet ((univ : Set ℝ) ×ˢ Ici (1 : ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ici
  set g : ℝ × ℝ → ℝ := (univ ×ˢ Ici 1).indicator 1
  have idealIdentity : Measurable g := measurable_one.indicator hs
  have gi : Integrable g (jointRankMeasure z (ofLatticeElement S)) := (integrable_const 1).indicator hs
  have hIntegrableIdentity_14 : Integrable (fun p => g p * p.1) (jointRankMeasure z (ofLatticeElement S)) :=
    ((integrableGt_2 z (ofLatticeElement S)).indicator hs).congr
      (ae_of_all _ fun p => by simp [g, indicator_apply])
  have hS : (ofLatticeElement S).step 1 = S := stepEqS S one_pos le_rfl
  have key (a : ℝ) : ((∫ p, g p * (if a ≤ p.1 then 1 else 0) ∂jointRankMeasure z (ofLatticeElement S)) -
      if a ≤ 0 then ∫ p, g p ∂jointRankMeasure z (ofLatticeElement S) else 0) =
      val (z.step a ⊓ S) - if a ≤ 0 then val S else 0 := by
    have e1 : (fun p => g p * if a ≤ p.1 then 1 else 0) = (Ici a ×ˢ Ici (1 : ℝ)).indicator 1 := by
      ext p
      simp only [g, indicator_apply, mem_prod, mem_univ, mem_Ici, Pi.one_apply]
      split_ifs <;> simp_all
    rw [e1, integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici),
      integral_indicator_one hs, jointRankMeasure_Ici_prod_Ici, measureEqStep_3, hS]
  refine ⟨(integrableGtStep_2 measurable_fst idealIdentity gi hIntegrableIdentity_14).congr (ae_of_all _ key), ?_⟩
  have h := prodIdentityEqIntegral z (ofLatticeElement S) 1
  rw [hS] at h
  rw [h, ← integral_congr_ae (ae_of_all _ key), integralIdentity_16 measurable_fst idealIdentity gi hIntegrableIdentity_14]
  simp [g, indicator_apply, mul_comm]

theorem prodIdentityEqZero (z : L2Filtration L) : prodIdentity_2 z (ofLatticeElement ⊥) = 0 := by
  simp [(integrableEqStep_5 z ⊥).2, CompleteRankLattice.val_bot]

theorem prodIdentityBound_2 (z : L2Filtration L) (S T : L) :
    prodIdentity_2 z (ofLatticeElement S) + prodIdentity_2 z (ofLatticeElement T) ≤ prodIdentity_2 z (ofLatticeElement (S ⊔ T)) + prodIdentity_2 z (ofLatticeElement (S ⊓ T)) := by
  obtain ⟨i1Impl, h1⟩ := integrableEqStep_5 z S
  obtain ⟨i2Impl, h2⟩ := integrableEqStep_5 z T
  obtain ⟨i3Impl, h3⟩ := integrableEqStep_5 z (S ⊔ T)
  obtain ⟨i4Impl, h4⟩ := integrableEqStep_5 z (S ⊓ T)
  rw [h1, h2, h3, h4, ← integral_add i1Impl i2Impl, ← integral_add i3Impl i4Impl]
  refine integral_mono (i1Impl.add i2Impl) (i3Impl.add i4Impl) fun a => ?_
  have k1Impl := RealValuedLattice.addBound_41 (z.step a) S T
  have k2Impl := RealValuedLattice.val_sup_add_val_inf S T
  dsimp only
  split_ifs <;> linarith

theorem prodIdentityBound (z : L2Filtration L) {x y : L2Filtration L} (hx : (range x.step).Finite)
    (hy : (range y.step).Finite) :
    prodIdentity_2 z x + prodIdentity_2 z y ≤ prodIdentity_2 z (convolution x y) := by
  rw [prodIdentityIdentity_4 z x, prodIdentityIdentity_4 z y, prodIdentityIdentity_4 z (convolution x y)]
  exact degBoundInProof_2 _ ⊤ (prodIdentityEqZero z) (fun a _ b _ => prodIdentityBound_2 z a b) hx hy
    (fun _ => Sublattice.mem_top _) (fun _ => Sublattice.mem_top _)

end ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory

module

public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.IndicatorMin
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.AddEqRange
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.MeasureEqLog
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.DepIndicatorLeC

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.IndicatorProfiles

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts

variable {p : ℕ} [Fact p.Prime] {n : ℕ}


theorem polynomialLeSqrt (L : PolynomialAPosMeasurableCondition p n) {B : Set ℝ} (hB : MeasurableSetPolynomialCondition L B) {r : ℕ} (hrp : r < p) {e : ℕ} (he : Odd e)
    (N : Finset (OnePoint (ZMod p))) (hN : N.card = 3) (c : OnePoint (ZMod p) → ℕ) (δ : ℕ)
    (hSumLeMul : ∑ v ∈ N, c v + δ ≤ (3 * e - 1) / 2) :
    coneInProof_3 p n (depIndicator r L.a L.c L.polynomialInProof_4 B e) (depIndicator r L.a L.c L.polynomialInProof_4 B e) ≤
      ∑ v ∈ N, (coneInProof_3 p n (sqrtInProof_4 r L.a (depInProof_20 L.a B e) (e - c v) L.b) (depIndicator r L.a L.c L.polynomialInProof_4 B e) +
          coneRev_3 p n (indicatorMin_3 r L.a (depInProof_20 L.a B e) (e - c v) L.b L.c) (depIndicator r L.a L.c L.polynomialInProof_4 B e)) -
        δ * matrixZModRange p n (depIndicator r L.a L.c L.polynomialInProof_4 B e) := by
  classical
  haveI : IsFiniteMeasure (logMeasure p) := ZeroFreeHalfPlane.ComplexCarrier.isFiniteMeasureMeasure
  have hIooIdentity : MeasurableSet (windowRange p) := ZeroFreeHalfPlane.Cone.MeasurablePiIffDistLePiDistTheory.measurableSetInProof_8
  set kl := depIndicator r L.a L.c L.polynomialInProof_4 B e with depIndicatorPolynomial_2
  have hMeasurableIdentity_9 : ∀ i j, Measurable (kl i j) := fun i j => ValRevMeasurableSetLtTheory.measurableDepIndicator L hB.1 r e i j
  have hRev_4 : ∀ i j, ∃ C : ℝ, ∀ μ ∈ windowRange p, (kl i j μ : ℝ) ≤ C := fun i j => ValRevMeasurableSetLtTheory.depIndicatorLeC L r e i j
  have nonnegativeLeMax := fun v => sqrtIdentity_6 L hB hrp he (e - c v)
  have hymImpl : ∀ v i j, Measurable (sqrtInProof_4 r L.a (depInProof_20 L.a B e) (e - c v) L.b i j) := fun v i j => ((nonnegativeLeMax v).1 i).1 j
  have hyCImpl : ∀ v i j, ∃ C : ℝ, ∀ μ ∈ windowRange p, (sqrtInProof_4 r L.a (depInProof_20 L.a B e) (e - c v) L.b i j μ : ℝ) ≤ C := fun v i j => by
    obtain ⟨-, ⟨C, hC⟩, -, -⟩ := (nonnegativeLeMax v).1 i
    exact ⟨C, fun μ _ => by exact_mod_cast hC j μ⟩
  have hMeasurableIdentity_15 : ∀ v i j, Measurable ((indicatorMin_3 r L.a (depInProof_20 L.a B e) (e - c v) L.b L.c) i j) := fun v i j => ((nonnegativeLeMax v).2.1 i).1 j
  have hDepIdentity_21 : ∀ v i j, ∃ C : ℝ, ∀ μ ∈ windowRange p, ((indicatorMin_3 r L.a (depInProof_20 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) ≤ C := fun v i j => by
    obtain ⟨-, ⟨C, hC⟩, -, -⟩ := (nonnegativeLeMax v).2.1 i
    exact ⟨C, fun μ _ => by exact_mod_cast hC j μ⟩
  have hμm : Measurable fun μ : ℝ => μ.toNNReal := measurable_id.real_toNNReal
  have hμC : ∀ μ ∈ windowRange p, ((μ.toNNReal : ℝ≥0) : ℝ) ≤ p := fun μ hμ => by
    have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := hμ
    rw [Real.coe_toNNReal _ (by linarith [hμ'.1])]
    exact hμ'.2.le
  have hIm : ∀ (f g : ℝ → ℝ≥0), Measurable f → Measurable g → (∃ C : ℝ, ∀ μ ∈ windowRange p, (f μ : ℝ) ≤ C) →
      (∃ C : ℝ, ∀ μ ∈ windowRange p, (g μ : ℝ) ≤ C) → Integrable (fun μ => (f μ : ℝ) * g μ) ((logMeasure p).restrict (windowRange p)) :=
    fun f g hf hg ⟨subringMvPolynomial_2, hCf⟩ ⟨expSym, hExpSymNonneg⟩ => ValRevMeasurableSetLtTheory.integrableGtMeasure_12 hf hg hCf hExpSymNonneg
  have e1 := ValRevMeasurableSetLtTheory.coneEqRange_2 (n := n) kl kl hMeasurableIdentity_9 hMeasurableIdentity_9 hRev_4 hRev_4
  have e2 : ∀ v, coneInProof_3 p n (sqrtInProof_4 r L.a (depInProof_20 L.a B e) (e - c v) L.b) kl = ∑ j ∈ Finset.range n,
      ∫ μ in windowRange p, ∑ i : Fin (r + 1), (sqrtInProof_4 r L.a (depInProof_20 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ ∂logMeasure p := fun v =>
    ValRevMeasurableSetLtTheory.coneEqRange_2 _ _ (hymImpl v) hMeasurableIdentity_9 (hyCImpl v) hRev_4
  have e3Impl : ∀ v, coneRev_3 p n ((indicatorMin_3 r L.a (depInProof_20 L.a B e) (e - c v) L.b L.c)) kl = ∑ j ∈ Finset.range n,
      ∫ μ in windowRange p, ∑ i : Fin (r + 1), ((indicatorMin_3 r L.a (depInProof_20 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ ∂logMeasure p := fun v =>
    ValRevMeasurableSetLtTheory.coneEqRange_2 _ (kl ∘ Fin.rev) (hMeasurableIdentity_15 v) (fun i j => hMeasurableIdentity_9 _ j) (hDepIdentity_21 v) (fun i j => hRev_4 _ j)
  have e4 : matrixZModRange p n kl = ∑ j ∈ Finset.range n,
      ∫ μ in windowRange p, ∑ i : Fin (r + 1), 2 * matrixZMod r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ)) ∂logMeasure p := by
    unfold matrixZModRange
    simp only [ValRevMeasurableSetLtTheory.measurePrimeEqMeasure_3]
    calc 2 * ∑ i : Fin (r + 1), matrixZMod r i * ∑ j ∈ Finset.range n,
          ∫ μ in windowRange p, (kl i j μ : ℝ) * (μ.toNNReal : ℝ) ∂logMeasure p
        = ∑ i : Fin (r + 1), ∑ j ∈ Finset.range n,
            2 * matrixZMod r i * ∫ μ in windowRange p, (kl i j μ : ℝ) * (μ.toNNReal : ℝ) ∂logMeasure p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = ∑ j ∈ Finset.range n, ∑ i : Fin (r + 1),
            2 * matrixZMod r i * ∫ μ in windowRange p, (kl i j μ : ℝ) * (μ.toNNReal : ℝ) ∂logMeasure p := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finset_sum _ fun i _ => (hIm _ _ (hMeasurableIdentity_9 i j) hμm (hRev_4 i j) ⟨p, hμC⟩).const_mul _]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_const_mul]
  rw [e1, e4]
  simp only [e2, e3Impl]
  have hR : ∀ (X Y : OnePoint (ZMod p) → ℕ → ℝ) (D : ℕ → ℝ),
      ∑ v ∈ N, (∑ j ∈ Finset.range n, X v j + ∑ j ∈ Finset.range n, Y v j) - (δ : ℝ) * ∑ j ∈ Finset.range n, D j =
        ∑ j ∈ Finset.range n, (∑ v ∈ N, (X v j + Y v j) - δ * D j) := by
    intro X Y D
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_add_distrib.symm
  rw [hR]
  refine Finset.sum_le_sum fun j _ => ?_
  have submonoidInProof_17 : Integrable (fun μ => ∑ i : Fin (r + 1), (kl i j μ : ℝ) * kl i j μ) ((logMeasure p).restrict (windowRange p)) :=
    integrable_finset_sum _ fun i _ => hIm _ _ (hMeasurableIdentity_9 i j) (hMeasurableIdentity_9 i j) (hRev_4 i j) (hRev_4 i j)
  have IYImpl : ∀ v, Integrable (fun μ => ∑ i : Fin (r + 1),
      (sqrtInProof_4 r L.a (depInProof_20 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) ((logMeasure p).restrict (windowRange p)) := fun v =>
    integrable_finset_sum _ fun i _ => hIm _ _ (hymImpl v i j) (hMeasurableIdentity_9 i j) (hyCImpl v i j) (hRev_4 i j)
  have hIntegrableGtSum : ∀ v, Integrable (fun μ => ∑ i : Fin (r + 1),
      ((indicatorMin_3 r L.a (depInProof_20 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)
      ((logMeasure p).restrict (windowRange p)) := fun v =>
    integrable_finset_sum _ fun i _ => hIm _ _ (hMeasurableIdentity_15 v i j) (hMeasurableIdentity_9 _ j) (hDepIdentity_21 v i j) (hRev_4 _ j)
  have LiftSubringCondition : Integrable (fun μ => ∑ i : Fin (r + 1), 2 * matrixZMod r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ)))
      ((logMeasure p).restrict (windowRange p)) :=
    integrable_finset_sum _ fun i _ => (hIm _ _ (hMeasurableIdentity_9 i j) hμm (hRev_4 i j) ⟨p, hμC⟩).const_mul _
  have IdealIdentitySubalgebraCondition : Integrable (fun μ => ∑ v ∈ N, ((∑ i : Fin (r + 1),
      (sqrtInProof_4 r L.a (depInProof_20 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + ∑ i : Fin (r + 1),
      ((indicatorMin_3 r L.a (depInProof_20 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ))
      ((logMeasure p).restrict (windowRange p)) :=
    integrable_finset_sum _ fun v _ => (IYImpl v).add (hIntegrableGtSum v)
  have h1 : ∫ μ in windowRange p, ∑ v ∈ N, ((∑ i : Fin (r + 1), (sqrtInProof_4 r L.a (depInProof_20 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((indicatorMin_3 r L.a (depInProof_20 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) ∂logMeasure p =
      ∑ v ∈ N, ∫ μ in windowRange p, ((∑ i : Fin (r + 1), (sqrtInProof_4 r L.a (depInProof_20 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((indicatorMin_3 r L.a (depInProof_20 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) ∂logMeasure p :=
    integral_finset_sum N fun v _ => (IYImpl v).add (hIntegrableGtSum v)
  have h2 : ∀ v, ∫ μ in windowRange p, ((∑ i : Fin (r + 1), (sqrtInProof_4 r L.a (depInProof_20 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((indicatorMin_3 r L.a (depInProof_20 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) ∂logMeasure p =
      (∫ μ in windowRange p, (∑ i : Fin (r + 1), (sqrtInProof_4 r L.a (depInProof_20 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) ∂logMeasure p) + ∫ μ in windowRange p, (∑ i : Fin (r + 1), ((indicatorMin_3 r L.a (depInProof_20 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ) ∂logMeasure p := fun v => integral_add (IYImpl v) (hIntegrableGtSum v)
  have h3 : ∫ μ in windowRange p, (∑ v ∈ N, ((∑ i : Fin (r + 1), (sqrtInProof_4 r L.a (depInProof_20 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((indicatorMin_3 r L.a (depInProof_20 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) - (δ : ℝ) * (∑ i : Fin (r + 1), 2 * matrixZMod r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ)))) ∂logMeasure p =
      (∫ μ in windowRange p, ∑ v ∈ N, ((∑ i : Fin (r + 1), (sqrtInProof_4 r L.a (depInProof_20 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((indicatorMin_3 r L.a (depInProof_20 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) ∂logMeasure p) - ∫ μ in windowRange p, (δ : ℝ) * (∑ i : Fin (r + 1), 2 * matrixZMod r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ))) ∂logMeasure p :=
    integral_sub IdealIdentitySubalgebraCondition (LiftSubringCondition.const_mul _)
  have h4 : ∫ μ in windowRange p, (δ : ℝ) * (∑ i : Fin (r + 1), 2 * matrixZMod r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ))) ∂logMeasure p = (δ : ℝ) * ∫ μ in windowRange p, (∑ i : Fin (r + 1), 2 * matrixZMod r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ))) ∂logMeasure p :=
    integral_const_mul _ _
  have hRHSImpl : ∑ v ∈ N, ((∫ μ in windowRange p, (∑ i : Fin (r + 1), (sqrtInProof_4 r L.a (depInProof_20 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) ∂logMeasure p) + ∫ μ in windowRange p, (∑ i : Fin (r + 1), ((indicatorMin_3 r L.a (depInProof_20 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ) ∂logMeasure p) -
      (δ : ℝ) * ∫ μ in windowRange p, (∑ i : Fin (r + 1), 2 * matrixZMod r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ))) ∂logMeasure p =
      ∫ μ in windowRange p, (∑ v ∈ N, ((∑ i : Fin (r + 1), (sqrtInProof_4 r L.a (depInProof_20 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((indicatorMin_3 r L.a (depInProof_20 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) - (δ : ℝ) * (∑ i : Fin (r + 1), 2 * matrixZMod r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ)))) ∂logMeasure p := by
    rw [h3, h4, h1]
    congr 1
    exact Finset.sum_congr rfl fun v _ => (h2 v).symm
  rw [hRHSImpl]
  refine integral_mono_ae submonoidInProof_17 (IdealIdentitySubalgebraCondition.sub (LiftSubringCondition.const_mul _)) (ae_restrict_of_forall_mem hIooIdentity fun μ hμ => ?_)
  have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := hμ
  have hμ0 : (0 : ℝ) ≤ μ := by linarith [hμ'.1]
  have h := ValRevMeasurableSetLtTheory.depIndicatorLeSqrt L hB he N hN c δ hSumLeMul j hμ (r := r)
  have hAevalIdentity_8 : ∀ v, ∑ i : Fin (r + 1), ((indicatorMin_3 r L.a (depInProof_20 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) *
      kl (Fin.rev i) j μ = ∑ i : Fin (r + 1), ((indicatorMin_3 r L.a (depInProof_20 L.a B e) (e - c v) L.b L.c) (Fin.rev i) j μ : ℝ) *
      kl i j μ := fun v => by
    rw [← Equiv.sum_comp Fin.revPerm]
    simp only [Fin.revPerm_apply, Fin.rev_rev]
  have hsq : ∑ i : Fin (r + 1), (kl i j μ : ℝ) * kl i j μ = ∑ i : Fin (r + 1), (kl i j μ : ℝ) ^ 2 :=
    Finset.sum_congr rfl fun i _ => (sq _).symm
  simp only [hAevalIdentity_8, hsq, Real.coe_toNNReal _ hμ0]
  exact h

end ArtinLSeries.IndicatorProfiles

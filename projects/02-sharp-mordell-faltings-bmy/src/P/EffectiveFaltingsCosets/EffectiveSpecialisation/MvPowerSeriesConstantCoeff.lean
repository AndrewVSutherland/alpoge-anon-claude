module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.PderivEqPolynomial
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.AlgebraMapIdentity

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.AevalMvPowerSeriesTheory
open NumberField MvPolynomial

def mvPowerSeriesConstantCoeff {ι F : Type} [Field F] {T : Finset ι} (w : ι → MvPowerSeries T F) (t : T) (j : ι) :
    F :=
  MvPowerSeries.constantCoeff (MvPowerSeries.pderiv t (w j))

private theorem mvPowerSeriesEqAeval {R S σ τ : Type} [CommSemiring R]
    [CommSemiring S] [Algebra R S] (u : σ → MvPowerSeries τ S) (p : MvPolynomial σ R) :
    MvPowerSeries.constantCoeff (aeval u p) =
      aeval (fun l => MvPowerSeries.constantCoeff (u l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem powerSeriesEqMvPolynomial_2 {ι F : Type} [Field F] {T : Finset ι} (x : ι → F)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (p : MvPolynomial ι ℤ) :
    MvPowerSeries.constantCoeff (aeval w p) = aeval x p := by
  rw [mvPowerSeriesEqAeval]
  simp only [hw0]

theorem mapAddDerivationEq {ι F : Type} [Field F] [DecidableEq ι] {T : Finset ι} (x : ι → F)
    (w : ι → MvPowerSeries T F)
    (hwTImpl : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) (s t : T) :
    mvPowerSeriesConstantCoeff w s t = if s = t then 1 else 0 := by
  rw [mvPowerSeriesConstantCoeff, hwTImpl t, map_add, Derivation.map_algebraMap, zero_add, MvPowerSeries.pderiv_X]
  by_cases h : s = t
  · subst h
    simp
  · simp [h]

theorem aevalEqZero_34 {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
    (mvPolynomialInProof_19 : ι → MvPolynomial ι ℤ) (x : ι → F) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (hw : ∀ i ∉ T, aeval w (mvPolynomialInProof_19 i) = 0) (s : T) (i : ι) (hi : i ∉ T) :
    ∑ j, mvPowerSeriesConstantCoeff w s j * aeval x (pderiv j (mvPolynomialInProof_19 i)) = 0 := by
  have h := congrArg (fun f => MvPowerSeries.constantCoeff (MvPowerSeries.pderiv s f)) (hw i hi)
  simp only [AevalMvPowerSeriesTheory.pderivEqPolynomial, map_zero, map_sum, map_mul, powerSeriesEqMvPolynomial_2 x w hw0]
    at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem aevalIdentity_246 {ι F : Type} [Field F] {T : Finset ι} (x : ι → F)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (endInProof_3 N : MvPolynomial ι ℤ) (t : T) (j : ι)
    (h : aeval w endInProof_3 * MvPowerSeries.pderiv t (w j) = aeval w N) :
    aeval x endInProof_3 * mvPowerSeriesConstantCoeff w t j = aeval x N := by
  have h' := congrArg MvPowerSeries.constantCoeff h
  rwa [map_mul, powerSeriesEqMvPolynomial_2 x w hw0, powerSeriesEqMvPolynomial_2 x w hw0] at h'

theorem arithmeticGtPointSubmodule {k : Type} [Field k] [NumberField k] {r : ℕ} {carrierInProof_17 : Type}
    {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k} {F : Type} [Field F] [Algebra k F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (hzo : z o = 1) {ι : Type} {T : Finset ι}
    (x : ι → F) (pointSubmodule : Fin (r + 1) → ι) (hxc : ∀ l, x (pointSubmodule l) = z l) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l) (Z : IsAlgClosedCharZeroCondition_2 k r)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F))
    (mvPowerSeries_47 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (pointSubmodule l))) (aevalInProof_85 : ∀ i, aeval Z.ξ (ρ i) = 0) (s : T) :
    Arithmetic.AmpleCotangent.Tangent ρ z (fun l => mvPowerSeriesConstantCoeff w s (pointSubmodule l)) := by
  have hzeroImpl : ∀ i, aeval (fun l => w (pointSubmodule l)) (ρ i) = 0 := fun i => by
    apply IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
    rw [← aevalEqAlgebraMap_12 Z e (fun l => w (pointSubmodule l)) mvPowerSeries_47, aevalInProof_85, map_zero, map_zero]
  have hcc : ∀ p : MvPolynomial (Fin (r + 1)) k,
      MvPowerSeries.constantCoeff (aeval (fun l => w (pointSubmodule l)) p) = aeval z p := fun p => by
    rw [mvPowerSeriesEqAeval]
    simp only [hw0, hxc]
  refine ⟨fun h => by simpa [hzo] using congrFun h o, fun i => ⟨?_, ?_⟩⟩
  · rw [← hcc, hzeroImpl, map_zero]
  · have h := congrArg (fun f => MvPowerSeries.constantCoeff (MvPowerSeries.pderiv s f)) (hzeroImpl i)
    simp only [AevalMvPowerSeriesTheory.pderivEqPolynomial, map_zero, map_sum, map_mul, hcc] at h
    rw [← h]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end Corollaries.GeneratedCotangent.AevalMvPowerSeriesTheory

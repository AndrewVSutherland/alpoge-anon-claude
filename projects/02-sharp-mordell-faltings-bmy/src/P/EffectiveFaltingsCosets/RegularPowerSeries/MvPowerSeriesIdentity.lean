module
public import P.EffectiveFaltingsCosets.RegularPowerSeries.RegAtPointSubmodule
public import P.EffectiveFaltingsCosets.RegularPowerSeries.AlgebraMapIdentity
public import P.EffectiveFaltingsCosets.RegularPowerSeries.MvPowerSeriesInverse
public import P.EffectiveFaltingsCosets.RegularPowerSeries.AlgebraMapIdentity3

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

theorem mvPowerSeriesIdentity_15 {k : Type} [Field k] [NumberField k] {r : ℕ} {carrierInProof_17 : Type}
    {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k} (ω : MvPolynomialHomogeneousIsData_2 ρ) (o : Fin (r + 1)) (Z : IsAlgClosedCharZeroCondition_2 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} [Fintype ι] (T : Finset ι)
    (mvPolynomialInProof_19 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : Arithmetic.V.EffectiveForm.AevalPderivCondition T mvPolynomialInProof_19 x)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (hwTImpl : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvPolynomialInProof_19 i) = 0) (pointSubmodule : Fin (r + 1) → ι)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (I₀ : Fin Z.n → Fin ω.g) {d : ℕ}
    (V' : Fin d → Derivation ℚ Z.K Z.K) (comapIffValuation : Fin d → T → MvPowerSeries T F)
    (hcvImpl : ∀ j t, RegAt x w (comapIffValuation j t))
    (hV' : ∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (V' j y) = algebraMap _ _ (∑ t, comapIffValuation j t * MvPowerSeries.pderiv t Y))
    (mvPowerSeries_52 : ∀ j a,
      e (Z.natDegreeIdentity ω a (V' j)) = algebraMap _ _ (∑ t, comapIffValuation j t * mvPowerSeries_9 ω o w pointSubmodule a t))
    (matrixIdentity_1352 : ∀ j I, V' j (Z.matrixIdentity_3 ω I₀ I) = 0) (P : Fin d → Fin ω.g)
    (hP : MvPowerSeries.constantCoeff
      (Matrix.of fun i j => ∑ t, comapIffValuation j t * mvPowerSeries_9 ω o w pointSubmodule (P i) t).det ≠ 0) :
    ∃ (V : Fin d → Derivation ℚ Z.K Z.K) (cUImpl : Fin d → T → MvPowerSeries T F),
      (∀ j t, RegAt x w (cUImpl j t)) ∧
      (∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
        e (V j y) = algebraMap _ _ (∑ t, cUImpl j t * MvPowerSeries.pderiv t Y)) ∧
      (∀ j I, V j (Z.matrixIdentity_3 ω I₀ I) = 0) ∧ ∀ i j, Z.natDegreeIdentity ω (P i) (V j) = if i = j then 1 else 0 := by
  classical
  set N : Matrix (Fin d) (Fin d) Z.K := Matrix.of fun i j => Z.natDegreeIdentity ω (P i) (V' j)
  set M : Matrix (Fin d) (Fin d) (MvPowerSeries T F) :=
    Matrix.of fun i j => ∑ t, comapIffValuation j t * mvPowerSeries_9 ω o w pointSubmodule (P i) t
  have hNM : ∀ i j,
      (e : Z.K →+* FractionRing (MvPowerSeries T F)) (N i j) = algebraMap _ _ (M i j) :=
    fun i j => mvPowerSeries_52 j (P i)
  have hDimIdentity_2 : ∀ i j, RegAt x w (M i j) := fun i j =>
    RegAt.mprInProof _ fun t _ => (hcvImpl j t).mul (regAtPointSubmodule ω o hx hw0 hwTImpl hw pointSubmodule (P i) t)
  have boundedDegree_139 : IsUnit M.det := isUnitDet_9 hP
  have hNu : IsUnit N.det := isUnit_iff_ne_zero.mpr (detNeZero_14 _ hNM boundedDegree_139)
  have hinv : ∀ l j, e (N⁻¹ l j) = algebraMap _ _ (M⁻¹ l j) := fun l j =>
    algebraMapIdentity_127 (e : Z.K →+* FractionRing (MvPowerSeries T F)) hNM boundedDegree_139 l j
  refine ⟨fun j => ∑ l, N⁻¹ l j • V' l, fun j t => ∑ l, M⁻¹ l j * comapIffValuation l t, ?_, ?_, ?_, ?_⟩
  · intro j t
    exact RegAt.mprInProof _ fun l _ => (RegAt.regAt_3 hw0 hDimIdentity_2 hP l j).mul (hcvImpl l t)
  · intro j y Y hy
    exact sumEqAlgebraMap_3 Z hV' (fun l => hinv l j) hy
  · intro j I
    simp [matrixIdentity_1352]
  · intro i j
    rw [IsAlgClosedCharZeroCondition_2.sumIdentity_261]
    calc ∑ l, N⁻¹ l j * Z.natDegreeIdentity ω (P i) (V' l) = (N * N⁻¹) i j := by
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      _ = if i = j then 1 else 0 := by
          rw [Matrix.mul_nonsing_inv _ hNu, Matrix.one_apply]

end Corollaries.GeneratedCotangent

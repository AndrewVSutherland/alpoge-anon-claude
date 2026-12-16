module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Specialise
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LeSelfPowPowPos
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.RegAt
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.SizedPointSubmodule
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.MvPowerSeriesIdentity
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.PowLeEffectiveForm2
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.MvPolynomialNeAeval3
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LogNonneg

@[expose] public section


noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

theorem mvPowerSeriesNeZero_2 {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k}
    {r : ℕ} {carrierInProof_17 : Type} [Fintype carrierInProof_17] {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k} (ω : MvPolynomialHomogeneousIsData_2 ρ)
    (hD : IntermediateFieldAdjoinCondition_2 g θ ρ ω) {F : Type} [Field F] [Algebra k F] (o : Fin (r + 1)) {ι : Type}
    [Fintype ι] (T : Finset ι)
    (mvPolynomialInProof_19 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : Arithmetic.V.EffectiveForm.AevalPderivCondition T mvPolynomialInProof_19 x) (m : ℕ)
    (hm : ∀ i ∉ T, Arithmetic.V.EffectiveForm.Bounded m (mvPolynomialInProof_19 i)) (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m)
    (pointSubmodule : Fin (r + 1) → ι) (realInProof_69 : ι) (hAlgebraMapIdentity_14 : x realInProof_69 = algebraMap k F θ) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (hwTImpl : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvPolynomialInProof_19 i) = 0) (hAlgebraMapIdentity_13 : w realInProof_69 = algebraMap F (MvPowerSeries T F) (x realInProof_69))
    (hnew : ∀ h : MvPolynomial ι ℤ, Arithmetic.V.EffectiveForm.Bounded (EffectiveFormImpl.effectiveForm m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
        aeval x h ≠ 0)
    {n : ℕ} (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) (hI : mvPowerSeries_12 ω o w pointSubmodule ν I ≠ 0) :
    MvPowerSeries.constantCoeff (mvPowerSeries_12 ω o w pointSubmodule ν I) ≠ 0 := by
  classical
  obtain ⟨J, A, hJImpl, hA, hJx, hJA⟩ :=
    AevalMvPowerSeriesTheory.mvPolynomialNeAeval_6 T mvPolynomialInProof_19 x hx m hm hcard w hwTImpl hw
  have hn : n ≤ m := by
    rw [← Fintype.card_fin n, Fintype.card_congr ν, Fintype.card_coe]
    exact T.card_le_univ.trans hcard
  have hm1 : 1 ≤ m := by have := hD.addLeG; omega
  have hs := MvPowerSeriesPderivTheory.sizedPointSubmodule (arithmeticInProof_3 := A) hD hgm o pointSubmodule realInProof_69 hAlgebraMapIdentity_14 hAlgebraMapIdentity_13 hA hJA ν I
  exact hs.mvPowerSeriesNeZero_3 hw0 hJx hI fun P hP =>
    hnew P (hP.mono (MvPowerSeriesPderivTheory.powLeEffectiveForm_4 hm1 hn))

theorem mvPowerSeriesNeZero {g : ℕ} {k : Type} [Field k]
    [NumberField k] {θ : k} {r : ℕ} {carrierInProof_17 : Type} [Fintype carrierInProof_17]
    {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k} (ω : MvPolynomialHomogeneousIsData_2 ρ) (hD : IntermediateFieldAdjoinCondition_2 g θ ρ ω)
    {F : Type} [Field F] [Algebra k F] (o : Fin (r + 1)) {ι : Type} [Fintype ι] (T : Finset ι)
    (mvPolynomialInProof_19 : ι → MvPolynomial ι ℤ) (x : ι → F)
    (hx : Arithmetic.V.EffectiveForm.AevalPderivCondition T mvPolynomialInProof_19 x) (m : ℕ) (hm : ∀ i ∉ T, Arithmetic.V.EffectiveForm.Bounded m (mvPolynomialInProof_19 i))
    (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m) (pointSubmodule : Fin (r + 1) → ι) (realInProof_69 : ι)
    (hAlgebraMapIdentity_14 : x realInProof_69 = algebraMap k F θ) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (hwTImpl : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvPolynomialInProof_19 i) = 0) (hAlgebraMapIdentity_13 : w realInProof_69 = algebraMap F (MvPowerSeries T F) (x realInProof_69))
    (hnew : ∀ h : MvPolynomial ι ℤ, Arithmetic.V.EffectiveForm.Bounded (EffectiveFormImpl.effectiveForm m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
        aeval x h ≠ 0)
    {n : ℕ} (ν : Fin n ≃ T) (I₀ : Fin n → Fin ω.g)
    (h₀ : MvPowerSeries.constantCoeff (mvPowerSeries_12 ω o w pointSubmodule ν I₀) ≠ 0) {c : ℕ}
    (R : Fin c → Fin n → Fin ω.g) (C : Fin c → T)
    (hR : (Matrix.of fun i j =>
      MvPowerSeries.pderiv (C j) (mvPowerSeries_14 ω o w pointSubmodule ν I₀ (R i))).det ≠ 0) :
    MvPowerSeries.constantCoeff (Matrix.of fun i j =>
      MvPowerSeries.pderiv (C j) (mvPowerSeries_14 ω o w pointSubmodule ν I₀ (R i))).det ≠ 0 := by
  classical
  obtain ⟨J, A, hJImpl, hA, hJx, hJA⟩ :=
    AevalMvPowerSeriesTheory.mvPolynomialNeAeval_6 T mvPolynomialInProof_19 x hx m hm hcard w hwTImpl hw
  have hTm : T.card ≤ m := T.card_le_univ.trans hcard
  have hn : n ≤ m := by
    rw [← Fintype.card_fin n, Fintype.card_congr ν, Fintype.card_coe]
    exact hTm
  have hm1 : 1 ≤ m := by have := hD.addLeG; omega
  have hC : Function.Injective C := by
    intro i j hij
    by_contra hNeInProof
    exact hR (Matrix.det_zero_of_column_eq hNeInProof fun l => by simp [hij])
  have hc : c ≤ m := by
    have h := Fintype.card_le_of_injective C hC
    rw [Fintype.card_fin, Fintype.card_coe] at h
    exact h.trans hTm
  set μ := mvPowerSeries_12 ω o w pointSubmodule ν
  have hs := fun I => MvPowerSeriesPderivTheory.sizedPointSubmodule (arithmeticInProof_3 := A) hD hgm o pointSubmodule realInProof_69 hAlgebraMapIdentity_14 hAlgebraMapIdentity_13 hA hJA ν I
  have hdetImpl := MvPowerSeriesPderivTheory.SizedImpl.det (M := Matrix.of fun i j =>
      μ I₀ * MvPowerSeries.pderiv (C j) (μ (R i)) - μ (R i) * MvPowerSeries.pderiv (C j) (μ I₀))
    fun i j => ((hs I₀).mul ((hs (R i)).evalGt_2 hcard hJImpl hA hJA (C j))).intermediateFieldGt
      ((hs (R i)).mul ((hs I₀).evalGt_2 hcard hJImpl hA hJA (C j)))
  have heq : (Matrix.of fun i j =>
      μ I₀ * MvPowerSeries.pderiv (C j) (μ (R i)) - μ (R i) * MvPowerSeries.pderiv (C j) (μ I₀)) =
      (μ I₀ ^ 2) • Matrix.of fun i j =>
        MvPowerSeries.pderiv (C j) (mvPowerSeries_14 ω o w pointSubmodule ν I₀ (R i)) := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mvPowerSeries_14]
    rw [MvPowerSeriesPderivTheory.mvPowerSeriesIdentity_19 h₀]
  rw [heq, Matrix.det_smul, Fintype.card_fin] at hdetImpl
  have hu : IsUnit ((μ I₀ ^ 2) ^ c) :=
    ((MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h₀)).pow 2).pow c
  have hcc := hdetImpl.mvPowerSeriesNeZero_3 hw0 hJx (fun h0 => hR (hu.mul_right_eq_zero.mp h0))
    fun P hP =>
      hnew P (hP.mono (MvPowerSeriesPderivTheory.powLeEffectiveForm_3 hm1 hn hc))
  rw [map_mul] at hcc
  exact right_ne_zero_of_mul hcc

end Corollaries.GeneratedCotangent

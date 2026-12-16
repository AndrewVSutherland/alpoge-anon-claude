module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.EffectiveForm
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.ValueNonneg
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LogHeightLeEffectiveForm3
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.HzLePow
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Specialise
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.Chart
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LeSelfPowPowPos
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.MvPolynomialNeAeval3
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.MvPowerSeriesConstantCoeff
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.MvPolynomialEqAeval
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LogHeightLeEffectiveForm4
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LogHeightLeFinrank
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.AlgebraMapIdentity
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.PowLeEffectiveForm
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.ExistsLogHeightMvPolynomial
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LogNonneg

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial GeneratedCotangent

private theorem mvPowerSeriesEqAeval {R S σ τ : Type} [CommSemiring R]
    [CommSemiring S] [Algebra R S] (u : σ → MvPowerSeries τ S) (p : MvPolynomial σ R) :
    MvPowerSeries.constantCoeff (aeval u p) =
      aeval (fun l => MvPowerSeries.constantCoeff (u l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem logHeightLeEffectiveForm_2 {G : ℕ → ℕ} (filterInProof_55 : Arithmetic.V.EffectiveForm.ValuationCondition G)
    (logHeightInProof_12 : Arithmetic.V.EffectiveForm.SizeCalculus.ModelCondition G) (hLinearIndependentGt : Arithmetic.V.EffectiveForm.MvPolynomialCardCondition_4 G (Arithmetic.V.EffectiveForm.atSum G))
    {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {carrierInProof_17 : Type} [Fintype carrierInProof_17]
    {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k}
    (ω : LogForms ρ) (hD : LogCotangent.IntermediateFieldAdjoinCondition_2 g θ ρ ω)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1))
    (hzo : z o = 1) (ho : ω.Λ o = ∅) {ι : Type} [Fintype ι] (T : Finset ι)
    (mvPolynomialInProof_19 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : Arithmetic.V.EffectiveForm.AevalPderivCondition T mvPolynomialInProof_19 x) (m : ℕ)
    (hm : ∀ i ∉ T, Arithmetic.V.EffectiveForm.Bounded m (mvPolynomialInProof_19 i)) (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m)
    (pointSubmodule : Fin (r + 1) → ι) (realInProof_69 : ι) (hxc : ∀ l, x (pointSubmodule l) = z l) (hAlgebraMapIdentity_14 : x realInProof_69 = algebraMap k F θ)
    (hcov : ∀ i, i = realInProof_69 ∨ ∃ l, i = pointSubmodule l)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (hwTImpl : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvPolynomialInProof_19 i) = 0) (hAlgebraMapIdentity_13 : w realInProof_69 = algebraMap F (MvPowerSeries T F) (x realInProof_69))
    (Z : IsAlgClosedCharZeroCondition_2 k r) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (hOIdentity_2 : Z.o = o) (mvPowerSeries_47 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (pointSubmodule l)))
    (hmaxIdx : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (aevalInProof_85 : ∀ i, aeval Z.ξ (ρ i) = 0) (I₀ : Fin Z.n → Fin ω.g)
    (hI₀ : Z.adjugateEqPerm (fun a i => Z.natDegreeIdentity ω.mvPolynomialInProof_64 a (Z.D i)) I₀ ≠ 0)
    (hnew : ∀ h : MvPolynomial ι ℤ, Arithmetic.V.EffectiveForm.Bounded (EffectiveFormImpl.effectiveForm m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
        aeval x h ≠ 0)
    (halg : (∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I =>
      Z.adjugateEqPerm (fun a i => Z.natDegreeIdentity ω.mvPolynomialInProof_64 a (Z.D i)) I /
        Z.adjugateEqPerm (fun a i => Z.natDegreeIdentity ω.mvPolynomialInProof_64 a (Z.D i)) I₀)) (Z.ξ l)))
    (hminImpl : ¬ Arithmetic.V.EffectiveForm.Exceptional (G (EffectiveFormImpl.effectiveForm_3 G m)) fun t : T => x t) :
    logHeight z ≤ effectiveForm_11 G m * ω.heightOneSpectrumValuation_2 z +
      EffectiveFormImpl.effectiveForm_8 G (Arithmetic.V.EffectiveForm.atSum G) m (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hz : ∀ i, aeval z (ρ i) = 0 := fun i => by
    have hzeroImpl : aeval (fun l => w (pointSubmodule l)) (ρ i) = 0 := by
      apply IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
      rw [← GeneratedCotangent.AevalMvPowerSeriesTheory.aevalEqAlgebraMap_12 Z e (fun l => w (pointSubmodule l)) mvPowerSeries_47,
        aevalInProof_85, map_zero, map_zero]
    have h := congrArg MvPowerSeries.constantCoeff hzeroImpl
    rw [mvPowerSeriesEqAeval, map_zero] at h
    simpa only [hw0, hxc] using h
  have hr : r + 1 ≤ m := hD.mvPolynomialInProof_64.addLeG.trans hgm
  have hLe_66 : ω.g ≤ m := hD.mvPolynomialInProof_64.gBound.trans hgm
  have hm1 : 1 ≤ m := by omega
  have hn : Z.n ≤ m := by
    have hCardCongrIdentity := Fintype.card_congr ν
    simp only [Fintype.card_fin, Fintype.card_coe] at hCardCongrIdentity
    have := Finset.card_le_univ T
    omega
  obtain ⟨endInProof_3, N, -, hN, hMulEqSubNonneg, hDN⟩ :=
    GeneratedCotangent.AevalMvPowerSeriesTheory.mvPolynomialNeAeval_6 T mvPolynomialInProof_19 x hx m hm hcard w hwTImpl hw
  obtain ⟨P, hP, hPe, hPx⟩ := GeneratedCotangent.AevalMvPowerSeriesTheory.mvPolynomialEqAeval_14 ω.mvPolynomialInProof_64 hD.mvPolynomialInProof_64 z o T x m hcard hgm pointSubmodule realInProof_69
    hxc hAlgebraMapIdentity_14 w hw0 hAlgebraMapIdentity_13 Z e ν hOIdentity_2 mvPowerSeries_47 hmaxIdx endInProof_3 N hN hDN
  set Φ := GeneratedCotangent.AevalMvPowerSeriesTheory.matrixAeval_2 ω.mvPolynomialInProof_64 z o (GeneratedCotangent.AevalMvPowerSeriesTheory.mvPowerSeriesConstantCoeff w) pointSubmodule ν with hΦ
  have hAevalDistinct_17 : aeval w endInProof_3 ≠ 0 := fun h => hMulEqSubNonneg (by
    rw [← GeneratedCotangent.AevalMvPowerSeriesTheory.powerSeriesEqMvPolynomial_2 x w hw0, h, map_zero])
  have hMvPolynomialEqZero_2 : algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w (P I₀)) ≠ 0 := by
    rw [← hPe I₀]
    refine mul_ne_zero ((map_ne_zero_iff e (RingHom.injective e.toRingHom)).2 hI₀)
      (pow_ne_zero _ ?_)
    exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPowerSeries T F) _)).2 hAevalDistinct_17
  have hP₀ : aeval x (P I₀) ≠ 0 :=
    hnew (P I₀) (hP I₀) (by rwa [← MvPolynomial.aeval_algebraMap_apply] at hMvPolynomialEqZero_2)
  have pointIsOfFinAddOrder : Φ I₀ ≠ 0 := fun h => hP₀ (by rw [hPx I₀, h, mul_zero])
  have hfP : logHeight (fun I => aeval x (P I)) = logHeight Φ := by
    have : (fun I => aeval x (P I)) = aeval x endInProof_3 ^ Z.n • Φ := by
      funext I
      rw [hPx I, Pi.smul_apply, smul_eq_mul]
    rw [this, logHeight_smul_eq_logHeight _ (pow_ne_zero _ hMulEqSubNonneg)]
  have cardInProof_137 : Fintype.card (Fin Z.n → Fin ω.g) ≤ EffectiveFormImpl.effectiveForm m := by
    simpa [Fintype.card_fun] using GeneratedCotangent.AevalMvPowerSeriesTheory.powLeEffectiveForm_2 hLe_66 hn
  have hcoord := fun l => GeneratedCotangent.AevalMvPowerSeriesTheory.logHeightLeEffectiveForm_3 filterInProof_55 logHeightInProof_12 ω.mvPolynomialInProof_64 z T mvPolynomialInProof_19 x hx m hm
    hcard pointSubmodule hxc w hw0 hwTImpl hw Z e mvPowerSeries_47 I₀ cardInProof_137 endInProof_3 hMulEqSubNonneg P hP hPe hI₀ hP₀ halg hminImpl l
  obtain ⟨μ, hμ0, arithmeticEffectiveForm_60, hHbasis_15⟩ := hD.mvPolynomialInProof_64.pNeNatDegree_4
  have hθ : logHeight₁ (algebraMap k F θ) ≤ 2 * ((m : ℝ) + 1) * finrank ℚ F := by
    have hLogHeightEqBy_14 : logHeight₁ (algebraMap k F θ) ≤ 2 * (g + 1) * finrank ℚ F := by
      refine GeneratedCotangent.AevalMvPowerSeriesTheory.logHeightLeFinrank_12 μ hμ0 arithmeticEffectiveForm_60 _ ?_
      have := MvPolynomial.aeval_algebraMap_apply F (fun _ : Unit => θ) μ
      simp only [Function.comp_def] at this
      rw [this, hHbasis_15, map_zero]
    have hAddEqLeTrans_2 : (g : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hgm 1
    have hd : (0 : ℝ) ≤ finrank ℚ F := by positivity
    nlinarith
  have hframe := Corollaries.LogCotangent.AevalMvPowerSeriesTheory.logHeightLeEffectiveForm hLinearIndependentGt ω hD z o hzo ho hz T mvPolynomialInProof_19 x hx m hm hcard
    hgm pointSubmodule realInProof_69 hxc hAlgebraMapIdentity_14 hcov (GeneratedCotangent.AevalMvPowerSeriesTheory.mvPowerSeriesConstantCoeff w)
    (GeneratedCotangent.AevalMvPowerSeriesTheory.mapAddDerivationEq x w hwTImpl)
    (fun s i hi => GeneratedCotangent.AevalMvPowerSeriesTheory.aevalEqZero_34 mvPolynomialInProof_19 x w hw0 hw s i hi)
    (GeneratedCotangent.AevalMvPowerSeriesTheory.arithmeticGtPointSubmodule z o hzo x pointSubmodule hxc w hw0 Z e mvPowerSeries_47 aevalInProof_85) ν I₀ pointIsOfFinAddOrder hminImpl
  have hdisc : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by linarith [logNonneg F]
  have hsum :
      ∑ l, logHeight₁ (z l) ≤ m * (EffectiveFormImpl.effectiveForm_4 G m + 1) * (logHeight Φ + 2 * finrank ℚ F) := by
    calc ∑ l, logHeight₁ (z l)
        ≤ ∑ _l : Fin (r + 1), ((EffectiveFormImpl.effectiveForm_4 G m + 1) * (logHeight Φ + 2 * finrank ℚ F) : ℝ) :=
          Finset.sum_le_sum fun l _ => by rw [← hfP]; exact hcoord l
      _ = (r + 1) * ((EffectiveFormImpl.effectiveForm_4 G m + 1) * (logHeight Φ + 2 * finrank ℚ F)) := by simp
      _ ≤ _ := by
          rw [← mul_assoc]
          have hr' : ((r + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hr
          have : (0 : ℝ) ≤ (EffectiveFormImpl.effectiveForm_4 G m + 1) * (logHeight Φ + 2 * finrank ℚ F) := by
            positivity
          push_cast at hr'
          nlinarith
  simpa only [EffectiveFormImpl.effectiveForm_8, effectiveForm_11] using Corollaries.LogCotangent.AevalMvPowerSeriesTheory.hzLePow
    (R := EffectiveFormImpl.effectiveForm_4 G m) (C := Arithmetic.V.EffectiveForm.atSum G (EffectiveFormImpl.effectiveForm_3 G m) (finrank ℚ F)) (d := finrank ℚ F)
    hm1 hdisc (logHeight_nonneg _) (ω.valueNonneg_45 z)
    (Arithmetic.V.LastSumUnivCastSuccTheory.heightBound_2 z) hsum hθ
    (by simpa only [EffectiveFormImpl.effectiveForm_3, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one] using hframe)

end Corollaries.LogCotangent

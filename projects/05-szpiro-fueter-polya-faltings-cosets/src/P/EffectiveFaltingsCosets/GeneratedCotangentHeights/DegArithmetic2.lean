module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Specialise
public import P.EffectiveFaltingsCosets.GeneratedCotangentHeights.HcommHsymm
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.MvPolynomialLeCard
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.AevalNeZero
public import P.EffectiveFaltingsCosets.GeneratedCotangentHeights.LogHeightLeCard
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LeSelfPowPowPos
public import P.EffectiveFaltingsCosets.GeneratedCotangentHeights.ArithmeticEqAlgebraicIndependent
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.AlgebraMapIdentity
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.MvPolynomialEqPolynomial
public import P.EffectiveFaltingsCosets.GeneratedCotangentHeights.FEqAlgebraMap
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.AevalIdentity
public import P.EffectiveFaltingsCosets.GeneratedCotangentHeights.AevalNeZero
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.EffectiveFormLeArithmetic
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LogHeightLeEffectiveForm5
import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.MvPolynomialIdentity2
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LogNonneg
import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.ModelConditionNorm
public import P.EffectiveFaltingsCosets.GeneratedCotangentHeights.FinsumCongrFinitePlaceEq
public import P.EffectiveFaltingsCosets.GeneratedCotangentHeights.Derivation
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LogHeightLeEffectiveForm2
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.ValueNonneg
public import P.EffectiveFaltingsCosets.GeneratedCotangentHeights.AlgebraMapGt2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial GeneratedCotangent

section Helpers

private theorem mLeGeneratedCotangent (w : ℕ → ℕ) (j m : ℕ) : m ≤ (EffectiveFormImpl.maxInProof_17 w)^[j] m :=
  Function.id_le_iterate_of_id_le (fun m => le_max_left m _) j m

end Helpers

theorem degArithmetic : LogCotangent.ArithmeticEffectiveFormCondition_10 := by
  classical
  intro G G' hJImpl logHeightInProof_12 arithmeticEffectiveForm_61 hLinearIndependentGt g k _ _ θ r carrierInProof_17 _ ρ hhom ω hspImpl hω hD F _ _ _ z hNormIdentity_2 hint hns
  have hDrestrict := hD.mvPolynomialInProof_64
  have filterInProof_55 : Arithmetic.V.EffectiveForm.ValuationCondition G := hJImpl.1
  have hL : Arithmetic.V.EffectiveForm.SizeCalculus.ModelCondition G := logHeightInProof_12 G fun _ => le_rfl
  have valuationCondition_92 := hL.norm
  have hByIdentity_69 := hL.t2SpaceEqSource
  have hdisc : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by linarith [logNonneg F]
  obtain ⟨o, hEmptyIdentity, ho⟩ := hint
  set c : F := (z o)⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero ho
  set z' : Fin (r + 1) → F := c • z with hz'
  have hHzIdentity : z' o = 1 := by simp [hz', hc, ho]
  have botInProof_2 : logHeight z = logHeight z' := (logHeight_smul_eq_logHeight z hc0).symm
  have hbc : ω.heightOneSpectrumValuation_2 z = ω.heightOneSpectrumValuation_2 z' := (ω.finsumCongrFinitePlaceEq z hc0).symm
  have hAevalIdentity_102 : ∀ i, aeval z' (ρ i) = 0 := by
    intro i
    obtain ⟨e, he⟩ := hhom i
    have h := he.mvPolynomialIdentity_19 c z
    rw [hNormIdentity_2 i, mul_zero] at h
    rw [← h]
    congr 1
  have hns' : ¬ ω.ArithmeticActionCondition fun l => algebraMap F (AlgebraicClosure F) (z' l) := by
    intro hs
    apply hns
    have hc' : algebraMap F (AlgebraicClosure F) c ≠ 0 := (map_ne_zero _).mpr hc0
    rw [← ω.iffMulDivMulLeftUnfold _ hc']
    convert hs using 1
    funext l
    simp [hz']
  obtain ⟨ρ₀, P, hUnivIdentity_15, hB₀, hMvPowerSeries_16, hMvPowerSeries_13, hP⟩ := mvPolynomialEqPolynomial_9 hDrestrict F z' o hHzIdentity
  set x : Option (Fin (r + 1)) → F := fun i => i.elim (algebraMap k F θ) z'
  set T₀ : Finset (Option (Fin (r + 1))) :=
    (Finset.univ.erase o).map ⟨some, Option.some_injective _⟩ with hT₀
  have hMvPowerSeries_3 : none ∉ T₀ := by simp [hT₀]
  have hMvPowerSeries_2 : some o ∉ T₀ := by simp [hT₀]
  have hCardEqCardEraseOfMem : T₀.card ≤ r := by simp [hT₀, Finset.card_erase_of_mem]
  obtain ⟨j, T, mvPolynomialInProof_19, hj, hMvPolynomial_40, hxs, hbs, hLogEqS, hex⟩ :=
    EffectiveFormImpl.mvPolynomialLeCard_2 hUnivIdentity_15 (fun i _ => hB₀ i) (EffectiveFormImpl.maxInProof_38 G)
  set m := (EffectiveFormImpl.maxInProof_17 (EffectiveFormImpl.maxInProof_38 G))^[j] (EffectiveFormImpl.arithmeticAbelianHeights_6 g)
  have hrgImpl : r + 1 ≤ g := hDrestrict.addLeG
  have hcmImpl : EffectiveFormImpl.arithmeticAbelianHeights_6 g ≤ m := mLeGeneratedCotangent _ _ _
  have hg2 : g + 2 ≤ m := le_trans (by unfold EffectiveFormImpl.arithmeticAbelianHeights_6; nlinarith) hcmImpl
  have hgm : g ≤ m := by omega
  have hcard : Fintype.card (Option (Fin (r + 1))) ≤ m := by simp; omega
  obtain ⟨hN1, hN2⟩ := effectiveFormLeArithmetic hJImpl g (finrank ℚ F) j (by omega)
  have hTsub : ∀ i, i ∉ T₀ → i ∉ T := fun i hi h => hi (hMvPolynomial_40 h)
  have hExpEqOneLeExp : ¬ Arithmetic.V.EffectiveForm.Exceptional (G (EffectiveFormImpl.effectiveForm_3 G m)) fun t : T => x t :=
    fun h => hex (h.mono (by unfold EffectiveFormImpl.maxInProof_38; omega))
  have hex2 :
      ¬ Arithmetic.V.EffectiveForm.Exceptional (G (max (EffectiveFormImpl.effectiveForm m) (G (EffectiveFormImpl.effectiveForm m)))) fun t : T => x t :=
    fun h => hex (h.mono (by unfold EffectiveFormImpl.maxInProof_38; omega))
  rw [botInProof_2, hbc]
  have hValuationDistinct_2 : 0 ≤ (G' g : ℝ) * ω.heightOneSpectrumValuation_2 z' :=
    mul_nonneg (Nat.cast_nonneg _) (ω.valueNonneg_45 z')
  rcases T.eq_empty_or_nonempty with hT | hT
  ·
    subst hT
    have hiso := EffectiveFormImpl.logHeightLeCard_4 hByIdentity_69 hxs
      (fun i => hbs i (Finset.notMem_empty i)) hcard
    have hsub : logHeight z' ≤ logHeight x := logHeight_comp_le some x
    have hnatImpl : Fintype.card (Option (Fin (r + 1))) * G m * finrank ℚ F ≤
        Arithmetic.V.EffectiveForm.atSum G' g (finrank ℚ F) := by
      refine le_trans ?_ hN2
      simp only [Fintype.card_option, Fintype.card_fin]
      gcongr
      omega
    calc logHeight z' ≤ logHeight x := hsub
      _ ≤ (Fintype.card (Option (Fin (r + 1))) * G m : ℕ) * (finrank ℚ F : ℝ) := hiso
      _ ≤ (Arithmetic.V.EffectiveForm.atSum G' g (finrank ℚ F) : ℝ) := by exact_mod_cast hnatImpl
      _ ≤ _ := le_mul_of_one_le_right (Nat.cast_nonneg _) hdisc
      _ ≤ _ := le_add_of_nonneg_left hValuationDistinct_2
  obtain ⟨w, hw0, hwTImpl, hw⟩ := mvPowerSeriesEqZero T mvPolynomialInProof_19 x hxs
  have hAlgebraMapIdentity_13 : w none = algebraMap F (MvPowerSeries T F) (x none) := by
    have h := fEqAlgebraMap_2 (P.map (algebraMap ℤ F)) (w none) ?_ ?_
    · rwa [hw0] at h
    · have h0 := hw none (hTsub none hMvPowerSeries_3)
      rw [hLogEqS none hMvPowerSeries_3, hMvPowerSeries_13, ← Polynomial.aeval_algHom_apply, aeval_X] at h0
      rw [Polynomial.aeval_map_algebraMap]
      exact h0
    · have key : (P.map (algebraMap ℤ F)).derivative.eval (algebraMap k F θ) =
          algebraMap k F ((P.map (Int.castRingHom k)).derivative.eval θ) := by
        rw [Polynomial.derivative_map, Polynomial.derivative_map, Polynomial.eval_map,
          Polynomial.eval_map, Polynomial.hom_eval₂]
        congr 1
        exact RingHom.ext_int _ _
      rw [hw0]
      exact key ▸ (map_ne_zero _).mpr hP
  have hwo : w (some o) = 1 := by
    have h0 := hw (some o) (hTsub _ hMvPowerSeries_2)
    rw [hLogEqS _ hMvPowerSeries_2, hMvPowerSeries_16, map_sub, aeval_X, map_one, sub_eq_zero] at h0
    exact h0
  obtain ⟨hspec, hAevalIdentityIdentity_2, hind⟩ := arithmeticEqAlgebraicIndependent T mvPolynomialInProof_19 x w hw0 hwTImpl hw
  have hAlgebraMapIdentity_22 : algebraMap _ (FractionRing (MvPowerSeries T F)) (w none) =
      algebraMap k (FractionRing (MvPowerSeries T F)) θ := by
    rw [hAlgebraMapIdentity_13]
    change algebraMap _ _ (algebraMap F _ (algebraMap k F θ)) = _
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have : CharZero (FractionRing (MvPowerSeries T F)) :=
    charZero_of_injective_algebraMap (algebraMap F (FractionRing (MvPowerSeries T F))).injective
  have hnew : ∀ h : MvPolynomial (Option (Fin (r + 1))) ℤ,
      Arithmetic.V.EffectiveForm.Bounded (EffectiveFormImpl.effectiveForm m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
      aeval x h ≠ 0 := by
    intro h hh hNeInProof
    refine EffectiveFormImpl.aevalNeZero_12 valuationCondition_92 hByIdentity_69 arithmeticEffectiveForm_61 hxs
      (fun i hi => (hbs i hi).mono (EffectiveFormImpl.mBound_8 m)) (hcard.trans (EffectiveFormImpl.mBound_8 m)) _
      hspec ?_ ?_ hex2 h hh ?_
    · convert hAevalIdentityIdentity_2 <;> exact Subsingleton.elim _ _
    · convert hind; exact Subsingleton.elim _ _
    · convert hNeInProof <;> exact Subsingleton.elim _ _
  have hgen : ∀ i, algebraMap _ (FractionRing (MvPowerSeries T F)) (w i) ∈
      IntermediateField.adjoin k
        (Set.range fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w (some l))) := by
    rintro (_ | l)
    · rw [hAlgebraMapIdentity_22]
      exact IntermediateField.algebraMap_mem _ _
    · exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
  obtain ⟨Z, e, ν, hOIdentity_2, mvPowerSeries_47, hmaxIdx⟩ :=
    algebraMapIdentity_156 (k := k) T mvPolynomialInProof_19 x hxs w hw0 hwTImpl hw some o hwo hgen
  have aevalInProof_85 : ∀ i, aeval Z.ξ (ρ i) = 0 := by
    intro i
    obtain ⟨q, hq, hNormIdentity_4⟩ := hD.2.2.2.2.2.2.1 i
    have hx0 : aeval x q = 0 := by
      rw [aevalIdentity_48 θ q x rfl, hNormIdentity_4]
      exact hAevalIdentity_102 i
    have hPolynomialGtAlgebraMap : aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) q = 0 := by
      by_contra hNeInProof
      exact hnew q (hq.mono (hgm.trans (EffectiveFormImpl.mBound_8 m))) hNeInProof hx0
    apply (map_eq_zero_iff e (RingHom.injective e.toRingHom)).mp
    calc e (aeval Z.ξ (ρ i))
        = aeval (fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w (some l)))
            (specialise θ q) := by
          rw [comp_aeval_apply, hNormIdentity_4]
          exact congrArg (fun y => aeval y (ρ i)) (funext mvPowerSeries_47)
      _ = 0 := by
          refine (aevalIdentity_48 θ q
            (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) hAlgebraMapIdentity_22).symm.trans ?_
          convert hPolynomialGtAlgebraMap <;> exact Subsingleton.elim _ _
  have hZImpl : ω.AevalCondition Z.o Z.ξ := ⟨by rw [hOIdentity_2]; exact hEmptyIdentity, Z.one, aevalInProof_85⟩
  have hspanImpl := ω.submoduleEqTop_10 hspImpl Z hZImpl
  obtain ⟨I₀, hI₀⟩ := aevalNeZero_2 _ hspanImpl
  by_cases halg : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I =>
      Z.adjugateEqPerm (fun a i => Z.natDegreeIdentity ω.mvPolynomialInProof_64 a (Z.D i)) I / Z.adjugateEqPerm (fun a i => Z.natDegreeIdentity ω.mvPolynomialInProof_64 a (Z.D i)) I₀))
      (Z.ξ l)
  · have h1 := LogCotangent.logHeightLeEffectiveForm_2 filterInProof_55 hL hLinearIndependentGt ω hD z' o hHzIdentity hEmptyIdentity T mvPolynomialInProof_19 x hxs m
      hbs hcard hgm some none (fun _ => rfl) rfl Option.eq_none_or_eq_some w hw0 hwTImpl hw hAlgebraMapIdentity_13 Z e ν
      hOIdentity_2 mvPowerSeries_47 hmaxIdx aevalInProof_85 I₀ hI₀ hnew halg hExpEqOneLeExp
    have equationInProof : (effectiveForm_11 G m : ℝ) ≤ G' g := by exact_mod_cast effectiveFormBound hJImpl g j (by omega)
    refine h1.trans (add_le_add (mul_le_mul_of_nonneg_right equationInProof (ω.valueNonneg_45 z'))
      (mul_le_mul_of_nonneg_right ?_ (by linarith)))
    exact_mod_cast hN1
  · exact absurd (LogForms.algebraMapGt_6 hcommHsymm ω hω hDrestrict z' o hHzIdentity hEmptyIdentity T mvPolynomialInProof_19 x
      hxs m hbs hcard hgm some none (fun _ => rfl) rfl Option.eq_none_or_eq_some w hw0 hwTImpl hw hAlgebraMapIdentity_13
      Z e ν hOIdentity_2 mvPowerSeries_47 hmaxIdx aevalInProof_85 I₀ hI₀ hnew halg) hns'

end Corollaries.LogCotangent

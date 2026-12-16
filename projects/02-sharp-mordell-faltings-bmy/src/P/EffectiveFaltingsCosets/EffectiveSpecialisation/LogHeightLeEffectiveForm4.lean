module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.MvPolynomialNeAeval
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.AevalNeZero2
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LogHeightLeFinrank2
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.SpecialisesGtAlgebraMap
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.MatrixMvPolynomial
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.AlgebraicIndependentGtAlgebraMap
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.Chart
import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.ModelConditionNorm

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.AevalMvPowerSeriesTheory
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm

private theorem bBound_2 {G : ℕ → ℕ} (filterInProof_55 : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (filterInProof_55.2 b)

private theorem effectiveFormBound_2 {G : ℕ → ℕ} (filterInProof_55 : ValuationCondition G) (m : ℕ) : G m ≤ EffectiveFormImpl.effectiveForm_4 G m := by
  have h : m ≤ EffectiveFormImpl.effectiveForm m :=
    (Nat.le_add_right m 2).trans (Nat.le_self_pow (by positivity) _)
  exact filterInProof_55.1 (h.trans ((bBound_2 filterInProof_55 _).trans (bBound_2 filterInProof_55 _)))

private theorem mvPowerSeriesEqAeval_4 {ι F : Type} [Field F] {T : Finset ι} (x : ι → F)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (p : MvPolynomial ι ℤ) :
    MvPowerSeries.constantCoeff (aeval w p) = aeval x p := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, hw0]

private theorem aevalEqAlgebraMap_59 {ι R K : Type} [CommRing R] [Algebra ℤ R] [CommRing K]
    [Algebra R K] (w : ι → R) (p : MvPolynomial ι ℤ) :
    aeval (fun i => algebraMap R K (w i)) p = algebraMap R K (aeval w p) := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem logHeightLeEffectiveForm_3 {G : ℕ → ℕ} (filterInProof_55 : ValuationCondition G) (logHeightInProof_12 : SizeCalculus.ModelCondition G) {k : Type}
    [Field k] [NumberField k] {r : ℕ} {carrierInProof_17 : Type} {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k}
    (ω : MvPolynomialHomogeneousIsData_2 ρ) {F : Type} [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F)
    {ι : Type} [Fintype ι] (T : Finset ι) (mvPolynomialInProof_19 : ι → MvPolynomial ι ℤ) (x : ι → F)
    (hx : AevalPderivCondition T mvPolynomialInProof_19 x) (m : ℕ) (hm : ∀ i ∉ T, Bounded m (mvPolynomialInProof_19 i)) (hcard : Fintype.card ι ≤ m)
    (pointSubmodule : Fin (r + 1) → ι) (hxc : ∀ l, x (pointSubmodule l) = z l) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (hwTImpl : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvPolynomialInProof_19 i) = 0) (Z : IsAlgClosedCharZeroCondition_2 k r)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F))
    (mvPowerSeries_47 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (pointSubmodule l))) (I₀ : Fin Z.n → Fin ω.g)
    (cardInProof_137 : Fintype.card (Fin Z.n → Fin ω.g) ≤ EffectiveFormImpl.effectiveForm m) (endInProof_3 : MvPolynomial ι ℤ)
    (hDl : aeval x endInProof_3 ≠ 0) (P : (Fin Z.n → Fin ω.g) → MvPolynomial ι ℤ)
    (hP : ∀ I, Bounded (EffectiveFormImpl.effectiveForm m) (P I))
    (hPe : ∀ I, e (Z.adjugateEqPerm (fun a i => Z.natDegreeIdentity ω a (Z.D i)) I) *
      algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w endInProof_3) ^ Z.n =
        algebraMap _ _ (aeval w (P I)))
    (hI₀ : Z.adjugateEqPerm (fun a i => Z.natDegreeIdentity ω a (Z.D i)) I₀ ≠ 0) (hP₀ : aeval x (P I₀) ≠ 0)
    (halg : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I =>
      Z.adjugateEqPerm (fun a i => Z.natDegreeIdentity ω a (Z.D i)) I / Z.adjugateEqPerm (fun a i => Z.natDegreeIdentity ω a (Z.D i)) I₀))
        (Z.ξ l))
    (hminImpl : ¬ Exceptional (G (EffectiveFormImpl.effectiveForm_3 G m)) fun t : T => x t) (l : Fin (r + 1)) :
    logHeight₁ (z l) ≤
      (EffectiveFormImpl.effectiveForm_4 G m + 1) * (logHeight (fun I => aeval x (P I)) + 2 * finrank ℚ F) := by
  classical
  have : CharZero (FractionRing (MvPowerSeries T F)) :=
    charZero_of_injective_algebraMap (R := F) (RingHom.injective _)
  have toSInProof := logHeightInProof_12.mvPolynomialDistinct
  have integralNormalizationInProof := logHeightInProof_12.dependent
  have valuationCondition_92 := logHeightInProof_12.norm
  have hEt := logHeightInProof_12.t2SpaceEqSource
  set M := Z.adjugateEqPerm (fun a i => Z.natDegreeIdentity ω a (Z.D i)) with hM
  set W : ι → FractionRing (MvPowerSeries T F) := fun i => algebraMap _ _ (w i) with hWdef
  have hWp := fun p : MvPolynomial ι ℤ =>
    aevalEqAlgebraMap_59 (K := FractionRing (MvPowerSeries T F)) w p
  have hinj := IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
  have hD : algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w endInProof_3) ≠ 0 := by
    refine (map_ne_zero_iff _ hinj).2 fun h => hDl ?_
    rw [← mvPowerSeriesEqAeval_4 x w hw0, h, map_zero]
  have he : Function.Injective e := e.toRingHom.injective
  set a : (Fin Z.n → Fin ω.g) → FractionRing (MvPowerSeries T F) := fun I =>
    algebraMap _ _ (aeval w (P I)) / algebraMap _ _ (aeval w (P I₀)) with hAEqAdd_2
  have hAlgebraMapDistinct_21 : algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w (P I₀)) ≠ 0 := by
    rw [← hPe I₀]
    exact mul_ne_zero ((map_ne_zero_iff _ he).2 hI₀) (pow_ne_zero _ hD)
  have haM : ∀ I, a I = e (M I / M I₀) := fun I => by
    simp only [hAEqAdd_2, ← hPe, map_div₀]
    exact mul_div_mul_right _ _ (pow_ne_zero _ hD)
  have ha : ∀ I, QuotOfSize (EffectiveFormImpl.effectiveForm m) W (a I) := fun I =>
    ⟨P I, P I₀, hP I, hP I₀, fun h => hAlgebraMapDistinct_21 ((hWp _).symm.trans h),
      ((congrArg (· * a I) (hWp (P I₀))).trans (mul_div_cancel₀ _ hAlgebraMapDistinct_21)).trans (hWp (P I)).symm⟩
  let E : FieldCharZeroCharZeroQuotData :=
    { K := FractionRing (MvPowerSeries T F), τ := T, y := fun t => W t,
      indep := by
        convert algebraicIndependentGtAlgebraMap_3 (T := T) (F := F) (fun t => x t) using 1
        all_goals first
          | exact Subsingleton.elim _ _
          | (funext t; simp only [hWdef, hwTImpl]) }
  have evalInProof_32 : ∀ l, AlgOfSize (G m) E.y (W l) :=
    hEt m ι (FractionRing (MvPowerSeries T F)) T mvPolynomialInProof_19 W hcard hm (by
      convert mvPolynomialGtAlgebraMap T mvPolynomialInProof_19 x hx w hw0 hw using 1
      exact Subsingleton.elim _ _)
  have hIsAlgebraicEqBy : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range a)) (W (pointSubmodule l)) := by
    let φ := e.toRingHom.toRatAlgHom
    have hmapImpl : (IntermediateField.adjoin ℚ (Set.range fun I => M I / M I₀)).map φ =
        IntermediateField.adjoin ℚ (Set.range a) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      congr 2
      funext I
      exact (haM I).symm
    have h := (halg l).ringHom_of_comp_eq
      ((IntermediateField.adjoin ℚ (Set.range fun I => M I / M I₀)).equivMap φ) e
      (AlgEquiv.injective _) (RingHom.ext fun _ => rfl)
    rw [hmapImpl, mvPowerSeries_47 l] at h
    exact h
  have hτ : Fintype.card E.τ ≤ m :=
    (Fintype.card_le_of_injective (Subtype.val : T → ι) Subtype.val_injective).trans hcard
  obtain ⟨L, A, hL, hA, hlead, hrel⟩ :=
    mvPolynomialNeAeval_10 filterInProof_55 toSInProof integralNormalizationInProof E W m hτ evalInProof_32 cardInProof_137 a ha (W (pointSubmodule l)) (evalInProof_32 (pointSubmodule l)) hIsAlgebraicEqBy
  have hspec := specialisesGtAlgebraMap w x hw0 P (P I₀) hP₀
  have hAevalDistinct_41 : aeval (fun I => aeval x (P I) / aeval x (P I₀)) (A (Fin.last L)) ≠ 0 :=
    aevalNeZero_34 filterInProof_55 valuationCondition_92 E W Subtype.val rfl a m
      (fun j => AlgOfSize.mono (effectiveFormBound_2 filterInProof_55 m) (evalInProof_32 j))
      (fun j => algOfSizeEffectiveForm filterInProof_55 toSInProof E W m evalInProof_32 a ha j)
      (A (Fin.last L)) (hA _) hlead x _ hspec hminImpl
  have hLogEqInfinitePlace : ∑ j, aeval (fun I => aeval x (P I) / aeval x (P I₀)) (A j) * z l ^ (j : ℕ) = 0 := by
    let R : MvPolynomial (ι ⊕ (Fin Z.n → Fin ω.g)) ℤ :=
      ∑ j, rename Sum.inr (A j) * X (Sum.inl (pointSubmodule l)) ^ (j : ℕ)
    have h2 := hspec R (by
      simp only [R, map_sum, map_mul, map_pow, aeval_rename, aeval_X, Sum.elim_inl,
        Sum.elim_comp_inr]
      exact hrel)
    simp only [R, map_sum, map_mul, map_pow, aeval_rename, aeval_X, Sum.elim_inl,
      Sum.elim_comp_inr] at h2
    rw [← hxc]
    exact h2
  have oneLeExpExp := logHeightLeFinrank_34 A hA (fun I => aeval x (P I)) I₀ hP₀ (z l) hAevalDistinct_41 hLogEqInfinitePlace
  have hh := logHeight_nonneg (fun I => aeval x (P I))
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have differentiableOnEqExp : Real.log ((L : ℝ) + 1) ≤ EffectiveFormImpl.effectiveForm_4 G m := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L + 1 by positivity)
    have hL' : (L : ℝ) ≤ EffectiveFormImpl.effectiveForm_4 G m := by exact_mod_cast hL
    linarith
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hS : (0 : ℝ) ≤ EffectiveFormImpl.effectiveForm_4 G m := Nat.cast_nonneg _
  have h1 : (finrank ℚ F : ℝ) * Real.log (L + 1) ≤ finrank ℚ F * EffectiveFormImpl.effectiveForm_4 G m :=
    mul_le_mul_of_nonneg_left differentiableOnEqExp hd
  have h2 : (EffectiveFormImpl.effectiveForm_4 G m : ℝ) * finrank ℚ F * Real.log 2 ≤ EffectiveFormImpl.effectiveForm_4 G m * finrank ℚ F :=
    mul_le_of_le_one_right (mul_nonneg hS hd) hLogIdentity_3
  nlinarith

end Corollaries.GeneratedCotangent.AevalMvPowerSeriesTheory

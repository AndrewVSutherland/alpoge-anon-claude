import P.PointedCurveHeights.SharpnessExamples.ArithmeticCondition2
import P.PointedCurveHeights.CurvesDiscsAndForms.IntermediateFieldAlgebraicClosure
import P.PointedCurveHeights.CurvesDiscsAndForms.IsSmoothForm
import P.PointedCurveHeights.ExplicitDiscriminantFamilies.BGtDiscr
import P.PointedCurveHeights.CurvesDiscsAndForms.HeightWith
import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood MilnorWood.Field MilnorWood.SharpnessExamples GenusImpl GenusImpl.NormalForms Module NumberField IsDedekindDomain
open scoped LaurentSeries

variable {F : Type} [Field F] [NumberField F]

theorem finitePlaceEqImage (S : Finset (FinitePlace F)) : primeSum (S : Set (FinitePlace F)) =
    ∑ l ∈ S.map FinitePlace.equivHeightOneSpectrum.toEmbedding, Real.log (Ideal.absNorm l.asIdeal) := by
  rw [primeSum, finsum_mem_coe_finset, Finset.sum_map]
  rfl

theorem EffectiveCaseTorsionCondition.finitePlaceIffField (T : EffectiveCaseTorsionCondition) (C : SmoothCurve F) (S : Finset (FinitePlace F)) :
    C.PrimeIsDedekindDomainCondition (S.map FinitePlace.equivHeightOneSpectrum.toEmbedding) ↔
      ∀ w ∉ S, ValuationSubringAlgebraMapCondition_6 C.field C.genus w.1 := by
  refine (FinitePlace.equivHeightOneSpectrum.forall_congr fun w => imp_congr ?_ ?_).symm
  · exact not_congr (Finset.mem_map' FinitePlace.equivHeightOneSpectrum.toEmbedding).symm
  exact (T.szpiroCount_4 F C w _ fun a => by simpa using T.valuationSubringInProof_16 F w.maximalIdeal a).symm

theorem EffectiveCaseTorsionCondition.pNeNatDegree_2 (T : EffectiveCaseTorsionCondition) (back : LaurentSeriesOrderTheory.NumberFieldSubalgebraCondition_9) {g : ℕ} (pos : 0 < g) {A : Subalgebra F F⸨X⸩}
    (h : IsPointedCurve g A) : ∃ (C : SmoothCurve F) (x : C.Point) (j : C.field →ₐ[F] F⸨X⸩), C.genus = g ∧
      OrderLocalRingCondition x j ∧ regularOff j = A ∧ ∀ w : FinitePlace F, GoodReduction g A w.1 → ValuationSubringAlgebraMapCondition_6 C.field g w.1 := by
  obtain ⟨K, _, _, j, gen, ⟨t, ht⟩, rfl, red⟩ := back F g A pos h
  obtain ⟨C, ⟨e⟩⟩ := T.detCastDet F K (((T.szpiroCount_5 F K).1 g).1 gen).1
  obtain ⟨up, hHEven, off⟩ := T.transport F _ K e g
  obtain ⟨x, hx⟩ := (T.szpiroCount_3 F C).2.1 (j.comp (e : _ →ₐ[F] K)) ⟨e.symm t, by simpa using ht⟩
  refine ⟨C, x, _, ?_, hx, off j, fun w hw => hHEven _ (red w hw)⟩
  exact (((T.szpiroCount_5 F _).1 _).1 (T.uniformMordellCountSharpEqRoot F C).2.2.1).2.symm.trans (((T.szpiroCount_5 F _).1 g).1 (up gen)).2

theorem goodRed (T : EffectiveCaseTorsionCondition) (back : LaurentSeriesOrderTheory.NumberFieldSubalgebraCondition_9) {g r : ℕ} {a b B : ℝ} (pos : 0 < g)
    (h : HeightWith g r a b B) : NumberFieldFinrankCondition_49 g r a b B := by
  intro F E _ _ _ _ _ hr A S aevalEqAlgebraMap good m hm
  obtain ⟨C, x, j, rfl, hx, rfl, red⟩ := T.pNeNatDegree_2 back pos aevalEqAlgebraMap
  exact finitePlaceEqImage S ▸ h F E C x j _ hr rfl hx ((T.finitePlaceIffField C S).2 fun w hw => red w (good w hw)) m hm

theorem smallInProof_6 (T : EffectiveCaseTorsionCondition) (placeDistinct : SchemeSettingImpl) {g r : ℕ} {a b B : ℝ} (pos : 0 < g) (h0 : 0 ≤ a)
    (h : NumberFieldFinrankCondition_49 g r a b B) : HeightWith g r a b (B + a * (r * small g)) := by
  classical
  rintro F E _ _ _ _ _ C x j S hr rfl hx good m hm η θ h₁ h₂ h₃
  obtain ⟨S, rfl⟩ := FinitePlace.equivHeightOneSpectrum.finsetCongr.surjective S
  obtain ⟨aevalEqAlgebraMap, reduce⟩ := placeDistinct F _ _ j pos (T.uniformMordellCountSharpEqRoot F C).2.2.1 hx.1
  have hpos : 0 < small C.genus := by unfold small; positivity
  have hT : {w : FinitePlace F | w (small C.genus) ≠ 1}.Finite :=
    FinitePlace.hasFiniteMulSupport (K := F) (Nat.cast_ne_zero.mpr hpos.ne')
  refine (h F E hr _ (S ∪ hT.toFinset) aevalEqAlgebraMap (fun w hw => ?_) m hm η θ h₁ h₂ h₃).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset] at hw
    exact reduce w (not_not.mp hw.2) ((T.finitePlaceIffField C S).1 good w hw.1)
  have hu := finsum_mem_union_inter (f := fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))
    S.finite_toSet hT
  have hi : 0 ≤ primeSum (S ∩ {w : FinitePlace F | w (small C.genus) ≠ 1}) :=
    finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hb := CosSinDistCondition.NumberFieldIsIntegralCondition_2.finitePlaceLeFinrank (small C.genus) hpos hT
  have hl : (finrank ℚ F : ℝ) * Real.log (small C.genus) ≤ r * small C.genus :=
    mul_le_mul (Nat.cast_le.mpr hr) (Real.log_le_self (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _)
      (Nat.cast_nonneg _)
  rw [Equiv.finsetCongr_apply, ← finitePlaceEqImage, Finset.coe_union, Set.Finite.coe_toFinset]
  unfold primeSum at hi hb ⊢
  nlinarith

theorem computableCurves (T : EffectiveCaseTorsionCondition) (back : LaurentSeriesOrderTheory.NumberFieldSubalgebraCondition_9) (h : GcdCondition_3 ∧ ArithmeticCondition_140) : CosSinDistCondition :=
  ⟨fun n pos a ha b B hB => h.1 n pos a ha b B
      (goodRed T back (by have := Nat.gcd_le_left 4 pos; omega) hB),
    fun g r two hr b hb a B hB => h.2 g r two hr b hb a B (goodRed T back (by omega) hB)⟩

theorem posRed (T : EffectiveCaseTorsionCondition) (back : LaurentSeriesOrderTheory.NumberFieldSubalgebraCondition_9) (good : NumberFieldCondition_18) (h : MilnorWood.IntermediateFieldAlgebraicClosure) : IntermediateFieldAlgebraicClosure := by
  intro F _ _ g pos
  obtain ⟨A, -, -, aevalEqAlgebraMap, -⟩ := h F g pos
  obtain ⟨C, x, j, rfl, -, -, red⟩ := T.pNeNatDegree_2 back pos aevalEqAlgebraMap
  exact ⟨C, _, rfl, ⟨x⟩, (T.finitePlaceIffField C (good F _ A pos aevalEqAlgebraMap).toFinset).2 fun w hw => red w (by simpa using hw)⟩

end Arithmetic.SmoothCurve

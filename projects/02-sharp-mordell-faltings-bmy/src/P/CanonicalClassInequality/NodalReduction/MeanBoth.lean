import P.CanonicalClassInequality.NodalReduction.ScaleFrame
import P.CanonicalClassInequality.NodalReduction.UnderRingsCentreRedData

noncomputable section

namespace Arithmetic.Parshin.NodalReduction

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

namespace meanBoth

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem keyInductionOnGt {t : Ω}
    (hA : ∀ p q : FieldPointAbsoluteValueStrictData L t → Prop, CharZeroIsHomogeneousCondition p → CharZeroIsHomogeneousCondition q → CharZeroIsHomogeneousCondition fun b => p b ∧ q b)
    {J : Type} (s : Finset J) (p : J → FieldPointAbsoluteValueStrictData L t → Prop) (hp : ∀ j ∈ s, CharZeroIsHomogeneousCondition (p j)) :
    CharZeroIsHomogeneousCondition fun b => ∀ j ∈ s, p j b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun b _ j hj => by simp at hj⟩
  | @insert j s hj ih =>
    obtain ⟨a, ha, h⟩ := hA _ _ (hp j (Finset.mem_insert_self j s))
      (ih fun j' hj' => hp j' (Finset.mem_insert_of_mem hj'))
    refine ⟨a, ha, fun b hb j' hj' => ?_⟩
    rcases Finset.mem_insert.1 hj' with rfl | hj'
    · exact (h b hb).1
    · exact (h b hb).2 j' hj'

theorem algebraMapDistinct_6 (X : Frame Ω F) (c : Ω) : X.x ≠ algebraMap Ω F c := by
  intro hc
  have h := X.hD
  rw [hc, Derivation.map_algebraMap] at h
  exact zero_ne_one h

theorem notAlgebraMap_3 (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (c : Ω) :
    ¬ContinuousOnPtsCondition b w (algebraMap Ω F c) := by
  intro h
  have h' := (h c).2
  rw [sub_self, map_zero] at h'
  exact (zero_lt_one.trans_le (le_max_left 1 (b c))).ne' h'.symm

theorem pEqZero (X : Frame Ω F) : LinearIndependent Ω ![(1 : F), X.x] := by
  rw [LinearIndependent.pair_iff]
  intro s u hsuImpl
  by_cases hu : u = 0
  · subst hu
    simp only [Algebra.smul_def, map_zero, zero_mul, add_zero, mul_one] at hsuImpl
    exact ⟨(map_eq_zero_iff _ (algebraMap Ω F).injective).1 hsuImpl, rfl⟩
  · exfalso
    apply algebraMapDistinct_6 X (-(s / u))
    have hu' : algebraMap Ω F u ≠ 0 := (map_ne_zero _).2 hu
    simp only [Algebra.smul_def, mul_one] at hsuImpl
    rw [map_neg, map_div₀]
    field_simp
    linear_combination hsuImpl

theorem univIdentity_56 (f : Fin 2 → ℝ≥0) : Finset.univ.sup f = f 0 ⊔ f 1 := by
  rw [Fin.univ_succ]
  simp

theorem univIdentitySumUnivTwo (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (x : F)
    (h : UnivSupCondition b w ![(1 : F), x]) : ContinuousOnPtsCondition b w x := by
  intro c
  have h1 := h ![c, 0]
  have h2 := h ![-c, 1]
  rw [univIdentity_56] at h1 h2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def,
    mul_one, map_zero, zero_mul, add_zero, map_neg, map_one, one_mul, Valuation.map_neg] at h1 h2
  refine ⟨by simpa using h1, ?_⟩
  rw [sub_eq_neg_add, h2, sup_comm]

end meanBoth

theorem meanBoth : ReadConditionCondition_3 := by
  intro k hAO ratFuncRatFunc L Ω F _ _ _ _ _ _ t h X Φ
  classical
  have hA := (k.meanInProof h).both
  set B : Finset Ω := insert 0 (insert 1 (X.K.support.image fun y => y.val X.x)) with hBdefImpl
  have hLeTransIdentity_44 : ((0 : Ω), (1 : Ω)) ∈ B.offDiag := by
    simp [B, Finset.mem_offDiag]
  have hBDistinct : B.offDiag.Nonempty := ⟨_, hLeTransIdentity_44⟩
  have isDedekindDomainHeightOneSpectrum_8 : ∀ y : PlaceImpl Ω F, y.oneLeFinrank 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B := fun y _ hy => by
    simp only [B, Finset.mem_insert, Finset.mem_image, Finsupp.mem_support_iff]
    exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
  have hflatImpl := k.heightInProof_14 L Ω F t h X.x B
  have hon : CharZeroIsHomogeneousCondition fun b : FieldPointAbsoluteValueStrictData L t => ∀ u ∈ Φ, ∀ w, ContinuousOnPtsCondition b.1 w u → ContinuousOnPtsCondition b.1 w X.x := by
    refine meanBoth.keyInductionOnGt hA Φ (fun u b => ∀ w, ContinuousOnPtsCondition b.1 w u → ContinuousOnPtsCondition b.1 w X.x)
      fun u _ => ?_
    by_cases hu : ∃ c, u = algebraMap Ω F c
    · obtain ⟨c, rfl⟩ := hu
      exact ⟨1, one_ne_zero, fun b _ w hw => absurd hw (meanBoth.notAlgebraMap_3 _ _ c)⟩
    · obtain ⟨a, ha, hh⟩ := hAO L Ω F t h u 2 ![1, X.x] (fun c hc => hu ⟨c, hc⟩) (meanBoth.pEqZero X)
      exact ⟨a, ha, fun b hb w hw => meanBoth.univIdentitySumUnivTwo _ _ _ (hh b hb w hw)⟩
  obtain ⟨a, ha, hh⟩ := hA _ _ hflatImpl hon
  refine ⟨a, ha, fun b hb => ?_⟩
  obtain ⟨hfl, hgu⟩ := hh b hb
  obtain ⟨S, M, hM, hvImpl, elimNode⟩ := k.tree L Ω F b.1 (k.scaleInProof_2 h b) X B hBDistinct isDedekindDomainHeightOneSpectrum_8
  have isLeftInProof_7 : ∀ w, ContinuousOnPtsCondition b.1 w X.x ↔ ∃ i, M.v i = w := fun w => by
    rw [hvImpl w]
    constructor
    · intro hw
      exact ⟨_, hLeTransIdentity_44, (hfl _ hLeTransIdentity_44 w).2 hw⟩
    · rintro ⟨π, hπ, hw⟩
      exact (hfl π hπ w).1 hw
  have hno : ∀ β : S.endInProof, S.topInProof β = β := by
    intro β
    by_contra hNeInProof
    have hβ : β ∈ S.rangeBound := by simp [FintFieldAlgRedData.rangeBound, hNeInProof]
    obtain ⟨c, hc⟩ := elimNode β hβ
    have g1 := ((isLeftInProof_7 _).2 ⟨β.1, rfl⟩ c).2
    have g2 := ((isLeftInProof_7 _).2 ⟨(S.topInProof β).1, rfl⟩ c).2
    exact hc (g1.trans g2.symm)
  have hconn : S.submonoidMatrix := k.connect L Ω F b.1 (k.scaleInProof_2 h b) X S M hM
  have hsub : Subsingleton S.ι := ⟨fun i j => by
    have hi := hconn {i} ⟨i, rfl⟩ fun β hβ => by rw [hno β]; exact hβ
    have hj : j ∈ ({i} : Set S.ι) := by rw [hi]; trivial
    exact (Set.mem_singleton_iff.1 hj).symm⟩
  refine ⟨S, M, hM, fun u hu β => ?_, hsub, isLeftInProof_7⟩
  exact ratFuncRatFunc L Ω F t h X b S M hM.pre u (fun w hw => (isLeftInProof_7 w).1 (hgu u hu w hw)) β

end Arithmetic.Parshin.NodalReduction

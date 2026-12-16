import P.CurvesOverFunctionFields.AdelicNormedSpaces.CommonInterLevelVData
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis
import P.CurvesOverFunctionFields.AdelicNormedSpaces.Arithmetic
import P.CurvesOverFunctionFields.AdelicNormedSpaces.Subty

noncomputable section

namespace Arithmetic.FunctionFieldCurves

open IntermediateField Module

namespace PlacePropextTheory

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem unfoldEqInProof_14 (N : GenElimCondition L t) {b b' : FieldPointAbsoluteValueStrictData L t} (h : FieldPointAbsoluteValueStrictData.ReadCondition N b b') :
    b.mvPolynomialIdentity N = b'.mvPolynomialIdentity N := by
  unfold FieldPointAbsoluteValueStrictData.mvPolynomialIdentity
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, he⟩
    exact ⟨hs, w, hw, by rw [← h w hw, he]⟩
  · rintro ⟨hs, w, hw, he⟩
    exact ⟨hs, w, hw, by rw [h w hw, he]⟩

theorem readConditionIff_3 (N : GenElimCondition L t) (c : FieldPointAbsoluteValueStrictData L t) {b b' : FieldPointAbsoluteValueStrictData L t} (h : FieldPointAbsoluteValueStrictData.ReadCondition N b b') :
    FieldPointAbsoluteValueStrictData.ReadCondition N c b ↔ FieldPointAbsoluteValueStrictData.ReadCondition N c b' := by
  constructor
  · intro hc a ha
    rw [hc a ha, h a ha]
  · intro hc a ha
    rw [hc a ha, h a ha]

theorem hsurjInProof {φ : FieldPointAbsoluteValueStrictData L t → ℝ} (hφ : SubmoduleColIdentityCondition φ) (c : ℝ) : SubmoduleColIdentityCondition (c • φ) := by
  obtain ⟨⟨N, h⟩, a, ha, hp⟩ := hφ
  exact ⟨⟨N, fun b b' hs => by simp [h b b' hs]⟩, a, ha, fun b hb => by simp [hp b hb]⟩

open Classical in
theorem finToFinite (hO : ∀ (N : GenElimCondition L t) (b : FieldPointAbsoluteValueStrictData L t), CharZeroIsHomogeneousCondition fun b' => ¬FieldPointAbsoluteValueStrictData.ReadCondition N b b')
    (N : GenElimCondition L t) (c : FieldPointAbsoluteValueStrictData L t) :
    SubmoduleColIdentityCondition fun b => if FieldPointAbsoluteValueStrictData.ReadCondition N c b then c.mvPolynomialIdentity N else 0 := by
  classical
  refine ⟨⟨N, fun b b' hs => ?_⟩, ?_⟩
  · simp only [propext (readConditionIff_3 N c hs)]
  · obtain ⟨a, ha, hp⟩ := hO N c
    exact ⟨a, ha, fun b hb => by simp [hp b hb]⟩

theorem readConditionPlace (hA : ∀ p q : FieldPointAbsoluteValueStrictData L t → Prop, CharZeroIsHomogeneousCondition p → CharZeroIsHomogeneousCondition q → CharZeroIsHomogeneousCondition fun b => p b ∧ q b)
    (hI : SmulPlaceReadConditionSInfData (eNNRealLeBall (L := L) (t := t)))
    (hO : ∀ (N : GenElimCondition L t) (b : FieldPointAbsoluteValueStrictData L t), CharZeroIsHomogeneousCondition fun b' => ¬FieldPointAbsoluteValueStrictData.ReadCondition N b b')
    (N : GenElimCondition L t) (π : FieldPointAbsoluteValueStrictData L t → PlaceImpl L N.1) (hπ : SurjectiveReadConditionCondition N π) (ψ : PlaceImpl L N.1 →₀ ℝ) :
    SubmoduleColIdentityCondition (fun b => ψ (π b) * b.mvPolynomialIdentity N) ∧
      eNNRealLeBall (fun b => ψ (π b) * b.mvPolynomialIdentity N) = ψ.sum (fun _ x => x) / finrank L⟮t⟯ N.1 := by
  classical
  obtain ⟨hsurj, hiff, -⟩ := hπ
  choose σ hσ using hsurj
  have hself : ∀ b, FieldPointAbsoluteValueStrictData.ReadCondition N (σ (π b)) b := fun b => (hiff _ _).mp (hσ (π b))
  let ι : PlaceImpl L N.1 → FieldPointAbsoluteValueStrictData L t → ℝ := fun P b => if FieldPointAbsoluteValueStrictData.ReadCondition N (σ P) b then (σ P).mvPolynomialIdentity N else 0
  have hι : ∀ P, SubmoduleColIdentityCondition (ι P) := fun P => finToFinite hO N (σ P)
  have heq : (fun b => ψ (π b) * b.mvPolynomialIdentity N) = ∑ P ∈ ψ.support, ψ P • ι P := by
    funext b
    rw [Finset.sum_apply]
    by_cases hb : π b ∈ ψ.support
    · rw [Finset.sum_eq_single (π b)]
      · simp [ι, hself b, unfoldEqInProof_14 N (hself b)]
      · intro P _ hP
        have hn : ¬FieldPointAbsoluteValueStrictData.ReadCondition N (σ P) b := fun hs => hP (by rw [← (hiff _ _).mpr hs, hσ P])
        simp [ι, hn]
      · exact fun h => absurd hb h
    · rw [Finsupp.notMem_support_iff.mp hb, zero_mul]
      refine (Finset.sum_eq_zero fun P hP => ?_).symm
      have hn : ¬FieldPointAbsoluteValueStrictData.ReadCondition N (σ P) b := fun hs => hb (by rw [← (hiff _ _).mpr hs, hσ P]; exact hP)
      simp [ι, hn]
  obtain ⟨hs, hm⟩ := hI.mprInProof hA ψ.support (fun P => ψ P • ι P)
    fun P _ => hsurjInProof (hι P) (ψ P)
  refine ⟨heq ▸ hs, ?_⟩
  rw [heq, hm, Finsupp.sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [hI.smul (ψ P) (ι P) (hι P), hI.place N (σ P), mul_one_div]

end PlacePropextTheory

theorem subtyArithmetic : AddCommMonoidCondition := by
  intro c hR hU hO hM L Ω _ _ _ t hb N π hπ ψ
  exact PlacePropextTheory.readConditionPlace (subty c arithmeticInProof_12 hR hU L Ω t hb) (hM L Ω t hb) (hO L Ω t hb) N π hπ ψ

end Arithmetic.FunctionFieldCurves

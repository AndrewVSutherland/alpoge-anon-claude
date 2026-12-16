module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open Module

namespace IntermediateFieldRangeCondition

variable {E H : Type} [Field E] [Algebra AlgebraicClosureCarrier E] [AddCommGroup H] (Θ : AddSubgroupAddGtFaithfulRelIndexData E H)

private theorem xIdentity_84 : Θ.t 0 = 1 := by
  ext x
  obtain ⟨y, rfl⟩ := (Θ.t 0).surjective x
  have h := Θ.addGt_5 0 0 y
  rw [add_zero] at h
  rw [AlgEquiv.one_apply]
  exact h.symm

private theorem addEqMul_92 (a b : H) : Θ.t (a + b) = Θ.t a * Θ.t b := AlgEquiv.ext (Θ.addGt_5 a b)

private theorem eqInvOfMulEqOneLeftNegAddCancelEq (a : H) : Θ.t (-a) = (Θ.t a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← addEqMul_92, neg_add_cancel, xIdentity_84])

private theorem injectiveInProof_97 : Function.Injective Θ.t := by
  intro a b h
  have h1 : ∀ x, Θ.t (a - b) x = x := fun x => by
    rw [sub_eq_add_neg, addEqMul_92, eqInvOfMulEqOneLeftNegAddCancelEq, h, mul_inv_cancel, AlgEquiv.one_apply]
  exact sub_eq_zero.mp (Θ.faithful _ h1)

private def subgroupInProof_80 (G : AddSubgroup H) : Subgroup (E ≃ₐ[AlgebraicClosureCarrier] E) where
  carrier := Set.range fun a : G => Θ.t a
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by simp [addEqMul_92]⟩
  one_mem' := ⟨0, by simp [xIdentity_84]⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, by simp [eqInvOfMulEqOneLeftNegAddCancelEq]⟩

private theorem subgroupIff_10 {G : AddSubgroup H} {σ : E ≃ₐ[AlgebraicClosureCarrier] E} :
    σ ∈ subgroupInProof_80 Θ G ↔ ∃ a ∈ G, Θ.t a = σ := by
  show (∃ a : G, Θ.t a = σ) ↔ _
  exact ⟨fun ⟨a, h⟩ => ⟨a, a.2, h⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩

private def subgroupInProof_103 (G : AddSubgroup H) : G ≃ subgroupInProof_80 Θ G :=
  Equiv.ofBijective (fun a => ⟨Θ.t a, (subgroupIff_10 Θ).mpr ⟨a, a.2, rfl⟩⟩)
    ⟨fun a b h => Subtype.ext (injectiveInProof_97 Θ (congrArg Subtype.val h)), fun ⟨σ, hσ⟩ => by
      obtain ⟨a, ha, rfl⟩ := (subgroupIff_10 Θ).mp hσ
      exact ⟨⟨a, ha⟩, rfl⟩⟩

private theorem fixedPointsIff {G : AddSubgroup H} {x : E} :
    x ∈ FixedPoints.subfield (subgroupInProof_80 Θ G) E ↔ ∀ a ∈ G, Θ.t a x = x := by
  change x ∈ MulAction.fixedPoints (subgroupInProof_80 Θ G) E ↔ _
  simp only [MulAction.mem_fixedPoints, Subtype.forall, Subgroup.mk_smul, AlgEquiv.smul_def]
  constructor
  · intro h a ha
    exact h _ ((subgroupIff_10 Θ).mpr ⟨a, ha, rfl⟩)
  · intro h σ hσ
    obtain ⟨a, ha, rfl⟩ := (subgroupIff_10 Θ).mp hσ
    exact h a ha

private theorem finrankEqCard_8 [Finite H] (G : AddSubgroup H) :
    finrank (FixedPoints.subfield (subgroupInProof_80 Θ G) E) E = Nat.card G := by
  have : Finite (subgroupInProof_80 Θ G) := Finite.of_equiv G (subgroupInProof_103 Θ G)
  have := Fintype.ofFinite (subgroupInProof_80 Θ G)
  rw [FixedPoints.finrank_eq_card, ← Nat.card_eq_fintype_card,
    Nat.card_congr (subgroupInProof_103 Θ G).symm]

private theorem finrankEqCard_13 [Finite H] {G : AddSubgroup H} {F : Type} [Field F] [Algebra F E]
    (j : F →+* E) (hjE : algebraMap F E = j) (hj : ∀ x, x ∈ Set.range j ↔ ∀ a ∈ G, Θ.t a x = x) :
    finrank F E = Nat.card G := by
  have hmem : ∀ x, j x ∈ FixedPoints.subfield (subgroupInProof_80 Θ G) E := fun x =>
    (fixedPointsIff Θ).mpr ((hj (j x)).mp ⟨x, rfl⟩)
  let i : F ≃+* FixedPoints.subfield (subgroupInProof_80 Θ G) E :=
    RingEquiv.ofBijective (j.codRestrict _ hmem) ⟨fun x y h => j.injective (congrArg Subtype.val h),
      fun ⟨y, hy⟩ => by
        obtain ⟨x, rfl⟩ := (hj y).mpr ((fixedPointsIff Θ).mp hy)
        exact ⟨x, rfl⟩⟩
  rw [Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl E) (RingHom.ext fun x => by
      rw [RingHom.comp_apply, RingHom.comp_apply, hjE]; rfl),
    finrankEqCard_8]

end IntermediateFieldRangeCondition

open IntermediateFieldRangeCondition in
public theorem unfoldIntermediateField_3 : ArithmeticAbelianHeightsCondition_376 := by
  unfold ArithmeticAbelianHeightsCondition_376 IntermediateFieldRangeCondition RelIndexCondition_8
  intro E H _ _ _ _ Θ
  refine ⟨fun G => ⟨IntermediateField.fixedField (subgroupInProof_80 Θ G), fun x => ?_⟩, ?_⟩
  · constructor
    · rintro ⟨y, rfl⟩ a ha
      have hy := y.2
      rw [IntermediateField.mem_fixedField_iff] at hy
      exact hy _ ((subgroupIff_10 Θ).mpr ⟨a, ha, rfl⟩)
    · intro h
      refine ⟨⟨x, ?_⟩, rfl⟩
      rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      obtain ⟨a, ha, rfl⟩ := (subgroupIff_10 Θ).mp hσ
      exact h a ha
  · intro F' F _ _ _ _ _ _ G G' j j' hGG' hj hj' hcomp
    letI : Algebra F E := j.toRingHom.toAlgebra
    letI : Algebra F' E := j'.toRingHom.toAlgebra
    haveI : IsScalarTower F' F E := IsScalarTower.of_algebraMap_eq fun x => (hcomp x).symm
    have hF : finrank F E = Nat.card G := finrankEqCard_13 Θ j.toRingHom rfl hj
    have hF' : finrank F' E = Nat.card G' := finrankEqCard_13 Θ j'.toRingHom rfl hj'
    have htower := Module.finrank_mul_finrank F' F E
    have hidx : Nat.card G * G.relIndex G' = Nat.card G' := by
      simpa [AddSubgroup.relIndex_bot_left] using
        AddSubgroup.relIndex_mul_relIndex ⊥ G G' bot_le hGG'
    have hpos : 0 < Nat.card G := Nat.card_pos
    have injectivePos_2 : 0 < Nat.card G' := Nat.card_pos
    have hrank : finrank F' F = G.relIndex G' := by
      rw [hF, hF', ← hidx, mul_comm (Nat.card G)] at htower
      exact Nat.eq_of_mul_eq_mul_right hpos htower
    have hRelIndexIdentity_2 : 0 < G.relIndex G' :=
      Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hidx; omega
    refine ⟨Module.finite_of_finrank_pos (hrank ▸ hRelIndexIdentity_2), hrank, fun a ha => ?_⟩
    have hinj : Function.Injective j := j.toRingHom.injective
    have hpres : ∀ (c : H) (x : F), ∃ z, j z = Θ.t c (j x) := fun c x => (hj _).mpr fun b hb => by
      rw [← Θ.addGt_5, add_comm, Θ.addGt_5, (hj (j x)).mp ⟨x, rfl⟩ b hb]
    choose s hs using hpres a
    let φ : F →ₐ[F'] F :=
      { toFun := s
        map_one' := hinj (show j (s 1) = j 1 by simp [hs])
        map_mul' := fun x y => hinj (show j (s (x * y)) = j (s x * s y) by simp [hs])
        map_zero' := hinj (show j (s 0) = j 0 by simp [hs])
        map_add' := fun x y => hinj (show j (s (x + y)) = j (s x + s y) by simp [hs])
        commutes' := fun c => hinj (show j (s (algebraMap F' F c)) = j (algebraMap F' F c) by
          rw [hs, hcomp, (hj' (j' c)).mp ⟨c, rfl⟩ a ha]) }
    have hbij : Function.Bijective φ := ⟨φ.toRingHom.injective, fun y => by
      obtain ⟨z, hz⟩ := hpres (-a) y
      refine ⟨z, hinj ?_⟩
      show j (s z) = j y
      rw [hs, hz, ← Θ.addGt_5, add_neg_cancel, xIdentity_84, AlgEquiv.one_apply]⟩
    exact ⟨AlgEquiv.ofBijective φ hbij, fun x => hs x⟩

end Arithmetic.AbelianHeights.Dual

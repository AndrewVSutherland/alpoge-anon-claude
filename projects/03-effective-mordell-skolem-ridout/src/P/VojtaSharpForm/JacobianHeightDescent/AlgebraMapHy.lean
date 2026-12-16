module

public import P.VojtaSharpForm.JacobianHeightDescent.OpenImmersionRestriction2

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm

open IsLocalRing

private theorem powEqA_3 {K : Type*} [Field K] [IsAlgClosed K] (a : Kˣ) {n : ℤ}
    (hn : n ≠ 0) : ∃ b : Kˣ, b ^ n = a := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a : K) (Int.natAbs_pos.mpr hn)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact a.ne_zero (by rw [← hc, zero_pow (Int.natAbs_pos.mpr hn).ne'])
  have hu : Units.mk0 c hc0 ^ n.natAbs = a := Units.ext (by simp [hc])
  rcases Int.natAbs_eq n with h | h
  · exact ⟨Units.mk0 c hc0, by rw [h, zpow_natCast, hu]⟩
  · exact ⟨(Units.mk0 c hc0)⁻¹, by rw [h, zpow_neg, inv_zpow, inv_inv, zpow_natCast, hu]⟩

@[instance_reducible]
private noncomputable def divisibleByAdditive (K : Type*) [Field K] [IsAlgClosed K] :
    DivisibleBy (Additive Kˣ) ℤ :=
  divisibleByOfSMulRightSurj _ _ fun hn a => by
    obtain ⟨b, hb⟩ := powEqA_3 (Additive.toMul a) hn
    exact ⟨Additive.ofMul b, by simp only; rw [← ofMul_zpow, hb, ofMul_toMul]⟩

variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω)

private abbrev AlgebraicClosureResidueFieldCarrier : Type := AlgebraicClosure (ResidueField O)

private def algebraMapResidueField_2 : O →+* AlgebraicClosureResidueFieldCarrier O :=
  (algebraMap (ResidueField O) (AlgebraicClosureResidueFieldCarrier O)).comp (residue O)

private def unitsSubtype : Oˣ →* Ωˣ := Units.map O.subtype.toMonoidHom

private theorem unitsSubtypeEqUnits :
    ∃ s : Ωˣ →* (AlgebraicClosureResidueFieldCarrier O)ˣ, ∀ x : Oˣ,
      s (unitsSubtype O x) = Units.map (algebraMapResidueField_2 O).toMonoidHom x := by
  have := divisibleByAdditive (AlgebraicClosureResidueFieldCarrier O)
  have hinj : Function.Injective (MonoidHom.toAdditive (unitsSubtype O)) := by
    intro x y h
    have h' : (((unitsSubtype O (Additive.toMul x) : Ωˣ) : Ω)) =
        ((unitsSubtype O (Additive.toMul y) : Ωˣ) : Ω) :=
      congrArg (fun z : Additive Ωˣ => ((Additive.toMul z : Ωˣ) : Ω)) h
    exact Additive.toMul.injective (Units.ext (Subtype.ext h'))
  have hBaerIdentity := Module.Baer.of_divisible (Additive (AlgebraicClosureResidueFieldCarrier O)ˣ)
  obtain ⟨s, hs⟩ := hBaerIdentity.extension_property_addMonoidHom _ hinj
    (MonoidHom.toAdditive (Units.map (algebraMapResidueField_2 O).toMonoidHom))
  exact ⟨MonoidHom.toAdditive.symm s, fun x => DFunLike.congr_fun hs (Additive.ofMul x)⟩

private abbrev MonoidAlgebraValueGroupCarrier : Type := MonoidAlgebra (AlgebraicClosureResidueFieldCarrier O) O.ValueGroupˣ

private def valueGroupInProof_5 : Ωˣ →* O.ValueGroupˣ :=
  Units.map O.valuation.toMonoidWithZeroHom.toMonoidHom

private def toFunMonoidAlgebra (s : Ωˣ →* (AlgebraicClosureResidueFieldCarrier O)ˣ) : Ωˣ →* MonoidAlgebraValueGroupCarrier O where
  toFun x := MonoidAlgebra.single (valueGroupInProof_5 O x) (s x : AlgebraicClosureResidueFieldCarrier O)
  map_one' := by simp [MonoidAlgebra.one_def]
  map_mul' x y := by simp [MonoidAlgebra.single_mul_single]

open scoped Classical in
private def toFunUnits (s : Ωˣ →* (AlgebraicClosureResidueFieldCarrier O)ˣ) : Ω →*₀ MonoidAlgebraValueGroupCarrier O where
  toFun y := if h : y = 0 then 0 else toFunMonoidAlgebra O s (Units.mk0 y h)
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [mul_ne_zero hx hy, hx, hy, dite_false, ← map_mul]
    exact congrArg _ (Units.ext rfl)

private theorem unitsIdentity_8 (s : Ωˣ →* (AlgebraicClosureResidueFieldCarrier O)ˣ) {u : Ω} (hu : u ≠ 0) :
    toFunUnits O s u = toFunMonoidAlgebra O s (Units.mk0 u hu) := by
  simp [toFunUnits, hu]

private theorem unitsSubtypeEqU {u : Ωˣ} (hu : O.valuation (u : Ω) = 1) :
    ∃ x : Oˣ, unitsSubtype O x = u :=
  ⟨O.unitGroupMulEquiv ⟨u, hu⟩, Units.ext rfl⟩

private theorem valuationIff_85 (x : Oˣ) :
    algebraMapResidueField_2 O (x : O) = 1 ↔ O.valuation (((x : O) : Ω) - 1) < 1 := by
  have key : algebraMapResidueField_2 O (x : O) = 1 ↔ residue O (x : O) = 1 := by
    rw [algebraMapResidueField_2, RingHom.comp_apply, ← map_one (algebraMap (ResidueField O) _)]
    exact (algebraMap (ResidueField O) (AlgebraicClosureResidueFieldCarrier O)).injective.eq_iff
  rw [key, ← sub_eq_zero, ← map_one (residue O), ← map_sub, residue_eq_zero_iff,
    O.valuation_lt_one_iff]
  simp

private theorem valuationIff_81 (s : Ωˣ →* (AlgebraicClosureResidueFieldCarrier O)ˣ)
    (hs : ∀ x : Oˣ, s (unitsSubtype O x) = Units.map (algebraMapResidueField_2 O).toMonoidHom x)
    (u : Ωˣ) : toFunMonoidAlgebra O s u = 1 ↔ O.valuation ((u : Ω) - 1) < 1 := by
  have hvalImpl : valueGroupInProof_5 O u = 1 ↔ O.valuation (u : Ω) = 1 := by
    rw [Units.ext_iff]
    rfl
  change MonoidAlgebra.single _ _ = MonoidAlgebra.single 1 1 ↔ _
  rw [MonoidAlgebra.single_inj]
  simp only [one_ne_zero, and_false, or_false]
  constructor
  · rintro ⟨hvImpl, hsuImpl⟩
    obtain ⟨x, rfl⟩ := unitsSubtypeEqU O (hvalImpl.mp hvImpl)
    rw [hs, Units.coe_map] at hsuImpl
    exact (valuationIff_85 O x).mp hsuImpl
  · intro h
    have hvImpl : O.valuation (u : Ω) = 1 := by
      have := O.valuation.map_add_eq_of_lt_right (x := (u : Ω) - 1) (y := 1)
        (by rwa [map_one])
      rwa [sub_add_cancel, map_one] at this
    refine ⟨hvalImpl.mpr hvImpl, ?_⟩
    obtain ⟨x, rfl⟩ := unitsSubtypeEqU O hvImpl
    rw [hs, Units.coe_map]
    exact (valuationIff_85 O x).mpr h

theorem algebraMapHy : CharZeroDerivationCondition_5 := by
  intro Ω _ _ O
  obtain ⟨s, hs⟩ := unitsSubtypeEqUnits O
  refine ⟨MonoidAlgebraValueGroupCarrier O, inferInstance, inferInstance,
    (algebraMap (AlgebraicClosureResidueFieldCarrier O) (MonoidAlgebraValueGroupCarrier O)).comp (algebraMapResidueField_2 O),
    toFunUnits O s, fun y => ?_, fun y y' hy' => ?_⟩
  · simp only [RingHom.comp_apply, MonoidAlgebra.coe_algebraMap, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, MonoidAlgebra.single_eq_zero, algebraMapResidueField_2]
    rw [map_eq_zero_iff _ (algebraMap (ResidueField O) (AlgebraicClosureResidueFieldCarrier O)).injective,
      residue_eq_zero_iff, O.valuation_lt_one_iff]
  · have hχ : ∀ u : Ω, toFunUnits O s u = 1 ↔ O.valuation (u - 1) < 1 := by
      intro u
      by_cases hu : u = 0
      · subst hu
        simp [toFunUnits]
      · rw [unitsIdentity_8 O s hu]
        exact valuationIff_81 O s hs (Units.mk0 u hu)
    have hNeInProof : toFunUnits O s y' ≠ 0 := by
      rw [unitsIdentity_8 O s hy']
      exact MonoidAlgebra.single_eq_zero.not.mpr (Units.ne_zero _)
    have hy : toFunUnits O s y = toFunUnits O s (y / y') * toFunUnits O s y' := by
      rw [← map_mul, div_mul_cancel₀ y hy']
    rw [hy, ← hχ]
    exact ⟨fun h => mul_right_cancel₀ hNeInProof (h.trans (one_mul _).symm),
      fun h => by rw [h, one_mul]⟩

end Arithmetic.V.SharpForm

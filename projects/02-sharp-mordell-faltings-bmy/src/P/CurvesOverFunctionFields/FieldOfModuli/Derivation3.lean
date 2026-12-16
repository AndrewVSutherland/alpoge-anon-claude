import P.CurvesOverFunctionFields.FieldOfModuli.TrdegFrame
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli.PowerSeriesConstantCoeffTheory

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]

noncomputable def derivationInProof_69 (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (ha : RedAlgebraMapMapAlgebraMapOnFunData d a) : Derivation Ω F F :=
  Derivation.mk'
    { toFun := fun f => X.D (a f) - a (X.D f)
      map_add' := fun f g => by simp only [map_add]; ring
      map_smul' := fun c f => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
        simp only [Derivation.leibniz, smul_eq_mul, map_add, ha c, Derivation.map_algebraMap,
          mul_zero, add_zero]
        ring }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, smul_eq_mul, map_add]
      ring

theorem addIdentity_1027 (hL : CardInjectiveSupportMonomialPrimes) (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (ha : RedAlgebraMapMapAlgebraMapOnFunData d a) (f : F) : X.D (a f) = a (X.D f) + X.D (a X.x) * X.D f := by
  have h := hL.derivationCondition Ω F X.D (derivationInProof_69 X ha) X.x X.hD
  have hf := congrArg (fun δ : Derivation Ω F F => δ f) h
  simp only [Derivation.smul_apply, smul_eq_mul] at hf
  change X.D (a f) - a (X.D f) = (X.D (a X.x) - a (X.D X.x)) * X.D f at hf
  rw [X.hD, Derivation.map_one_eq_zero, sub_zero] at hf
  linear_combination hf

theorem addMembership_11 (hL : CardInjectiveSupportMonomialPrimes) (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (ha : RedAlgebraMapMapAlgebraMapOnFunData d a) (hflatImpl : ∀ P : PlaceImpl Ω F, P.oneLeFinrank 0 (a P.aevalIff_4)) {q : F} (hq : q ∈ X.R 3 0) :
    a q + 3 * q * X.D (a X.x) ∈ X.R 3 0 := by
  have hM := hL.unfoldVAdd
  unfold Frame.R at hq ⊢
  rw [hL.placeCondition] at hq ⊢
  intro P
  have hqPImpl := hq P
  simp only [Finsupp.smul_apply, add_zero, smul_eq_mul] at hqPImpl ⊢
  have hz : P.valuationIdentity P.aevalIff_4 = 1 := P.evalIdentity_6 hL.ratFunc_3
  obtain ⟨hw, hK⟩ := X.valuationIdentityDistinct hL.ratFunc hL.frameCondition hL.derivationCondition hL.ratFunc_9 P hz
  have hDl := addIdentity_1027 hL X ha P.aevalIff_4
  have hHouseEqBy : a P.aevalIff_4 ∈ P.R := (hL.placeCondition_2 Ω F P _).mpr (hflatImpl P)
  rw [hK] at hqPImpl ⊢
  set z := P.aevalIff_4
  set w := X.D z
  have listHeightLog : q / w ^ 3 ∈ P.R := by
    rw [hL.placeCondition_2]
    rcases hqPImpl with h0 | h0
    · left; rw [h0, zero_div]
    · by_cases hq0Impl : q = 0
      · left; rw [hq0Impl, zero_div]
      · right
        rw [P.valuationIdentityIdentity_2 hM hq0Impl (pow_ne_zero 3 hw), P.orderIdentity_3 hM hw]
        push_cast
        linarith
  set h := q / w ^ 3 with hh
  have coeffInProof_59 : q = w ^ 3 * h := by rw [hh]; field_simp
  have edgeInProof_6 := ((hL.ratFunc_11 Ω F P z a d hz ha).1).mpr hHouseEqBy
  let e : Derivation ℤ F F := w⁻¹ • X.D.restrictScalars ℤ
  have he : ∀ f, e f = w⁻¹ * X.D f := fun f => rfl
  have he0 : ∀ c : Ω, e (algebraMap Ω F c) = algebraMap Ω F ((0 : Derivation ℤ Ω Ω) c) := by
    intro c
    rw [he, Derivation.map_algebraMap, mul_zero, Derivation.zero_apply, map_zero]
  have hRatFuncIdentity_5 := ((hL.ratFunc_11 Ω F P z e 0 hz he0).1).mpr
    (by rw [he, inv_mul_cancel₀ hw]; exact P.R.one_mem)
  have hbrImpl : a h + 3 * h * e (a z) ∈ P.R := by
    refine add_mem (edgeInProof_6 h listHeightLog) (mul_mem (mul_mem ?_ listHeightLog) (hRatFuncIdentity_5 _ hHouseEqBy))
    rw [show (3 : F) = 1 + 1 + 1 by norm_num]
    exact add_mem (add_mem P.R.one_mem P.R.one_mem) P.R.one_mem
  have heq : a q + 3 * q * X.D (a X.x) = w ^ 3 * (a h + 3 * h * e (a z)) := by
    rw [he, hDl, coeffInProof_59, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    field_simp
    ring
  rw [heq, show -(3 * -P.valuationIdentity w) = 3 * P.valuationIdentity w + 0 by ring]
  refine P.algebraMapInProof_3 hM ?_ ((hL.placeCondition_2 Ω F P _).mp hbrImpl)
  right
  rw [P.orderIdentity_3 hM hw]
  push_cast
  rfl

end Arithmetic.FunctionFieldCurves.FieldOfModuli.PowerSeriesConstantCoeffTheory

import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

omit [IrreducibleSubmoduleCondition k F] in
private theorem liftKaehlerDifferentialEqMul (Φ : Frame k F) (q s : F) :
    Φ.D.liftKaehlerDifferential (q • KaehlerDifferential.D k F s) = q * Φ.D s := by
  rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]

private theorem injectiveLiftKaehlerDifferential (hO : DerivationCondition_4) (Φ : Frame k F) :
    Function.Injective Φ.D.liftKaehlerDifferential := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ω hω
  rw [← Module.forall_dual_apply_eq_zero_iff F ω]
  intro ψ
  have hD := hO k F Φ.D (ψ.compDer (KaehlerDifferential.D k F)) Φ.x Φ.hD
  have hψ : ψ = (ψ.compDer (KaehlerDifferential.D k F) Φ.x) • Φ.D.liftKaehlerDifferential := by
    apply LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation k F)
    intro s
    have hs := congrArg (fun d : Derivation k F F => d s) hD
    simp only [Derivation.smul_apply, smul_eq_mul] at hs
    rw [LinearMap.smul_apply, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, ← hs]
    rfl
  rw [hψ, LinearMap.smul_apply, hω, smul_zero]

private theorem derivationRestrictScalarsMem (hE : FrameCondition_3) (hO : DerivationCondition_4) (hX : PlaceDerivationCondition)
    (hC : PlaceValuationIdentityCondition_3) (Φ : Frame k F) (P : PlaceImpl k F) {z : F} (hz : P.valuationIdentity z = 1) {s : F}
    (hs : s ∈ P.R) : Φ.D s / Φ.D z ∈ P.R := by
  have hDz := Φ.valueNeZero_19 hC hE hO P hz
  let a : Derivation ℤ F F := ((Φ.D z)⁻¹ • Φ.D).restrictScalars ℤ
  have ha : ∀ f, a f = Φ.D f / Φ.D z := fun f => by
    simp [a, div_eq_inv_mul]
  have hb : ∀ c : k, a (algebraMap k F c) = algebraMap k F ((0 : Derivation ℤ k k) c) := by
    intro c
    simp [ha]
  have h1 := (hX k F P z a 0 hz hb).1.mpr (by rw [ha, div_self hDz]; exact P.R.one_mem)
  simpa [ha] using h1 s hs

private theorem algebraicIndependentIffIsAlgebraic (hE : FrameCondition_3) (hO : DerivationCondition_4) (hX : PlaceDerivationCondition)
    (hC : PlaceValuationIdentityCondition_3) (hR : PlaceCondition_3) (Φ : Frame k F) (P : PlaceImpl k F) {z : F} (hz : P.valuationIdentity z = 1)
    (ω : Ω[F⁄k]) :
    ω ∈ AddSubmonoid.closure {η | ∃ r ∈ P.R, ∃ s ∈ P.R, η = r • KaehlerDifferential.D k F s} ↔
      Φ.D.liftKaehlerDifferential ω / Φ.D z ∈ P.R := by
  have hDz := Φ.valueNeZero_19 hC hE hO P hz
  constructor
  · intro h
    induction h using AddSubmonoid.closure_induction with
    | mem η hη =>
      obtain ⟨r, hr, s, hs, rfl⟩ := hη
      rw [liftKaehlerDifferentialEqMul, mul_div_assoc]
      exact P.R.mul_mem _ _ hr (derivationRestrictScalarsMem hE hO hX hC Φ P hz hs)
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add, add_div]
      exact P.R.add_mem _ _ ha hb
  · intro h
    apply AddSubmonoid.subset_closure
    refine ⟨_, h, z, (hR k F P z).mpr (Or.inr (by omega)), ?_⟩
    apply injectiveLiftKaehlerDifferential hO Φ
    rw [liftKaehlerDifferentialEqMul, div_mul_cancel₀ _ hDz]

private theorem iffNegNegPlace (hE : FrameCondition_3) (hO : DerivationCondition_4) (hK : FramePlaceCondition_2) (hM : PlaceValuationIdentityCondition_2)
    (hC : PlaceValuationIdentityCondition_3) (hR : PlaceCondition_3) (Φ : Frame k F) (P : PlaceImpl k F) {z : F} (hz : P.valuationIdentity z = 1)
    (f : F) : P.oneLeFinrank (-(Φ.K P)) f ↔ f / Φ.D z ∈ P.R := by
  have hDz := Φ.valueNeZero_19 hC hE hO P hz
  rw [hK k F Φ P z hz, neg_neg, hR k F P]
  by_cases hf : f = 0
  · simp [hf, PlaceImpl.oneLeFinrank]
  · rw [P.valuationIdentityIff hf, P.valuationIdentityIff (div_ne_zero hf hDz), P.valuationIdentityIdentity_2 hM hf hDz]
    omega

private theorem liftKaehlerDifferentialIdentity (hE : FrameCondition_3) (hO : DerivationCondition_4) (hK : FramePlaceCondition_2) (hX : PlaceDerivationCondition)
    (hM : PlaceValuationIdentityCondition_2) (hC : PlaceValuationIdentityCondition_3) (hR : PlaceCondition_3) (hP : PlaceValuationIdentityCondition_5) (Φ : Frame k F) :
    (submoduleInProof_239 k F).map (Φ.D.liftKaehlerDifferential.restrictScalars k) = pImpl k Φ.K := by
  unfold submoduleInProof_239 pImpl
  rw [Submodule.map_span]
  congr 1
  ext f
  simp only [Set.mem_image, Set.mem_ofPred_eq, LinearMap.coe_restrictScalars]
  constructor
  · rintro ⟨ω, hω, rfl⟩ P
    have hz := P.evalIdentity_6 hP
    rw [iffNegNegPlace hE hO hK hM hC hR Φ P hz]
    exact (algebraicIndependentIffIsAlgebraic hE hO hX hC hR Φ P hz ω).mp (hω P)
  · intro hf
    refine ⟨f • KaehlerDifferential.D k F Φ.x, fun P => ?_, ?_⟩
    · have hz := P.evalIdentity_6 hP
      rw [algebraicIndependentIffIsAlgebraic hE hO hX hC hR Φ P hz, liftKaehlerDifferentialEqMul, Φ.hD, mul_one,
        ← iffNegNegPlace hE hO hK hM hC hR Φ P hz]
      exact hf P
    · rw [liftKaehlerDifferentialEqMul, Φ.hD, mul_one]

theorem linearEquivFinrankEq : FrameConditionDerivationCondition_3 := by
  intro hE hO hK _ _ hX hM _ hC hR hP k F _ _ _ _ Φ
  rw [← liftKaehlerDifferentialIdentity hE hO hK hX hM hC hR hP Φ]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (Φ.D.liftKaehlerDifferential.restrictScalars k)
    (injectiveLiftKaehlerDifferential hO Φ) (submoduleInProof_239 k F)))

end Arithmetic.FunctionFieldCurves

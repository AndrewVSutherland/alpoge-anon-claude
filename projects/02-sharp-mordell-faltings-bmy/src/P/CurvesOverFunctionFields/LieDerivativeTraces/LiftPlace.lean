import P.CurvesOverFunctionFields.LieDerivativeTraces.ArithmeticConditionCondition

noncomputable section

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open Module
open scoped Classical

namespace DualAnnihilatorBotDualTheory

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

theorem valuationIdentityIdentity_100 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (P : PlaceImpl k F) {p u : F} (hp : P.valuationIdentity p = 1)
    (hp0 : p ≠ 0) (h : P.oneLeFinrank 0 (u - p⁻¹)) : P.valuationIdentity u = -1 := by
  have hinv : P.valuationIdentity p⁻¹ = -1 := by rw [P.orderIdentity hM hp0, hp]
  have hi0Impl : p⁻¹ ≠ 0 := inv_ne_zero hp0
  have hu : u ≠ 0 := by
    rintro rfl
    rw [zero_sub] at h
    rcases h with h | h
    · exact hi0Impl (neg_eq_zero.mp h)
    · rw [P.valuationIdentityIdentity_6 hM, hinv] at h
      omega
  have h1 : P.oneLeFinrank (-1) u := by
    have := hA k F P (-1) _ _ (P.leTransInProof (by norm_num) h) (Or.inr hinv.ge : P.oneLeFinrank (-1) p⁻¹)
    rwa [sub_add_cancel] at this
  have h2 : ¬ P.oneLeFinrank 0 u := by
    intro hu0
    have := P.subEqAddNeg hM hA hu0 h
    rw [sub_sub_cancel] at this
    rcases this with h | h
    · exact hi0Impl h
    · omega
  rcases h1 with h1 | h1
  · exact absurd h1 hu
  · have : ¬ 0 ≤ P.valuationIdentity u := fun h' => h2 (Or.inr h')
    omega

end DualAnnihilatorBotDualTheory

theorem liftPlace : DerivationConditionEndCondition_2 := by
  intro hL hC hA hS hK hD hM Ω F _ _ _ _ X
  obtain ⟨lift, -, -, -⟩ := hA Ω F X
  obtain ⟨θ, hθ⟩ := hK Ω F X
  refine ⟨lift, θ, hθ, fun d => ?_, fun hV y => ?_, ?_⟩
  · obtain ⟨a, ha, -⟩ := (lift d 0).exists
    constructor
    · intro h0
      by_cases hP : Nonempty (PlaceImpl Ω F)
      · obtain ⟨y⟩ := hP
        obtain ⟨a', ha', hy, hreg⟩ := hD Ω F X d a y 0 ha fun q hq => by
          rw [zero_mul]
          exact (hθ d a ha ⟨q, hq⟩).trans (by rw [h0]; rfl)
        refine ⟨a', ha', fun P => ?_⟩
        by_cases hAlgebraicNumbersDivisibility : P = y
        · subst hAlgebraicNumbersDivisibility
          simpa using hy
        · exact hreg P hAlgebraicNumbersDivisibility
      · exact ⟨a, ha, fun P => (hP ⟨P⟩).elim⟩
    · rintro ⟨a', ha', hreg⟩
      refine LinearMap.ext fun q => ?_
      rw [← hθ d a' ha' q, hS Ω F X d a' ∅ (fun P => P.aevalIff_4) 0 ha' ⟨by simp, fun P _ => hreg P⟩ q q.2]
      simp
  · have hz := y.evalIdentity_6 hL.ratFunc_3
    obtain ⟨haddImpl, hsmulImpl, -⟩ := hC Ω F X y y.aevalIff_4 hz
    let φ : X.R 2 0 →ₗ[Ω] Ω :=
      { toFun := fun q => prodGt X 2 y.aevalIff_4 y 0 q
        map_add' := fun q q' => by
          simp only [prodGt, Submodule.coe_add, add_div]
          exact haddImpl 0 _ _
        map_smul' := fun c q => by
          simp only [prodGt, Submodule.coe_smul, smul_div_assoc, RingHom.id_apply, smul_eq_mul]
          exact hsmulImpl 0 c _ }
    have : FiniteDimensional Ω (X.R 2 0) := hL.ratFunc_5 Ω F _
    have hcoImpl : (LinearMap.range θ).dualCoannihilator = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun v hvImpl => Subtype.ext ?_
      rw [Submodule.mem_dualCoannihilator] at hvImpl
      exact hV v.1 v.2 fun d a ha => (hθ d a ha v).trans (hvImpl (θ d) ⟨d, rfl⟩)
    have htop : LinearMap.range θ = ⊤ := by
      have := Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range θ)
      rwa [hcoImpl, Submodule.dualAnnihilator_bot, eq_comm] at this
    obtain ⟨d, hd⟩ : φ ∈ LinearMap.range θ := htop ▸ Submodule.mem_top
    obtain ⟨a, ha, -⟩ := (lift d 0).exists
    obtain ⟨a', ha', hy, hreg⟩ := hD Ω F X d a y 1 ha fun q hq => by
      rw [one_mul]
      exact (hθ d a ha ⟨q, hq⟩).trans (by rw [hd]; rfl)
    refine ⟨d, a', ha', DualAnnihilatorBotDualTheory.valuationIdentityIdentity_100 hL.unfoldVAdd hL.addValuationWithTop y hz (y.aevalIffNeZero hL.ratFunc_3) ?_,
      hreg⟩
    simpa using hy
  · intro j σ hj d d' hd q q' hq'
    obtain ⟨a, ha, -⟩ := (lift d 0).exists
    obtain ⟨a', ha', mulIdentity_8⟩ := hM Ω F X ⟨j, σ, hj⟩ d d' a hd ha
    rw [← hθ d' a' ha' q', ← hθ d a ha q, hq']
    exact mulIdentity_8 q.1 q.2 (hq' ▸ q'.2)

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces

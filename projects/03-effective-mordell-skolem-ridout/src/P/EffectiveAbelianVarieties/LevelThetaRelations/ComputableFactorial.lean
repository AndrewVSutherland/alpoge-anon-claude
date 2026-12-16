import P.EffectiveAbelianVarieties.QExpansionSystems.IsIntegralGtPow
import P.EffectiveAbelianVarieties.QExpansionSystems.EvalEqZero2
import P.EffectiveAbelianVarieties.LevelThetaRelations.PowGt
import P.EffectiveAbelianVarieties.LevelThetaRelations.MvPowerSeriesIdentity
import P.EffectiveAbelianVarieties.LevelThetaRelations.ValueIdentity
import P.EffectiveAbelianVarieties.RiemannForms.ComputablePredComputable

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Arithmetic.AbelianHeights MvPolynomial QExpansionSystems

private theorem mNeZero {g M : ℕ} (h : factorialInProof g ≤ M) : M ≠ 0 :=
  (lt_of_lt_of_le (by unfold factorialInProof; positivity) h).ne'

private theorem aevalEqMvPowerSeries_2 {K L σ ι : Type} [CommRing K] [CommRing L] (i : K →+* L)
    (a : ι → MvPowerSeries σ K) (H : MvPolynomial ι K) :
    aeval (fun c => MvPowerSeries.map i (a c)) (MvPolynomial.map i H) = MvPowerSeries.map i (aeval a H) := by
  induction H using MvPolynomial.induction_on with
  | C x => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p c hp => simp only [map_mul, hp, map_X, aeval_X]

theorem addCommMulNeZero : FactorialSiegelCondition := by
  intro g M hL h₄ p
  refine ⟨fun hp => ⟨?_, fun G _ h => h p hp⟩, fun ⟨⟨χ, hχ, h₀⟩, h⟩ => ?_⟩
  · obtain ⟨τ, hτ, c, c₀, rfl⟩ := hp
    obtain ⟨χ, hχ, h₀⟩ := intermediateFieldNeZero addCommInProof neIffEvenTwo (mNeZero hL) h₄ hτ
    refine ⟨χ, hχ, fun b => mul_ne_zero c₀ ?_⟩
    rw [mulIdentity_20 hτ.1]
    exact mul_ne_zero (SpanBoundArithmeticActionCondition.valueNeZero _) (h₀ b)
  · obtain ⟨S, _, X, o, -, -, cone, imm, proper, -⟩ := valueIdentity_16 hL h₄
    rw [← cone] at h ⊢
    exact X.isIntegralGtPow_2 imm (proper χ hχ) h₀ h

theorem domCone : FactorialMvPolynomialCondition_2 := by
  intro g M hL h₄ k G hG
  obtain ⟨S, _, X, o, dom, ne, cone, -, -, value, lin⟩ := valueIdentity_16 hL h₄
  rw [← cone]
  refine X.mvPowerSeriesEqZero_2 ne (o := o) (fun b => ?_)
    (fun s b => (lin s b).imp fun _ => Exists.imp fun _ h ξ _ => h ξ) hG
  simp only [dom, value]
  exact powGt_8 (mNeZero hL) b

theorem neZeroPowNeZero_6 : FactorialIsPrimitiveRootCondition := by
  rintro g M hL h₄ K _ i s ⟨ζ, hζ⟩
  have hM := mNeZero hL
  have := NeZero.mk (pow_ne_zero 2 hM)
  have prim := isPrimitiveRoot_4 hM
  obtain ⟨n, -, hn⟩ := (hζ.map_of_injective i.injective).eq_pow_of_pow_eq_one prim.pow_eq_one
  rw [← map_pow] at hn
  obtain ⟨σ, ε, hε, relBound_6, twist⟩ := mvPowerSeriesIdentity_23 hM h₄ prim
    (((hn ▸ prim).of_map_of_injective i.injective).map_of_injective s.injective)
  have ε₀ : ∀ c, ε c ≠ 0 := fun c e => by simpa [e, hM] using hε c
  refine ⟨σ, ε, hε, fun y hy => ⟨fun c => (ε (σ.symm c))⁻¹ * s (y (σ.symm c)), ?_, fun c => by simp [ε₀]⟩⟩
  obtain ⟨⟨χ, hχ, h₀⟩, -⟩ := (addCommMulNeZero g M hL h₄ _).1 hy
  refine (addCommMulNeZero g M hL h₄ _).2 ⟨⟨σ ∘ χ, relBound_6 χ hχ, fun c => by simpa [ε₀] using h₀ c⟩, fun G hG h => ?_⟩
  have hom : (aeval (fun c => (C (ε (σ.symm c))⁻¹ * X (σ.symm c) : MvPolynomial _ ℂ)) G).IsHomogeneous
      (systemInProof (factorialInProof_29 g M)) := by
    simpa using hG.aeval _ fun c => isHomogeneous_C_mul_X (ε (σ.symm c))⁻¹ (σ.symm c)
  have key := evalEqZero_66 s (a := mvPowerSeries_10 M (ζ ^ n)) (y := y)
    (n := factorialInProof_29 g M ^ 3 * systemInProof (factorialInProof_29 g M)) (fun H hH hd => ?_) hom fun d hd => ?_
  · rw [← key, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval, RingHom.coe_coe, RingHom.coe_coe, ← AlgHom.comp_apply,
      comp_aeval]
    simp
  · have e := (domCone g M hL h₄ _ _ (hH.map i)).2 (fun d h' => by
      rw [← hn, ← funext (mvPowerSeriesIdentity_14 i _), aevalEqMvPowerSeries_2, MvPowerSeries.coeff_map, hd d h', map_zero]) _ hy
    rw [eval_map, ← eval₂_comp] at e
    exact (map_eq_zero i).1 e
  · rw [← (domCone g M hL h₄ _ _ hG).1 h d hd, ← AlgHom.comp_apply, comp_aeval]
    congr 3
    funext c
    rw [map_mul, aeval_C, aeval_X, mvPowerSeriesIdentity_14, twist, MvPowerSeries.algebraMap_apply, ← mul_assoc, ← map_mul]
    simp [ε₀]

private theorem computableGtFactorial_14 {α : Type} [Primcodable α] {g M : α → ℕ} (hg : Computable g)
    (hM : Computable M) : Computable fun x => factorialInProof_29 (g x) (M x) := by
  unfold factorialInProof_29
  fun_prop

theorem computableFactorial_12 : Computable₂ factorialInProof_29 :=
  computableGtFactorial_14 Computable.fst Computable.snd

end ExplicitAbelianVarieties

import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.Base
import P.EffectiveAbelianVarieties.ComplexTori.SymEvenTwo
import P.EffectiveAbelianVarieties.ComplexUniformization.AddSubgroupTor
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.Matrix
import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.SMemEval
set_option autoImplicit false

open ThetaCharacteristics.K

theorem CanonicalHeights.OfSubAddNegCancelLeftTheory.mvPolynomialEqSubtype {g : ℕ} {W : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial W) : Continuous (inlIdentity 4 W) := by
  have d : Differentiable ℂ (periodPair 4 W) := differentiableOn_univ.1
    (analyticOnNhdGt (Ω := fun _ => W) (z := fun u : Fin g → ℂ => u) isOpen_univ (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 4).differentiableOn
  refine continuous_pi fun b => OpensDifferentiableAtToMulData.continuousInProof (Ω := W) (k := ((4 : ℕ) : ℝ) ^ 2) ⟨fun z => periodPair 4 W z b, differentiable_pi.1 d b, fun a => ?_⟩
  rw [Complex.ofReal_pow, Complex.ofReal_natCast]
  exact congrFun (h.inlIdentityEqPow 4 a) b

theorem CanonicalHeights.P.pts : CanonicalHeights.FamIsAlgClosedCondition := by
  intro h e W c ε θ minpolyIdentity
  obtain ⟨⟨L, hL⟩, T, x, τ, h1, h2, h3⟩ := CanonicalHeights.OfSubAddNegCancelLeftTheory.sMemEval e (AddMonoidHom.mk' ChartsAndUniformization.existsEncArr subgroupInProof_3.addIdentity_71) subgroupInProof_3.denseRangeInProof_3 (CanonicalHeights.OfSubAddNegCancelLeftTheory.mvPolynomialEqSubtype minpolyIdentity.sg) (ComplexTori.T.inlIdentity_11 minpolyIdentity.sg).ne (ThetaConstants.lab_2.inlIdentityEqMul minpolyIdentity)
    (fun i i' => by
      obtain ⟨P, p, q⟩ := (ComplexTori.T.inlIdentity_11 minpolyIdentity.sg).law i i' Fin.elim0
      obtain ⟨M, hM⟩ := CanonicalHeights.OfSubAddNegCancelLeftTheory.algebraMapIdentity_15 p
      exact ⟨M, fun a b => (hM _ _).symm.trans ((q a b).trans (mul_one _))⟩)
    (ComplexTori.T.addSubgroupInProof h) fun v l m => by
      obtain ⟨l, rfl⟩ := ComplexTori.T.RingAutSumUpdateOfMemTheory.addSubgroupIff_2.1 m
      exact ⟨_, minpolyIdentity.sg.inlIdentityEqSym (by decide) v l⟩
  exact ⟨⟨L, fun a b => funext (hL a b)⟩, T, inferInstance, x, τ, T.subtype, Subtype.val_injective, h1, h2, fun v c η q => ⟨⟨_, h3 v c η q⟩, rfl⟩⟩

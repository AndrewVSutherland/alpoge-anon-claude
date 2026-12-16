import P.PureShimuraVarieties.GaloisActionOnPoints.MaxFactorial

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.S
open Matrix Complex Filter Topology MvPolynomial
open AutomorphicForms (adjoinEqA)
open AutomorphicForms.P (E subalgebraInProof_6 chartMulIdentity chartImpl mulEqArithmeticAction arithmeticActionMembership mvPolynomialEqSum)
variable {D : Dt} (K : HasDerivAtCondition D) {x y : MatrixMvPolynomialCondition D.n ℝ} {f : DerivationMatrixCondition D} {k m r : ℕ} {S : Set (MatrixMvPolynomialCondition D.n ℝ)} {s : ℂ}

theorem submoduleSubmodule_8 (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (it : DifferentiableAnalyticOnNhdCondition) (mvPolynomialEqEval_2 : ModelHeightCondition) (subIsSymm : MatrixSubmoduleCondition_2) (rk : ProConditionIdealCondition) : submoduleSubmodule_2 := by
  intro D K k r θ bs y hy j
  obtain ⟨⟨𝒢, -, g1, g2⟩, s2⟩ := subIsSymm D K k r θ bs
  obtain ⟨⟨m, G⟩, continuousLinearMapInProof, d⟩ := g2 y hy
  obtain ⟨ho, Q, hQ⟩ := bindEqAdd K ch auImpl it mvPolynomialEqEval_2 subIsSymm bs (g1 _ continuousLinearMapInProof)
  obtain ⟨R, hR⟩ := idealInclusion K mvPolynomialEqEval_2 Q k m
  have c := hR (.id ℂ) 1 θ G _ 1 det_one submoduleInProof_117 ho (fun q h => ⟨_, hQ q h⟩) 1 one_ne_zero y hy d
  simp only [detIdentity_2] at c
  have hU : ∀ j, TwoFamGenSymData K.V (1, K.cd y) (maxFactorial K k m θ G 1) (maxFactorial K k m θ G 1 j) := fun j => ⟨(c j).1, fun z => ⟨_, (c j).2 z⟩⟩
  have finrankEqProd := prodMemNhdsIsOpenNeMem K submoduleInProof_117 hy one_ne_zero
  have mt : ∀ i, K.hat k (θ · i) ∈ subalgebraInProof (1, K.cd y) (maxFactorial K k m θ G 1) := fun i => subalgebraInProof.existsArithmeticAbelianHeights (U := maxFactorial K k m θ G 1) (.inl i)
  have polynomialMvPolynomial : ∀ s, ∀ x ∈ D.X, (fun i => K.hat k (θ · i) (s, K.cd x)) = s ^ k • θ x := fun s x h => funext fun i => powIdentity_125 K (f := (θ · i)) h
  refine ⟨fun f hf => ?_, fun G' h' a b => valuationBound_13 hU ?_⟩
  · obtain ⟨j₁, f₁, 𝒪, P, P', _, a1, a2, -, a3, -, -, a4Impl⟩ := (rk D K k r θ bs).2 Unit (fun _ => j) (fun _ => f) (fun _ => hf) y hy
    have e : ∀ q ∈ addSubgroupLam K D.X, (P.map (eval fun i => K.hat k (θ · i) q)).eval (K.hat (k * j₁) f₁ q) = 0 ∧
        K.hat (k * j) f q * (P.derivative.map (eval fun i => K.hat k (θ · i) q)).eval (K.hat (k * j₁) f₁ q) =
          ((P' ()).map (eval fun i => K.hat k (θ · i) q)).eval (K.hat (k * j₁) f₁ q) := by
      rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
      rw [polynomialMvPolynomial s x hx, powIdentity_125 K hx, powIdentity_125 K hx, pow_mul, pow_mul]
      refine ⟨?_, ((a4Impl _ x hx).2 ()).2⟩
      rw [(a4Impl _ x hx).1, Polynomial.eval_prod]
      refine Finset.prod_eq_zero a2 ?_
      rw [AutomorphicForms.idealInProof, AutomorphicForms.P.arithmeticActionEqEval, show adjoinEqA D 1 = 1 from L.idealIdentityEqOne, AutomorphicForms.P.castGtEqOne cn hx]
      simp
    obtain ⟨U, u1, primrecGtUnpair⟩ := pNeNatDegree hU mt (analyticAtInProof_3 K hy ((it D _).1.1 a1.1.1 y hy)) P (P' ()) (Eventually.mono finrankEqProd e) (aevalIdentity_17 a3 (by
      simpa only [polynomialMvPolynomial 1 y hy, one_pow, one_mul] using (a4Impl 1 y hy).1) (e _ (mem_of_mem_nhds finrankEqProd)).1)
    exact valuationBound_13 u1 primrecGtUnpair
  choose P p1 p2 using fun l => ((((s2 m G (g1 _ continuousLinearMapInProof)).2.2 a).2 l b).2.2 j G' h' :)
  refine subalgebraInProof.congr (mul_mem (subalgebraInProof.existsArithmeticAbelianHeights (.inr (.inr ()))) (rootMultiplicityEqD (fun l => subalgebraInProof.existsArithmeticAbelianHeights (.inr (.inl (a, l)))) fun l => evalEqMatrix mt (P l))) ?_
  have analyticAtGtPolynomial : AnalyticAt ℂ (fun q => (of fun i j => K.hat (k * m) (G · i j) q).det) (1, K.cd y) :=
    (detMemAdjugate (𝓡 := subalgebraInProof_66 _) (F := fun q => of fun i j => K.hat (k * m) (G · i j) q) fun i j => analyticAtInProof_3 K hy ((ho y hy).2 i j)).1
  filter_upwards [finrankEqProd, analyticAtGtPolynomial.continuousAt.eventually_ne (by rwa [powIdentity_188 K hy, one_pow, one_smul])]
  rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩ n
  simp only [Pi.mul_apply, evalEqZero_3, Sum.elim_inr, Sum.elim_inl, powIdentity_188 K hx, polynomialMvPolynomial s x hx, hsmImpl (p1 _), ← p2 _ x hx] at n ⊢
  simp only [powIdentity_125 K hx]
  exact powEqDet n _ a b

end PureShimura.GaloisActionOnPoints.S

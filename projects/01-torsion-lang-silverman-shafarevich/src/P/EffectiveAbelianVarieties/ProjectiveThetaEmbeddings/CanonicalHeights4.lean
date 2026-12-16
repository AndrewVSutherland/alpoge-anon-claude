import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.ToOverIsMonHom
import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.Lift
import P.EffectiveAbelianVarieties.ThetaNullHeights.ExponentIdentity
import P.EffectiveAbelianVarieties.ComplexTori.TEqZero
set_option autoImplicit false

theorem CanonicalHeights.P.canonicalHeights_28 (he : CanonicalHeights.supportMonomial_2) (hk : CanonicalHeights.YPairCondition) : CanonicalHeights.EvenArithmeticCondition := by
  intro g e W c ε θ minpolyIdentity R H hR ev jt L _ _ i y hy
  obtain ⟨κ, hy⟩ := hy
  obtain ⟨j, hj⟩ := hGt_28.intermediateFieldInProof_36 e i
  choose ζ hζ commuteInProof_58 using fun b : ThetaCharacteristics.K.toLexInProof (Fin g) R => hGt_28.pNeNatDegree e (by positivity : 0 < 2 * R ^ 2) (ExplicitAbelianVarieties.powEqOne_2 b)
  have wittVectorIdentity : ∀ b : ThetaCharacteristics.K.toLexInProof (Fin g) R, ThetaCharacteristics.K.mvPolynomialEqAeval b = ChartsAndUniformization.existsEncArr (ChartsAndUniformization.natDegreeEqEval b) := fun b =>
    Prod.ext (funext fun i => by simp [ThetaCharacteristics.K.mvPolynomialEqAeval, ChartsAndUniformization.existsEncArr, ChartsAndUniformization.natDegreeEqEval]) (funext fun i => by simp [ThetaCharacteristics.K.mvPolynomialEqAeval, ChartsAndUniformization.existsEncArr, ChartsAndUniformization.natDegreeEqEval])
  have eq : ∀ b, κ * i (y b) = ExplicitAbelianVarieties.phaseInProof_2 b * ThetaCharacteristics.K.intermediateFieldInProof W (ThetaCharacteristics.K.mvPolynomialEqAeval b) := fun b =>
    (congrFun hy b).symm.trans (ExplicitAbelianVarieties.mulIdentity_20 minpolyIdentity.sg.1 b)
  have padicAlgCl_21 : κ ≠ 0 := fun q => ThetaCharacteristics.K.subringMvPolynomial.valueNeZero_10 minpolyIdentity.sg ev hR.ne' 0 (funext fun b => by
    have := eq b
    rw [q, zero_mul] at this
    have h0 : ThetaCharacteristics.K.intermediateFieldInProof W (ThetaCharacteristics.K.mvPolynomialEqAeval b) = 0 := (mul_eq_zero.1 this.symm).resolve_left (Complex.exp_ne_zero _)
    simp only [ThetaCharacteristics.K.inlIdentity, ThetaCharacteristics.K.algebraicIndependentEqZero, smul_zero, zero_add, h0, mul_zero, Pi.zero_apply])
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin (ThetaCharacteristics.K.toLexInProof (Fin g) R)
  have val : ∀ b, ChartsAndUniformization.subIffIdeal 4 ε θ ((1 / 4 : ℚ) • ChartsAndUniformization.natDegreeEqEval (σ.symm (σ b))) 0 = θ (ChartsAndUniformization.natDegreeEqEval b) := fun b => by
    have p0 : ChartsAndUniformization.natDegreeEqEval (0 : ThetaCharacteristics.K.toLexInProof (Fin g) 4) = 0 := Prod.ext (funext fun i => by simp [ChartsAndUniformization.natDegreeEqEval]) (funext fun i => by simp [ChartsAndUniformization.natDegreeEqEval])
    have e0 : ε 0 = 1 := e.injective (by rw [minpolyIdentity.ex]; simp [ThetaCharacteristics.K.ex])
    have e1 : (4 : ℕ) • (1 / 4 : ℚ) • ChartsAndUniformization.natDegreeEqEval b = ChartsAndUniformization.natDegreeEqEval b := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      norm_num
    have e2 : ChartsAndUniformization.subIsSymm 0 (ChartsAndUniformization.natDegreeEqEval b) = 0 := by simp [ChartsAndUniformization.subIsSymm]
    rw [σ.symm_apply_apply, ChartsAndUniformization.subIffIdeal, p0, e1, add_zero, e2, e0, one_mul]
  have hz : CanonicalHeights.ht (fun b => ζ b * θ (ChartsAndUniformization.natDegreeEqEval b)) ≤ H :=
    ((hk (Fin n × ThetaCharacteristics.K.toLexInProof (Fin g) 4) _ (fun p => ChartsAndUniformization.subIffIdeal 4 ε θ ((1 / 4 : ℚ) • ChartsAndUniformization.natDegreeEqEval (σ.symm p.1)) p.2) fun b => ζ b * θ (ChartsAndUniformization.natDegreeEqEval b)).2.2.2.2.2.1
      fun b => .inr ⟨(σ b, 0), ζ b, hζ b, congrArg (ζ b * ·) (val b).symm⟩).trans (jt n fun k => (1 / 4 : ℚ) • ChartsAndUniformization.natDegreeEqEval (σ.symm k))
  have hy' : CanonicalHeights.ht (j ∘ y) ≤ H := by
    rcases hGt_28.evalIffAeval e (y := j ∘ y) (z := fun b => ζ b * θ (ChartsAndUniformization.natDegreeEqEval b)) (c := c) padicAlgCl_21
      (fun b => by rw [Function.comp_apply, hj, eq, map_mul, commuteInProof_58, wittVectorIdentity, minpolyIdentity.polynomialMvPolynomial]; ring) with q | q
    · exact ((hk _ _ (fun b => ζ b * θ (ChartsAndUniformization.natDegreeEqEval b)) (j ∘ y)).2.2.2.2.2.1 fun b => .inl (congrFun q b)).trans hz
    · exact ((hk _ _ (j ∘ y) (j ∘ y)).2.1 _ q).trans_le hz
  rw [he _ L j y] at hy'
  rw [mul_div_assoc]
  linarith

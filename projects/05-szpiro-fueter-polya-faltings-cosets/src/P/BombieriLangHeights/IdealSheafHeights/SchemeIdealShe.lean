module
public import P.BombieriLangHeights.IdealSheafHeights.ArithmeticCondition

@[expose] public section

noncomputable section

namespace Arithmetic.CompleteVarieties.IdealSheafHeights.ArithmeticCondition_482

open AlgebraicGeometry Module Arithmetic.V.SchemeSetting Variety

theorem detIdentity_40 {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Fintype ι] [DecidableEq ι] (e : Module.Basis ι R M)
    (f : M [⋀^ι]→ₗ[R] N) (v : ι → M) : f v = e.det v • f e := by
  have hf : f = e.det.smulRight (f e) := by
    refine Module.Basis.ext_alternating e fun i h => ?_
    let σ : Equiv.Perm ι := Equiv.ofBijective i (Finite.injective_iff_bijective.1 h)
    change f (e ∘ σ) = e.det.smulRight (f e) (e ∘ σ)
    simp [AlternatingMap.map_perm, Module.Basis.det_self]
  conv_lhs => rw [hf]
  rfl

variable {k : Type} [Field k] {V : Variety k}

theorem dimIdentity_34 (hrank : Module.rank V.K Ω[V.K⁄k] = V.dim) (d : Fin V.dim → Derivation k V.K V.K)
    (y : Fin V.dim → V.K) (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) (u : Fin V.dim → V.K) :
    dimInProof_4 u = arithmeticEqMvPolynomial d u • dimInProof_4 y := by
  have hli : LinearIndependent V.K fun l => KaehlerDifferential.D k V.K (y l) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (d i).liftKaehlerDifferential hg
    simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D, hd] using this
  have : FiniteDimensional V.K Ω[V.K⁄k] := FiniteDimensional.of_rank_eq_nat hrank
  let b := basisOfLinearIndependentOfCardEqFinrank' _ hli (by simp [finrank_eq_of_rank_eq hrank])
  have hb : ⇑b = fun l => KaehlerDifferential.D k V.K (y l) := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have hrepr : ∀ w l, b.repr w l = (d l).liftKaehlerDifferential w := by
    intro w l
    have : b.coord l = (d l).liftKaehlerDifferential := by
      refine b.ext fun i => ?_
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, congrFun hb i, Derivation.liftKaehlerDifferential_comp_D,
        hd, Finsupp.single_apply]
    exact congrArg (fun φ : Ω[V.K⁄k] →ₗ[V.K] V.K => φ w) this
  unfold dimInProof_4
  rw [detIdentity_40 b, hb, Module.Basis.det_apply, arithmeticEqMvPolynomial, ← Matrix.det_transpose]
  congr 2
  ext i j
  simp [Module.Basis.toMatrix_apply, hrepr, Derivation.liftKaehlerDifferential_comp_D]

end Arithmetic.CompleteVarieties.IdealSheafHeights.ArithmeticCondition_482

namespace Arithmetic.CompleteVarieties.IdealSheafHeights

open AlgebraicGeometry Module IsLocalRing CategoryTheory Arithmetic.V.SchemeSetting Variety ArithmeticCondition_482

theorem schemeIdealShe : ArithmeticCondition_482 := by
  intro hDiv trivSqZeroExt_11 hPBound_6 hRankEqDim hClosedBallCons k _ _ V Y hY
  obtain ⟨D, hCutEqMin, hnc, -⟩ := hDiv k V Y hY
  obtain ⟨K, ω, hω⟩ := (trivSqZeroExt_11 k V).2
  have hYne : Y ≠ ⊥ := by
    rintro rfl
    obtain ⟨x⟩ := (inferInstance : Nonempty V.X)
    obtain ⟨-, U, hx, -⟩ := hY x
    have h := hCutEqMin U 0 x hx (by simp [Scheme.IdealSheafData.ideal_bot])
    simp [IsUnitAt] at h
  refine ⟨hYne, fun htop => hYne (le_bot_iff.mp (htop ▸ le_top)), ?_⟩
  intro x O hO hreg _ η hη j hj
  obtain ⟨-, U₀, hx₀, n, p, J, -, hU₀⟩ := hY x
  obtain ⟨W, hxW, hW⟩ := K.locally x
  obtain ⟨r, hLeTransIdentity_8, hxr⟩ := U₀.2.exists_basicOpen_le (V := W) ⟨x, hxW⟩ hx₀
  set U := V.X.affineBasicOpen r
  have hxU : x ∈ U.1 := hxr
  have hUle : U ≤ U₀ := V.X.affineBasicOpen_le r
  set a : Γ(V.X, U.1) := (V.X.presheaf.map (homOfLE hUle).op).hom (∏ i ∈ J, p i)
  have hPowLeQ_3 : Y.ideal U = Ideal.span {a} := by
    rw [← Y.map_ideal hUle, hU₀, Ideal.map_span, Set.image_singleton]
  set h : V.K := algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU a)
  have hgerm : ∀ y (hy : y ∈ U.1), algebraMap _ V.K (V.X.presheaf.germ U.1 y hy a) = h := by
    intro y hy
    have : Nonempty U.1 := ⟨⟨x, hxU⟩⟩
    simp [h]
  have isHomogeneousTotalDegree_4 : D.EqnCondition_3 U h := fun y hy => hgerm y hy ▸ hCutEqMin U a y hy hPowLeQ_3
  have hTrdegEqBy_3 : K.EqnCondition_3 U (K.eqn x) := fun y hy => hW y (hLeTransIdentity_8 hy)
  have hκ : K.eqn x ≠ 0 := fun h0 => (hTrdegEqBy_3 x hxU).1 (by simp [h0])
  obtain ⟨s, t, ht⟩ := hPBound_6 k V U ⟨x, hxU⟩
  have hcont : ArithmeticCondition_2 O t := by
    refine ⟨fun q => ?_, fun l => hreg _ ((ht (t l)).2 (Algebra.subset_adjoin ⟨l, rfl⟩) x hxU)⟩
    rw [← map_ratCast (algebraMap k V.K)]
    exact hO.1 _
  obtain ⟨I, d, u, hd, ⟨c, hOneBound_27, hc⟩, -, hvalImpl⟩ :=
    hClosedBallCons k V U s t K D ω (K.eqn x) h O ⟨x, hxU⟩ ht hω hTrdegEqBy_3 hnc isHomogeneousTotalDegree_4 hcont
  have hA : h * arithmeticEqMvPolynomial d u / ∏ i, u i ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hvalImpl
    exact absurd hvalImpl (by simp)
  have hMulEqMatrix_2 : (h * arithmeticEqMvPolynomial d u / ∏ i, u i)⁻¹ ∈ O := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ hvalImpl
  obtain ⟨⟨listHeightLog, hJ0Impl⟩, hu0⟩ : (h ≠ 0 ∧ arithmeticEqMvPolynomial d u ≠ 0) ∧ ∏ i, u i ≠ 0 := by
    simpa only [ne_eq, div_eq_zero_iff, mul_eq_zero, not_or] using hA
  have hwe := dimIdentity_34 (hRankEqDim k V) d (t ∘ I) hd
  obtain ⟨T, b, z, -, -, hAevalIdentity_40⟩ := id hη
  set F := ∑ e, b e * arithmeticEqMvPolynomial d (z e)
  have hAlgebraMapNeRoot_6 : η = F • dimInProof_4 (t ∘ I) := by
    rw [hAevalIdentity_40, show F = ∑ e, b e * arithmeticEqMvPolynomial d (z e) from rfl, Finset.sum_smul]
    exact Finset.sum_congr rfl fun e _ => by rw [hwe (z e), smul_smul]
  have hScIdentity_4 : ω = (K.eqn x * c) • dimInProof_4 (t ∘ I) := by
    rw [mul_smul, ← hc, smul_inv_smul₀ hκ]
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hω.1 (by simp [hScIdentity_4])
  have hEqnIdentity_2 : η = (F / (K.eqn x * c)) • ω := by
    rw [hScIdentity_4, smul_smul, div_mul_cancel₀ _ (mul_ne_zero hκ hc0), hAlgebraMapNeRoot_6]
  have hEqnIdentity : F / (K.eqn x * c) * K.eqn x ∈ O := hreg _ ((hω.2 x _).1 (hEqnIdentity_2 ▸ hη))
  have hFormallyUnramified : j ∈ O := by
    obtain ⟨U', hx', a', -, rfl⟩ := hj
    exact hreg _ ⟨_, rfl⟩
  refine ⟨u, F * (∏ i, u i) / arithmeticEqMvPolynomial d u, h, ⟨U, hxU, a, hPowLeQ_3 ▸ Ideal.mem_span_singleton_self a, rfl⟩, listHeightLog, ?_, ?_⟩
  · rw [hwe u, smul_smul, hAlgebraMapNeRoot_6]
    congr 1
    field_simp
  · have key : (j * (F * (∏ i, u i) / arithmeticEqMvPolynomial d u)) ^ (1 : ℚ≥0).den / h ^ (1 : ℚ≥0).num =
        j * (F / (K.eqn x * c) * K.eqn x) * c * (h * arithmeticEqMvPolynomial d u / ∏ i, u i)⁻¹ := by
      simp only [NNRat.den_one, NNRat.num_one, pow_one]
      field_simp
    rw [key]
    exact mul_mem (mul_mem (mul_mem hFormallyUnramified hEqnIdentity) hOneBound_27) hMulEqMatrix_2

end Arithmetic.CompleteVarieties.IdealSheafHeights

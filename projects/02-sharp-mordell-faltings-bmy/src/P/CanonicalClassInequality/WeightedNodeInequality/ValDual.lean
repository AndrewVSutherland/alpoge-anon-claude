import P.CanonicalClassInequality.WeightedNodeInequality.Uniform

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

theorem rulesCondition (o : CramerGeneratesSolutionsGlobalData) (h1 : ArithmeticCondition_536) (h2 : ContainsSpecialLinearTopCondition) (h4 : LamFramesCondition_5) (h5 : ArithmeticCondition_489) (h6Impl : TailGtAlgebraMapCondition_2)
    (h8Impl : DimCondition_5) (h9Impl : CountCondition_3) (h11Impl : SymMapSymSymMapData) : RulesCondition := by
  intro L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P ω N G k y hP hN hG hk hy
  obtain ⟨m, w, io, hm, hA⟩ := o.adapted L Ω F t hB hg E.X b S M hP.model P hP ρ η hE.span hE.ind
  have hEImpl := o.parInProof_15 L Ω F t hB hg ρ r E η ξ hE m hm
  obtain ⟨f, lam, hF⟩ := o.frames L Ω F t hB hg ρ r _ _ ξ hEImpl b S M P w io hP hA
  obtain ⟨c, hc⟩ := o.parInProof_11 L Ω F t hB hg ρ r _ _ ξ hEImpl b S M P w io hP hA f lam hF
  obtain ⟨la, hl⟩ := h1 L Ω F t hB hg ρ r _ _ ξ hEImpl b S M P w io hP hA ω N k hk
  obtain ⟨g1, g2⟩ := h2 L Ω F t hB hg E.X b S M hP.model P hP N G k hN hG hk.topInProof fun β => (hk.one β).2
  obtain ⟨d, d', hd⟩ := h4 L Ω F t hB hg ρ r _ _ ξ hEImpl b S M P w io hP hA f lam _ _ k ω la (t - algebraMap L Ω c) hF g1
    ⟨g1.rangeEqTop, fun β => (hk.one β).1, g2⟩ hl
  have a : ∀ {p}, LamFramesCondition_6 p → p L Ω F t ρ r (E.subMemSubmodule m) ξ b.1 S M P ω (N * N) N d d' :=
    fun h => h L Ω F t hB hg ρ r _ _ ξ hEImpl b S M P w io hP hA f lam _ N _ k ω la c d d' hF g1 hc hN hk hl hd
  obtain ⟨μ, 𝒱, hμ⟩ := a h9Impl
  exact ⟨_, _, h11Impl L Ω F t hB hg ρ r E η ξ hE m hm _ N b d d' y
    ⟨⟨(a h5).1, (a h5).2, (a h6Impl).1, (a h6Impl).2⟩, _, μ, 𝒱, a h8Impl y hy, hμ⟩⟩

theorem algebraicIndependentAlgebraic (o : CramerGeneratesSolutionsGlobalData) (it : ArithmeticConditionCondition_7) (h3 : UniformImpl) (h4 : NumberFieldFinrankCondition_13) (h9Impl : IntermediateFieldAlgebraicClosure) (h10Impl : SpaceAnalyticAtCondition) (hR : LamCountableCondition)
    (h11Impl : SubTranscendentalCondition) (h12 : MatrixConditionMatrixCondition_5) (h13 : PrimeCharPCondition_11) : GenusConditionDerivationCondition_2 := by
  intro L Ω F _ _ _ _ _ _ t hB hg C r ξ d₀ a hd hL ha hk φ hφ hc
  obtain ⟨ρ, E, η, hX, hE, hκ⟩ := o.isDedekindDomainNeIsIntegral L Ω F t hB hg C r ξ d₀ a hd hL ha hk
  obtain ⟨K, _, _, _, _, hK, hn, A, A', hA, hA'⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra Ω K) (_ : Algebra F K)
      (_ : IsScalarTower Ω F K), ElimInrCondition Ω (algebraMap F K E.X.x) ∧ 0 < finrank Ω⟮E.X.x⟯ F ∧
      ∃ A A', DerivationConstFilterParData L t (algebraMap F K E.X.x) A A' ∧
        ∀ f, A (algebraMap F K f) = algebraMap F K (E.a f) ∧ A' (algebraMap F K f) = algebraMap F K (E.X.D f) :=
    ⟨AlgebraicClosure F, _, _, _, inferInstance, o.closure L Ω F t hB hg ρ r E η ξ hE⟩
  have := hK.closed
  obtain ⟨B, hI⟩ := it L Ω K t _ hB hK
  have aevalEqZero := o.k.meanInProof hB
  have hχ : (0 : ℝ) < 2 * genusImpl Ω F - 2 := by
    have : (2 : ℝ) ≤ genusImpl Ω F := by exact_mod_cast hg
    linarith
  set χ : ℝ := 2 * genusImpl Ω F - 2 with hHasFDerivAtEqDifferentiableAt
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨y, n, N, hN, hy, hHball_24, hex⟩ := h3 L Ω F t hB hg ρ r E η ξ hE φ (ε / 2) hφ (hX ▸ hc) (by positivity)
  obtain ⟨d, d', hG⟩ := h4 L Ω F t hB hg ρ r E η ξ hE y n N hN hy hex
  obtain ⟨b₀⟩ := o.k.algebraMapIff_4 hB
  have hadm := (hG b₀).1.adm
  obtain ⟨ν, hν, hball⟩ := o.parInProof_16 L Ω t hB F ρ d hadm.base.1 hadm.base.2
  have differentiableOnEqExp := o.parInProof_17 L Ω t hB ρ ν hν E.κ fun b => by
    obtain ⟨c, hc⟩ := (hG b).1.hTailGtLeOne
    exact ⟨c, fun v hvImpl => hc v ((hball b v).1 hvImpl)⟩
  obtain ⟨-, hls, hl⟩ := o.logInProof L Ω t hB ρ ν hν r E.Ξ
  obtain ⟨n', π, κ', ν', hν', hle, hκ', hFinrankIdentity_3, hst, hdegImpl⟩ :=
    o.flags L Ω t hB ρ ν hν r E.Ξ E.κ (ε / 2 / χ) hκ differentiableOnEqExp (by positivity)
  have s1 : SubmoduleColIdentityCondition ((N ^ 2 / 3 : ℝ) • y) := aevalEqZero.map₂ (fun u _ => (N ^ 2 / 3 : ℝ) * u) y y (by simp) hy hy
  have s2 : SubmoduleColIdentityCondition ((-χ * N ^ 2 / 3) • logInProof ν E.Ξ) :=
    aevalEqZero.map₂ (fun u _ => (-χ * N ^ 2 / 3) * u) _ _ (by simp) hls hls
  have hz := aevalEqZero.map₂ (fun u v => u + v) _ _ (by simp) s1 s2
  have hm := aevalEqZero.vInProof.add _ _ s1 s2
  rw [aevalEqZero.vInProof.smul _ _ hy, aevalEqZero.vInProof.smul _ _ hls] at hm
  obtain ⟨m1, prodEqMul, maxLeMaxRightMap⟩ := h9Impl L Ω F t hB hg ρ r E η ξ hE (_ + _) n d hz hadm fun b => by
    obtain ⟨z, μ, 𝒱, ⟨m, m', p1, p2, p3Impl, primrecGtPair⟩, primrecGt⟩ := (hG b).2
    refine ⟨_, μ, 𝒱, ?_, primrecGt⟩
    have := hl b m m' (fun v hvImpl => p1 v ((hball b v).1 hvImpl)) (fun j => ⟨(hball b _).2 (p2 j).1, (p2 j).2⟩) p3Impl
    have := mul_le_mul_of_nonneg_left this hχ.le
    have := mul_le_mul_of_nonneg_left (show z ≤ (y b - χ * logInProof ν E.Ξ b) / 3 by linarith) (sq_nonneg (N : ℝ))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  obtain ⟨hInlIdentityIdentity, P, G, G', Ψ, hS⟩ := h10Impl L Ω F t hB hg ρ r E η ξ hE _ hK B hI A A' n N d d' hN hA' (fun b => (hG b).1)
    _ π κ' ν' hν' (fun b v hvImpl => (hle b v).trans ((hball b v).2 hvImpl)) hκ' hFinrankIdentity_3
  have hU := o.vert L Ω F t hB hg ρ r E η ξ hE _ hK B hI n d (_ + _) 0 hadm hz hInlIdentityIdentity m1 prodEqMul maxLeMaxRightMap
  obtain ⟨r1, r2, addBound, -⟩ := hR K
  have inlInr : (0 : ℚ) < N := by exact_mod_cast hN
  have hN1 : (0 : ℚ) ≤ 1 - 1 / N := by
    rw [sub_nonneg, div_le_one inlInr]
    exact_mod_cast hN
  have q0 : ∀ q : ℚ, 0 ≤ q → MatrixCondition_6 (q • ringHomBound K t) := fun q hq => addBound q _ hq (r1 _ _)
  have q1Impl : MatrixCondition_6 (algebraMapInProof t K E + (E.k / 3 : ℚ) • ringHomBound K t) := by
    convert addBound (1 / 3) _ (by norm_num) (r1 _ (algebraMap F K ∘ fun q : E.l => q.1)) using 1
    rw [algebraMapInProof]
    module
  have q2Impl : MatrixCondition_6 (continuousGtFderiv K d - (1 / N : ℚ) • polynomialInProof_5 t K E d + (algebraMapInProof t K E + (E.k / 3 : ℚ) • ringHomBound K t)) := by
    convert r2 _ _ (addBound _ _ hN1 (r2 (continuousGtFderiv K d) _ (r1 _ _) q1Impl)) (addBound (1 / N) _ (by positivity)
      (r2 _ _ (r1 _ (algebraMap F K ∘ fun i : d => i.1.g.2)) (q0 (E.k / 3) (by positivity)))) using 1
    rw [polynomialInProof_5]
    module
  obtain ⟨H, H', D', e, hS', hsub⟩ := h11Impl L Ω _ t _ hB hK A A' hA _ κ' ν' P G G' Ψ N _ _ _ _ hS q1Impl q2Impl
  have existsNumberFieldFinrank := (h12 L Ω _ t _ hB hK B hI).1
  have hLogBound : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 := h13 L Ω _ t _ hB hK A A' hA n' κ' ν' P H _ _ _ hS' B
    ((1 / 3 * eNNRealLeBall y + -χ / 3 * eNNRealLeBall (logInProof ν E.Ξ)) / finrank Ω⟮E.X.x⟯ F) H' _ hI
    ⟨?_, hU.parInProof_7, hU.rangeIdentity_3, hU.fL, hU.pImpl, by simp [hU.submoduleZMod_2], ?_, by simp [hU.SubSubalgebraCondition], ?_⟩
    (existsNumberFieldFinrank _ (r2 _ _ q2Impl (q0 e (by positivity)))) hsub hst
  · obtain ⟨-, -, e2⟩ := o.parInProof_12 L Ω F t hB hg ρ r E η ξ hE _ hK B hI
    have e3Impl := o.parInProof_13 L Ω F t hB hg ρ r E η ξ hE _ hK B hI C hX.symm
    have hn' : (0 : ℝ) < finrank Ω⟮E.X.x⟯ F := by exact_mod_cast hn
    have e4 := mul_le_mul_of_nonneg_left e1 hn'.le
    rw [mul_add, mul_left_comm, e2, mul_left_comm, mul_div_cancel₀ _ hn'.ne'] at e4
    have e5 := mul_le_mul_of_nonneg_right hdegImpl hχ.le
    rw [add_mul, div_mul_cancel₀ _ hχ.ne'] at e5
    linarith
  · convert existsNumberFieldFinrank _ (r2 _ _ (r2 (continuousGtFderiv K d) _ (r1 _ _) q1Impl) (q0 e (by positivity))) using 1
    module
  · have := hU.MatrixDetCondition_4
    simp only [Nat.cast_zero, zero_smul, add_zero] at this
    simp [this, hU.SubSubalgebraCondition, hU.submoduleZMod_2]
  · have := hU.hcoordEachInl
    rw [hm] at this
    have e : B ((1 / N : ℚ) • polynomialInProof_5 t K E d) ((1 / N : ℚ) • polynomialInProof_5 t K E d) = B (polynomialInProof_5 t K E d) (polynomialInProof_5 t K E d) / N ^ 2 := by
      simp only [map_smul, LinearMap.smul_apply, Rat.smul_def]
      push_cast
      ring
    rw [e, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) this
    ring

theorem valDual (keyTop : ValuationConditionCondition_6) (preModel : LiftCondition_150) (preZpowNatCast : NumberFieldBasisCondition) (preImp : LiftDimConditionCondition)
    (lamModel_4 : LiftConeConditionCondition) (lamModel_2 : LiftDimConditionCondition_2) (lamModel_7 : DimConditionCountConditionCondition_4) (lamPre : DimConditionCountConditionCondition_2)
    (lamPre_2 : DimConditionCountConditionCondition_3) (lamModel_3 : DimConditionCountConditionCondition) (lamModel_6 : CountConditionBoundedDegreeCondition) (algebraMapVecMulLinear : ArithmeticCondition_104)
    (formInProof_6 : LocalCondition) (hsHd : BoundedDegreeRulesConditionCondition) (hcAlgebraMap : SubmoduleCoreCondition) (meanAdm : ArithmeticCondition_43) (adjoinSimpleGen : BoundedDegreeCondition_4)
    (twistRepIdentity : RulesConditionUniformCondition) (inlInrMean : InterPositivityCondition) (repIdentityIdealIdentity : ArithmeticAbelianHeightsCondition_28) (letIToRingHom : FamIndepCondition) (matrixConditionImage : LamConditionCondition_2)
    (imageLamSubmodule : AddCommMonoidCondition) (finFinrankPos : FamIndepCondition_2) (closedOver : ArithmeticCondition_278) (starIdentityTri : ArithmeticFixedDegreeCondition) :
    CramerGeneratesSolutionsGlobalData → ArithmeticConditionCondition_7 → BasisSubmoduleCondition → BasisBoundConditionCondition → GenusConditionDerivationCondition_2 := fun o it starIdentity_2 auxTerm =>
  algebraicIndependentAlgebraic o it (twistRepIdentity o (keyTop o) (rulesCondition o (preModel o) (preZpowNatCast o) (lamModel_2 o (preImp o) (lamModel_4 o))
    (lamPre o) (lamPre_2 o (lamModel_7 o)) (lamModel_3 o) (lamModel_6 o) (algebraMapVecMulLinear o)) (formInProof_6 o))
    (inlInrMean o (formInProof_6 o) (hsHd o) (hcAlgebraMap o) (meanAdm o) (adjoinSimpleGen o)) (repIdentityIdealIdentity o) (letIToRingHom o) matrixConditionImage
    (finFinrankPos o matrixConditionImage imageLamSubmodule) (closedOver o) (starIdentityTri o starIdentity_2 auxTerm (closedOver o))

end Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData

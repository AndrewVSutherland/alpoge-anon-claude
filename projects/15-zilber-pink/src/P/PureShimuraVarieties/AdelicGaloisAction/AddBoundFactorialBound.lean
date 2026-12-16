import P.PadicFrobeniusMethod.FrobeniusEigenvalues.DEqSingle
import P.PureShimuraVarieties.AdelicGaloisAction.FactorialBound
import P.PureShimuraVarieties.AdelicGaloisAction.AevalIdentity2
import P.PureShimuraVarieties.AdelicGaloisAction.PadicAlgClCompletion
import P.PureShimuraVarieties.AdelicGaloisAction.StarMemSInf
import P.SiegelThetaBounds.ThetaMapImages.SpanBoundSubmodule
import P.PureShimuraVarieties.AdelicGaloisAction.Cardinal
import P.PureShimuraVarieties.AdelicGaloisAction.IsAlgebraicFinrankBoundMap

set_option autoImplicit false
noncomputable section
namespace PureShimura.NumberFieldLamCondition
open Matrix Polynomial PureShimura.L PureShimura.LT.A IntermediateField

theorem aIdentity_16 (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] {c : ℂ} (h : ∀ σ : valuationSubringArithmeticAction, (∀ y ∈ K, σ y = y) → σ c = c) : c ∈ K :=
  SiegelModularVarieties.InrInlCondition.isLocalRingIdentity (SiegelModularVarieties.F.isAlgebraicFinrankBoundMap SiegelModularVarieties.F.cardinalInProof) (K := K.toSubfield) (Module.finBasis ℚ K).equivFun.injective.countable h
theorem integralBoundMembership_3 {n : ℕ} {U : CoeffConstantZeroCondition n} {x} (σ : valuationSubringArithmeticAction) (h : x ∈ integralBound U) : S σ x ∈ integralBound U :=
  toCMemIntegralBound.2 fun φ => toCMemIntegralBound.1 h (φ ∘ₗ σ.toRingHom.toRatAlgHom.toLinearMap)
theorem existsIsIntegralStar {D : Dt} {E} (p : Top.submoduleInProof_22 D E) (q : StarIdentityConstantCoeffCondition D.L.c) : ∃ θ : ℂ, IsIntegral ℚ θ ∧
    (∀ b ∈ E, star b = b → ∃ s : ℚ[X], aeval θ s = b) ∧ ∃ ω : FlipCondition D.n ℚ, (∀ x, ω * ad D.L ℚ x = ad D.L ℚ x * ω) ∧
      aeval ω (minpoly ℚ θ) = 0 ∧ ∀ (μ : ℂ) v, v ≠ 0 → ω.map (algebraMap ℚ ℂ) *ᵥ v = μ • v → ∃ σ : valuationSubringArithmeticAction, σ θ = μ := by
  obtain ⟨θ, t1, t2, t3Impl, univPiFinset, -⟩ := mvPolynomialIffValuation p.cm
  have it : IsIntegral ℚ θ := t2.tower_top
  refine ⟨θ, it, fun b b1Impl b2Impl => ?_, ?_⟩
  · have := adjoin.finiteDimensional it
    exact (Algebra.adjoin_singleton_eq_range_aeval ℚ θ).le ((adjoin_simple_toSubalgebra_of_isAlgebraic it.isAlgebraic).le
      (aIdentity_16 ℚ⟮θ⟯ fun σ a => univPiFinset σ (.refl ℂ) (a θ (mem_adjoin_simple_self ℚ θ)) b b1Impl b2Impl))
  let T : ℂ → Set (MatrixMvPolynomialCondition D.n ℂ) := fun μ => {v | ∃ j σ, ∃ x ∈ submoduleInProof_24 D.L (p.P j).e (p.P j).f, σ θ = μ ∧ v = S σ x}
  have z : ∀ i j, i ≠ j → ∀ x ∈ integralBound (p.U i), ∀ y ∈ integralBound (p.U j), matrixInProof_158 D.L.c ℂ x *ᵥ y = 0 := fun i j n x a y b =>
    valueEqZero_253 (fun y r => q.equivPerm (valueEqZero_253 (fun x s => by rw [← algebraMapIdentity_2, totalDegreeIffEval]; exact cenIff.1 (p.sum.2 i j n s) y r)
      (iffSubtypeExistsLeftInverseOf.2 (toCMemIntegralBound.1 a)))) (iffSubtypeExistsLeftInverseOf.2 (toCMemIntegralBound.1 b))
  have m : ∀ j σ, ∀ x ∈ submoduleInProof_24 D.L (p.P j).e (p.P j).f, S σ x ∈ Submodule.span ℂ (⋃ μ, T μ) := fun j σ x a =>
    Submodule.subset_span (Set.mem_iUnion.2 ⟨_, j, σ, x, a, rfl, rfl⟩)
  have sub : Lie.Sub D.L (Submodule.span ℂ (⋃ μ, T μ)) := fun x a y b =>
    (Submodule.span_le (p := (Submodule.span ℂ (⋃ μ, T μ)).comap ((B D.L).flip y))).2 (fun x a' =>
      (Submodule.span_le (p := (Submodule.span ℂ (⋃ μ, T μ)).comap (B D.L x))).2 (fun y b' => by
        obtain ⟨_, i, σ, x, a, -, rfl⟩ := Set.mem_iUnion.1 a'
        obtain ⟨_, j, ρ, y, b, -, rfl⟩ := Set.mem_iUnion.1 b'
        change B D.L (S σ x) (S ρ y) ∈ Submodule.span ℂ (⋃ μ, T μ)
        rcases eq_or_ne i j with rfl | n
        · rw [← xIdentity_8 ρ (S σ x), ← mulVecDotProductEq_2]
          exact m i ρ _ (colLeSpan _ (integralBoundMembership_3 _ (integralBoundMembership_3 _ (submoduleLeIntegralBound _ a))) b)
        · exact (congrArg (· ∈ _) (z i j n _ (integralBoundMembership_3 _ (submoduleLeIntegralBound _ a)) _ (integralBoundMembership_3 _ (submoduleLeIntegralBound _ b)))).mpr (zero_mem _)) b) a
  obtain ⟨ω, P, P', d, e, f, g, c⟩ := q.cenImpl T (top_unique fun v _ => sumLeCard (K := ℚ) (U := ⊤) (W := .span ℂ (⋃ μ, T μ)) (fun x _ =>
    (iSup_le fun j x a => gen (p.P j) sub (fun σ i => m j σ _ (submoduleMembership_5 i)) (toCMemIntegralBound.2 (iffSubtypeExistsLeftInverseOf.1 (algebraMapMembership_6 a))) : ⨆ j, p.U j ≤
      ((Submodule.span ℂ (⋃ μ, T μ)).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _)) (p.sum.1.ge trivial))
      (iffSubtypeExistsLeftInverseOf.2 fun _ => trivial)) (by
    rintro _ _ n _ ⟨i, σ, x, a, rfl, rfl⟩ _ ⟨j, ρ, y, b, rfl, rfl⟩
    rcases eq_or_ne i j with rfl | n'
    · exact (triImpl (p.P i)).mvPolynomialNeAeval (p.mulEqPow_2 i).1 (fun r => n (r θ t1 t3Impl)) a b
    · exact z i j n' _ (integralBoundMembership_3 _ (submoduleLeIntegralBound _ a)) _ (integralBoundMembership_3 _ (submoduleLeIntegralBound _ b)))
  have r : ∀ τ : valuationSubringArithmeticAction, ω.map τ = ω := fun τ => aEqB_38 (P := P.map τ) (P' := P'.map τ) (by rw [← Matrix.map_mul, e]; simp) fun i => by
    obtain ⟨j, σ, x, a, b, s⟩ := f i
    exact (mulVecDotProductEq_5 τ _ ω).symm.trans ((congrArg _ (g _ _ (f i))).trans ((mapMulMulVecEq τ _ _).trans
      (g _ _ ⟨j, σ.trans τ, x, a, congrArg τ b, congrArg (S τ) s⟩).symm))
  choose w hw using fun i j => mem_bot.1 (aIdentity_16 ⊥ fun τ _ => congrFun₂ (r τ) i j)
  obtain rfl : (of w).map (algebraMap ℚ ℂ) = ω := Matrix.ext hw
  have h := (scalarColumnImageEqToReal _ _ _).2 fun i => g _ _ (f i)
  have u := @Matrix.map_injective (Fin D.n) (Fin D.n) _ _ _ (algebraMap ℚ ℂ).injective
  refine ⟨of w, fun x => u (Matrix.map_mul.trans (Eq.trans ?_ Matrix.map_mul.symm)), u ((aevalIdentity_47 _ _ _).trans
    (((aevalIffEval_3 e h).2 fun i => ?_).trans (Matrix.map_zero _ (map_zero _)).symm)), fun μ v a b => ?_⟩
  · exact algebraMapIdentity_2 (c := D.L.c) (algebraMap ℚ ℂ) x ▸ c _
  · obtain ⟨j, σ, x, a, b, s⟩ := f i
    rw [eval_map_algebraMap, ← b]
    exact (aeval_algHom_apply σ.toRingHom.toRatAlgHom θ _).trans (by rw [minpoly.aeval, map_zero])
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (show P' *ᵥ v ≠ 0 from fun s => a (by rw [← one_mulVec v, ← e, ← mulVec_mulVec, s, mulVec_zero]))
    obtain ⟨j, σ, x, -, s, -⟩ := f i
    exact ⟨σ, s.trans (co e h b hi)⟩
theorem absoluteValueEqNorm (r : ℕ) [Fact r.Prime] : ∃ j : PadicAlgCl r →+* ℂ, ∀ σ : valuationSubringArithmeticAction, ∃ ν : AbsoluteValue ℂ ℝ, IsNonarchimedean ν ∧ ν r < 1 ∧
    ∀ a, ν (σ.symm.toRingHom.comp j a) = ‖a‖ := by
  obtain ⟨j⟩ := ToMonoidHomUnderTheory.ContinuousMapMemZmultiplesOfPrimeTheory.topEqAlg r
  refine ⟨j.symm.toRingHom.comp (ToMonoidHomUnderTheory.ContinuousMapMemZmultiplesOfPrimeTheory.co r), fun σ => ⟨(NormedField.toAbsoluteValue ℂ_[r]).comp (f := (σ.trans j).toRingHom)
    (σ.trans j).injective, fun a b => (congrArg norm (map_add (σ.trans j) a b)).trans_le (IsUltrametricDist.norm_add_le_max _ _),
    ((congrArg norm ((map_natCast (σ.trans j) r).trans (map_natCast (ToMonoidHomUnderTheory.ContinuousMapMemZmultiplesOfPrimeTheory.co r) r).symm)).trans (ToMonoidHomUnderTheory.ContinuousMapMemZmultiplesOfPrimeTheory.normIdentity_34 r _)).trans_lt ?_,
    fun a => (congrArg norm ((σ.trans j).apply_symm_apply (ToMonoidHomUnderTheory.ContinuousMapMemZmultiplesOfPrimeTheory.co r a))).trans (ToMonoidHomUnderTheory.ContinuousMapMemZmultiplesOfPrimeTheory.normIdentity_34 r a)⟩⟩
  rw [← map_natCast (algebraMap ℚ_[r] _), norm_algebraMap']
  exact Padic.norm_p_lt_one
theorem factorialBound {D : Dt} {U E} (q : StarIdentityConstantCoeffCondition D.L.c) (f : Top.SubfieldWittVectorCondition D U) (p : Top.submoduleInProof_22 D E) (r : ℕ) [Fact r.Prime]
    (oneLtLog : Top.InjInjectivePadicValNatData r (Module.finrank ℚ U) E) : MulFinTwoEtaFinTwoTheory.ContainsSpecialLinearImpl D r U := by
  obtain ⟨θ, it, t1, ω, w1Impl, w2Impl, submoduleExpSym⟩ := existsIsIntegralStar p q
  obtain ⟨j, hj⟩ := absoluteValueEqNorm r
  refine q.factorialBound (k := PadicAlgCl r) f.2 f.1 w1Impl (minpoly.irreducible it).separable w2Impl fun μ v v0 e g g1 g2 α z => ?_
  obtain ⟨σ, hσ⟩ := submoduleExpSym (j μ) (j ∘ v) (fun t => v0 (funext fun i => (map_eq_zero j).1 (congrFun t i))) (by
    rw [show ω.map (algebraMap ℚ ℂ) = ((ω.map (algebraMap ℚ ℚ_[r])).map (algebraMap _ (PadicAlgCl r))).map j by ext; simp, ← mapMatrixIdentity_7, e]
    exact funext fun _ => map_mul j _ _)
  obtain ⟨ν, n1, n2Impl, toNNRealSubmodule⟩ := hj σ
  refine aevalIdentity_328 _ ν toNNRealSubmodule μ (fun g g1 g2 x x0 ε ε0 => ?_) g1 g2 z
  obtain ⟨b, b1Impl, b2Impl, b3Impl⟩ := oneLtLog ν n1 n2Impl g g1 g2 x x0 ε ε0
  obtain ⟨s, rfl⟩ := t1 b b1Impl b2Impl
  exact ⟨s, by rwa [show σ.symm.toRingHom.comp j μ = θ from (congrArg σ.symm hσ.symm).trans (σ.symm_apply_apply θ)]⟩
theorem addBoundFactorialBound : MulFinTwoEtaFinTwoTheory.TopPrimeCondition := fun _ U ⟨f, _, p, _, r, hr, addBound, oneLtLog⟩ =>
  have := Fact.mk hr
  ⟨r, this, by omega, fun _ hy m => ⟨U, ⟨hy, f.1, m⟩, factorialBound (mapMatrixPiEqSumUniv hy) f p r oneLtLog⟩⟩

end PureShimura.NumberFieldLamCondition

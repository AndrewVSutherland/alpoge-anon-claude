import P.EffectiveAbelianVarieties.ThetaValueHeights.ValuationLtOne
import P.EffectiveAbelianVarieties.RationalPeriodLattices.ValuationIdentityNeForm
import P.EffectiveAbelianVarieties.AnalyticCones.RingHomIff
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.NormedField

namespace ExplicitAbelianVarieties.ThetaHeights.RealCondition_3

open ThetaCharacteristics.K ChartsAndUniformization GaloisIsCommMonObjOfIsProperOfTheory

variable {K : snocLast} {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {m g k : ℕ} {c : MatrixLinearIndependentCondition A.X (Fin m)}
  {u : (Fin g → ℂ) →+ Pt A (e.comp (algebraMap K AlgebraicNumbers))}

theorem vIdentity_31 (Z : MatrixLinearCoverActionData c u k)
    (period : ∀ l, Z.cover l = 0 → ∀ a, valuationLtOne_7 Z (a + l) = ex (256 * sym a l) • valuationLtOne_7 Z a)
    (differentiableAtGtTop : ∀ i, OpensDifferentiableAtToMulData Z.Ω 256 fun a => valuationLtOne_7 Z a i) (ne : ∀ a, (fun p => valuationLtOne_7 Z a (.inl p)) ≠ 0)
    {v : ElimCarrier g m → ℂ} (hvImpl : v ≠ 0)
    (h : ∀ P : MvPolynomial (ElimCarrier g m) ℂ, (∀ a (c : ℂ), MvPolynomial.eval (c • valuationLtOne_7 Z a) P = 0) →
      MvPolynomial.eval v P = 0) :
    ∃ (a : V (Fin g)) (c : ℂ), v = c • valuationLtOne_7 Z a := by
  classical
  obtain ⟨R, hR⟩ := Z.pNeEval.algebraMapEqAeval
  choose f hf e using differentiableAtGtTop
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Fin g → ℂ) → ElimCarrier g m → ℂ, ∀ z i, ψ z i = f i z := ⟨_, fun _ _ => rfl⟩
  have subRightInProof : Differentiable ℂ ψ := differentiable_pi.2 fun i => by
    simpa only [hψ] using hf i
  have value (a : V (Fin g)) :
      valuationLtOne_7 Z a = ex (((256 : ℝ) : ℂ) * (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Z.Ω a)) • ψ (R a) := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, hψ, hR]
    exact e i a
  have theta (z : Fin g → ℂ) (b : toLexInProof (Fin g) 4) : ψ z (.inr b) = periodPair 4 Z.Ω ((4 : ℂ) • z) b := by
    obtain ⟨a, rfl⟩ := R.surjective z
    have h2 : inlIdentity 4 Z.Ω (4 • a) =
        ex (((256 : ℝ) : ℂ) * (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Z.Ω a)) • periodPair 4 Z.Ω ((4 : ℂ) • mapsToIdentity Z.Ω a) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, Z.pNeEval.inlIdentityEqPow, Prod.smul_fst, symEq_2, smulFstSmulSndEq]
      congr 2
      · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
        push_cast
        ring
    have h1 := congrFun (value a) (.inr b)
    rw [Pi.smul_apply, smul_eq_mul, valuationLtOne_7, Sum.elim_inr, h2, Pi.smul_apply, smul_eq_mul] at h1
    rw [← hR] at h1
    exact (mul_left_cancel₀ (valueNeZero_7 _) h1).symm
  have ne' (z : Fin g → ℂ) : ψ z ≠ 0 := by
    obtain ⟨a, rfl⟩ := R.surjective z
    intro h0
    refine ne a (funext fun p => ?_)
    have h1 := congrFun (value a) (.inl p)
    rw [h0, smul_zero] at h1
    exact h1
  obtain ⟨B, hB, cover⟩ := ChartsAndUniformization.isCompactEqAdd (n := Fin g)
  have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Z.ne_zero
  have compact : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ z ∈ Set.univ, ∃ w ∈ C, ∃ c : ℂ, ψ z = c • ψ w := by
    refine ⟨(fun x => R ((k : ℝ) • x)) '' B, hB.image (R.continuous.comp (continuous_const_smul _)),
      Set.subset_univ _, fun z _ => ?_⟩
    obtain ⟨a, rfl⟩ := R.surjective z
    obtain ⟨x, hx, l, hl⟩ := cover ((k : ℝ)⁻¹ • a)
    have ha : (k : ℝ) • x + k • weierstrassPIdentity l = a := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← smul_add, ← hl, smul_inv_smul₀ k₀]
    have p := period (k • weierstrassPIdentity l) (Z.exponent l) ((k : ℝ) • x)
    rw [ha, value, value, smul_smul, ← eq_inv_smul_iff₀ (valueNeZero_7 _), smul_smul] at p
    exact ⟨_, ⟨x, hx, rfl⟩, _, p⟩
  have E := addSubgroupInProof_9 Z.pNeEval (by decide : Even 4) four_ne_zero
  let π : (ElimCarrier g m → ℂ) →L[ℂ] (toLexInProof (Fin g) 4 → ℂ) :=
    ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (.inr b)
  have comp : (fun z => π (ψ z)) = fun z => periodPair 4 Z.Ω ((4 : ℂ) • z) :=
    funext fun z => funext fun b => theta z b
  have imm (z : Fin g → ℂ) (_ : z ∈ Set.univ) (t : Fin g → ℂ) (c : ℂ) (ht : fderiv ℂ ψ z t = c • ψ z) : t = 0 := by
    have d1 : HasFDerivAt (fun z => periodPair 4 Z.Ω ((4 : ℂ) • z))
        ((fderiv ℂ (periodPair 4 Z.Ω) ((4 : ℂ) • z)).comp ((4 : ℂ) • ContinuousLinearMap.id ℂ (Fin g → ℂ))) z :=
      (E.differentiable _).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul (4 : ℂ))
    have d2 : HasFDerivAt (fun z => π (ψ z)) (π.comp (fderiv ℂ ψ z)) z :=
      π.hasFDerivAt.comp z (subRightInProof z).hasFDerivAt
    rw [comp] at d2
    have d3 := DFunLike.congr_fun (d1.unique d2) t
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, ht, map_smul] at d3
    have h4 := E.matrixIsSymm ((4 : ℂ) • z) ((4 : ℂ) • t) c (by
      rw [map_smul, d3]
      exact congrArg (c • ·) (congrFun comp z))
    exact (smul_eq_zero.1 h4).resolve_left (by norm_num)
  have cone : Cone Set.univ ψ := ⟨isOpen_univ, isPreconnected_univ,
    analyticOnNhdInProof isOpen_univ subRightInProof.differentiableOn, fun z _ => ne' z, compact, imm⟩
  obtain ⟨z, -, c, hc⟩ := cone.ringHomIff hvImpl fun P hP => h P fun a c => by
    rw [value, smul_smul]
    exact hP _ trivial _
  obtain ⟨a, rfl⟩ := R.surjective z
  refine ⟨a, c * (ex (((256 : ℝ) : ℂ) * (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Z.Ω a)))⁻¹, ?_⟩
  rw [hc, value, smul_smul, mul_assoc, inv_mul_cancel₀ (valueNeZero_7 _), mul_one]

end ExplicitAbelianVarieties.ThetaHeights.RealCondition_3

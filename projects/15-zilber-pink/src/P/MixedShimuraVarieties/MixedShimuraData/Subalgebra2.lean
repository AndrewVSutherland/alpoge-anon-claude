import P.MixedShimuraVarieties.MixedShimuraData.RelativeInequalityAt
import P.MixedShimuraVarieties.MixedShimuraData.MulSelfPosSumUnivSucc
import P.MixedShimuraVarieties.MixedShimuraData.SubringCoefficientNormMap2
import P.MixedShimuraVarieties.JacobiForms.ToCMulVecLin
import P.MixedShimuraVarieties.CutOutByForms.TransitionMap
import P.MixedShimuraVarieties.JacobiForms.ForAllDataCondition

set_option autoImplicit false
noncomputable section
namespace MixedShimura.SiegelModel
open Matrix Complex PureShimura Set
open SiegelModularVarieties (matrixSymplecticGroup Pt submoduleAddSubmonoid)
open OptimalSubvarieties (detEqUniv)

theorem addMembership_40 (g r : ℕ) : I • (1 : Pt (g + r)) ∈ detEqUniv g r := by
  refine ⟨isSymm_one.smul I, ?_⟩
  rw [show (I • (1 : Pt (g + r))).submatrix (Fin.castAdd r) (Fin.castAdd r) = I • (1 : Pt g) from
    Matrix.ext fun i j => by simp [one_apply, (Fin.castAdd_injective g r).eq_iff]]
  refine ⟨isSymm_one.smul I, ?_⟩
  rw [show (I • (1 : Pt g)).map im = 1 from Matrix.ext fun i j => by by_cases h : i = j <;> simp [one_apply, h]]
  exact PosDef.one

theorem existsRelativeInequalityAt_3 (a : SubmoduleFrameSubalgebraEmbGraphData) {n g r : ℕ} {𝔲 : OptimalSubvarieties.Sub r} {D : Datum n} {ρ : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ} (p : PbImpl 𝔲 D ρ)
    {T : Pt (g + r)} (h : T ∈ detEqUniv g r) : ∃ μ, ComplexStructureMatchesParam ρ T μ := by
  obtain ⟨𝔭, q, s⟩ := (a.l.extInProof_3 g r).2.1
  obtain ⟨x, e⟩ := (Submodule.span_le (p := LinearMap.range (finrankLeMinpoly ρ ℂ))).2 (by
    rintro _ ⟨A, m, rfl⟩
    obtain ⟨x, rfl⟩ := (p.mulMemLinearMap A).1 ((q A).1 m)
    exact ⟨_, EqTsubOfAddEqFromColsZeroTheory.mvPolynomialIdentity_144 ρ x⟩) (s T h).1.2.2
  exact ⟨(2 * I)⁻¹ • x, h, by rw [map_smul, smul_inv_smul₀ (by simp), e]⟩

theorem eqvInProof_43 {n : ℕ} (D : Datum n) (Γ : Subgroup (memPts n)) (μ : MatrixMvPolynomialCondition n ℂ) : Eqv D Γ μ μ :=
  ⟨1, one_mem _, 0, zero_mem _, by
    rw [L.valueEqZero, add_zero, mul_one, show (1 : memPts n).1.map (Int.cast : ℤ → ℂ) = 1 from L.idealIdentityEqOne, one_mulVec]⟩

theorem subfieldIff (a : SubmoduleFrameSubalgebraEmbGraphData) (existsMvPolynomialIdeal : SubmoduleFilterCondition) (toAffinePoint : PrimeMatrixCondition) (pt : FamIsAlgClosedCondition) (isIntegralDistinct : SubringCharZeroCondition_4) (fr : MatrixIsHomogeneousCondition) (c1 : MvPolynomialAlgebraicNumbers) (c2 : C2Impl) (aevalNeEval : CharZeroIsAlgClosedCondition_11) (psImpl : ClosedFormsCondition) :
    MatrixMatrixCondition_3 := fun g => by
  obtain ⟨M₀, M0, go⟩ := a.b.extInProof_13 g
  refine ⟨M₀, M0, fun M m0 m1 r 𝔲 𝒟 => ?_⟩
  obtain ⟨c, 𝒯, go⟩ := go M m0 m1
  have submoduleInProof_8 := a.b.extInProof_2 g r M c 𝒯 go
  obtain ⟨n, D, ρ, p⟩ := existsMvPolynomialIdeal g r 𝔲 𝒟.symm
  choose! ε hε using fun T => existsRelativeInequalityAt_3 a p (T := T)
  have u1 : ∀ {T μ}, ComplexStructureMatchesParam ρ T μ → ε T = μ := fun h => (toAffinePoint n g r 𝔲 D ρ p ℂ).1
    (smul_right_injective _ (show 2 * I ≠ 0 by simp) ((hε _ h.1).2.symm.trans h.2))
  have primrecGtUnpair : ∀ {T T' μ}, ComplexStructureMatchesParam ρ T μ → ComplexStructureMatchesParam ρ T' μ → T = T' := fun h h' =>
    OptimalSubvarieties.ModelSequenceOfBlowupsCondition.injectiveLeCard (a.l.extInProof_9 g r _ h.1).1 (a.l.extInProof_9 g r _ h'.1).1 (h.2.trans h'.2.symm)
  have h₀ := hε _ (addMembership_40 g r)
  generalize ε (I • 1) = μ₀ at h₀
  obtain ⟨p0, p1⟩ := pt n g r 𝔲 D ρ _ _ p h₀
  obtain ⟨Γ, ar, im⟩ := isIntegralDistinct n g r 𝔲 D ρ _ _ p h₀ (OptimalSubvarieties.subgroupInProof_5 g r M) (fun β h => ((submoduleInProof_8.mem β).1 h).1)
    (submoduleInProof_8.fin.imp fun G h β b => (h β b).2)
  replace c1 := c1 n g r 𝔲 D ρ _ _ p h₀ M c 𝒯 Γ go im
  replace c2 := c2 n g r 𝔲 D ρ _ _ p h₀ M c 𝒯 Γ go im 𝒟
  obtain ⟨e1, e2⟩ := aevalNeEval n g r 𝔲 D ρ _ _ p h₀ M c 𝒯 Γ go im
  replace psImpl := (psImpl n D μ₀ p0 Γ ar).1
  have minpolyIdentity : ∀ T ∈ detEqUniv g r, ε T ∈ hermitianDomain D μ₀ := fun T h => (p1 _).2 ⟨T, hε T h⟩
  have ijImpl : InjOn ε (detEqUniv g r) := fun T h T' h' e => primrecGtUnpair (hε T h) (e ▸ hε T' h')
  have integrableGt : ∀ S ⊆ detEqUniv g r, ε '' S = {μ | ∃ T ∈ S, ComplexStructureMatchesParam ρ T μ} := fun S s => Set.ext fun μ =>
    ⟨fun ⟨T, t, e⟩ => ⟨T, t, e ▸ hε T (s t)⟩, fun ⟨T, t, e⟩ => ⟨T, t, u1 e⟩⟩
  have om : ∀ 𝔥 T, SiegelModularVarieties.fixedFieldMemIcc (OptimalSubvarieties.subgroupInProof_5 g r M) (OptimalSubvarieties.submoduleSubmodule 𝔥 T) ⊆ detEqUniv g r := by
    rintro 𝔥 T _ ⟨γ, b, T', t, rfl⟩
    exact OptimalSubvarieties.arithmeticActionMembership a.G a.l ((submoduleInProof_8.mem γ).1 b).1 t.1
  refine ⟨n, D, μ₀, Γ, ε, p0, ar, ⟨minpolyIdentity, ijImpl, fun μ m => ((p1 μ).1 m).imp fun T t => ⟨t.1, u1 t⟩⟩, (fr n g r 𝔲 D ρ _ _ p h₀).1,
    fun T h T' h' => (e1 T _ _ (hε T h)).trans ⟨fun ⟨T'', t, e⟩ => primrecGtUnpair e (hε T' h') ▸ t, fun t => ⟨T', t, hε T' h'⟩⟩,
    fun W w => ⟨?_, fun h => ?_⟩, ?_, fun S' s => ?_⟩
  · rintro ⟨𝒮, s, rfl⟩
    refine (psImpl _).2 ⟨⟨{F ∈ castGtDet D μ₀ | ∃ f ∈ 𝒮, ∀ T μ, ComplexStructureMatchesParam ρ T μ → F μ = f T}, fun F h => h.1, Set.ext fun μ => ⟨?_, fun h => ?_⟩⟩,
      Subset.antisymm ?_ fun μ h => ⟨μ, h, eqvInProof_43 D Γ μ⟩⟩
    · rintro ⟨T, t, rfl⟩
      exact ⟨minpolyIdentity T t.1, fun F ⟨_, f, b, e⟩ => (e T _ (hε T t.1)).trans (t.2 f b)⟩
    · obtain ⟨T, t⟩ := (p1 μ).1 h.1
      refine ⟨T, ⟨t.1, fun f b => ?_⟩, u1 t⟩
      obtain ⟨F, k, e⟩ := c2 f (s b)
      exact (e T μ t).symm.trans (h.2 F ⟨k, f, b, e⟩)
    · rintro μ ⟨_, ⟨T, t, rfl⟩, e⟩
      obtain ⟨T', o, t'⟩ := (e1 T _ μ (hε T t.1)).1 e
      exact ⟨T', ⟨t'.1, fun f b => (OptimalSubvarieties.JacobiForms.evalIff_2 (s b) ((𝒟.sep T t.1 T' t'.1).2 o)).2 (t.2 f b)⟩, u1 t'⟩
  · have q := (((a.b.conjInProof_4 g r M c 𝒯 go 𝔲 𝒟).2.1 ⊤).2.1 W).2
    rw [Subfield.coe_top] at q
    refine q ⟨⟨{f ∈ SiegelModularVarieties.F.isHomogeneousIdentity (OptimalSubvarieties.co M) | ∀ T ∈ W, f T = 0}, fun f b => b.1, Set.ext fun T =>
      ⟨fun t => ⟨w t, fun f b => b.2 T t⟩, fun t => ?_⟩⟩, fun T t T' t' => ?_⟩
    · obtain ⟨𝒮, s, e⟩ := h
      refine (ijImpl.mem_image_iff w t.1).1 (e.ge ⟨minpolyIdentity T t.1, fun F b => ?_⟩)
      obtain ⟨𝒰, k, z⟩ := c1 F (s b)
      obtain ⟨μ, i, j⟩ := z.ge ⟨t.1, fun f o => t.2 f ⟨k o, fun Z y =>
        (z.le ⟨_, hε Z (w y), (e.le ⟨Z, y, rfl⟩).2 F b⟩).2 f o⟩⟩
      exact u1 i ▸ j
    · exact (ijImpl.mem_image_iff w t'.1).1 (((psImpl _).1 h).2.le ⟨_, ⟨T, t, rfl⟩, (e1 T _ _ (hε T (w t))).2
        ⟨T', ⟨1, one_mem _, T', t', (OptimalSubvarieties.arithmeticActionEqEval _).symm⟩, hε T' t'.1⟩⟩)
  · rintro _ ⟨𝔥, T, b, k, rfl⟩
    exact ⟨om 𝔥 T, (e2 _).2 ⟨𝔥, T, b, k, integrableGt _ (om 𝔥 T)⟩⟩
  · obtain ⟨𝔥, T, b, k, rfl⟩ := (e2 S').1 s
    exact ⟨_, ⟨𝔥, T, b, k, rfl⟩, integrableGt _ (om 𝔥 T)⟩

theorem forAllData_18 (d : MatrixMatrixCondition_3) (H : ZilberPink) : OptimalSubvarieties.UnivSubgroupCondition OptimalSubvarieties.ForAllDataInProof := fun g => by
  obtain ⟨M₀, M0, d⟩ := d g
  refine ⟨M₀, M0, fun M m0 m1 r 𝔲 𝒟 V v _ => ?_⟩
  obtain ⟨n, D, μ₀, Γ, ε, p, ar, b, -, -, c, s1, s2⟩ := d M m0 m1 r 𝔲 𝒟
  have k : ∀ W ⊆ detEqUniv g r, W = detEqUniv g r ∩ ε ⁻¹' (ε '' W) := fun W w =>
    ((inter_comm _ _).trans (b.injOn.preimage_image_inter w)).symm
  refine (C.subringCoefficientNormMap (𝓕 := 𝒟.isHomogeneousIdentity) (S := 𝒟.subMembershipSubalgebra) (R := fun p q => q ∈ detEqUniv g r ∧ Eqv D Γ (ε p) (ε q)) b.image_eq
    (fun W w => (c _ inter_subset_left).2 ?_) (fun W w => ?_) (fun W => ⟨fun w => ⟨_, (s1 W w).2, k W (s1 W w).1⟩, ?_⟩)
    (fun _ _ _ => Iff.rfl) (H n D μ₀ Γ p ar)).2.1 V v
  · rwa [image_inter_preimage, b.image_eq, inter_eq_right.2 (w.elim fun T t => t.2.le.trans (sep_subset _ _))]
  · have u : W ⊆ detEqUniv g r := w.elim fun T t => t.2.le.trans (sep_subset _ _)
    exact ⟨_, (c W u).1 w, k W u⟩
  · rintro ⟨W', w, rfl⟩
    obtain ⟨S, u, rfl⟩ := s2 W' w
    exact k S (s1 S u).1 ▸ u

theorem subalgebraInProof_152 (pairIdentitySubmoduleMatrix_2 : OptimalSubvarieties.ForAllDataSubgroupConditionCondition) (pairIdentitySubmoduleMatrix : OptimalSubvarieties.JacobiForms.ForAllDataCondition_2) (d : MatrixMatrixCondition_3) : SubgroupConditionCondition_2 := fun H => ⟨pairIdentitySubmoduleMatrix_2 (forAllData_18 d H), pairIdentitySubmoduleMatrix (forAllData_18 d H)⟩
end MixedShimura.SiegelModel

module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.GPointConditionCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition_2
open MvPolynomial Pointwise

theorem subMemSubring_2 (S : UltrafilterTendstoTendstoCharZero) {Ω C : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] {submoduleBinaryPolynomial : S.G.Point Ω} {ξ : Fin (S.r + 1) → Ω} (hPW : submoduleBinaryPolynomial.SrcCompatAevalIffTgtData ξ)
    {IntermediateFieldCondition_2 : S.G.Point C} {η : Fin (S.r + 1) → C} (hqcImpl : IntermediateFieldCondition_2.SrcCompatAevalIffTgtData η) (homogeneousInProof_3 : MvPolynomialAevalCondition_3 C ξ η)
    {H : AddSubgroup (S.G.Point S.E)}
    (hH : S.supportMatrix (submoduleBinaryPolynomial - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) IntermediateFieldCondition_2) = H)
    (hstab : H ≤ S.addSubgroupPoint submoduleBinaryPolynomial) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (hσ : Homogeneous σ)
    (subringInProof_511 : submoduleBinaryPolynomial.subringInProof_3 σ) (A : Subalgebra S.E Ω) (φ : A →ₐ[S.E] S.E) (hAMembership_2 : ∀ l, ξ l ∈ A)
    (algebraMapInProof_165 : ∀ l, algebraMap C Ω (η l) ∈ A) {P Q : S.G.Point S.E} (hP : P.SrcCompatAevalIffTgtData fun l => φ ⟨ξ l, hAMembership_2 l⟩)
    (hQ : Q.SrcCompatAevalIffTgtData fun l => φ ⟨algebraMap C Ω (η l), algebraMapInProof_165 l⟩) : P - Q ∈ H ∧ ∀ b ∈ H, (Q + b).subringInProof_3 σ := by
  classical
  have hMvPolynomial_9 : ∀ (t : Fin (S.r + 1) → A) (q : MvPolynomial (Fin (S.r + 1)) S.E),
      aeval (fun l => (t l : Ω)) q = 0 → aeval (fun l => φ (t l)) q = 0 := by
    intro t q hq
    have h2 : A.val (aeval t q) = aeval (fun l => (t l : Ω)) q :=
      DFunLike.congr_fun (MvPolynomial.comp_aeval t A.val) q
    have h1 : aeval t q = 0 := Subtype.val_injective (by
      change A.val (aeval t q) = A.val 0
      rw [h2, hq, map_zero])
    have h3 : φ (aeval t q) = aeval (fun l => φ (t l)) q := DFunLike.congr_fun (MvPolynomial.comp_aeval t φ) q
    rw [← h3, h1, map_zero]
  have hspec : ∀ {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] (X : S.G.Point K) (p : S.G.Point S.E)
      (t : Fin (S.r + 1) → K) (s : Fin (S.r + 1) → S.E), X.SrcCompatAevalIffTgtData t → p.SrcCompatAevalIffTgtData s →
      (∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval t q = 0 → aeval s q = 0) → X.Specialises S.E p := by
    intro K _ _ _ X p t s hX hp h q e hq h0
    have coeffInProof_59 : Homogeneous (fun _ : Unit => q) := fun _ => ⟨e, hq⟩
    have h1 := (hX.subringIffEval coeffInProof_59).1 (fun _ => h0) ()
    exact (hp.subringIffEval coeffInProof_59).2 (fun _ => h q h1) ()
  obtain ⟨J, hJImpl, -⟩ := S.realEqCell A.val Subtype.val_injective φ
  have hPJ : (submoduleBinaryPolynomial, P) ∈ J := (hJImpl _ _).2 ⟨fun l => ⟨ξ l, hAMembership_2 l⟩, hPW, hP⟩
  have realInProof_73 : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) IntermediateFieldCondition_2, Q) ∈ J :=
    (hJImpl _ _).2 ⟨fun l => ⟨algebraMap C Ω (η l), algebraMapInProof_165 l⟩, S.G.pointGtHIdentityGt S.homogeneous _ hqcImpl, hQ⟩
  obtain ⟨t, hOneIdentity_18, hSubMem⟩ := (hJImpl _ _).1 (J.sub_mem hPJ realInProof_73)
  refine ⟨?_, fun b hb => ?_⟩
  · have h : P - Q ∈ S.supportMatrix (submoduleBinaryPolynomial - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) IntermediateFieldCondition_2) :=
      hspec _ _ _ _ hOneIdentity_18 hSubMem fun q hq => hMvPolynomial_9 t q hq
    rw [hH] at h
    exact h
  ·
    have hSupportMatrixEqBy : Q ∈ S.supportMatrix submoduleBinaryPolynomial := by
      refine hspec _ _ _ _ hPW hQ fun q hq => hMvPolynomial_9 (fun l => ⟨algebraMap C Ω (η l), algebraMapInProof_165 l⟩) q ?_
      have h1 : aeval η (map (algebraMap S.E C) q) = 0 := homogeneousInProof_3 _ (by rw [aeval_map_algebraMap]; exact hq)
      rw [aeval_map_algebraMap] at h1
      change aeval (algebraMap C Ω ∘ η) q = 0
      rw [aeval_algebraMap_apply, h1, map_zero]
    have hbs : b +ᵥ S.supportMatrix submoduleBinaryPolynomial = S.supportMatrix submoduleBinaryPolynomial := AddAction.mem_stabilizer_iff.1 (hstab hb)
    have hQb : Q + b ∈ S.supportMatrix submoduleBinaryPolynomial := by
      rw [← hbs, add_comm]
      exact Set.vadd_mem_vadd_set hSupportMatrixEqBy
    intro i
    obtain ⟨e, he⟩ := hσ i
    have h := hQb (map (algebraMap S.k S.E) (σ i)) e (he.map _) (by rw [aeval_map_algebraMap]; exact subringInProof_511 i)
    rwa [aeval_map_algebraMap] at h

end Corollaries.LogCotangent.GPointConditionCondition_2

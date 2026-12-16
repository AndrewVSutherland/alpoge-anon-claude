import P.EffectiveFaltingsCosets.GroupSchemeLogForms.ProofCondition2
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.MatrixIdentitySpan2

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField MvPolynomial Corollaries.LogCotangent SubgroupOfCondition_2
  GroupConditionCondition

namespace CorollariesLogCotangentCondition_22

theorem primeCondition_20 {k : Type} [Field k] {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) k}
    {ω : LogForms ρ} (G : ω.GroupLaw) (hΛ : ∀ b, ω.Λ b = ∅) : G.PrimeCondition_9 := by
  refine ⟨∅, fun L _ _ O _ n P x y _ hx _ _ => ?_⟩
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun l => O.valuation (x l)) Finset.univ_nonempty
  have hxb : x b ≠ 0 := by
    intro h0
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
    have h1 := hb l (Finset.mem_univ _)
    rw [h0, map_zero, le_zero_iff, map_eq_zero] at h1
    exact hl h1
  refine ⟨b, hΛ b, hxb, fun l => ?_⟩
  rw [← O.valuation_le_one_iff, div_eq_mul_inv, map_mul, map_inv₀]
  calc O.valuation (x l) * (O.valuation (x b))⁻¹ ≤ O.valuation (x b) * (O.valuation (x b))⁻¹ :=
        mul_le_mul_left (hb l (Finset.mem_univ _)) _
    _ = 1 := mul_inv_cancel₀ ((map_ne_zero _).2 hxb)

theorem toAddSubgroupDistinct {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) {Γ Γ₀ : Subgroup M}
    (h : ∀ Q ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ Q ^ n ∈ Γ₀) :
    ∀ v ∈ Γ.toAddSubgroup.map f.toAddMonoidHom, ∃ n : ℕ, n ≠ 0 ∧ n • v ∈ Γ₀.toAddSubgroup.map f.toAddMonoidHom := by
  rintro _ ⟨Q, hQ, rfl⟩
  obtain ⟨n, hn, hNatDegreeEqLeAntisymm⟩ := h (Additive.toMul Q) hQ
  refine ⟨n, hn, ⟨.ofMul (Additive.toMul Q ^ n), hNatDegreeEqLeAntisymm, ?_⟩⟩
  change f (.ofMul (Additive.toMul Q ^ n)) = n • f Q
  rw [ofMul_pow, ofMul_toMul, map_nsmul]

end CorollariesLogCotangentCondition_22

open CorollariesLogCotangentCondition_22 in
theorem cutPresentation_2 : CorollariesLogCotangentCondition_22 := by
  intro valuationConditionIff aevalAevalInProof cut presentation matrixIdentity_5 K _ A X hX Γ Γ₀ hoInProof hdivImpl
  obtain ⟨m, ⟨c⟩⟩ := valuationConditionIff K A
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (lamNeZero c)
  obtain ⟨n', σ, hEqInvOfMulEqOneLeftIdentity, hσ⟩ := cut K A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := mvPolynomialIffEtaleCoordinates aevalAevalInProof presentation c
  haveI : IsAlgClosure K Algebraic := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨s, hs⟩ := matrixIdentity_5 K r (Fin n) (Fin n') ρ hρ ω G span closed (primeCondition_20 G hΛ) Algebraic
    (fun i => map (algebraMap K Algebraic) (σ i)) (fun i => (hEqInvOfMulEqOneLeftIdentity i).imp fun _ h => h.map _)
    (Γ.toAddSubgroup.map f.toAddMonoidHom) (Γ₀.toAddSubgroup.map f.toAddMonoidHom) (toAddSubgroupToAddMonoidHom f hoInProof)
    (toAddSubgroupDistinct f hdivImpl)
  classical
  refine ⟨s.image fun a => ((f.symm a.1).toMul, preimageImpl f a.2), fun P => ?_⟩
  have on : (f (.ofMul P)).subringInProof_3 (fun i => map (algebraMap K Algebraic) (σ i)) ↔ Set.range P.left ⊆ X := by
    rw [← subringIffEval hf hσ P]
    simp only [LogForms.Point.subringInProof_3, aeval_map_algebraMap]
  have mem : f (.ofMul P) ∈ Γ.toAddSubgroup.map f.toAddMonoidHom ↔ P ∈ Γ := by
    rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply]
    rfl
  rw [← mem, ← on, hs]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨_, Finset.mem_image_of_mem _ ha, (toMulIffOfMul f a P).2 h⟩
  · rintro ⟨_, hb, h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨a, ha, (toMulIffOfMul f a P).1 h⟩

namespace GrpOverSpecDomainData

open CorollariesLogCotangentCondition_22 in
theorem cutPresentation_2 : CorollariesLogCotangentCondition_22 := by
  intro ext embeds embedsSat valuationConditionIff sat matrixIdentity_5 K _ G X hX Γ Γ₀ hoInProof hdivImpl
  obtain ⟨r, n, ρ, T, E, ψ, hρ, hchart, hψ⟩ := ext K G
  obtain ⟨r', n', ρ', T', φ, o, e, ω, h, hLamBound_4, hφ, h0, hΛ, dirInProof_11⟩ := embeds K r (Fin n) ρ hρ T hchart G.t E
  obtain ⟨H, span, closed, hH⟩ := embedsSat K r' (Fin n') ρ' hLamBound_4 T' o e h0 ω h hΛ dirInProof_11
  have existsHyperfilterGerm : H.PrimeCondition_9 :=
    sat K r (Fin n) ρ hρ T hchart G.t E r' (Fin n') ρ' hLamBound_4 T' φ hφ ω H hΛ hH
  let ψ' : ∀ (R : Type) [CommRing R] [Algebra K R],
      T'.Pt R ≃+ Additive (Over.mk (specMap (algebraMap K R)) ⟶ G.X) := fun R _ _ => (φ R).symm.trans (ψ R)
  have hψ' : ∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : T'.Pt R),
      (ψ' S (T'.map f P)).toMul.left = specMap (f : R →+* S) ≫ (ψ' R P).toMul.left := by
    intro R S _ _ _ _ f P
    obtain ⟨Q, rfl⟩ := (φ R).surjective P
    simp only [ψ', AddEquiv.trans_apply]
    rw [← hφ, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    exact hψ R S f Q
  obtain ⟨-, hCutEqMin⟩ := valuationConditionIff K G r' (Fin n') ρ' T' ψ' hψ'
  obtain ⟨eL, hELeL⟩ := hH Algebraic
  let f : Additive G.PointImpl ≃+ H.Point Algebraic := (ψ' Algebraic).symm.trans eL
  obtain ⟨n'', σ, hEqInvOfMulEqOneLeftIdentity, hσ⟩ := hCutEqMin X hX
  have on : ∀ P : G.PointImpl, (f (.ofMul P)).subringInProof_3 (fun i => map (algebraMap K Algebraic) (σ i)) ↔
      Set.range P.left ⊆ X := by
    intro P
    have hQ := (hELeL ((ψ' Algebraic).symm (.ofMul P)) _).1
      ⟨(eL ((ψ' Algebraic).symm (.ofMul P))).1.rep_nonzero, (eL ((ψ' Algebraic).symm (.ofMul P))).1.mk_rep⟩
    have key := hσ _ _ hQ
    rw [AddEquiv.apply_symm_apply, toMul_ofMul] at key
    rw [key]
    simp only [f, AddEquiv.trans_apply, LogForms.Point.subringInProof_3, aeval_map_algebraMap]
  haveI : IsAlgClosure K Algebraic := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨s, hs⟩ := matrixIdentity_5 K r' (Fin n') (Fin n'') ρ' hLamBound_4 ω H span closed existsHyperfilterGerm Algebraic
    (fun i => map (algebraMap K Algebraic) (σ i)) (fun i => (hEqInvOfMulEqOneLeftIdentity i).imp fun _ h => h.map _)
    (Γ.toAddSubgroup.map f.toAddMonoidHom) (Γ₀.toAddSubgroup.map f.toAddMonoidHom) (toAddSubgroupToAddMonoidHom f hoInProof)
    (toAddSubgroupDistinct f hdivImpl)
  classical
  refine ⟨s.image fun a => ((f.symm a.1).toMul, preimageImpl f a.2), fun P => ?_⟩
  have mem : f (.ofMul P) ∈ Γ.toAddSubgroup.map f.toAddMonoidHom ↔ P ∈ Γ := by
    rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply]
    rfl
  rw [← mem, ← on, hs]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨_, Finset.mem_image_of_mem _ ha, (toMulIffOfMul f a P).2 h⟩
  · rintro ⟨_, hb, h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨a, ha, (toMulIffOfMul f a P).1 h⟩

theorem matrixIdentityLetI : ProofCondition_6 := by
  intro matrixIdentity_5 K _ G X hX
  letI : IsCommMonObj G.X := G.comm
  obtain ⟨s, hs⟩ := matrixIdentity_5 K G X hX (CommGroup.torsion G.PointImpl) ⊥
    ⟨∅, by rw [Finset.coe_empty, Subgroup.closure_empty]⟩ fun Q (hQ : IsOfFinOrder Q) =>
      ⟨orderOf Q, hQ.orderOf_pos.ne', by rw [pow_orderOf_eq_one]; exact Subgroup.one_mem _⟩
  exact ⟨s, hs⟩

end GrpOverSpecDomainData
end AbelianSetting

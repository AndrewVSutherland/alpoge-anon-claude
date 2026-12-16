import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.RegularPluriforms.TransitionMap
set_option autoImplicit false
set_option linter.style.haveILetI false

open MvPolynomial ProjectiveVarieties.ExistsComapEqOfMemMinimalPrimesOfTheory in
theorem ProjectiveVarieties.distIdentityMinpolyIdentityMap : CramerGeneratesSolutionsGlobalData → UniformBoundsValuationIffUniformData → CoeffFrameCondition → ValuationFilterCondition_2 → UniformBoundsIsPointCondition → IsPointUniformBoundsCondition := by
  intro o u distIdentity_6 toAddEquivInProof up s N n d a b p E _ _ τ δ₀ F a0 b0Impl _ aMemIntermediateField minpolyIdentity R _ _ l S x D pt idealIdentity r ψ aevalDistinct_2
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbersImpl E).injective
  obtain ⟨s₁, mapDomainEqDegree⟩ := toAddEquivInProof E R r ψ idealIdentity aevalDistinct_2
  refine ⟨s₁ + 4, fun L _ _ _ _ ι finrankEqSubmodule w => by_contra fun h => ?_⟩
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbersImpl L).injective
  letI : Algebra AlgebraicNumbersImpl R := ((algebraMap E R).comp (algebraMap AlgebraicNumbersImpl E)).toAlgebra
  haveI : IsScalarTower AlgebraicNumbersImpl E R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have tendstoGtAtTop := aevalDistinct_2.1
  obtain ⟨e⟩ : Nonempty (Option (Fin r) ↪ Fin (s₁ + 4) × Fin r) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    nlinarith [Nat.zero_le (s₁ * r)])
  obtain ⟨M, M0, -, hM⟩ := (u.valuationInProof_5 AlgebraicNumbersImpl E R pt.frame.fg idealIdentity r ψ aevalDistinct_2 (Fin (s₁ + 4)) L ι finrankEqSubmodule).2.2 (by simp) e
  obtain ⟨Ω, _, _, j, hj, t⟩ := vEqAlgebraicIndependent (K := UniformBounds.Φ AlgebraicNumbersImpl ψ ι) h
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  obtain ⟨g, g0Impl, hg⟩ := algebraMapLeMul (algebraMap L Ω) j M0
  obtain ⟨R', _, _, i', j', li, valuationEqMatrix⟩ := mapDomainEqDegree L Ω _ ι (algebraMap L Ω) j g (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.le_add_right _ 4).trans (Nat.le_mul_of_pos_right _ tendstoGtAtTop)) finrankEqSubmodule g0Impl fun z => by
      obtain ⟨c, ν, m, q⟩ := hM z
      exact hg c ν _ (fun a => hj ⟨_, m a⟩) q
  have hom := ((o.valueEqZero_11 s N d).2 E F aMemIntermediateField.valueEqZero_17).1
  have tm : ∀ φ : E →+* Ω, toAffinePoint φ (valueEqZero_11 d F) = valueEqZero_11 d (map φ F) := fun φ => by
    obtain ⟨ε, -, hε⟩ := (o.valueEqZero_11 s N d).1
    refine funext fun β => MvPolynomial.ext _ _ fun α => ?_
    rw [hε, toAffinePoint, coeff_map, coeff_map, hε]
  obtain ⟨D1, p1⟩ := up N n d E R _ _ l S x D hom pt Ω R' _ i' idealIdentity li
  obtain ⟨D2, p2⟩ := up N n d E R _ _ l S x D hom pt Ω R' _ j' idealIdentity valuationEqMatrix
  rw [tm] at p1 p2
  obtain ⟨δ, hδ⟩ := (o.smoothHypersurfaces L Ω).2.1 1 (fun _ => j (algebraMap E L w)) (algebraicIndependent_unique_type_iff.2 t)
  have supportEqUpdate : ∀ (φ : E →+* Ω) α, (supportMonomial_4 (δ 0) (map φ F)).coeff α = δ 0 (φ (F.coeff α)) := fun φ α => by
    obtain ⟨-, -, -, -, -, -, -, -, -, m⟩ := o.aevalInProof s N Ω (map φ F)
    rw [(m L (δ 0)).1, coeff_map]
  obtain ⟨Y, hY⟩ := distIdentity_6 s N n d a b L Ω R' _ _ l l S S _ _ D1 D2 (δ 0) a0 b0Impl (((o.globalInProof s N n d a b E F).2 Ω _).2 aMemIntermediateField)
    (((o.globalInProof s N n d a b E F).2 Ω _).2 aMemIntermediateField) p1 p2 (MvPolynomial.ext _ _ fun α => (supportEqUpdate _ α).trans ((δ 0).map_algebraMap _))
  letI : Algebra E Ω := (j.comp (algebraMap E L)).toAlgebra
  refine one_ne_zero ((hδ 0 0).symm.trans ((Module.forall_dual_apply_eq_zero_iff E _).1 fun f => ?_))
  obtain ⟨D', hD⟩ := transitionMapImpl (k := AlgebraicNumbersImpl) (E := E) (δ 0) (fun c => by
    show δ 0 (j (algebraMap E L (algebraMap AlgebraicNumbersImpl E c))) = 0
    rw [← IsScalarTower.algebraMap_apply, show j (algebraMap AlgebraicNumbersImpl L c) = algebraMap L Ω (algebraMap AlgebraicNumbersImpl L c) from hj ⟨_, (UniformBounds.Φ AlgebraicNumbersImpl ψ ι).algebraMap_mem c⟩,
      Derivation.map_algebraMap]) f
  have z := minpolyIdentity D' (Y.map f) (MvPolynomial.ext _ _ fun α => by
    obtain ⟨-, -, -, -, -, m1, prodEqMul, -, -, maxLeMaxRightMap⟩ := o.aevalInProof s N E F
    obtain ⟨-, -, -, -, -, -, modelInProof, -⟩ := o.aevalInProof s N Ω (map (j.comp (algebraMap E L)) F)
    have c := supportEqUpdate (j.comp (algebraMap E L)) α
    rw [hY, modelInProof Y (fun _ => α) (l, l), (m1 Ω _).2.2.1] at c
    rw [(maxLeMaxRightMap AlgebraicNumbersImpl D').1, prodEqMul (Y.map f) (fun _ => α) (l, l), hD]
    refine (congrArg f c.symm).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ => map_smul f _ (Y q.1 q.2))
  exact (hD w).symm.trans (by rw [z]; rfl)

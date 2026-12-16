import P.ArithmeticMiyaokaYau.SlopeInequalities.FormInfFinDimData

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module FunctionFieldCurves NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

namespace ValCondition_24

theorem univIdentity_70 {s : ℕ} (e : Fin s ≃ Fin s) (h : Fin s → AlgebraicClosureCarrier) (i : Fin s) :
    ∏ j ∈ Finset.univ.erase i, h (e j) = ∏ j ∈ Finset.univ.erase (e i), h j := by
  have hm : (Finset.univ.erase i).map e.toEmbedding = Finset.univ.erase (e i) := by
    rw [Finset.map_erase, Finset.map_univ_equiv]; rfl
  rw [← hm, Finset.prod_map]; rfl

end ValCondition_24

theorem valCondition_12 : ValCondition_24 := by
  intro hp V hRT F K _ _ _ _ _ _ n C X s N b u hP hu η hη hSpanIdentity_5
  have hPoints := hRT F K n C X s N b hP
  have toSInProof : C.RationalPointInProof F (η * endInProof_2 X b) := fun γ h => by rw [map_mul, hSpanIdentity_5 γ h, hPoints.1 γ h]
  have hIs : AevalAdjoinSimpleCondition X (η * endInProof_2 X b) := (V.traceForm AlgebraicClosureCarrier K X s b hP.branch η hη).1
  apply (hp.plain F).2.2.1
  intro γ
  choose τ hτ using hP.points.intermediateFieldAlgebraicNumbers γ
  have hinj : Function.Injective τ := fun i j h => hP.points.inj (γ.injective (by rw [hτ, hτ, h]))
  let e : Fin s ≃ Fin s := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj)
  have hmapImpl := hPoints.2 _ toSInProof hIs γ
  have logHeightLeFinrank : ∀ c, γ ((algebraicIndependentEqZero X (η * endInProof_2 X b)).eval c) = (algebraicIndependentEqZero X (η * endInProof_2 X b)).eval (γ c) := fun c => by
    conv_rhs => rw [← hmapImpl]
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_hom (γ : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier) c).symm
  have hu' : ∀ i, γ (u i) = u (τ i) := fun i => hu γ i (τ i) (hτ i)
  unfold evalEqZero
  rw [map_sum]
  simp only [map_div₀, map_mul, map_prod, map_sub, logHeightLeFinrank, hτ, hu']
  refine Fintype.sum_bijective τ (Finite.injective_iff_bijective.1 hinj) _ _ (fun i => ?_)
  congr 1
  exact ValCondition_24.univIdentity_70 e (fun j => b (τ i) - b j) i

end Arithmetic.Parshin.PluricanonicalDegree

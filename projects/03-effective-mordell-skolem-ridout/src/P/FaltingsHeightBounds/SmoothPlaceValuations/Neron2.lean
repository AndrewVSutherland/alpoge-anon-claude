module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.HcoeffAlgebraMap
public import P.FaltingsHeightBounds.SmoothPlaceValuations.IntermediateFieldMemAdjoinIffDiv
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open IntermediateField Polynomial

namespace IsAlgClosedIsSeparableCondition

theorem neron (h₁ : AlgebraicIndependentAdjoinCondition_5) (h₂ : IsAlgClosedAlgebraicIndependent) : IsAlgClosedIsSeparableCondition := by
  intro k F E Ω _ _ _ _ _ _ _ _ _ _ a g T hsep hind n x hx
  haveI := hsep
  set K₀ : IntermediateField k F := adjoin k (Set.range T) with hK₀
  set t : Fin g → Ω := a ∘ T with ht
  set K : IntermediateField k Ω := adjoin k (Set.range t) with hK
  have hmapImpl : K₀.map a = K := by
    rw [hK₀, hK, IntermediateField.adjoin_map, ← Set.range_comp]
  let ψ : K₀ ≃ₐ[k] K := (IntermediateField.equivMap K₀ a).trans (IntermediateField.equivOfEq hmapImpl)
  have hψ : ∀ y : K₀, ((ψ y : K) : Ω) = a y := fun y => rfl
  have hint : ∀ y : F, IsIntegral K₀ y := Algebra.IsSeparable.isIntegral K₀
  let F' : IntermediateField K₀ F := adjoin K₀ (Set.range x)
  haveI : FiniteDimensional K₀ F' := IntermediateField.finiteDimensional_adjoin (fun y _ => hint y)
  haveI : Algebra.IsSeparable K₀ F' := Algebra.isSeparable_tower_bot_of_isSeparable K₀ F' F
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K₀ F'
  set θ : F := (α : F) with eNNRealOfReal_14
  have hAlgebraMapIdentity_14 : ∀ i, x i ∈ K₀⟮θ⟯ := by
    intro i
    have h1 : x i ∈ F' := IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩
    have h2 : (⟨x i, h1⟩ : F') ∈ K₀⟮α⟯ := by rw [hα]; trivial
    have h3 : (K₀⟮α⟯).map F'.val = K₀⟮θ⟯ := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
    rw [← h3, ← SetLike.mem_coe, IntermediateField.coe_map]
    exact ⟨_, h2, rfl⟩
  have hθ : IsIntegral K₀ θ := hint θ
  let pb := IntermediateField.adjoin.powerBasis hθ
  have hdim : pb.dim = (minpoly K₀ θ).natDegree := IntermediateField.adjoin.powerBasis_dim hθ
  let rep : Fin n → Fin pb.dim → K₀ := fun i => pb.basis.repr ⟨x i, hAlgebraMapIdentity_14 i⟩
  have hexpImpl : ∀ i, x i = ∑ j, (rep i j : F) * θ ^ (j : ℕ) := by
    intro i
    have := congrArg (fun y : K₀⟮θ⟯ => (y : F)) (pb.basis.sum_repr ⟨x i, hAlgebraMapIdentity_14 i⟩)
    simp only [pb.basis_eq_pow, IntermediateField.adjoin.powerBasis_gen, IntermediateField.coe_sum,
      IntermediateField.coe_smul, IntermediateField.coe_pow, IntermediateField.AdjoinSimple.coe_gen,
      Algebra.smul_def, IntermediateField.algebraMap_apply] at this
    exact this.symm
  have hExpEqOneLeExp_3 : ∀ i, a (x i) = ∑ j, a (rep i j : F) * a θ ^ (j : ℕ) := by
    intro i; rw [hexpImpl i]; simp only [map_sum, map_mul, map_pow]
  have isAlgebraicInProof_149 : ∀ y : Ω, y ∈ K → y ∈ adjoin E (Set.range t) := by
    intro y hy
    have : K ≤ (adjoin E (Set.range t)).restrictScalars k :=
      IntermediateField.adjoin_le_iff.mpr (fun z hz => IntermediateField.subset_adjoin E _ hz)
    exact this hy
  let M : IntermediateField K Ω :=
    (adjoin E (Set.range t)).toSubfield.toIntermediateField (fun y => isAlgebraicInProof_149 _ y.2)
  have hComapAlgebraMap : ∀ p : K₀[X], aeval (a θ) (p.map (ψ : K₀ →+* K)) = a (aeval θ p) := by
    intro p
    have hc : (algebraMap K Ω).comp (ψ : K₀ →+* K) = (a : F →+* Ω).comp (algebraMap K₀ F) := by
      ext y; exact hψ y
    rw [aeval_def, aeval_def, eval₂_map, hc]
    exact (Polynomial.hom_eval₂ p (algebraMap K₀ F) (a : F →+* Ω) θ).symm
  have hf₀ : (minpoly K₀ θ).Monic := minpoly.monic hθ
  have oneLeExpExp : aeval (a θ) ((minpoly K₀ θ).map (ψ : K₀ →+* K)) = 0 := by
    rw [hComapAlgebraMap, minpoly.aeval, map_zero]
  have hIsIntegralEqIntermediateField : IsIntegral K (a θ) := ⟨_, hf₀.map _, by rwa [aeval_def] at oneLeExpExp⟩
  have hIsIntegralEqTowerTop_4 : IsIntegral M (a θ) := hIsIntegralEqIntermediateField.tower_top
  have hdvd : minpoly M (a θ) ∣ ((minpoly K₀ θ).map (ψ : K₀ →+* K)).map (algebraMap K M) := by
    apply minpoly.dvd; rw [aeval_map_algebraMap, oneLeExpExp]
  have hlift := integralClosure.mem_lifts_of_monic_of_dvd_map M (hf₀.map _) (minpoly.monic hIsIntegralEqTowerTop_4) hdvd
  have hMinpolyEqBy_4 : minpoly M (a θ) ∈ Polynomial.lifts (algebraMap K M) := by
    rw [Polynomial.lifts_iff_coeff_lifts] at hlift ⊢
    intro m
    obtain ⟨y, hy⟩ := hlift m
    have hIsIntegralIdentity_2 : IsIntegral K ((y : M) : Ω) := (y.2).map (IsScalarTower.toAlgHom K M Ω)
    have hIsIntegralIdentity : ((y : M) : Ω) ∈ K := h₂ k E Ω g t hind _ (y : M).2 hIsIntegralIdentity_2
    exact ⟨⟨_, hIsIntegralIdentity⟩, by rw [← hy]; rfl⟩
  obtain ⟨q, hResidueEqMinpoly, hPolynomialIntegral, hMonicEqPolynomial⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hMinpolyEqBy_4 (minpoly.monic hIsIntegralEqTowerTop_4)
  have hq0Impl : aeval (a θ) q = 0 := by
    rw [← aeval_map_algebraMap M, hResidueEqMinpoly, minpoly.aeval]
  have hRep : (q.map (ψ.symm : K →+* K₀)).map (ψ : K₀ →+* K) = q := by
    rw [Polynomial.map_map]
    convert Polynomial.map_id
    ext y; simp
  have hEvalIdentity_41 : aeval θ (q.map (ψ.symm : K →+* K₀)) = 0 := by
    have h := hComapAlgebraMap (q.map (ψ.symm : K →+* K₀))
    rw [hRep, hq0Impl] at h
    exact (a : F →+* Ω).injective (by simpa using h.symm)
  have hNeZeroDistinct_9 : q.map (ψ.symm : K →+* K₀) ≠ 0 := (hMonicEqPolynomial.map _).ne_zero
  have hdegImpl : pb.dim ≤ (minpoly M (a θ)).natDegree := by
    rw [hdim, ← hPolynomialIntegral]
    have := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K₀ θ hNeZeroDistinct_9 hEvalIdentity_41)
    rwa [Polynomial.natDegree_map] at this
  have hpowImpl : LinearIndependent M (fun j : Fin pb.dim => a θ ^ (j : ℕ)) :=
    (linearIndependent_pow (K := M) (a θ)).comp (Fin.castLE hdegImpl) (Fin.castLE_injective hdegImpl)
  have hc : ∀ i j, a (rep i j : F) ∈ K := fun i j => by
    rw [← hmapImpl, ← SetLike.mem_coe, IntermediateField.coe_map]; exact ⟨_, (rep i j).2, rfl⟩
  have hlinImpl : LinearIndependent k (fun i j => a (rep i j : F)) := by
    rw [Fintype.linearIndependent_iff] at hx ⊢
    intro l hl
    apply hx l
    apply (a : F →+* Ω).injective
    have hj : ∀ j, ∑ i, l i • a (rep i j : F) = 0 := fun j => by
      simpa using congrFun hl j
    rw [map_zero]
    change a (∑ i, l i • x i) = 0
    simp only [map_sum, map_smul, hExpEqOneLeExp_3, Finset.smul_sum, ← smul_mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hj, zero_mul, Finset.sum_const_zero]
  rw [Fintype.linearIndependent_iff]
  intro e he
  have hmem : ∀ j, ∑ i, algebraMap E Ω (e i) * a (rep i j : F) ∈ M := fun j =>
    (adjoin E (Set.range t)).sum_mem fun i _ =>
      (adjoin E (Set.range t)).mul_mem ((adjoin E (Set.range t)).algebraMap_mem _) (isAlgebraicInProof_149 _ (hc i j))
  have hzeroImpl := Fintype.linearIndependent_iff.mp hpowImpl (fun j => ⟨_, hmem j⟩) (by
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
    change ∑ j, (∑ i, algebraMap E Ω (e i) * a (rep i j : F)) * a θ ^ (j : ℕ) = 0
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← hExpEqOneLeExp_3]
    simpa [Algebra.smul_def] using he)
  have he0 := h₁ k E Ω g t hind n pb.dim _ hc hlinImpl e (fun j => by
    simpa using congrArg (fun m : M => (m : Ω)) (hzeroImpl j))
  intro i
  rw [he0]
  rfl

end IsAlgClosedIsSeparableCondition

public theorem neron_8 : TagConditionCondition_4 := fun _ =>
  IsAlgClosedIsSeparableCondition.neron IsAlgClosedIsSeparableCondition.hcoeffAlgebraMap
    IsAlgClosedIsSeparableCondition.intermediateFieldMemAdjoinIffDiv

end Arithmetic.AbelianHeights.SmoothPlaces

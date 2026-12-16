module

public import P.ThetaNullHeights.GradedReductionModels.ConePrimeCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ExplicitInequalitiesImpl

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

variable {𝒞 : Cone} {k : Type} [CommRing k]

private def mvPolynomialInProof_60 (c : 𝒞.θ → k) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k :=
  ∑ a, C (c a) * X (.inl a)

private theorem mvPolynomialIsWeightedHomogeneous_3 (c : 𝒞.θ → k) :
    (mvPolynomialInProof_60 c).IsWeightedHomogeneous 𝒞.expBound 1 :=
  IsWeightedHomogeneous.sum _ _ _ fun a _ => by
    have h := (isWeightedHomogeneous_C 𝒞.expBound (c a)).mul
      (isWeightedHomogeneous_X k 𝒞.expBound (.inl a))
    rw [zero_add] at h
    exact h

private theorem mvPolynomialEqAeval_10 {A : Type} [CommRing A] [Algebra k A] (c : 𝒞.θ → k)
    (z : 𝒞.θ ⊕ 𝒞.η → A) : aeval z (mvPolynomialInProof_60 c) = ∑ a, c a • z (.inl a) := by
  simp [mvPolynomialInProof_60, Algebra.smul_def]

theorem inlCoeff_2 : InfiniteConditionCondition_2 := by
  intro hCardDistinct 𝒞 p _ k D _ _ _ x g w m P hx hP
  obtain ⟨c, hc⟩ := hCardDistinct k 𝒞.θ D (fun _ => k) (fun j a => (x j (.inl a)).coeff 0)
    fun j h => (hx j).elim fun a ha => ha (congrFun h a)
  set L := rename (depthInProof_2 𝒞) (mvPolynomialInProof_60 c)
  have hL {S : Type} [CommRing S] [Algebra k S] (y : Pt p (𝒞.θ ⊕ 𝒞.η) S) :
      ev k 𝒞.depth y L = ∑ a, c a • (y (.inl a)).coeff 0 := by
    rw [depthEqAeval, mvPolynomialEqAeval_10]
  refine ⟨fun f => L ^ m * P f, ⟨fun f => ?_, fun f => ?_, fun j => ?_, ?_, ?_⟩⟩
  · rw [add_comm]
    simpa using ((renameGtExpBound p
      (mvPolynomialIsWeightedHomogeneous_3 c)).pow m).mul (hP.homogeneous f)
  · exact (weightedTotalDegreeBound
      (by simpa using (renameGt _).pow m) _).trans
      (hP.factorialBound_2 f)
  · obtain ⟨f, hf⟩ := hP.exists_ne_zero j
    exact ⟨f, by rw [map_mul, map_pow, hL]; exact mul_ne_zero (pow_ne_zero _ (hc j)) hf⟩
  · intro S _ _ y hy f f'
    simp only [map_mul, map_pow]
    rw [mul_left_comm, hP.cross S y hy f f', mul_left_comm]
  · intro S _ _ y hy f t ht
    simp only [map_mul, map_pow, hL, coeffIdentity_37 ht, hP.scale S y hy f t ht]

end Arithmetic.AbelianHeights.ExplicitInequalitiesImpl

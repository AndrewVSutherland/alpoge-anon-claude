module

public import P.DiophantineApplications.PowerSeriesAtPoints.ImLmEqReLm
public import P.DiophantineApplications.PowerSeriesAtPoints.PowerSeriesMvPolynomial

@[expose] public section

noncomputable section
namespace Corollaries.Curves
namespace CommutesPowerSeriesTheory

open Polynomial MulEqLinearIndependentSmulTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K} {ι : Type} [DecidableEq ι]
  {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)} (Y : EtaleCoordinatesCoordConstPrimesData P)
  {A : Type} [CommRing A] [Algebra k A] [Algebra P.L A] [IsScalarTower k P.L A] (φ : K →ₐ[k] A)

theorem mulIdentity_1179 (f g : subalgebraInProof_17 Y) : imLmEqReLm Y (f * g) = mulEq 𝓑 (imLmEqReLm Y f) (imLmEqReLm Y g) :=
  yIdentity_19 Y (by rw [← mulIdentity_139, fIdentity_24, fIdentity_24]; rfl)

theorem affineIdentity_2 (f g : subalgebraInProof_17 Y) : imLmEqReLm Y (f + g) = imLmEqReLm Y f + imLmEqReLm Y g :=
  yIdentity_19 Y (by rw [addIdentity_7, fIdentity_24, fIdentity_24]; rfl)

theorem algebraMapIdentity_638 (c : P.L) :
    imLmEqReLm Y (algebraMap P.L (subalgebraInProof_17 Y) c) = fun l => if l = 0 then C c else 0 :=
  yIdentity_19 Y (by rw [algebraMapIdentity_97]; rfl)

def polynomialMvPolynomial_19 : subalgebraInProof_17 Y →ₐ[P.L] A where
  toFun f := gramEqDet 𝓑 φ (imLmEqReLm Y f)
  map_one' := by
    rw [← map_one (algebraMap P.L (subalgebraInProof_17 Y)), algebraMapIdentity_638, algebraMapIdentity_97, map_one]
  map_mul' f g := by rw [mulIdentity_1179, mulIdentity_139]
  map_zero' := by
    rw [← map_zero (algebraMap P.L (subalgebraInProof_17 Y)), algebraMapIdentity_638, algebraMapIdentity_97, map_zero]
  map_add' f g := by rw [affineIdentity_2, addIdentity_7]
  commutes' c := by rw [algebraMapIdentity_638, algebraMapIdentity_97]

theorem yIdentityEq_2 (a : Fin (𝓑.m + 1) → P.L[X]) (h : gramEqDet 𝓑 Y.y a ∈ subalgebraInProof_17 Y) :
    polynomialMvPolynomial_19 Y φ ⟨_, h⟩ = gramEqDet 𝓑 φ a := by
  change gramEqDet 𝓑 φ (imLmEqReLm Y ⟨_, h⟩) = _
  rw [yIdentity_19 Y rfl]

theorem sumEqSingleEq (l : Fin (𝓑.m + 1)) : polynomialMvPolynomial_19 Y φ ⟨_, subalgebraMembership_8 Y l⟩ = φ (𝓑.ω l) := by
  have h : gramEqDet 𝓑 Y.y (fun j => if j = l then (1 : P.L[X]) else 0) = Y.y (𝓑.ω l) := by
    rw [gramEqDet, Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]; simp
  have h' : gramEqDet 𝓑 φ (fun j => if j = l then (1 : P.L[X]) else 0) = φ (𝓑.ω l) := by
    rw [gramEqDet, Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]; simp
  rw [← h', ← yIdentityEq_2 Y φ _ (h ▸ subalgebraMembership_8 Y l)]
  congr 1
  exact Subtype.ext h.symm

theorem aevalIdentity_226 (q : P.L[X]) : polynomialMvPolynomial_19 Y φ ⟨_, aevalMemAdjoin Y q⟩ = aeval (φ 𝓑.t) q := by
  rw [← finsuppIdentity_3 𝓑 φ q, ← yIdentityEq_2 Y φ _ ((finsuppIdentity_3 𝓑 Y.y q).symm ▸ aevalMemAdjoin Y q)]
  congr 1
  exact Subtype.ext (finsuppIdentity_3 𝓑 Y.y q).symm

theorem mapSumMapMulEq_2 {A' : Type} [CommRing A'] [Algebra k A'] [Algebra P.L A'] [IsScalarTower k P.L A']
    (ψ : A →ₐ[P.L] A') (φ' : K →ₐ[k] A') (h : ∀ f, ψ (φ f) = φ' f) (f : subalgebraInProof_17 Y) :
    ψ (polynomialMvPolynomial_19 Y φ f) = polynomialMvPolynomial_19 Y φ' f := by
  change ψ (gramEqDet 𝓑 φ _) = gramEqDet 𝓑 φ' _
  simp only [gramEqDet, map_sum, map_mul, h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← aeval_algHom_apply, h]

def valueImpl (p : 𝓑.CardCarrier ⊕ ι) : subalgebraInProof_17 Y →ₐ[P.L] P.L := polynomialMvPolynomial_19 Y (P.x p)

def aevalIdentity_10 (p : 𝓑.CardCarrier ⊕ ι) : subalgebraInProof_17 Y →ₐ[P.L] PowerSeries P.L := polynomialMvPolynomial_19 Y (IterateMapZeroIterateMapAddTheory.powerSeriesMvPolynomial 𝓑.D (P.x p))

theorem powerSeriesEqValue (p : 𝓑.CardCarrier ⊕ ι) (f : subalgebraInProof_17 Y) :
    PowerSeries.constantCoeff (aevalIdentity_10 Y p f) = valueImpl Y p f := by
  let ψ : PowerSeries P.L →ₐ[P.L] P.L :=
    { PowerSeries.constantCoeff with commutes' := fun c => by simp }
  exact mapSumMapMulEq_2 Y (IterateMapZeroIterateMapAddTheory.powerSeriesMvPolynomial 𝓑.D (P.x p)) ψ (P.x p)
    (fun g => by
      change PowerSeries.constantCoeff _ = _
      simp [IterateMapZeroIterateMapAddTheory.powerSeriesIdentity_20, IterateMapZeroIterateMapAddTheory.powerSeries_3]) f

end CommutesPowerSeriesTheory
end Corollaries.Curves

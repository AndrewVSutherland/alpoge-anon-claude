import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.ArtinReciprocity.HeightOneSpectrumEqCard

namespace DeductionImpl
namespace IicPrimeCardCondition

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

def heightOneSpectrum_20 (σ : Gal(L/K)) (x : ℝ) : Set (HeightOneSpectrum (𝓞 L)) :=
  {Q | Q.asIdeal.inertia Gal(L/K) = ⊥ ∧ IsArithFrobAt (𝓞 K) σ Q.asIdeal ∧
    (Ideal.absNorm (Q.asIdeal.under (𝓞 K)) : ℝ) ≤ x}

private lemma heightOneSpectrumBound_6 (x : ℝ) :
    {v : HeightOneSpectrum (𝓞 K) | (Ideal.absNorm v.asIdeal : ℝ) ≤ x}.Finite := by
  have hT : {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ ⌊x⌋₊}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) ⌊x⌋₊).preimage
      (f := HeightOneSpectrum.asIdeal) (fun a _ b _ h => HeightOneSpectrum.ext_iff.mpr h)
  refine hT.subset ?_
  intro v hvImpl
  exact Nat.le_floor hvImpl

omit [IsGalois K L] in
private lemma heightOneSpectrumEqAsIdeal_5 (v : HeightOneSpectrum (𝓞 K)) :
    {Q : HeightOneSpectrum (𝓞 L) | Q.asIdeal.under (𝓞 K) = v.asIdeal}.Finite := by
  have := v.isMaximal
  refine ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L)).preimage
    (f := HeightOneSpectrum.asIdeal) (fun a _ b _ h => HeightOneSpectrum.ext_iff.mpr h)).subset ?_
  intro Q hQ
  exact ⟨Q.isPrime, ⟨hQ.symm⟩⟩

theorem biUnionSubset (σ : Gal(L/K)) (x : ℝ) : (heightOneSpectrum_20 σ x).Finite := by
  refine ((heightOneSpectrumBound_6 (K := K) x).biUnion fun v _ => heightOneSpectrumEqAsIdeal_5 (L := L) v).subset ?_
  intro Q hQ
  simp only [Set.mem_iUnion]
  exact ⟨HeightOneSpectrum.under (𝓞 K) Q, hQ.2.2, rfl⟩

theorem ncardEqCard (σ : Gal(L/K)) (x : ℝ) :
    (heightOneSpectrum_20 σ x).ncard * orderOf σ =
      Nat.card (Subgroup.centralizer ({σ} : Set Gal(L/K))) * idealAbsNorm_3 (heightOneSpectrum_4 σ) x := by
  classical
  have hS := biUnionSubset σ x
  have hT : {v ∈ heightOneSpectrum_4 σ | (Ideal.absNorm v.asIdeal : ℝ) ≤ x}.Finite :=
    (heightOneSpectrumBound_6 (K := K) x).subset fun v hvImpl => hvImpl.2
  have key : hS.toFinset.card = ∑ v ∈ hT.toFinset,
      (hS.toFinset.filter fun Q => HeightOneSpectrum.under (𝓞 K) Q = v).card := by
    refine Finset.card_eq_sum_card_fiberwise ?_
    intro Q hQ
    rw [Set.Finite.coe_toFinset] at hQ
    rw [Set.Finite.coe_toFinset]
    exact ⟨⟨Q.asIdeal, Q.isMaximal, rfl, hQ.1, hQ.2.1⟩, hQ.2.2⟩
  have hSLeUniv : ∀ v ∈ hT.toFinset,
      (hS.toFinset.filter fun Q => HeightOneSpectrum.under (𝓞 K) Q = v).card * orderOf σ =
        Nat.card (Subgroup.centralizer ({σ} : Set Gal(L/K))) := by
    intro v hvImpl
    rw [Set.Finite.mem_toFinset] at hvImpl
    rw [← heightOneSpectrumEqCard σ v hvImpl.1, ← Set.ncard_coe_finset]
    congr 2
    ext Q
    rw [Finset.coe_filter]
    constructor
    · rintro ⟨hQ, rfl⟩
      rw [Set.Finite.mem_toFinset] at hQ
      exact ⟨rfl, hQ.1, hQ.2.1⟩
    · rintro ⟨h0, h1, h2⟩
      have hv' : HeightOneSpectrum.under (𝓞 K) Q = v := HeightOneSpectrum.ext_iff.mpr h0
      subst hv'
      exact ⟨(Set.Finite.mem_toFinset hS).mpr ⟨h1, h2, hvImpl.2⟩, rfl⟩
  rw [Set.ncard_eq_toFinset_card _ hS, key, Finset.sum_mul, Finset.sum_congr rfl hSLeUniv,
    Finset.sum_const, smul_eq_mul, idealAbsNorm_3, Set.ncard_eq_toFinset_card _ hT, mul_comm]

end

end IicPrimeCardCondition
end DeductionImpl

module

public import P.DiophantineApplications.RationalDistanceSets.LiftCondition5

@[expose] public section

namespace Corollaries.RationalDistanceSets

open Module Polynomial IntermediateField
open Corollaries.Curves Corollaries.IsSquareCosphericalTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma sumEqCard_19 (𝓑 : MatrixIsSymmHermiteHermiteData k K) :
    ∑ l, 𝓑.d l = Fintype.card 𝓑.CardCarrier + 𝓑.m := by
  have h : ∀ i : Fin 𝓑.m, 𝓑.d i.succ = (𝓑.d i.succ - 1) + 1 := fun i =>
    (Nat.sub_add_cancel (𝓑.d_pos _ (Fin.succ_ne_zero i))).symm
  rw [Fintype.card_sigma, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fintype.card_fin, 𝓑.d_zero]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib]
  simp

private lemma isIntegralGtAlgebraMap (t : K) (p : k[X]) :
    IsIntegral (Algebra.adjoin k {t}) (aeval t p) :=
  isIntegral_algebraMap (x := (⟨aeval t p, aeval_mem_adjoin_singleton k t⟩ : Algebra.adjoin k {t}))

theorem hsmoothHdisc : CorollariesCondition_402 := by
  classical
  intro hsmooth idealSpan_48 hdisc redInProof_16 k K _ _ _ _ t A hK ht hA isDedekindDomainHeightOneSpectrum_8
  obtain ⟨𝓑, rfl, memUnivPi⟩ := hsmooth k K hK t ht
  obtain ⟨hω, Δ, hΔ, hdegImpl, hc⟩ := hdisc k K 𝓑
  have hsmoothInProof := (idealSpan_48 k K 𝓑).2.2.2.1 memUnivPi
  have hfin : FiniteDimensional k⟮𝓑.t⟯ K := 𝓑.ω.finiteDimensional_of_finite
  have oneLeExpExp : ∀ c ∈ A, Δ.eval c = 0 := by
    intro c hc'
    obtain ⟨O, y, hO, hy, intermediateFieldAdjoin_54⟩ := isDedekindDomainHeightOneSpectrum_8 c hc'
    refine redInProof_16 k K 𝓑.t Δ ht hfin (fun s hs => ?_) c O y hO hy intermediateFieldAdjoin_54
    obtain ⟨c, hsum⟩ := hc s fun l => hs _ (hω l)
    rw [hsum]
    exact IsIntegral.sum _ fun l _ => (isIntegralGtAlgebraMap _ _).mul (hω l)
  have hcard : A.card ≤ Δ.natDegree := by
    refine (Finset.card_le_card fun c hc' => ?_).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' Δ))
    exact Multiset.mem_toFinset.2 ((mem_roots hΔ).2 (oneLeExpExp c hc'))
  rw [finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at hA
  have := sumEqCard_19 𝓑
  omega

end Corollaries.RationalDistanceSets

import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.PhiPiecewise
import P.EllipticTranscendence.UnlikelyIntersections.FractionRingCompAevalApply

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularOptimalSubvarieties

open Filter Topology MvPolynomial ModularOptimalSubvarieties.B
open UnlikelyIntersections.Z (subringInProof_2 IooCarrier)

noncomputable section

theorem repDetIdentity : IsAlgClosedAlgCondition → MvPolynomialAevalCondition_5 → EncArrCondition := by
  intro hE hΦ
  unfold EncArrCondition
  intro n k x J T1 I hP
  classical
  obtain ⟨z, himImpl, hj, hrel, hcst, hHasStrictDerivAtSmulIdentity⟩ := elimDistinct_5 hΦ k x J T1 I hP
  choose! o c0 c1 c2 c3Impl ho hmo using hHasStrictDerivAtSmulIdentity
  have hdom : IsDomain subringInProof_2 := UnlikelyIntersections.Z.CoeCoeRingHomEqOnOfDerivEqTheory.letINontrivial
  have matroidInProof_6 : UnlikelyIntersections.Z.IsDomainSubringCondition := UnlikelyIntersections.Z.CoeCoeRingHomEqOnOfDerivEqTheory.fractionRingDerivation
  obtain ⟨D0Impl, hD0, hkerImpl⟩ := @matroidInProof_6 hdom
  obtain ⟨s0⟩ : Nonempty IooCarrier := ⟨⟨1 / 2, by norm_num [Set.mem_Ioo]⟩⟩
  let inrLeValuation : Fin n → Fin 4 → ℂ := fun i => ![c0 i, c1 i, c2 i, c3Impl i]
  obtain ⟨E, φ, D, y', l', -, hy, -⟩ := hE k (FractionRing subringInProof_2) (toLexInProof n) Empty (fractionRingSubring z himImpl inrLeValuation)
    (fun j => D0Impl (fractionRingSubring z himImpl inrLeValuation j)) Empty.elim hP.logLeFinrank fun G hG => by rw [← aevalIdentity_408 D0Impl _ G, hG, map_zero]
  have hy1 : ∀ j, (y' j : FractionRing subringInProof_2) = fractionRingSubring z himImpl inrLeValuation j := fun j => (hy j).1
  have hl1Impl : ∀ j, (l' j : FractionRing subringInProof_2) = D0Impl (fractionRingSubring z himImpl inrLeValuation j) := fun j => (hy j).2.1
  have hD : ∀ j, D (φ (y' j)) = φ (l' j) := fun j => (hy j).2.2
  refine ⟨D, fun i => φ (y' (.inl (i, 0))), fun i => φ (y' (.inl (i, 1))), fun i => φ (y' (.inl (i, 2))),
    fun i => φ (y' (.inl (i, 3))), fun q => φ (y' (elimInr_31 q)), o, fun i e => φ (y' (.inr (.inl (i, e)))),
    fun G => (valueEqZero_605 z himImpl inrLeValuation hj φ y' hy1 s0 G).trans (hrel G), fun i =>
      ⟨inlInProof_39 z himImpl inrLeValuation D0Impl hD0 φ D y' l' hy1 hl1Impl hD s0 i, (cIdentity_24 z himImpl inrLeValuation D0Impl hkerImpl φ D y' l' hl1Impl hD i).trans (hcst i),
        inrEqZero z himImpl inrLeValuation D0Impl φ D y' l' hl1Impl hD i, fun hi =>
          ⟨ho i hi, inrNeInl z himImpl inrLeValuation φ y' hy1 s0 i (o i) (hmo i hi)⟩⟩⟩

end

end ModularOptimalSubvarieties

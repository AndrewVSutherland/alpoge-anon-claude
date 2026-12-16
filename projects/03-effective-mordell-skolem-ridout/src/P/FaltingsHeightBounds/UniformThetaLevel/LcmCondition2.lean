module
public import P.FaltingsHeightBounds.UniformThetaLevel.LcmCondition
public import P.FaltingsHeightBounds.SiegelReduction.SelUnivHprime

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open ThetaEmbeddingBounds

private theorem lcmPos {L L' : ℕ → ℕ} {g : ℕ} (hL : 0 < L g) (hL' : 0 < L' g) :
    0 < lcmInProof L L' g :=
  Nat.mul_pos two_pos (Nat.lcm_pos (by norm_num) (Nat.lcm_pos hL hL'))

private theorem lcmDvdDvd {L L' : ℕ → ℕ} {g M : ℕ}
    (h : lcmInProof L L' g ∣ M) :
    2 ∣ M ∧ 4 ∣ M ∧ L g ∣ M ∧ L' g ∣ M := by
  have hl : Nat.lcm 4 (Nat.lcm (L g) (L' g)) ∣ M := Dvd.dvd.trans (Dvd.intro_left 2 rfl) h
  have hlength : Nat.lcm (L g) (L' g) ∣ M := (Nat.dvd_lcm_right _ _).trans hl
  exact ⟨(Dvd.intro _ rfl).trans h, (Nat.dvd_lcm_left _ _).trans hl,
    (Nat.dvd_lcm_left _ _).trans hlength, (Nat.dvd_lcm_right _ _).trans hlength⟩

theorem lcmCondition : LcmCondition := by
  intro hprimeInProof hprime hdescInProof_5 hdescInProof_2 L L' hB hS g
  obtain ⟨hdesc, htwist⟩ := hcompLt hcompHuniq_2
    hcompHuniq hmonoEvalGt hsuppSupport
    injectiveMapInjective memVanishingIdealIffInsert
    (fun g M => maxUniv (g := g) (M := M)) keyProdGt
    summableMFourier (fun g M => subsetToSubtype (g := g) (M := M))
    submoduleSpanInProof_2 mapDomainEquiv mvPolynomialInductionOn_3
  refine ⟨lcmPos (hB g).1 (hS g).1, fun M hM hdvd => ?_⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact oneIdentityMulOne M hM
  obtain ⟨h2InProof_3, h4, hDifferentiableOnStrictBound, hFinrankEqHgood⟩ := lcmDvdDvd hdvd
  have h2 : 2 ≤ M := Nat.le_of_dvd hM h2InProof_3
  exact hprimeExp expPolynomial hprime hdescInProof_5
    existsOfLtLtOfLeOfNe algebraicIndependentIffAeval g M hM hg h2 h2InProof_3
    (hprimeInProof selUniv oneIdentityKey hdescInProof_2 cIdentityOneIdentity g M hM h4
      ((hB g).2 M hM hDifferentiableOnStrictBound) ((hS g).2 M hM hFinrankEqHgood)
      (hspanSubmodule subfieldCondition g M hM (hdesc g M)
        (htwist g M hM)))

end Arithmetic.AbelianHeights

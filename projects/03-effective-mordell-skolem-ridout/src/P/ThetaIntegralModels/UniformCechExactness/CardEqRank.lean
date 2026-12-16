module
public import P.ThetaIntegralModels.UniformCechExactness.ArithmeticAbelianHeightsCondition

public section

namespace Arithmetic.AbelianHeights.UniformCechExactness

open MvPolynomial RankTwistDiffVertexData

variable {ι B : Type*} [CommRing B]

private lemma aMemCoeff_2 {κ : Type*} {s : Finset κ}
    {g : κ → addMonoidAlgebra_2 ι B} {a : ι → ℤ} (ha : a ∈ (∑ l ∈ s, g l).coeff.support) :
    ∃ l ∈ s, a ∈ (g l).coeff.support := by
  classical
  rw [AddMonoidAlgebra.coeff_sum] at ha
  simpa using Finsupp.support_finsetSum ha

private lemma aIdentity_138 {p : MvPolynomial ι B}
    {a : ι → ℤ} (ha : a ∈ (mvPolynomialInProof_123 ι B p).coeff.support) :
    ∃ e ∈ p.support, toFunMapZero ι e = a := by
  classical
  simpa [mvPolynomialInProof_123] using Finsupp.mapDomain_support ha

private lemma coeffEqA_4 {p : MvPolynomial ι B} {f : addMonoidAlgebra_2 ι B}
    {a : ι → ℤ} (ha : a ∈ (mvPolynomialInProof_123 ι B p * f).coeff.support) :
    ∃ e ∈ p.support, ∃ b ∈ f.coeff.support, toFunMapZero ι e + b = a := by
  classical
  obtain ⟨c, hc, b, hb, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset _ _ ha)
  obtain ⟨e, he, rfl⟩ := aIdentity_138 hc
  exact ⟨e, he, b, hb, rfl⟩

private lemma mvPolynomialInProof_865 {J : Finset ι} (p : MvPolynomial ι B) {f : addMonoidAlgebra_2 ι B}
    (hf : RenamingDisjointCondition J f) : RenamingDisjointCondition J (mvPolynomialInProof_123 ι B p * f) := by
  intro a ha i hi
  obtain ⟨e, -, b, hb, rfl⟩ := coeffEqA_4 ha
  exact add_nonneg (Int.natCast_nonneg (e i)) (hf b hb i hi)

private lemma mvPolynomialInProof_759 [Fintype ι] {p : MvPolynomial ι B} {n : ℕ}
    (hp : p.IsHomogeneous n) {f : addMonoidAlgebra_2 ι B} {d : ℤ} (hf : CoeffSupportCondition_2 d f) :
    CoeffSupportCondition_2 (n + d) (mvPolynomialInProof_123 ι B p * f) := by
  intro a ha
  obtain ⟨e, he, b, hb, rfl⟩ := coeffEqA_4 ha
  have hn : ∑ i, e i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.1 he)
  simp only [Pi.add_apply, Finset.sum_add_distrib, hf b hb, ← hn]
  simp [toFunMapZero]

namespace RankTwistDiffVertexData

variable (C : RankTwistDiffVertexData ι B)

private lemma rankEqMvPolynomial (j : ℕ) (c : Finset ι → Fin (C.rank (j + 1)) → addMonoidAlgebra_2 ι B)
    (J : Finset ι) (k : Fin (C.rank j)) :
    C.rankInProof_2 j c J k = ∑ l, mvPolynomialInProof_123 ι B (C.diff j k l) * c J l := by
  simp [rankInProof_2, Matrix.mulVec, dotProduct]

end RankTwistDiffVertexData

theorem cardEqRank : LinearOrderRankCondition_2 := by
  intro ι B _ _ _ C j n m c
  refine ⟨fun hc => ⟨fun J hJImpl => hc.card_eq J fun h0 => hJImpl ?_, fun J k => ?_⟩, fun hc J k => ?_⟩
  · simp [rankInProof_2, h0]
  · intro a ha i hi
    rw [C.rankEqMvPolynomial] at ha
    obtain ⟨l, -, hl⟩ := aMemCoeff_2 ha
    exact mvPolynomialInProof_865 _ (hc.renamingZIdentity J l) a hl i hi
  · intro a ha
    rw [C.rankEqMvPolynomial] at ha
    obtain ⟨l, -, hl⟩ := aMemCoeff_2 ha
    by_cases h0 : C.diff j k l = 0
    · simp [h0] at hl
    obtain ⟨d, hd, hh⟩ := C.homogeneous j k l h0
    have := mvPolynomialInProof_759 hh (hc J l) a hl
    simp only [RankTwistDiffVertexData.rankInProof] at this ⊢
    omega

end Arithmetic.AbelianHeights.UniformCechExactness

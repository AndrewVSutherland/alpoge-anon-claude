module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.HaveIPrime

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem SubalgebraGamPrimitiveElementData.subalgebraEqIic {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B}
    {K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl : ℕ} (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl) (g : ℕ → (L ≃ₐ[ℚ] L) → ℝ) :
    ∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 * g (p.1.1.P : ℕ) (R.L' p).frameInProof =
      ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P * ∑ c, frobeniusWeight L c P * g P c := by
  classical
  open ArtinLSeries.InertiaDegInInertiaDegInEqInertiaTheory in
  have hA : ∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 * g (p.1.1.P : ℕ) (R.L' p).frameInProof =
      ∑ q ∈ R.supp with K₀ < (q.1.P : ℕ), subalgebraInProof.w.logCard q * g (q.1.P : ℕ) (haveIPrime_4 q) := by
    rw [SubalgebraGamPrimitiveElementData.logLeFinrank, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_attach R.supp (fun q => if K₀ < (q.1.P : ℕ) then
        subalgebraInProof.w.logCard q * g (q.1.P : ℕ) (haveIPrime_4 q) else 0)]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · rw [haveIPrimeIdentity_2 p.1 (R.L' p).frameInProof (R.L' p).frob]
    · rfl
  have hmaps : ∀ q ∈ R.supp.filter (fun q => K₀ < (q.1.P : ℕ)),
      (q.1.P : ℕ) ∈ (Finset.Iic (R.q₀ ^ 2)).filter (fun P => P.Prime ∧ K₀ < P) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    rcases (R.mem_supp q).1 hq.1 with h | h
    · exact Finset.mem_filter.2 ⟨Finset.mem_Iic.2 h.2, q.1.P.2, hq.2⟩
    · exact absurd hq.2 (by rw [h]; exact not_lt.2 R.hQBound)
  rw [hA, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun P hP => ?_
  obtain ⟨hPle, hPprime, hKP⟩ : P ≤ R.q₀ ^ 2 ∧ P.Prime ∧ K₀ < P := by
    rw [Finset.mem_filter, Finset.mem_Iic] at hP; exact ⟨hP.1, hP.2⟩
  have : Fact P.Prime := ⟨hPprime⟩
  have hgood : ¬ (P : ℤ) ∣ NumberField.discr L := by
    intro hdvd
    have hNeInProof : NumberField.discr L ≠ 0 := NumberField.discr_ne_zero L
    have h1 : (P : ℤ) ≤ |NumberField.discr L| :=
      Int.le_of_dvd (abs_pos.2 hNeInProof) ((dvd_abs _ _).2 hdvd)
    have h2 := R.logLeFinrank_3
    omega
  have : Finite (𝓞 L →+* AlgebraicClosure (ZMod P)) := Nat.finite_of_card_ne_zero (by
    rw [cardEqFinrank_2 (L := L) P hgood]; exact Module.finrank_pos.ne')
  have : Fintype (𝓞 L →+* AlgebraicClosure (ZMod P)) := Fintype.ofFinite _
  have hB : ∑ q ∈ (R.supp.filter fun q => K₀ < (q.1.P : ℕ)) with (q.1.P : ℕ) = P,
      subalgebraInProof.w.logCard q * g (q.1.P : ℕ) (haveIPrime_4 q) =
      ∑ ι : 𝓞 L →+* AlgebraicClosure (ZMod P),
        Real.log P / Fintype.card subalgebraInProof.w.D * g P (powIdentity_408 hgood ι) := by
    symm
    refine Finset.sum_bij (fun ι _ => (⟨⟨⟨P, hPprime⟩, ι⟩, hgood⟩ : valuationSubringInProof L)) ?_ ?_ ?_ ?_
    · intro ι _
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(R.mem_supp _).2 (Or.inl ⟨hKP, hPle⟩), hKP⟩, rfl⟩
    · intro a _ b _ h
      injection h with h1
      injection h1
    · intro q hq
      obtain ⟨⟨P', ι'⟩, hg'⟩ := q
      have hP' : P' = ⟨P, hPprime⟩ := Subtype.ext (Finset.mem_filter.1 hq).2
      subst hP'
      exact ⟨ι', Finset.mem_univ _, rfl⟩
    · intro ι _
      rfl
  rw [hB, ← Finset.mul_sum, algebraicClosureEqFinrank hgood (g P), Module.finrank_eq_card_basis subalgebraInProof.w.b]
  have hd0Impl : (Fintype.card subalgebraInProof.w.D : ℝ) ≠ 0 := by
    have : 0 < Fintype.card subalgebraInProof.w.D := by
      rw [← Module.finrank_eq_card_basis subalgebraInProof.w.b]; exact Module.finrank_pos
    exact_mod_cast this.ne'
  field_simp

end ArtinLSeries

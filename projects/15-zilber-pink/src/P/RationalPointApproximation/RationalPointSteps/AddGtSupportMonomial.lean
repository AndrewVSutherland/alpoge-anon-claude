module
public import P.RationalPointApproximation.RationalPointSteps.NeZeroSubmoduleZModDigitsData
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace SumAttachPowLeOneIffOfNonnegTheory

private theorem cardStrictBound_4 (w : PairMemDomUpperData L) : (0 : ℝ) < Fintype.card w.D := by
  have h := Module.finrank_eq_card_basis w.b
  have h0 : 0 < Module.finrank ℚ L := Module.finrank_pos
  rw [h] at h0
  exact_mod_cast h0

private theorem cardGtPairNode (w : PairMemDomUpperData L) {ω : TotalDegreeRegularCondition} (hω : w.subalgebraInProof ω) (f : valuationSubringInProof L → ℝ) (hf : ∀ q, 0 ≤ f q)
    {B K : ℝ} (hK : 0 < K) (hB : ∀ T : Finset (valuationSubringInProof L), ∑ q ∈ T, f q * w.logCard q ≤ B) :
    ω.EvalGtNcardCondition ((Fintype.card w.D : ℝ) * B / (K * ω.Λ)) fun P => ∀ hP : P ∈ w.submoduleAddSubmonoid, f (w.pairNode P hP) < K := by
  classical
  set g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.submoduleAddSubmonoid then f (w.pairNode P hP) else 0 with hg
  have hg0 : ∀ P, 0 ≤ g P := by
    intro P
    simp only [hg]
    split_ifs
    · exact hf _
    · exact le_rfl
  have hd := cardStrictBound_4 w
  have hT := hB (ω.S.attach.image fun P => w.pairNode P.1 (hω P.2))
  rw [Finset.sum_image (by
    intro P _ Q _ hPQ
    exact Subtype.ext (congrArg (fun q : valuationSubringInProof L => q.1.P) hPQ))] at hT
  have key : ∑ P ∈ ω.S.attach, g P * Real.log P =
      (Fintype.card w.D : ℝ) * ∑ P ∈ ω.S.attach, f (w.pairNode P.1 (hω P.2)) * w.logCard (w.pairNode P.1 (hω P.2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [hg, dif_pos (hω P.2), ZeroFreeHalfPlane.Field.Ext.logCard, PairMemDomUpperData.pairNode]
    field_simp
  have hsum : ∑ P ∈ ω.S, g P * Real.log P ≤ (Fintype.card w.D : ℝ) * B := by
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P * Real.log P :=
          (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
      _ = _ := key
      _ ≤ _ := mul_le_mul_of_nonneg_left hT hd.le
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω (TotalDegreeRegularCondition.mulGt ω g hg0 hK hsum) le_rfl ?_
  intro P _ h hP
  simpa [hg, dif_pos hP] using h

private theorem logIdentity_69 (n : ℕ) : Real.log ((max n 1 : ℕ) : ℝ) = Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · rw [max_eq_left h]

private theorem numberFieldBound_3 {x : ℤ} {H : ℕ} (hx : |x| ≤ (H : ℤ)) :
    NumberField.house (((x : 𝓞 L)) : L) ≤ (H : ℝ) := by
  have hc : (((x : 𝓞 L)) : L) = (x : L) := by push_cast; rfl
  rw [hc, NumberField.house_intCast]
  exact_mod_cast hx

end SumAttachPowLeOneIffOfNonnegTheory

open SumAttachPowLeOneIffOfNonnegTheory in
theorem addGtSupportMonomial (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (hω : w.subalgebraInProof ω) {k : ℕ} (E : w.SupportMonomialDataMatrixExtData k) (Q : ℕ) {M : ℝ}
    (hM : w.algebraMapHeight w.algebraMapInProof E (Q + k) ≤ M) :
    ω.EvalGtNcardCondition (((k : ℝ) + 1) * ((Fintype.card w.D : ℝ) * (4 * ((E.sumR : ℝ) + 1) * M) / ω.Λ)) fun P =>
      ∀ hP : P ∈ w.submoduleAddSubmonoid, ∀ E' : BinaryForms.Data (w.A.res P).M k, E.ResCondition (w.pairNode P hP) E' →
        dist (w.polynomialIdentity P ((E.h w.W.mass).fiber (((Q : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).fiber (((Q : ℤ) : AlgebraicClosureZMod P), ((1 : ℤ) : AlgebraicClosureZMod P))) ≤ 1 ∧
        ∀ v : Fin k, dist (w.polynomialIdentity P ((E.h w.W.mass).fiber ((-((v : ℕ) : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).fiber ((-((v : ℕ) : ℤ) : AlgebraicClosureZMod P), ((1 : ℤ) : AlgebraicClosureZMod P))) ≤ 1 := by
  classical
  have hCardLeR : (0 : ℝ) ≤ (E.sumR : ℝ) := Nat.cast_nonneg _
  set K : ℝ := 1 / (4 * ((E.sumR : ℝ) + 1)) with hLogIdentity_4
  have hCoefficientNormEqMulPos : 0 < K := by rw [hLogIdentity_4]; positivity
  set Hp : ℕ := max (Q + k) 1 with hHp
  have hLeMaxRightIdentity_3 : 1 ≤ Hp := le_max_right _ _
  have hMb : w.algebraMapHeight w.algebraMapInProof E Hp ≤ M := by
    have he : w.algebraMapHeight w.algebraMapInProof E Hp = w.algebraMapHeight w.algebraMapInProof E (Q + k) := by
      simp only [hHp, SubmoduleMaskElimMaskData.algebraMapHeight, logIdentity_69]
    rw [he]
    exact hM
  let pt : Option (Fin k) → ℤ := fun o => match o with
    | none => (Q : ℤ)
    | some v => -((v : ℕ) : ℤ)
  have hptImpl : ∀ o, |pt o| ≤ (Hp : ℤ) := by
    intro o
    have h1 : ((Q + k : ℕ) : ℤ) ≤ (Hp : ℤ) := by exact_mod_cast le_max_left (Q + k) 1
    cases o with
    | none =>
      simp only [pt, Nat.abs_cast]
      push_cast at h1
      omega
    | some v =>
      simp only [pt, abs_neg, Nat.abs_cast]
      have hvImpl := v.isLt
      push_cast at h1
      omega
  have h1 : |(1 : ℤ)| ≤ (Hp : ℤ) := by rw [abs_one]; exact_mod_cast hLeMaxRightIdentity_3
  have key : ∀ o : Option (Fin k), ω.EvalGtNcardCondition ((Fintype.card w.D : ℝ) * (4 * ((E.sumR : ℝ) + 1) * M) / ω.Λ) fun P =>
      ∀ hP : P ∈ w.submoduleAddSubmonoid, ∀ E' : BinaryForms.Data (w.A.res P).M k, E.ResCondition (w.pairNode P hP) E' →
        dist (w.polynomialIdentity P ((E.h w.W.mass).fiber (((pt o : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P).mass).fiber (((pt o : ℤ) : AlgebraicClosureZMod P), ((1 : ℤ) : AlgebraicClosureZMod P))) ≤ 1 := by
    intro o
    have hp0 : ((((pt o : ℤ) : 𝓞 L)), (((1 : ℤ) : 𝓞 L))) ≠ 0 := by
      intro h
      have h2 := congrArg Prod.snd h
      simp at h2
    obtain ⟨-, -, err, hUnfoldIdentity_2, hErrHdist, hdist⟩ := w.algebraMapInProof_5.node E ((((pt o : ℤ) : 𝓞 L)), (((1 : ℤ) : 𝓞 L))) Hp hp0
      hLeMaxRightIdentity_3 (numberFieldBound_3 (hptImpl o)) (numberFieldBound_3 h1)
    have hm := cardGtPairNode w hω err hUnfoldIdentity_2 hCoefficientNormEqMulPos fun T => (hErrHdist T).trans hMb
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hm (le_of_eq ?_) ?_
    · rw [hLogIdentity_4]
      have hΛ : ω.Λ ≠ 0 := ne_of_gt ω.hValuePos_5
      have h4 : (4 * ((E.sumR : ℝ) + 1)) ≠ 0 := by positivity
      field_simp
    · intro P _ hP hSp E' hEImpl
      have hNeInProof : ((w.pairNode P hSp).1.ι (((pt o : ℤ) : 𝓞 L)), (w.pairNode P hSp).1.ι (((1 : ℤ) : 𝓞 L))) ≠ 0 := by
        intro h
        have h2 := congrArg Prod.snd h
        simp at h2
      have h2 := hdist (w.pairNode P hSp) E' hEImpl hNeInProof
      have hc1 : (((pt o : ℤ) : 𝓞 L) : L) = ((pt o : ℤ) : L) := by push_cast; rfl
      have hc2Impl : (((1 : ℤ) : 𝓞 L) : L) = ((1 : ℤ) : L) := by push_cast; rfl
      have hi1 : (w.pairNode P hSp).1.ι (((pt o : ℤ) : 𝓞 L)) = ((pt o : ℤ) : AlgebraicClosureZMod P) := map_intCast _ _
      have hi2Impl : (w.pairNode P hSp).1.ι (((1 : ℤ) : 𝓞 L)) = ((1 : ℤ) : AlgebraicClosureZMod P) := map_intCast _ _
      dsimp only at h2
      rw [hc1, hc2Impl, hi1, hi2Impl] at h2
      have hred : w.polynomialIdentity P ((E.h w.W.mass).fiber (((pt o : ℤ) : L), ((1 : ℤ) : L))) =
          w.resInProof (w.pairNode P hSp) (E.saturatedFiltration.fiber (((pt o : ℤ) : L), ((1 : ℤ) : L))) := by
        simp only [PairMemDomUpperData.polynomialIdentity, dif_pos hSp]
        rfl
      rw [hred]
      have hlt : 4 * (E.sumR : ℝ) * err (w.pairNode P hSp) < 1 := by
        have hP' := hP hSp
        have h1Impl : 4 * (E.sumR : ℝ) * err (w.pairNode P hSp) ≤ 4 * (E.sumR : ℝ) * K :=
          mul_le_mul_of_nonneg_left hP'.le (by positivity)
        have h3 : 4 * (E.sumR : ℝ) * K < 1 := by
          rw [hLogIdentity_4]
          have hpos : (0 : ℝ) < 4 * ((E.sumR : ℝ) + 1) := by positivity
          rw [mul_one_div, div_lt_one hpos]
          linarith
        linarith
      have hsq : dist (w.resInProof (w.pairNode P hSp) (E.saturatedFiltration.fiber (((pt o : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P).mass).fiber (((pt o : ℤ) : AlgebraicClosureZMod P), ((1 : ℤ) : AlgebraicClosureZMod P))) ^ 2 ≤ 1 :=
        (lt_of_le_of_lt h2 hlt).le
      exact (pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero).1 hsq
  have hallImpl := TotalDegreeRegularCondition.inductionOnEmptyMem ω (Finset.univ : Finset (Option (Fin k)))
    (fun _ => (Fintype.card w.D : ℝ) * (4 * ((E.sumR : ℝ) + 1) * M) / ω.Λ) _ (fun o _ => key o)
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hallImpl (le_of_eq ?_) ?_
  · simp [Finset.sum_const, Finset.card_univ, Fintype.card_option]
  · intro P _ hP hSp E' hEImpl
    refine ⟨?_, fun v => ?_⟩
    · simpa [pt] using hP none (Finset.mem_univ _) hSp E' hEImpl
    · simpa [pt] using hP (some v) (Finset.mem_univ _) hSp E' hEImpl

end ZeroFreeHalfPlane.Field.QuantitativeImpl

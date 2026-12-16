import P.TranscendenceValuations.CurvePlaces.PointsUniformCondition
import P.TranscendenceValuations.CurvePlaces.CountableNatEmbedding
import P.TranscendenceValuations.BoundedComplexityLifts.KIdeal

set_option autoImplicit false
noncomputable section
namespace UniformPoints.ValuationLeOneIffPowLePowLeftTheory.Y
open MvPolynomial Filter
open DynamicalSetting (AlgebraicClosureCarrier)
open BoundedComplexity (MatrixSymCondition U IdealSpanCondition_3 matrixInProof_9)
open ValuationHeightToolkit (colLeSpan)
open Fintype (card)

variable {ι K : Type} [Fintype ι] [Field K] [Algebra AlgebraicClosureCarrier K]
abbrev MvPolynomialCarrier_3 (ι : Type) := MvPolynomial ι AlgebraicClosureCarrier

def submoduleInProof_18 (G : ℕ → ℕ) (c k : ℕ) : ℕ := (U 30 ∘ G)^[k] c

theorem submoduleIdentity_218 (G : ℕ → ℕ) (c k : ℕ) : submoduleInProof_18 G c (k + 1) = U 30 (G (submoduleInProof_18 G c k)) := Function.iterate_succ_apply' _ _ _

def AevalNormCondition (g : ℕ) (t : ι → K) : Set (MvPolynomialCarrier_3 ι) := {P | matrixInProof_9 g P ∧ aeval t P = 0}

theorem valuationBoundIffEval {g : ℕ} {t : ι → K} {P : MvPolynomialCarrier_3 ι} : P ∈ AevalNormCondition g t ↔ matrixInProof_9 g P ∧ aeval t P = 0 := Iff.rfl

theorem aevalIff_88 {t : ι → K} {P : MvPolynomialCarrier_3 ι} : P ∈ colLeSpan AlgebraicClosureCarrier t ↔ aeval t P = 0 := RingHom.mem_ker

theorem isPrimeInProof_15 (t : ι → K) : (colLeSpan AlgebraicClosureCarrier t).IsPrime := RingHom.ker_isPrime _

theorem heightLeCard (p : Ideal (MvPolynomialCarrier_3 ι)) [p.IsPrime] : p.height ≤ (card ι : ℕ∞) := by
  have h := Ideal.height_le_ringKrullDim_of_isPrime (I := p)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add,
    Nat.card_eq_fintype_card] at h
  first
  | exact_mod_cast h
  | exact WithBot.coe_le_coe.mp h

theorem isPrimeBound (idsInProof : BoundedComplexity.SubringIdealCondition) {G : ℕ → ℕ} (hG : ∀ n, n ≤ G n) {t : ι → K} {m : ℕ} (hm : card ι ≤ m) {I : Ideal (MvPolynomialCarrier_3 ι)}
    (hI : IdealSpanCondition_3 (G m) I) (ht : I ≤ colLeSpan AlgebraicClosureCarrier t) :
    ∃ q : Ideal (MvPolynomialCarrier_3 ι), q.IsPrime ∧ I ≤ q ∧ IdealSpanCondition_3 (U 30 (G m)) q ∧ q ≤ colLeSpan AlgebraicClosureCarrier t := by
  haveI := isPrimeInProof_15 t
  obtain ⟨q, hq, hqt⟩ := Ideal.exists_minimalPrimes_le ht
  have hc : card ι + card Empty ≤ G m := by rw [Fintype.card_empty, add_zero]; exact hm.trans (hG m)
  exact ⟨q, hq.1.1, hq.1.2, ((idsInProof K ι Empty (G m) hc).2.1 I hI q hq).mono (BoundedComplexity.monotoneLe (by omega) le_rfl), hqt⟩

theorem mvPolynomialMemP (idsInProof : BoundedComplexity.SubringIdealCondition) : UniformPoints.Y.CardAlgebraicIndependentCondition := by
  intro K ι _ _ _ _ _ G monicInProof_33 hG t
  have : Countable AlgebraicClosureCarrier := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ AlgebraicClosureCarrier).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  have hNBound_5 : ∀ k, card ι ≤ submoduleInProof_18 G (card ι) k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [submoduleIdentity_218]; exact ih.trans ((hG _).trans (BoundedComplexity.xBound_3 _ _))
  have binaryPolynomialLam : ∀ k : ℕ, (∃ n ≤ submoduleInProof_18 G (card ι) k, ∃ ξ : ι → K, MatrixSymCondition n ξ ∧ BoundedComplexity.subgroupInProof_4 (G n) (colLeSpan AlgebraicClosureCarrier ξ) t) ∨
      ∃ p : Ideal (MvPolynomialCarrier_3 ι), p.IsPrime ∧ IdealSpanCondition_3 (submoduleInProof_18 G (card ι) (k + 1)) p ∧ p ≤ colLeSpan AlgebraicClosureCarrier t ∧ ((k : ℕ) : ℕ∞) ≤ p.height := by
    intro k
    induction k with
    | zero =>
      right
      obtain ⟨q, hq, -, evalRenameInProof, hqt⟩ := isPrimeBound idsInProof hG (hNBound_5 0) (I := Ideal.span (AevalNormCondition (G (submoduleInProof_18 G (card ι) 0)) t))
        (BoundedComplexity.IdealSpanCondition_3.subringLinearMap rfl fun P hP => (valuationBoundIffEval.1 hP).1) (Ideal.span_le.2 fun P hP => aevalIff_88.2 (valuationBoundIffEval.1 hP).2)
      refine ⟨q, hq, ?_, hqt, by simp⟩
      rw [submoduleIdentity_218]; exact evalRenameInProof
    | succ k ih =>
      rcases ih with ⟨n, hn, h⟩ | ⟨p, hp, hpI, hptImpl, hk⟩
      · refine Or.inl ⟨n, hn.trans ?_, h⟩
        rw [submoduleIdentity_218]; exact (hG _).trans (BoundedComplexity.xBound_3 _ _)
      · haveI := hp
        by_cases hg : BoundedComplexity.subgroupInProof_4 (G (submoduleInProof_18 G (card ι) (k + 1))) p t
        · obtain ⟨η, hη⟩ : ∃ η : ι → K, colLeSpan AlgebraicClosureCarrier η = p := gen AlgebraicClosureCarrier K p
          refine Or.inl ⟨submoduleInProof_18 G (card ι) (k + 1), le_rfl, η, And.intro (hNBound_5 _) (by rw [hη]; exact hpI), ?_⟩
          show BoundedComplexity.subgroupInProof_4 _ (colLeSpan AlgebraicClosureCarrier η) t
          rw [hη]; exact hg
        · obtain ⟨P, hP, hEvalGtElim, hPp⟩ : ∃ P : MvPolynomialCarrier_3 ι, matrixInProof_9 (G (submoduleInProof_18 G (card ι) (k + 1))) P ∧ aeval t P = 0 ∧ P ∉ p := by
            by_contra hc
            push_neg at hc
            exact hg (And.intro hptImpl fun P hP h0 => hc P hP h0)
          have hp' : p = Ideal.span {P ∈ p | matrixInProof_9 (submoduleInProof_18 G (card ι) (k + 1)) P} := hpI
          have hI : IdealSpanCondition_3 (G (submoduleInProof_18 G (card ι) (k + 1))) (p ⊔ Ideal.span (AevalNormCondition (G (submoduleInProof_18 G (card ι) (k + 1))) t)) :=
            BoundedComplexity.IdealSpanCondition_3.subringLinearMap ((congrArg (· ⊔ Ideal.span (AevalNormCondition (G (submoduleInProof_18 G (card ι) (k + 1))) t)) hp').trans
              (Ideal.span_union _ _).symm) (by
                rintro Q (hQ | hQ)
                · exact hQ.2.mono (hG _)
                · exact (valuationBoundIffEval.1 hQ).1)
          obtain ⟨q, hq, hIq, evalRenameInProof, hqt⟩ := isPrimeBound idsInProof hG (hNBound_5 (k + 1)) hI
            (sup_le hptImpl (Ideal.span_le.2 fun Q hQ => aevalIff_88.2 (valuationBoundIffEval.1 hQ).2))
          haveI := hq
          have hlt : p < q := lt_of_le_of_ne (le_sup_left.trans hIq) fun e =>
            hPp (by rw [e]; exact hIq (Ideal.mem_sup_right (Ideal.subset_span (valuationBoundIffEval.2 ⟨hP, hEvalGtElim⟩))))
          have hh := Ideal.height_add_one_le_of_lt_of_isPrime hlt
          refine Or.inr ⟨q, hq, ?_, hqt, ?_⟩
          · rw [submoduleIdentity_218]; exact evalRenameInProof
          · push_cast
            exact (add_le_add hk (le_refl 1)).trans hh
  rcases binaryPolynomialLam (card ι + 1) with ⟨n, hn, h⟩ | ⟨p, hp, -, -, hk⟩
  · exact ⟨n, hn, h⟩
  · haveI := hp
    exact absurd (hk.trans (heightLeCard p)) (by norm_cast <;> omega)

end UniformPoints.ValuationLeOneIffPowLePowLeftTheory.Y

module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.SubmoduleZMod
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.CardNeZero

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.SmulOnePiFinTwoEquivTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.UpdateApplySysTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L)

theorem existsSubmoduleZMod_9 {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) (n : ℕ) {q q' : ℕ} [NeZero q] [NeZero q'] (Q : ℕ)
    (hPQ : (P : ℕ) ^ n ≤ Q) (hQ : Q ≤ q) (hQ' : Q ≤ q') {X : MixedSampleSpace → expIdentity w.D q} {Y : MixedSampleSpace → expIdentity w.D q'}
    (hXY : IsUniformLocal (pairVariables X Y)) :
    ∃ E : Fin 2 × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n),
      w.ScCondition P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q) E ![w.submoduleInProof_5 1 X, w.submoduleInProof_5 1 Y] := by
  classical
  let matrixInProof_17 : Fin 2 → ℕ := ![q, q']
  haveI : ∀ α, NeZero (matrixInProof_17 α) := fun α => by
    obtain rfl | rfl : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    · exact ‹NeZero q›
    · exact ‹NeZero q'›
  let e := (piFinTwoEquiv fun α => expIdentity w.D (matrixInProof_17 α)).symm
  let submoduleExpIdentity_4 : ∀ α, MixedSampleSpace → expIdentity w.D (matrixInProof_17 α) := fun α o => e (X o, Y o) α
  have hFDivisibility : IsUniformLocal fun o α => submoduleExpIdentity_4 α o := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hXY e
  have hQf : ∀ α, Q ≤ matrixInProof_17 α := fun α => by
    obtain rfl | rfl : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    · exact hQ
    · exact hQ'
  obtain ⟨E, hE⟩ := w.zModGt_4 hP n (ν := Fin 2) (q := matrixInProof_17) Q hPQ hQf submoduleExpIdentity_4 hFDivisibility
  refine ⟨E, ?_⟩
  have hV : (fun α => w.submoduleInProof_5 1 (submoduleExpIdentity_4 α)) = ![w.submoduleInProof_5 1 X, w.submoduleInProof_5 1 Y] := by
    funext α
    obtain rfl | rfl : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    · rfl
    · rfl
  rw [← hV]
  exact hE

theorem unfoldQuantitative {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) {n : ℕ} {ε δ : ℝ}
    {E : Fin 2 × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} {V W V' : MixedSampleSpace → 𝓞 L}
    (hE : w.ScCondition P n ε E ![V, W]) (s : 𝓞 L) (hs : s = 1 ∨ s = -1)
    (h : eventProbability (fun o => V' o ≠ V o + s * W o) ≤ δ) :
    w.ScCondition P n (δ + 2 * ε) (submoduleZMod_88 (w.fractionRingAlgebraMap P n s) E) ![V', W] := by
  classical
  unfold ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.ScCondition at hE ⊢
  obtain ⟨hU, hpr⟩ := hE
  have hε : 0 ≤ ε := le_trans measureReal_nonneg (hpr 0 1)
  have hδ : 0 ≤ δ := le_trans measureReal_nonneg h
  refine ⟨?_, fun α τ' => ?_⟩
  · let F : ZMod ((P : ℕ) ^ n) → (Fin 2 × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) →
        (Fin 2 × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      fun σ e i => if i.1 = 0 then e i + σ * e (1, i.2) else e i
    have hF : ∀ σ e, F (-σ) (F σ e) = e := by
      intro σ e
      funext i
      by_cases hi : i.1 = 0
      · simp only [F, hi, if_true, if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)]
        ring
      · simp only [F, hi, if_false]
    let eqv : (Fin 2 × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃ (Fin 2 × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := F (w.fractionRingAlgebraMap P n s)
        invFun := F (-w.fractionRingAlgebraMap P n s)
        left_inv := hF _
        right_inv := fun e => by simpa using hF (-w.fractionRingAlgebraMap P n s) e }
    have hU' : IsUniformLocal (fun o i => E i o) := by convert hU
    convert ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hU' eqv
    rfl
  · have tendstoAtTop_25 : τ' • s = s := by
      rcases hs with rfl | rfl
      · exact smul_one τ'
      · rw [smul_neg, smul_one]
    obtain rfl | rfl : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    · have h0 := hpr 0 τ'
      have h1 := hpr 1 τ'
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1 ⊢
      have hsub : {o | submoduleZMod_88 (w.fractionRingAlgebraMap P n s) E (0, τ') o ≠ w.fractionRingAlgebraMap P n (τ' • V' o)} ⊆
          ({o | E (0, τ') o ≠ w.fractionRingAlgebraMap P n (τ' • V o)} ∪ {o | E (1, τ') o ≠ w.fractionRingAlgebraMap P n (τ' • W o)}) ∪
            {o | V' o ≠ V o + s * W o} := by
        intro o ho
        by_contra hn
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hn
        apply ho
        obtain ⟨⟨e0, e1⟩, eVImpl⟩ := hn
        simp only [submoduleZMod_88, if_true]
        rw [e0, e1, eVImpl, smul_add, smul_mul', tendstoAtTop_25, map_add, w.mulIdentity_25 hP]
      calc eventProbability (fun o => submoduleZMod_88 (w.fractionRingAlgebraMap P n s) E (0, τ') o ≠ w.fractionRingAlgebraMap P n (τ' • V' o))
          ≤ productUniformMeasure.real (({o | E (0, τ') o ≠ w.fractionRingAlgebraMap P n (τ' • V o)} ∪
              {o | E (1, τ') o ≠ w.fractionRingAlgebraMap P n (τ' • W o)}) ∪ {o | V' o ≠ V o + s * W o}) :=
            measureReal_mono hsub
        _ ≤ (ε + ε) + δ := by
            refine (measureReal_union_le _ _).trans (add_le_add ?_ h)
            exact (measureReal_union_le _ _).trans (add_le_add h0 h1)
        _ = δ + 2 * ε := by ring
    · have h1 := hpr 1 τ'
      simp only [Matrix.cons_val_one, Matrix.head_cons] at h1 ⊢
      have hsh : ∀ o, submoduleZMod_88 (w.fractionRingAlgebraMap P n s) E (1, τ') o = E (1, τ') o := fun o => by
        simp only [submoduleZMod_88, if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)]
      simp only [hsh]
      linarith

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.SmulOnePiFinTwoEquivTheory

module

public import P.GaloisPrimeEstimates.GaloisConjugateShifts.ArtinLSeries
public import P.GaloisPrimeEstimates.ResidueCoordinates.SubmoduleExpIdentity
public import P.GaloisPrimeEstimates.ModulusChanges.EuclideanSpaceSpace

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem injectiveIdentity_8 {σ : Type} [Fintype σ] [DecidableEq σ] {D : Type} [Fintype D] [DecidableEq D]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {m : ℕ} [NeZero m]
    {Z : MixedSampleSpace → (α : σ) → expIdentity D (q α)} {X' : MixedSampleSpace → (α : σ) → expIdentity D (q' α)} (hU : IsUniformLocal (pairVariables Z X'))
    (hm : ∀ α, m ≤ q α) (hm' : ∀ α, m ≤ q' α) :
    ∃ (Θ carrierInProof : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (_ : ∀ α, Fintype (carrierInProof α)) (_ : ∀ α, DecidableEq (carrierInProof α)) (_ : ∀ α, Nonempty (carrierInProof α))
      (dec : (α : σ) → expIdentity D m × Θ α → expIdentity D (q α)) (bIdentity : (α : σ) → expIdentity D m × carrierInProof α → expIdentity D (q' α))
      (F F' : MixedSampleSpace → σ → expIdentity D m) (Q : MixedSampleSpace → (α : σ) → Θ α) (Q' : MixedSampleSpace → (α : σ) → carrierInProof α),
      (∀ α, Function.Injective (dec α)) ∧ (∀ α, Function.Injective (bIdentity α)) ∧
        (∀ α e θ j, (((dec α (e, θ) j).val : ℕ) : ZMod m) = e j) ∧
        (∀ α e θ j, (((bIdentity α (e, θ) j).val : ℕ) : ZMod m) = e j) ∧
        IsUniformLocal (pairVariables (pairVariables F Q) (pairVariables F' Q')) ∧
        (∀ α, eventProbability (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ Fintype.card D * (m : ℝ) / q α) ∧
        (∀ α, eventProbability (fun o => X' o α ≠ bIdentity α (F' o α, Q' o α)) ≤ Fintype.card D * (m : ℝ) / q' α) := by
  classical
  let idealSpan_3 : σ × D → ℕ := fun k => q k.1
  let naturalInProof_89 : σ × D → ℕ := fun k => q' k.1
  have : ∀ k, NeZero (idealSpan_3 k) := fun k => inferInstanceAs (NeZero (q k.1))
  have : ∀ k, NeZero (naturalInProof_89 k) := fun k => inferInstanceAs (NeZero (q' k.1))
  let colIdentity_3 : MixedSampleSpace → (k : σ × D) → ZMod (idealSpan_3 k) := fun o k => Z o k.1 k.2
  let submoduleExpIdentity_4 : MixedSampleSpace → (k : σ × D) → ZMod (naturalInProof_89 k) := fun o k => X' o k.1 k.2
  let e : (((α : σ) → expIdentity D (q α)) × ((α : σ) → expIdentity D (q' α))) ≃
      (((k : σ × D) → ZMod (idealSpan_3 k)) × ((k : σ × D) → ZMod (naturalInProof_89 k))) :=
    { toFun := fun x => (fun k => x.1 k.1 k.2, fun k => x.2 k.1 k.2)
      invFun := fun y => (fun α j => y.1 (α, j), fun α j => y.2 (α, j))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hUf : IsUniformLocal (pairVariables colIdentity_3 submoduleExpIdentity_4) := by
    convert ExportDependsOnTheory.submoduleIndep hU e using 1
  obtain ⟨DetIdentityAlgAlgebraicNumbersToData, hMatrix_40, matrixInProof_56, hMatrix_38, hAevalEqDerivation, hSubsetIdentity, hFDivisibility⟩ :=
    ArithmeticCondition.addBound_100 (σ := σ × D) (q := idealSpan_3) (q' := naturalInProof_89) hUf (m := m) (fun k => hm k.1) (fun k => hm' k.1)
  have hlt : ∀ {N : ℕ} (a : ZMod m) (t : Fin (N / m)), a.val + m * (t : ℕ) < N := by
    intro N a t
    have ha : a.val < m := ZMod.val_lt a
    have ht : (t : ℕ) + 1 ≤ N / m := t.isLt
    have h1 : m * ((t : ℕ) + 1) ≤ m * (N / m) := Nat.mul_le_mul_left m ht
    have h2 : m * (N / m) ≤ N := Nat.mul_div_le N m
    nlinarith
  let supportEqUpdate : ∀ {N : ℕ}, expIdentity D m × (D → Fin (N / m)) → expIdentity D N :=
    fun p j => (((p.1 j).val + m * (p.2 j : ℕ) : ℕ) : ZMod _)
  have hvalImpl : ∀ {N : ℕ} (p : expIdentity D m × (D → Fin (N / m))) (j : D),
      (supportEqUpdate p j).val = (p.1 j).val + m * (p.2 j : ℕ) := by
    intro N p j
    exact ZMod.val_cast_of_lt (hlt (p.1 j) (p.2 j))
  have hred : ∀ {N : ℕ} (p : expIdentity D m × (D → Fin (N / m))) (j : D),
      (((supportEqUpdate p j).val : ℕ) : ZMod m) = p.1 j := by
    intro N p j
    rw [hvalImpl]
    push_cast
    rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
  have hinj : ∀ {N : ℕ}, Function.Injective (supportEqUpdate (N := N)) := by
    intro N p p' h
    have hj : ∀ j, (p.1 j).val + m * (p.2 j : ℕ) = (p'.1 j).val + m * (p'.2 j : ℕ) := by
      intro j
      rw [← hvalImpl p j, ← hvalImpl p' j, h]
    have hm0 : 0 < m := NeZero.pos m
    have hmodImpl : ∀ j, (p.1 j).val = (p'.1 j).val := by
      intro j
      have h1 := congrArg (· % m) (hj j)
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at h1
      exact h1
    have hdivImpl : ∀ j, (p.2 j : ℕ) = (p'.2 j : ℕ) := by
      intro j
      have h1 := hj j
      rw [hmodImpl j] at h1
      exact Nat.eq_of_mul_eq_mul_left hm0 (by omega)
    exact Prod.ext (funext fun j => ZMod.val_injective _ (hmodImpl j)) (funext fun j => Fin.ext (hdivImpl j))
  have hpos : ∀ {N : ℕ}, m ≤ N → Nonempty (Fin (N / m)) := fun {N} h =>
    ⟨⟨0, Nat.div_pos h (NeZero.pos m)⟩⟩
  have hex : ∀ (A : D → MixedSampleSpace → Prop), eventProbability (fun o => ∃ j, A j o) ≤ ∑ j, eventProbability (A j) := by
    intro A
    have hs : {o | ∃ j, A j o} = ⋃ j ∈ (Finset.univ : Finset D), {o | A j o} := by ext; simp
    show productUniformMeasure.real {o | ∃ j, A j o} ≤ ∑ j, productUniformMeasure.real {o | A j o}
    rw [hs]
    exact measureReal_biUnion_finset_le _ _
  have hcoord : ∀ {N : ℕ} [NeZero N] (z : expIdentity D N) (p : expIdentity D m × (D → Fin (N / m))),
      z ≠ supportEqUpdate p → ∃ j, ((z j).val : ℤ) ≠ ((p.1 j).val : ℤ) + (m : ℤ) * ((p.2 j : ℕ) : ℤ) := by
    intro N _ z p hNeInProof
    by_contra hc
    push Not at hc
    apply hNeInProof
    funext j
    have h1 : (z j).val = (supportEqUpdate p j).val := by
      rw [hvalImpl]
      exact_mod_cast hc j
    exact ZMod.val_injective _ h1
  have hsum : ∀ (N : ℕ) (r : D → ℝ), (∀ j, r j ≤ (m : ℝ) / N) →
      ∑ j, r j ≤ Fintype.card D * (m : ℝ) / N := by
    intro N r hr
    calc ∑ j, r j ≤ ∑ _j : D, (m : ℝ) / N := Finset.sum_le_sum fun j _ => hr j
      _ = Fintype.card D * (m : ℝ) / N := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
  let e2 : (((σ × D → ZMod m) × ((k : σ × D) → Fin (idealSpan_3 k / m))) ×
        ((σ × D → ZMod m) × ((k : σ × D) → Fin (naturalInProof_89 k / m)))) ≃
      (((σ → expIdentity D m) × ((α : σ) → D → Fin (q α / m))) ×
        ((σ → expIdentity D m) × ((α : σ) → D → Fin (q' α / m)))) :=
    { toFun := fun x => ((fun α j => x.1.1 (α, j), fun α j => x.1.2 (α, j)),
        (fun α j => x.2.1 (α, j), fun α j => x.2.2 (α, j)))
      invFun := fun y => ((fun k => y.1.1 k.1 k.2, fun k => y.1.2 k.1 k.2),
        (fun k => y.2.1 k.1 k.2, fun k => y.2.2 k.1 k.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨fun α => D → Fin (q α / m), fun α => D → Fin (q' α / m), fun α => inferInstance,
    fun α => inferInstance, fun α => ⟨fun _ => (hpos (hm α)).some⟩, fun α => inferInstance,
    fun α => inferInstance, fun α => ⟨fun _ => (hpos (hm' α)).some⟩, fun α => supportEqUpdate, fun α => supportEqUpdate,
    fun o α j => DetIdentityAlgAlgebraicNumbersToData o (α, j), fun o α j => hMatrix_40 o (α, j), fun o α j => matrixInProof_56 o (α, j),
    fun o α j => hMatrix_38 o (α, j), fun α => hinj, fun α => hinj, fun α e θ j => hred (e, θ) j,
    fun α e θ j => hred (e, θ) j, ?_, fun α => ?_, fun α => ?_⟩
  · convert ExportDependsOnTheory.submoduleIndep hAevalEqDerivation e2 using 1
  · refine (measureReal_mono fun o ho => hcoord _ _ ho).trans ((hex _).trans (hsum _ _ fun j => ?_))
    exact hSubsetIdentity (α, j)
  · refine (measureReal_mono fun o ho => hcoord _ _ ho).trans ((hex _).trans (hsum _ _ fun j => ?_))
    exact hFDivisibility (α, j)

theorem primesZModIdentity_2 (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) (n : ℕ) {q : ℕ} (x : expIdentity w.D q)
    (e : expIdentity w.D ((P : ℕ) ^ n)) (hx : ∀ j, (((x j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    (τ' : L ≃ₐ[ℚ] L) :
    w.fractionRingAlgebraMap P n (τ' • ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1) x) =
      euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (fun τ'' => (w.primesZMod P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ''))
        e τ' := by
  have hrd : ∀ a, w.fractionRingAlgebraMap P n a = w.primesZMod P hP n a := fun a => by rw [PairMemDomUpperData.fractionRingAlgebraMap, dite_cond_eq_true (eq_true hP)]; rfl
  rw [hrd]
  simp only [euclideanSpaceSpace, ZeroFreeHalfPlane.Field.lieLeNorm, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
    Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm τ' (((x j).val : ℤ)), map_zsmul, zsmul_eq_mul, Int.cast_natCast, hx j]

end ArtinLSeries.GaloisConjugateShifts

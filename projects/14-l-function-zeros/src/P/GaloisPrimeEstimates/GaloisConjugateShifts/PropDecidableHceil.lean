module

public import P.GaloisPrimeEstimates.GaloisConjugateShifts.ArtinLSeries
public import P.ResidueConePoints.PrimewiseSpans.MeasurableConditionCardCondition
public import P.GaloisPrimeEstimates.ProfileRealization.Restrict
public import P.GaloisPrimeEstimates.ProfileRealization.FamilyConditionDrop
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.PrimeFamilies.LamMatrix
public import P.GaloisPrimeEstimates.DigitExpansions.UnfoldEqOrLtLe
public import P.GaloisPrimeEstimates.GaloisConjugateShifts.Primes

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ToRingHomApplySumPiEquivProdPiTheory

theorem submoduleIndep {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E) (e : Γ ≃ Δ) :
    IsUniformLocal fun o => e (E o) := by
  obtain ⟨⟨I, hI⟩, hp⟩ := hE
  refine ⟨⟨I, fun x y hxy => by simp only [hI hxy]⟩, fun c => ?_⟩
  have h1 : (fun o => e (E o) = c) = fun o => E o = e.symm c := by
    funext o; exact propext (e.eq_symm_apply).symm
  rw [h1, hp, Fintype.card_congr e]

theorem zModBound_38 {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ k, NeZero (q k)]
    {X : (k : ι) → MixedSampleSpace → ZMod (q k)} (hX : IsUniformLocal fun o k => X k o) {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z)
    (hXZ : Indep (fun o k => X k o) Z) {m : ℕ} [NeZero m] (hm : ∀ k, m ≤ q k) :
    ∃ E : ι → MixedSampleSpace → ZMod m, IsUniformLocal (fun o k => E k o) ∧
      Indep (fun o => ((fun k => X k o), (fun k => E k o))) Z ∧
      ∀ k, eventProbability (fun o => E k o ≠ submoduleInProof_2 m (lieLeNorm (X k)) o) ≤ (m : ℝ) / q k := by
  obtain ⟨E, Q, hGt_9, hind, hpr⟩ := ZeroFreeHalfPlane.expIdentityLePow hX hZImpl hXZ hm
  refine ⟨E, submoduleIndepEquivGt hGt_9, hind.mono (fun o o' h => ?_) (fun _ _ h => h),
    fun k => submoduleLeT (Q := fun o => ((Q k o : ℕ))) (hpr k)⟩
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨h.1, h.2.1⟩

open Classical in
theorem zModGtSubmodule (w : PairMemDomUpperData L) {ν : Type} [Fintype ν] [DecidableEq ν] {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid)
    (n : ℕ) {q : ν → ℕ} [∀ α, NeZero (q α)] (Q : ℕ) (hPQ : (P : ℕ) ^ n ≤ Q) (hQ : ∀ α, Q ≤ q α)
    (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (hX : IsUniformLocal fun o α => X α o) {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z)
    (hXZ : Indep (fun o α => X α o) Z) :
    ∃ E : ν × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n),
      w.ScCondition P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q) E (fun α => w.submoduleInProof_5 1 (X α)) ∧
      Indep (fun o => ((fun α => X α o), (fun i => E i o))) Z := by
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ n
  let idealSpan_3 : ν × w.D → ℕ := fun k => q k.1
  haveI : ∀ k, NeZero (idealSpan_3 k) := fun k => inferInstanceAs (NeZero (q k.1))
  let hContinuousEqBy_2 : (k : ν × w.D) → MixedSampleSpace → ZMod (idealSpan_3 k) := fun k o => X k.1 o k.2
  let e : ((α : ν) → expIdentity w.D (q α)) ≃ ((k : ν × w.D) → ZMod (idealSpan_3 k)) :=
    { toFun := fun x k => x k.1 k.2
      invFun := fun y α j => y (α, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hXc : IsUniformLocal fun o k => hContinuousEqBy_2 k o := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hX e
  have hIndepIdentity_133 : Indep (fun o k => hContinuousEqBy_2 k o) Z :=
    hXZ.mono (fun o o' h => by funext k; exact congrFun (congrFun h k.1) k.2) fun _ _ h => h
  obtain ⟨subalgebraInProof_29, squarefreeInProof_10, hEi, hMaxEqBy⟩ := zModBound_38 (q := idealSpan_3) (X := hContinuousEqBy_2) hXc hZImpl hIndepIdentity_133 (m := m)
    (fun k => hPQ.trans (hQ k.1))
  let e' : ((k : ν × w.D) → ZMod m) ≃ (ν → expIdentity w.D m) :=
    { toFun := fun y α j => y (α, j)
      invFun := fun x k => x k.1 k.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let Y : MixedSampleSpace → ν → expIdentity w.D m := fun o => e' fun k => subalgebraInProof_29 k o
  have hY : IsUniformLocal Y := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep squarefreeInProof_10 e'
  let mvPolynomialInProof_19 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.primesZMod P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19) := w.bijectiveGtMulSemiringAction hP n
  refine ⟨fun i o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 (Y o i.1) i.2, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · convert expIdentityZModGt (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 hb hY
  · have hrd : ∀ a, w.fractionRingAlgebraMap P n a = w.primesZMod P hP n a := fun a => by rw [PairMemDomUpperData.fractionRingAlgebraMap, dif_pos hP]; rfl
    have hsub : ∀ o, euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 (Y o α) τ' ≠ w.fractionRingAlgebraMap P n (τ' • w.submoduleInProof_5 1 (X α) o) →
        ∃ j : w.D, subalgebraInProof_29 (α, j) o ≠ submoduleInProof_2 m (ArithmeticProofFramework.ResidueGeometry.lieLeNorm (hContinuousEqBy_2 (α, j))) o := by
      intro o ho
      by_contra hc
      push_neg at hc
      apply ho
      have hYSubsetMulAction : Y o α = fun j => ((((X α o j).val : ℕ) : ℤ) : ZMod m) := by
        funext j
        exact hc j
      rw [hYSubsetMulAction, hrd]
      simp only [euclideanSpaceSpace, mvPolynomialInProof_19, PairMemDomUpperData.submoduleInProof_5, ZeroFreeHalfPlane.Field.lieLeNorm, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
        Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm τ' (((X α o j).val : ℤ)), map_zsmul, zsmul_eq_mul]
    calc eventProbability (fun o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 (Y o α) τ' ≠ w.fractionRingAlgebraMap P n (τ' • w.submoduleInProof_5 1 (X α) o))
        ≤ eventProbability (fun o => ∃ j : w.D, subalgebraInProof_29 (α, j) o ≠ submoduleInProof_2 m (ArithmeticProofFramework.ResidueGeometry.lieLeNorm (hContinuousEqBy_2 (α, j))) o) :=
          measureReal_mono (fun o ho => hsub o ho)
      _ ≤ ∑ j : w.D, eventProbability (fun o => subalgebraInProof_29 (α, j) o ≠ submoduleInProof_2 m (ArithmeticProofFramework.ResidueGeometry.lieLeNorm (hContinuousEqBy_2 (α, j))) o) :=
          ToRingHomApplyMeasureRealBiUnionTheory.sumBound_4 _
      _ ≤ ∑ _j : w.D, ((m : ℕ) : ℝ) / Q := by
          refine Finset.sum_le_sum fun j _ => (hMaxEqBy (α, j)).trans ?_
          have hAevalGtElim : (0 : ℝ) < Q := by
            have : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
            exact_mod_cast this.trans_le hPQ
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hAevalGtElim (by exact_mod_cast hQ α)
      _ = (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
  · refine hEi.mono (fun o o' h => ?_) fun _ _ h => h
    simp only [Prod.mk.injEq] at h ⊢
    refine ⟨funext fun α => funext fun j => congrFun h.1 (α, j), funext fun i => ?_⟩
    show euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 (e' (fun k => subalgebraInProof_29 k o) i.1) i.2 = euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 (e' (fun k => subalgebraInProof_29 k o') i.1) i.2
    rw [h.2]

theorem lamGt_30 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {a : Nat.Primes → ι → ℕ → ℝ → ℝ≥0} {V : ι → MixedSampleSpace → 𝓞 L}
    (h : w.lamInProof ω S n a V) (eq : ι ≃ κ) : w.lamInProof ω S n (fun P => a P ∘ eq.symm) (V ∘ eq.symm) := by
  obtain ⟨hl, hc, hP⟩ := h
  refine ⟨fun k => hl _, ?_, fun P hP' => ?_⟩
  · rw [← Fintype.card_congr eq]; exact hc
  · obtain ⟨h1, h2, h3, E, hE⟩ := hP P hP'
    exact ⟨fun k => h1 _, fun k m μ => h2 _ m μ, h3, fun k => E (eq.symm k),
      IsUniformLocal.reindexImpl hE.1 eq.symm.injective, fun k => hE.2 _⟩

theorem powBoundInProof_1926 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} (hS : 1 ≤ S) {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {q : ι → ℕ} (hq : w.MatrixPosCardBitsData ω S n q) : ∀ γ, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ q γ := fun γ P hP => by
  have hf := (hq γ).2 P hP
  have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.2 P.2.pos
  have hSumMemRange := pow_pos hP0 n
  have memComplSingletonIff : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have h4 : ((P : ℕ) : ℝ) ^ n ≤ 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 := by nlinarith
  have h5 : (((P : ℕ) ^ n : ℕ) : ℝ) ≤ ((q γ : ℕ) : ℝ) := by push_cast; exact h4.trans hf
  exact_mod_cast h5

end ToRingHomApplySumPiEquivProdPiTheory

open Classical in
theorem SubmoduleExpIdentityCondition.swap {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {σ σ' : Type} [Fintype σ] [DecidableEq σ]
    [Fintype σ'] [DecidableEq σ'] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} {q' : σ' → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {B e : ℝ}
    (hs : MeasurableConditionCardCondition ω S n fun P (i : (σ ⊕ σ') × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1)
    (h : SubmoduleExpIdentityCondition w ω S n (fun P i => Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1)
      (Sum.elim q q') B e) :
    SubmoduleExpIdentityCondition w ω S n (fun P i => Sum.elim (fun α => a' P (α, i.2)) (fun α => a P (α, i.2)) i.1)
      (Sum.elim q' q) B e := by
  intro X hX
  let _ : DecidableEq (σ ⊕ σ') := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq (σ' ⊕ σ) := fun a b => Classical.propDecidable (a = b)
  let equivPerm : ((γ : σ' ⊕ σ) → expIdentity w.D (Sum.elim q' q γ)) ≃ ((γ : σ ⊕ σ') → expIdentity w.D (Sum.elim q q' γ)) :=
    { toFun := fun c γ => match γ with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      invFun := fun c γ => match γ with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      left_inv := fun c => by funext γ; cases γ <;> rfl
      right_inv := fun c => by funext γ; cases γ <;> rfl }
  let Y : (γ : σ ⊕ σ') → MixedSampleSpace → expIdentity w.D (Sum.elim q q' γ) := fun γ o => equivPerm (fun δ => X δ o) γ
  have hY : IsUniformLocal fun o γ => Y γ o := ToRingHomApplySumPiEquivProdPiTheory.submoduleIndep hX equivPerm
  let eq : (σ ⊕ σ') × (L ≃ₐ[ℚ] L) ≃ (σ' ⊕ σ) × (L ≃ₐ[ℚ] L) :=
    Equiv.prodCongr (Equiv.sumComm σ σ') (Equiv.refl _)
  have h1 := PairMemDomUpperData.FamilyCondition.reindexImpl hs (h Y hY) eq
  have e1 : (fun P (i : (σ' ⊕ σ) × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a' P (α, i.2)) (fun α => a P (α, i.2)) i.1) =
      fun P => (fun (i : (σ ⊕ σ') × (L ≃ₐ[ℚ] L)) =>
        Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1) ∘ eq.symm := by
    funext P i; rcases i with ⟨γ | γ, τ⟩ <;> rfl
  have e2 : eqvInProof_8 w X = eqvInProof_8 w Y ∘ eq.symm := by
    funext i; rcases i with ⟨γ | γ, τ⟩ <;> rfl
  rw [e1, e2]; exact h1

open Classical in
theorem SubmoduleExpIdentityCondition.drop {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ} {σ σ' : Type}
    [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : MeasurableConditionCardCondition ω S n fun P (i : (σ ⊕ σ') × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1)
    {q : σ → ℕ} {q' : σ' → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (hq : w.MatrixPosCardBitsData ω S n (Sum.elim q q'))
    (hbig : ∀ γ, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Sum.elim q q' γ)
    {B e : ℝ} (hB : B ≤ 4 * G) (he : e ≤ 3)
    (h : SubmoduleExpIdentityCondition w ω S n (fun P i => Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1)
      (Sum.elim q q') B e) :
    SubmoduleExpIdentityCondition w ω S n a q (B + S ^ 30) (e + 1 / S) := by
  intro X hX
  let _ : DecidableEq σ := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq σ' := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq (σ ⊕ σ') := fun a b => Classical.propDecidable (a = b)
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  obtain ⟨Y, hY, hYX⟩ := isRatLeSqrt ((α : σ') → expIdentity w.D (q' α)) hX.1
  let Y' : (α : σ') → MixedSampleSpace → expIdentity w.D (q' α) := fun α o => Y o α
  let wittVectorInl : (γ : σ ⊕ σ') → MixedSampleSpace → expIdentity w.D (Sum.elim q q' γ) := fun γ =>
    Sum.rec (motive := fun γ => MixedSampleSpace → expIdentity w.D (Sum.elim q q' γ)) (fun α => X α) (fun α => Y' α) γ
  have hX2 : IsUniformLocal fun o α => X α o := by convert hX
  have hU : IsUniformLocal fun o γ => wittVectorInl γ o := by
    have := ExportDependsOnTheory.submoduleIndep (indepIff.2 ⟨hX2, hY, hYX.symm⟩)
      (Equiv.sumPiEquivProdPi fun γ => expIdentity w.D (Sum.elim q q' γ)).symm
    convert this using 1
    funext o γ
    cases γ <;> rfl
  have realInProof_31 : ∀ γ, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ Sum.elim q q' γ := ToRingHomApplySumPiEquivProdPiTheory.powBoundInProof_1926 hS1 hq
  have hHAIdentity : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    have h0 := hs.2.1
    rw [Fintype.card_prod, Fintype.card_sum] at h0
    rw [Fintype.card_prod]
    push_cast at h0 ⊢
    nlinarith [(Nat.cast_nonneg (Fintype.card σ') : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg (Fintype.card (L ≃ₐ[ℚ] L)) : (0 : ℝ) ≤ _)]
  have hPrimesEqBy : MeasurableConditionCardCondition ω S n a :=
    ⟨fun P hP => ⟨fun i => (hs.1 P hP).1 (Sum.inl i.1, i.2), fun i m μ => (hs.1 P hP).2 (Sum.inl i.1, i.2) m μ⟩,
      hHAIdentity, hs.2.2⟩
  let eq : (σ ⊕ σ') × (L ≃ₐ[ℚ] L) ≃ (σ × (L ≃ₐ[ℚ] L)) ⊕ (σ' × (L ≃ₐ[ℚ] L)) :=
    Equiv.sumProdDistrib σ σ' (L ≃ₐ[ℚ] L)
  have e1 : (fun P => Sum.elim (a P) (a' P)) = fun P => (fun (i : (σ ⊕ σ') × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1) ∘ eq.symm := by
    funext P i; rcases i with ⟨α, τ⟩ | ⟨α, τ⟩ <;> rfl
  have e2 : Sum.elim (eqvInProof_8 w X) (eqvInProof_8 w Y') = eqvInProof_8 w wittVectorInl ∘ eq.symm := by
    funext i; rcases i with ⟨α, τ⟩ | ⟨α, τ⟩ <;> rfl
  have hJImpl : w.FamilyCondition ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim (eqvInProof_8 w X) (eqvInProof_8 w Y')) B e := by
    rw [e1, e2]; exact PairMemDomUpperData.FamilyCondition.reindexImpl hs (h wittVectorInl (by convert hU)) eq
  have htJ : w.lamInProof ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim (eqvInProof_8 w X) (eqvInProof_8 w Y')) := by
    rw [e1, e2]
    exact ToRingHomApplySumPiEquivProdPiTheory.lamGt_30 (CurryArrowCongrTheory.lamInProof_38 hS1 hreg.2.1 hs realInProof_31 hbig (by convert hU)) eq
  have htA : w.lamInProof ω S n a (eqvInProof_8 w X) :=
    CurryArrowCongrTheory.lamInProof_38 hS1 hreg.2.1 hPrimesEqBy (fun α => realInProof_31 (Sum.inl α)) (fun α => hbig (Sum.inl α)) hX
  refine PairMemDomUpperData.FamilyCondition.drop hreg htJ htA ?_ hB he hJImpl
  intro P hP
  have hSp : P ∈ w.submoduleAddSubmonoid := hreg.2.1 (Finset.mem_coe.2 hP)
  set Q : ℕ := max ((P : ℕ) ^ n) ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ with hQEqAdd
  have hPQ : (P : ℕ) ^ n ≤ Q := le_max_left _ _
  have hQ : ∀ γ, Q ≤ Sum.elim q q' γ := fun γ => max_le (realInProof_31 γ P hP) (Nat.ceil_le.2 (hbig γ P hP))
  have hAevalGtElim : (0 : ℝ) < Q := by
    have : 0 < (P : ℕ) ^ n := pow_pos P.2.pos n
    exact_mod_cast lt_of_lt_of_le this hPQ
  have hceil : ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ ≤ Q := le_max_right _ _
  have hCardIdentity_19 : (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Q :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hErrBound : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / Q ≤ rankLeMinpoly S := by
    rw [div_le_iff₀ hAevalGtElim, ZeroFreeHalfPlane.rankLeMinpoly, inv_pow]
    have hValueNonneg_28 : (0 : ℝ) < S ^ 20 := by positivity
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℝ) ^ n)
        = (S ^ 20)⁻¹ * ((Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20) := by field_simp
      _ ≤ (S ^ 20)⁻¹ * Q := mul_le_mul_of_nonneg_left hCardIdentity_19 (inv_nonneg.2 hValueNonneg_28.le)
  obtain ⟨E, hE, hiX⟩ := ToRingHomApplySumPiEquivProdPiTheory.zModGtSubmodule w hSp n Q hPQ (fun α => hQ (Sum.inl α)) X hX2 hY.1
    hYX.symm
  obtain ⟨E', hEImpl, hIndepIdentity_20⟩ := ToRingHomApplySumPiEquivProdPiTheory.zModGtSubmodule w hSp n Q hPQ (fun α => hQ (Sum.inr α)) Y' hY hiX.1
    (hiX.symm.mono (fun o o' h => by funext α; exact congrFun h α) fun _ _ h => h)
  have hIndepIdentity_2 : Indep (fun o i => E i o) (fun o i => E' i o) :=
    hIndepIdentity_20.symm.mono (fun o o' h => congrArg Prod.snd h) fun o o' h => congrArg Prod.snd h
  refine ⟨E, E', ⟨elimGt_11 hE.1 hEImpl.1 hIndepIdentity_2, ?_⟩, ?_⟩
  · rintro (⟨α, τ⟩ | ⟨α, τ⟩)
    · exact (hE.2 α τ).trans hErrBound
    · exact (hEImpl.2 α τ).trans hErrBound
  · refine hIndepIdentity_20.mono (fun o o' h => congrArg Prod.snd h) fun o o' h => ?_
    replace h := Prod.ext_iff.1 h
    show (fun i => eqvInProof_8 w X i o, fun i => E i o) = (fun i => eqvInProof_8 w X i o', fun i => E i o')
    rw [Prod.mk.injEq]
    refine ⟨funext fun i => ?_, h.2⟩
    have hx : X i.1 o = X i.1 o' := congrFun h.1 i.1
    show i.2 • lieLeNorm (w.linearIndependentMemSubmodule 1) (X i.1 o) = i.2 • lieLeNorm (w.linearIndependentMemSubmodule 1) (X i.1 o')
    rw [hx]

end ArtinLSeries.GaloisConjugateShifts

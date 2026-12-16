module

public import P.GaloisPrimeEstimates.GaloisConjugateShifts.ArtinLSeries
public import P.GaloisPrimeEstimates.GaloisConjugateShifts.PrimesZModIdentity
public import P.GaloisPrimeEstimates.ResidueCoordinates.AddLeCard
public import P.ResidueConePoints.PrimewiseSpans.DistLeLog
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.CurryArrowCongrTheory.NcardLeCardMeasureRealBiUnionTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem unfoldMeasureRealMonoLe_4 {A B : MixedSampleSpace → Prop} (h : ∀ o, A o → B o) : eventProbability A ≤ eventProbability B :=
  measureReal_mono fun o ho => h o ho

theorem addBound_33 (A B : MixedSampleSpace → Prop) : eventProbability (fun o => A o ∨ B o) ≤ eventProbability A + eventProbability B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

theorem sumBound_3 {ι : Type} [Fintype ι] (A : ι → MixedSampleSpace → Prop) :
    eventProbability (fun o => ∃ i, A i o) ≤ ∑ i, eventProbability (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold eventProbability
  rw [e]
  exact measureReal_biUnion_finset_le _ _

theorem addIdentity_957 {O D T : Type} [CommRing O] [Fintype D] [Fintype T] {m : ℕ} (b : Module.Basis D ℤ O)
    (ρ : T → O →+* ZMod m) (x y : D → ZMod m) :
    euclideanSpaceSpace b ρ (x + y) = euclideanSpaceSpace b ρ x + euclideanSpaceSpace b ρ y := by
  funext τ
  simp only [euclideanSpaceSpace, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem reprIdentity_13 {O D : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {n : ℕ}
    (x : expIdentity D n) (j : D) : b.repr (ZeroFreeHalfPlane.Field.lieLeNorm b x) j = ((x j).val : ℤ) := by
  unfold ZeroFreeHalfPlane.Field.lieLeNorm
  rw [map_sum, Finsupp.finset_sum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

theorem qBound_4 {O D : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O)
    {n : ℕ} [NeZero n] (x : expIdentity D n) : univSup_2 b (ZeroFreeHalfPlane.Field.lieLeNorm b x) ≤ n := by
  unfold univSup_2
  refine Finset.sup_le fun j _ => ?_
  rw [reprIdentity_13, Int.natAbs_natCast]
  exact (ZMod.val_lt (x j)).le

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def matrixZMod (w : PairMemDomUpperData L) (P : Nat.Primes) (hP : P ∈ w.submoduleAddSubmonoid) (n : ℕ) :
    (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod ((P : ℕ) ^ n) :=
  fun τ' => (w.primesZMod P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')

theorem matrixZModLeDec (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) {n : ℕ} {σ : Type} {q : σ → ℕ}
    {Θ : σ → Type} {dec : (α : σ) → expIdentity w.D ((P : ℕ) ^ n) × Θ α → expIdentity w.D (q α)}
    (hdec : ∀ α e θ j, (((dec α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    {Z : MixedSampleSpace → (α : σ) → expIdentity w.D (q α)} {F : MixedSampleSpace → σ → expIdentity w.D ((P : ℕ) ^ n)} {Q : MixedSampleSpace → (α : σ) → Θ α}
    (α : σ) (τ' : L ≃ₐ[ℚ] L) :
    eventProbability (fun o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (matrixZMod w P hP n) (F o α) τ' ≠ w.fractionRingAlgebraMap P n (τ' • ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1) (Z o α))) ≤
      eventProbability (fun o => Z o α ≠ dec α (F o α, Q o α)) := by
  refine unfoldMeasureRealMonoLe_4 fun o ho heq => ho ?_
  rw [heq, primesZModIdentity_2 w hP n _ (F o α) (hdec α (F o α) (Q o α)) τ']
  rfl

open Classical in
theorem elimGt_13 (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) {n : ℕ} {σ : Type} [Fintype σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {Θ carrierInProof : σ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, Fintype (carrierInProof α)] {dec : (α : σ) → expIdentity w.D ((P : ℕ) ^ n) × Θ α → expIdentity w.D (q α)}
    {bIdentity : (α : σ) → expIdentity w.D ((P : ℕ) ^ n) × carrierInProof α → expIdentity w.D (q' α)}
    (hdec : ∀ α e θ j, (((dec α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    (bIdentity_56 : ∀ α e θ j, (((bIdentity α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    {Z : MixedSampleSpace → (α : σ) → expIdentity w.D (q α)} {X' : MixedSampleSpace → (α : σ) → expIdentity w.D (q' α)}
    {F F' : MixedSampleSpace → σ → expIdentity w.D ((P : ℕ) ^ n)} {Q : MixedSampleSpace → (α : σ) → Θ α} {Q' : MixedSampleSpace → (α : σ) → carrierInProof α}
    (hU : IsUniformLocal (pairVariables (pairVariables F Q) (pairVariables F' Q'))) {t : ℝ}
    (hZImpl : ∀ α, eventProbability (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ t)
    (hX : ∀ α, eventProbability (fun o => X' o α ≠ bIdentity α (F' o α, Q' o α)) ≤ t) :
    w.SubmoduleCondition_2 P n t (fun i o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (matrixZMod w P hP n)
        (Sum.elim (fun α => F o α) (fun α => F' o α) i.1) i.2)
      (eqvInProof_8 w fun γ o => ArithmeticCondition.submoduleExpIdentity_12 Z X' γ o) := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.2.ne_zero⟩
  obtain ⟨hAevalEqDerivation, hIndepIffIdentity_2, hI⟩ := indepIff.1 hU
  have hP2 : IsUniformLocal (pairVariables F F') := indepIff.2 ⟨ExportDependsOnTheory.submoduleSubmoduleHA hAevalEqDerivation, ExportDependsOnTheory.submoduleSubmoduleHA hIndepIffIdentity_2,
    hI.mono (ExportDependsOnTheory.submoduleInjective F Q) (ExportDependsOnTheory.submoduleInjective F' Q')⟩
  let eRImpl : expIdentity w.D ((P : ℕ) ^ n) ≃ ((L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    Equiv.ofBijective _ (w.bijectiveGtMulSemiringAction hP n)
  let e : (σ → expIdentity w.D ((P : ℕ) ^ n)) × (σ → expIdentity w.D ((P : ℕ) ^ n)) ≃
      ((σ ⊕ σ) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    (Equiv.sumArrowEquivProdArrow σ σ _).symm.trans
      ((Equiv.arrowCongr (Equiv.refl _) eRImpl).trans (Equiv.curry _ _ _).symm)
  refine ⟨?_, ?_⟩
  · convert ExportDependsOnTheory.submoduleIndep hP2 e using 1
    funext o i
    rcases i with ⟨γ | γ, τ'⟩ <;> rfl
  · rintro ⟨γ | γ, τ'⟩
    · exact (matrixZModLeDec w hP hdec (Q := Q) γ τ').trans (hZImpl γ)
    · exact (matrixZModLeDec w hP bIdentity_56 (Q := Q') γ τ').trans (hX γ)

open Classical in
theorem matrixZModLeCard (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) {n : ℕ} {σ : Type} [Fintype σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {Θ carrierInProof : σ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, Fintype (carrierInProof α)] {dec : (α : σ) → expIdentity w.D ((P : ℕ) ^ n) × Θ α → expIdentity w.D (q α)}
    {bIdentity : (α : σ) → expIdentity w.D ((P : ℕ) ^ n) × carrierInProof α → expIdentity w.D (q' α)}
    (hdec : ∀ α e θ j, (((dec α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    (bIdentity_56 : ∀ α e θ j, (((bIdentity α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    {Z : MixedSampleSpace → (α : σ) → expIdentity w.D (q α)} {X' : MixedSampleSpace → (α : σ) → expIdentity w.D (q' α)} (setoidInProof_19 : IsUniformLocal (pairVariables Z X'))
    {F F' : MixedSampleSpace → σ → expIdentity w.D ((P : ℕ) ^ n)} {Q : MixedSampleSpace → (α : σ) → Θ α} {Q' : MixedSampleSpace → (α : σ) → carrierInProof α}
    (hU : IsUniformLocal (pairVariables (pairVariables F Q) (pairVariables F' Q'))) {s s' : σ → ℝ}
    (hZImpl : ∀ α, eventProbability (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ s α)
    (hX : ∀ α, eventProbability (fun o => X' o α ≠ bIdentity α (F' o α, Q' o α)) ≤ s' α) :
    (IsUniformLocal fun o (i : σ × (L ≃ₐ[ℚ] L)) => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (matrixZMod w P hP n) (F o i.1) i.2 +
        euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (matrixZMod w P hP n) (F' o i.1) i.2) ∧
      ∀ α τ', eventProbability (fun o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (matrixZMod w P hP n) (F o α) τ' +
          euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (matrixZMod w P hP n) (F' o α) τ' ≠
            w.fractionRingAlgebraMap P n (τ' • ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1) (expIdentity_3 (w.linearIndependentMemSubmodule 1) (Z o α) (ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1) (X' o α))))) ≤
        s α + s' α + (Fintype.card w.D : ℝ) * q' α / q α := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.2.ne_zero⟩
  obtain ⟨hAevalEqDerivation, hIndepIffIdentity_2, hI⟩ := indepIff.1 hU
  have hENNRealBound : Indep F' F :=
    (hI.mono (ExportDependsOnTheory.submoduleInjective F Q) (ExportDependsOnTheory.submoduleInjective F' Q')).symm
  have hsum : IsUniformLocal fun o α => F o α + F' o α := by
    convert (Indep.mvPolynomialDvdAeval (ExportDependsOnTheory.submoduleSubmoduleHA hIndepIffIdentity_2) hENNRealBound fun x => Equiv.addLeft x).1 using 1
    funext o
    rfl
  refine ⟨?_, fun α τ' => ?_⟩
  · let eRImpl : expIdentity w.D ((P : ℕ) ^ n) ≃ ((L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      Equiv.ofBijective _ (w.bijectiveGtMulSemiringAction hP n)
    let e : (σ → expIdentity w.D ((P : ℕ) ^ n)) ≃ (σ × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      (Equiv.arrowCongr (Equiv.refl σ) eRImpl).trans (Equiv.curry _ _ _).symm
    convert ExportDependsOnTheory.submoduleIndep hsum e using 1
    funext o i
    exact (congrFun (addIdentity_957 (w.linearIndependentMemSubmodule 1) (matrixZMod w P hP n) (F o i.1) (F' o i.1)) i.2).symm
  obtain ⟨hZ0, -, hIndepIff_4⟩ := indepIff.1 setoidInProof_19
  have hAlgebraMapEqBy : IsUniformLocal fun o => Z o α := ((iffCardSubmoduleIndep (E := fun α o => Z o α)).1 hZ0).1 α
  have overIndep_2 : Indep (fun o => Z o α) (fun o => ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1) (X' o α)) :=
    hIndepIff_4.mono (fun o o' e => congrFun e α) fun o o' e => by rw [e]
  have hw := addLeCard_2 (w.linearIndependentMemSubmodule 1) hAlgebraMapEqBy overIndep_2 (B := q' α) fun o => qBound_4 (w.linearIndependentMemSubmodule 1) (X' o α)
  have key : ∀ o, Z o α = dec α (F o α, Q o α) → X' o α = bIdentity α (F' o α, Q' o α) →
      ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1) (expIdentity_3 (w.linearIndependentMemSubmodule 1) (Z o α) (ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1) (X' o α))) =
        ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1) (Z o α) + ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1) (X' o α) →
      euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (matrixZMod w P hP n) (F o α) τ' + euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) (matrixZMod w P hP n) (F' o α) τ' =
        w.fractionRingAlgebraMap P n (τ' • ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1) (expIdentity_3 (w.linearIndependentMemSubmodule 1) (Z o α) (ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1) (X' o α)))) := by
    intro o h1 h2 h3
    rw [h3, smul_add, map_add, h1, h2, primesZModIdentity_2 w hP n _ (F o α) (hdec α _ _) τ',
      primesZModIdentity_2 w hP n _ (F' o α) (bIdentity_56 α _ _) τ']
    rfl
  calc _ ≤ eventProbability (fun o => (Z o α ≠ dec α (F o α, Q o α) ∨ X' o α ≠ bIdentity α (F' o α, Q' o α)) ∨
          ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1) (expIdentity_3 (w.linearIndependentMemSubmodule 1) (Z o α) (ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1) (X' o α))) ≠
            ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1) (Z o α) + ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1) (X' o α)) :=
        unfoldMeasureRealMonoLe_4 fun o ho => by
          by_contra hc
          push_neg at hc
          exact ho (key o hc.1.1 hc.1.2 hc.2)
    _ ≤ _ := addBound_33 _ _
    _ ≤ _ := add_le_add (addBound_33 _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (hZImpl α) (hX α)) hw

theorem distLog {K : Type} [Field K] (W : GaussianGeometry K) {O D T : Type} [CommRing O] [Fintype D]
    [DecidableEq D] [Fintype T] {m : ℕ} [NeZero m] (b : Module.Basis D ℤ O) (ρ : T → O →+* ZMod m)
    (hR : Function.Injective (euclideanSpaceSpace b ρ)) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {Θ : σ → Type} [∀ α, Fintype (Θ α)] {Z : MixedSampleSpace → (α : σ) → expIdentity D (q α)} (hZu : IsUniformLocal Z)
    {dec : (α : σ) → expIdentity D m × Θ α → expIdentity D (q α)} (hinj : ∀ α, Function.Injective (dec α))
    {F : MixedSampleSpace → σ → expIdentity D m} {Q : MixedSampleSpace → (α : σ) → Θ α} (hAevalEqDerivation : IsUniformLocal (pairVariables F Q)) {s : σ → ℝ}
    (hZImpl : ∀ α, eventProbability (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ s α) (h₁ : ∑ α, s α ≤ 1) :
    dist (entropyFiltration W Z) (entropyFiltration W (pairVariables (fun o (i : σ × T) => euclideanSpaceSpace b ρ (F o i.1) i.2) Q)) ≤
      2 * toFunToLex (∑ α, s α) (Real.log (Fintype.card ((α : σ) → expIdentity D (q α)))) := by
  have hlab : entropyFiltration W (pairVariables (fun o (i : σ × T) => euclideanSpaceSpace b ρ (F o i.1) i.2) Q) = entropyFiltration W (pairVariables F Q) := by
    refine leAntisymmSetoidBoundEq (fun a c e => ?_) (fun a c e => ?_)
    · have e1 : F a = F c := congrArg Prod.fst e
      have e2 : Q a = Q c := congrArg Prod.snd e
      show (fun i : σ × T => euclideanSpaceSpace b ρ (F a i.1) i.2, Q a) = (fun i : σ × T => euclideanSpaceSpace b ρ (F c i.1) i.2, Q c)
      rw [e1, e2]
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      refine Prod.ext (funext fun α => hR (funext fun τ => ?_)) e2
      exact congrFun e1 (α, τ)
  set G : MixedSampleSpace → (α : σ) → expIdentity D (q α) := fun o α => dec α (F o α, Q o α) with hG
  have hkerImpl : Setoid.ker (pairVariables F Q) = Setoid.ker G := by
    ext a c
    show (F a, Q a) = (F c, Q c) ↔ G a = G c
    constructor
    · intro e
      simp only [Prod.mk.injEq] at e
      simp only [G, e.1, e.2]
    · intro e
      have e' : ∀ α, (F a α, Q a α) = (F c α, Q c α) := fun α => hinj α (congrFun e α)
      rw [Prod.mk.injEq]
      exact ⟨funext fun α => (Prod.mk.inj (e' α)).1, funext fun α => (Prod.mk.inj (e' α)).2⟩
  have logHeightInProof_10 : entropyFiltration W (pairVariables F Q) = entropyFiltration W G := by unfold entropyFiltration; rw [hkerImpl]
  rw [hlab, logHeightInProof_10]
  have monicInProof_37 : Loc G := hAevalEqDerivation.1.comp fun x : (σ → expIdentity D m) × ((α : σ) → Θ α) => fun α => dec α (x.1 α, x.2 α)
  have hr : ∀ Y : MixedSampleSpace → (α : σ) → expIdentity D (q α), (Set.range Y).ncard ≤ Fintype.card ((α : σ) → expIdentity D (q α)) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have hs0 : 0 ≤ ∑ α, s α := Finset.sum_nonneg fun α _ => (measureReal_nonneg).trans (hZImpl α)
  refine distLeLog_2 W hZu.1 monicInProof_37 (hr Z) (hr G) hs0 h₁ ?_
  refine le_trans (unfoldMeasureRealMonoLe_4 (B := fun o => ∃ α, Z o α ≠ dec α (F o α, Q o α)) fun o ho => ?_)
    ((sumBound_3 _).trans (Finset.sum_le_sum fun α _ => hZImpl α))
  by_contra hc
  push_neg at hc
  exact ho (funext fun α => hc α)

end ArtinLSeries.GaloisConjugateShifts.CurryArrowCongrTheory.NcardLeCardMeasureRealBiUnionTheory

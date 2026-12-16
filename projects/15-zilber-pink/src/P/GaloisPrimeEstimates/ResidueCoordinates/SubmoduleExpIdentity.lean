module
public import P.GaloisPrimeEstimates.ResidueCoordinates.Split
public import P.GaloisPrimeEstimates.ResidueCoordinates.AddLeCard
public import P.ResidueConePoints.PrimewiseSpans.SubmoduleZMod

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace ArithmeticCondition

def submoduleExpIdentity_12 {q q' : σ → ℕ} (Z : MixedSampleSpace → (α : σ) → expIdentity D (q α)) (X' : MixedSampleSpace → (α : σ) → expIdentity D (q' α)) :
    (β : σ ⊕ σ) → MixedSampleSpace → expIdentity D (Sum.elim q q' β)
  | Sum.inl α => fun o => Z o α
  | Sum.inr α => fun o => X' o α

variable {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

private theorem setoidKer_4 {Γ Δ : Type} {A : MixedSampleSpace → Γ} {B : MixedSampleSpace → Δ} (h : Setoid.ker A = Setoid.ker B) :
    IsDeterminedBy B A := fun ω ω' e => by
  have e' : (Setoid.ker A) ω ω' := e
  rw [h] at e'
  exact e'

private theorem measureRealMonoLe_4 {A B : MixedSampleSpace → Prop} (h : ∀ o, A o → B o) : eventProbability A ≤ eventProbability B :=
  measureReal_mono fun o ho => h o ho

private theorem addBound_412 (A B : MixedSampleSpace → Prop) : eventProbability (fun o => A o ∨ B o) ≤ eventProbability A + eventProbability B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

private theorem sumBound_111 {ι : Type} [Fintype ι] (A : ι → MixedSampleSpace → Prop) :
    eventProbability (fun o => ∃ i, A i o) ≤ ∑ i, eventProbability (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold eventProbability
  rw [e]
  exact measureReal_biUnion_finset_le _ _

private theorem reprIdentity_19 (b : Module.Basis D ℤ O) {n : ℕ} (x : expIdentity D n) (j : D) :
    b.repr (lieLeNorm b x) j = ((x j).val : ℤ) := by
  unfold lieLeNorm
  rw [map_sum, Finsupp.finset_sum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

private theorem univSupLeN (b : Module.Basis D ℤ O) {n : ℕ} [NeZero n] (x : expIdentity D n) :
    univSup_2 b (lieLeNorm b x) ≤ n := by
  unfold univSup_2
  refine Finset.sup_le fun j _ => ?_
  rw [reprIdentity_19, Int.natAbs_natCast]
  exact (ZMod.val_lt (x j)).le

theorem existsSubmoduleExpIdentity_2 (q q' : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] :
    ∃ (Z : MixedSampleSpace → (α : σ) → expIdentity D (q α)) (X' : MixedSampleSpace → (α : σ) → expIdentity D (q' α)) (I I' : Finset MixedAlphabetIndex),
      Disjoint I I' ∧ IsUniformLocal (pairVariables Z X') ∧ IsDeterminedBy Z (submoduleSize I) ∧ IsDeterminedBy (submoduleSize I) Z ∧ IsDeterminedBy X' (submoduleSize I') ∧
        IsDeterminedBy (submoduleSize I') X' := by
  obtain ⟨Z, I, -, hZu, isNilpotentInProof_22⟩ := finsuppIdentity ((α : σ) → expIdentity D (q α)) ∅
  obtain ⟨X', I', hd, hXLeExp, hValuePos_32⟩ := finsuppIdentity ((α : σ) → expIdentity D (q' α)) I
  have hSetoidIdentity : Setoid.ker Z = Setoid.ker (submoduleSize I) := by rw [setoidIdentity]; exact ExportDependsOnTheory.setoidIff.1 isNilpotentInProof_22
  have kX : Setoid.ker X' = Setoid.ker (submoduleSize I') := by rw [setoidIdentity]; exact ExportDependsOnTheory.setoidIff.1 hValuePos_32
  exact ⟨Z, X', I, I', hd, indepIff.2 ⟨hZu, hXLeExp, indepInProof (ExportDependsOnTheory.dependsOnInProof_2 isNilpotentInProof_22)
    (ExportDependsOnTheory.dependsOnInProof_2 hValuePos_32) hd⟩, setoidKer_4 hSetoidIdentity.symm, setoidKer_4 hSetoidIdentity,
    setoidKer_4 kX.symm, setoidKer_4 kX⟩

theorem submoduleIndepEquivGt_3 {Z : MixedSampleSpace → (α : σ) → expIdentity D (q α)} {X' : MixedSampleSpace → (α : σ) → expIdentity D (q' α)}
    (h : IsUniformLocal (pairVariables Z X')) : IsUniformLocal fun o β => submoduleExpIdentity_12 Z X' β o := by
  convert ExportDependsOnTheory.submoduleIndep h (Equiv.sumPiEquivProdPi fun β => expIdentity D (Sum.elim q q' β)).symm using 1
  funext o β
  cases β <;> rfl

theorem expIdentityGt_2 (b : Module.Basis D ℤ O) {Z : MixedSampleSpace → (α : σ) → expIdentity D (q α)}
    {X' : MixedSampleSpace → (α : σ) → expIdentity D (q' α)} (h : IsUniformLocal (pairVariables Z X')) :
    IsUniformLocal fun o α => expIdentity_3 b (Z o α) (lieLeNorm b (X' o α)) := by
  obtain ⟨hZImpl, -, hI⟩ := indepIff.1 h
  convert (Indep.mvPolynomialDvdAeval hZImpl hI fun x : (α : σ) → expIdentity D (q' α) =>
    Equiv.addRight fun α => expIdentity_2 b (q α) (lieLeNorm b (x α))).1 using 1
  funext o α
  rfl

private def zModInl_2 (m : ℕ) (Θ : σ ⊕ σ → Type) :
    ((β : σ ⊕ σ) → ZMod m × Θ β) ≃
      ((σ → ZMod m) × ((α : σ) → Θ (Sum.inl α))) × ((σ → ZMod m) × ((α : σ) → Θ (Sum.inr α))) where
  toFun g := ((fun α => (g (Sum.inl α)).1, fun α => (g (Sum.inl α)).2),
    (fun α => (g (Sum.inr α)).1, fun α => (g (Sum.inr α)).2))
  invFun p
    | Sum.inl α => (p.1.1 α, p.1.2 α)
    | Sum.inr α => (p.2.1 α, p.2.2 α)
  left_inv g := by funext β; cases β <;> rfl
  right_inv p := rfl

theorem injectiveEqBIdentity (b : Module.Basis D ℤ O) {m : ℕ} [NeZero m] (ρ : O →+* ZMod m)
    (hρ : ∃ j, IsUnit (ρ (b j))) {Z : MixedSampleSpace → (α : σ) → expIdentity D (q α)} {X' : MixedSampleSpace → (α : σ) → expIdentity D (q' α)}
    (hU : IsUniformLocal (pairVariables Z X')) (hm : ∀ α, m ≤ q α) (hm' : ∀ α, m ≤ q' α) :
    ∃ (Θ carrierInProof : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (_ : ∀ α, Fintype (carrierInProof α)) (_ : ∀ α, DecidableEq (carrierInProof α)) (_ : ∀ α, Nonempty (carrierInProof α))
      (dec : (α : σ) → ZMod m × Θ α → expIdentity D (q α)) (bIdentity : (α : σ) → ZMod m × carrierInProof α → expIdentity D (q' α))
      (F F' : MixedSampleSpace → σ → ZMod m) (Q : MixedSampleSpace → (α : σ) → Θ α) (Q' : MixedSampleSpace → (α : σ) → carrierInProof α),
      (∀ α, Function.Injective (dec α)) ∧ (∀ α, Function.Injective (bIdentity α)) ∧
        (∀ α e θ, ρ (lieLeNorm b (dec α (e, θ))) = e) ∧ (∀ α e θ, ρ (lieLeNorm b (bIdentity α (e, θ))) = e) ∧
        IsUniformLocal (pairVariables (pairVariables F Q) (pairVariables F' Q')) ∧
        (∀ α, eventProbability (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α) ∧
        ∀ α, eventProbability (fun o => X' o α ≠ bIdentity α (F' o α, Q' o α)) ≤ (m : ℝ) / q' α := by
  have hJImpl := submoduleIndepEquivGt_3 hU
  obtain ⟨I, hI⟩ := hJImpl.1
  have hind : Indep (fun o β => submoduleExpIdentity_12 Z X' β o) (fun _ : MixedSampleSpace => ()) :=
    indepInProof (I := I) (I' := ∅) hI (fun _ _ _ => rfl) (Finset.disjoint_empty_right I)
  obtain ⟨hDecElim, _, _, _, E, Q, dec, hinj, hdec, hGt_9, -, hb⟩ := expIdentityBound_2 b ρ hρ (q := Sum.elim q q')
    (X := fun β => submoduleExpIdentity_12 Z X' β) hJImpl (Z := fun _ : MixedSampleSpace => ()) ⟨∅, fun _ _ _ => rfl⟩ hind
    (fun β => by cases β <;> simp [hm, hm'])
  exact ⟨fun α => hDecElim (Sum.inl α), fun α => hDecElim (Sum.inr α), fun α => inferInstance, fun α => inferInstance,
    fun α => inferInstance, fun α => inferInstance, fun α => inferInstance, fun α => inferInstance,
    fun α => dec (Sum.inl α), fun α => dec (Sum.inr α), fun o α => E (Sum.inl α) o, fun o α => E (Sum.inr α) o,
    fun o α => Q (Sum.inl α) o, fun o α => Q (Sum.inr α) o, fun α => hinj _, fun α => hinj _,
    fun α => hdec _, fun α => hdec _, ExportDependsOnTheory.submoduleIndep hGt_9 (zModInl_2 m hDecElim),
    fun α => hb (Sum.inl α), fun α => hb (Sum.inr α)⟩

private theorem arithmeticConditionLe_2 (b : Module.Basis D ℤ O) {m : ℕ} (ρ : O →+* ZMod m) {n : σ → ℕ} {Θ : σ → Type}
    {dec : (α : σ) → ZMod m × Θ α → expIdentity D (n α)} (hdec : ∀ α e θ, ρ (lieLeNorm b (dec α (e, θ))) = e)
    {Z : MixedSampleSpace → (α : σ) → expIdentity D (n α)} {F : MixedSampleSpace → σ → ZMod m} {Q : MixedSampleSpace → (α : σ) → Θ α}
    (hZImpl : ∀ α, eventProbability (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / n α) (α : σ) :
    eventProbability (fun o => F o α ≠ ρ (lieLeNorm b (Z o α))) ≤ (m : ℝ) / n α := by
  refine (measureRealMonoLe_4 ?_).trans (hZImpl α)
  intro o ho he
  apply ho
  rw [he, hdec]

section ProjectiveVarietiesCondition_5

variable {m : ℕ} [NeZero m] {Θ carrierInProof : σ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)]
  [∀ α, Fintype (carrierInProof α)] [∀ α, DecidableEq (carrierInProof α)]

theorem elimGt_16 (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) {dec : (α : σ) → ZMod m × Θ α → expIdentity D (q α)}
    {bIdentity : (α : σ) → ZMod m × carrierInProof α → expIdentity D (q' α)} (hdec : ∀ α e θ, ρ (lieLeNorm b (dec α (e, θ))) = e)
    (bIdentity_56 : ∀ α e θ, ρ (lieLeNorm b (bIdentity α (e, θ))) = e) {Z : MixedSampleSpace → (α : σ) → expIdentity D (q α)}
    {X' : MixedSampleSpace → (α : σ) → expIdentity D (q' α)} {F F' : MixedSampleSpace → σ → ZMod m} {Q : MixedSampleSpace → (α : σ) → Θ α}
    {Q' : MixedSampleSpace → (α : σ) → carrierInProof α} (hU : IsUniformLocal (pairVariables (pairVariables F Q) (pairVariables F' Q')))
    (hZImpl : ∀ α, eventProbability (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α)
    (hX : ∀ α, eventProbability (fun o => X' o α ≠ bIdentity α (F' o α, Q' o α)) ≤ (m : ℝ) / q' α)
    {t : ℝ} (ht : ∀ α, (m : ℝ) / q α ≤ t) (ht' : ∀ α, (m : ℝ) / q' α ≤ t) :
    DecCondition ρ t (fun β => Sum.elim (fun α o => F o α) (fun α o => F' o α) β)
      (fun β o => lieLeNorm b (submoduleExpIdentity_12 Z X' β o)) := by
  obtain ⟨hAevalEqDerivation, hIndepIffIdentity_2, hI⟩ := indepIff.1 hU
  have hP : IsUniformLocal (pairVariables F F') := indepIff.2 ⟨ExportDependsOnTheory.submoduleSubmoduleHA hAevalEqDerivation, ExportDependsOnTheory.submoduleSubmoduleHA hIndepIffIdentity_2,
    hI.mono (ExportDependsOnTheory.submoduleInjective F Q) (ExportDependsOnTheory.submoduleInjective F' Q')⟩
  refine ⟨?_, ?_⟩
  · convert ExportDependsOnTheory.submoduleIndep hP (Equiv.sumArrowEquivProdArrow σ σ (ZMod m)).symm using 1
    funext o β
    cases β <;> rfl
  · rintro (α | α)
    · exact (arithmeticConditionLe_2 b ρ hdec hZImpl α).trans (ht α)
    · exact (arithmeticConditionLe_2 b ρ bIdentity_56 hX α).trans (ht' α)

theorem arithmeticConditionLe (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m)
    {dec : (α : σ) → ZMod m × Θ α → expIdentity D (q α)} (hdec : ∀ α e θ, ρ (lieLeNorm b (dec α (e, θ))) = e)
    {Z : MixedSampleSpace → (α : σ) → expIdentity D (q α)} {F : MixedSampleSpace → σ → ZMod m} {Q : MixedSampleSpace → (α : σ) → Θ α}
    (hZImpl : ∀ α, eventProbability (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α) (α : σ) :
    eventProbability (fun o => F o α ≠ ρ (lieLeNorm b (Z o α))) ≤ (m : ℝ) / q α :=
  arithmeticConditionLe_2 b ρ hdec hZImpl α

theorem distLog_2 {K : Type} [Field K] (W : GaussianGeometry K) {Z : MixedSampleSpace → (α : σ) → expIdentity D (q α)}
    (hZu : IsUniformLocal Z) {dec : (α : σ) → ZMod m × Θ α → expIdentity D (q α)} (hinj : ∀ α, Function.Injective (dec α))
    {F : MixedSampleSpace → σ → ZMod m} {Q : MixedSampleSpace → (α : σ) → Θ α} (hAevalEqDerivation : IsUniformLocal (pairVariables F Q))
    (hZImpl : ∀ α, eventProbability (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α) (h₁ : ∑ α, (m : ℝ) / q α ≤ 1) :
    dist (entropyFiltration W Z) (entropyFiltration W (pairVariables F Q)) ≤
      2 * toFunToLex (∑ α, (m : ℝ) / q α) (Real.log (Fintype.card ((α : σ) → expIdentity D (q α)))) := by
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
  rw [logHeightInProof_10]
  have monicInProof_37 : Loc G := hAevalEqDerivation.1.comp fun x : (σ → ZMod m) × ((α : σ) → Θ α) => fun α => dec α (x.1 α, x.2 α)
  have hr : ∀ Y : MixedSampleSpace → (α : σ) → expIdentity D (q α), (Set.range Y).ncard ≤ Fintype.card ((α : σ) → expIdentity D (q α)) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have hs0 : 0 ≤ ∑ α, (m : ℝ) / q α := Finset.sum_nonneg fun _ _ => by positivity
  refine distLeLog_2 W hZu.1 monicInProof_37 (hr Z) (hr G) hs0 h₁ ?_
  refine le_trans (measureRealMonoLe_4 (B := fun o => ∃ α, Z o α ≠ dec α (F o α, Q o α)) fun o ho => ?_)
    ((sumBound_111 _).trans (Finset.sum_le_sum fun α _ => hZImpl α))
  by_contra hc
  push Not at hc
  exact ho (funext fun α => hc α)

theorem expIdentityLeCard_4 (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) {dec : (α : σ) → ZMod m × Θ α → expIdentity D (q α)}
    {bIdentity : (α : σ) → ZMod m × carrierInProof α → expIdentity D (q' α)} (hdec : ∀ α e θ, ρ (lieLeNorm b (dec α (e, θ))) = e)
    (bIdentity_56 : ∀ α e θ, ρ (lieLeNorm b (bIdentity α (e, θ))) = e) {Z : MixedSampleSpace → (α : σ) → expIdentity D (q α)}
    {X' : MixedSampleSpace → (α : σ) → expIdentity D (q' α)} (setoidInProof_19 : IsUniformLocal (pairVariables Z X')) {F F' : MixedSampleSpace → σ → ZMod m}
    {Q : MixedSampleSpace → (α : σ) → Θ α} {Q' : MixedSampleSpace → (α : σ) → carrierInProof α} (hU : IsUniformLocal (pairVariables (pairVariables F Q) (pairVariables F' Q')))
    (hZImpl : ∀ α, eventProbability (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α)
    (hX : ∀ α, eventProbability (fun o => X' o α ≠ bIdentity α (F' o α, Q' o α)) ≤ (m : ℝ) / q' α) :
    (IsUniformLocal fun o α => F o α + F' o α) ∧
      ∀ α, eventProbability (fun o => F o α + F' o α ≠ ρ (lieLeNorm b (expIdentity_3 b (Z o α) (lieLeNorm b (X' o α))))) ≤
        (m : ℝ) / q α + (m : ℝ) / q' α + (Fintype.card D : ℝ) * q' α / q α := by
  obtain ⟨hAevalEqDerivation, hIndepIffIdentity_2, hI⟩ := indepIff.1 hU
  have hENNRealBound : Indep F' F :=
    (hI.mono (ExportDependsOnTheory.submoduleInjective F Q) (ExportDependsOnTheory.submoduleInjective F' Q')).symm
  refine ⟨?_, fun α => ?_⟩
  · convert (Indep.mvPolynomialDvdAeval (ExportDependsOnTheory.submoduleSubmoduleHA hIndepIffIdentity_2) hENNRealBound fun x => Equiv.addLeft x).1 using 1
    funext o
    rfl
  obtain ⟨hZ0, -, hIndepIff_4⟩ := indepIff.1 setoidInProof_19
  have hAlgebraMapEqBy : IsUniformLocal fun o => Z o α := ((iffCardSubmoduleIndep (E := fun α o => Z o α)).1 hZ0).1 α
  have overIndep_2 : Indep (fun o => Z o α) (fun o => lieLeNorm b (X' o α)) :=
    hIndepIff_4.mono (fun o o' e => congrFun e α) fun o o' e => by rw [e]
  have hw := addLeCard_2 b hAlgebraMapEqBy overIndep_2 (B := q' α) fun o => univSupLeN b (X' o α)
  have key : ∀ o, Z o α = dec α (F o α, Q o α) → X' o α = bIdentity α (F' o α, Q' o α) →
      lieLeNorm b (expIdentity_3 b (Z o α) (lieLeNorm b (X' o α))) = lieLeNorm b (Z o α) + lieLeNorm b (X' o α) →
      F o α + F' o α = ρ (lieLeNorm b (expIdentity_3 b (Z o α) (lieLeNorm b (X' o α)))) := by
    intro o h1 h2 h3
    rw [h3, map_add, h1, h2, hdec, bIdentity_56]
  calc eventProbability (fun o => F o α + F' o α ≠ ρ (lieLeNorm b (expIdentity_3 b (Z o α) (lieLeNorm b (X' o α)))))
      ≤ eventProbability (fun o => (Z o α ≠ dec α (F o α, Q o α) ∨ X' o α ≠ bIdentity α (F' o α, Q' o α)) ∨
          lieLeNorm b (expIdentity_3 b (Z o α) (lieLeNorm b (X' o α))) ≠ lieLeNorm b (Z o α) + lieLeNorm b (X' o α)) :=
        measureRealMonoLe_4 fun o ho => by
          by_contra hc
          push Not at hc
          exact ho (key o hc.1.1 hc.1.2 hc.2)
    _ ≤ _ := addBound_412 _ _
    _ ≤ _ := add_le_add (addBound_412 _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (hZImpl α) (hX α)) hw

end ProjectiveVarietiesCondition_5

theorem expIdentityLePow_2 {Z : MixedSampleSpace → (α : σ) → expIdentity D (q α)} (hZImpl : IsUniformLocal Z) {S : ℝ} (hS : 0 ≤ S)
    (hq : ∀ α, (Fintype.card D : ℝ) * Real.log (q α) ≤ S) (hσ : (Fintype.card σ : ℝ) ≤ S) :
    H Z ≤ S ^ 2 ∧ Real.log (Fintype.card ((α : σ) → expIdentity D (q α))) ≤ S ^ 2 := by
  have differentiableOnEqExp : Real.log (Fintype.card ((α : σ) → expIdentity D (q α))) ≤ S ^ 2 := by
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun α _ => Nat.cast_ne_zero.2 Fintype.card_ne_zero]
    calc ∑ α, Real.log ((Fintype.card (expIdentity D (q α)) : ℕ) : ℝ) ≤ ∑ _α : σ, S :=
          Finset.sum_le_sum fun α _ => by
            rw [show Fintype.card (expIdentity D (q α)) = q α ^ Fintype.card D by
              simp [expIdentity, Fintype.card_fun, ZMod.card], Nat.cast_pow, Real.log_pow]
            exact hq α
      _ = Fintype.card σ * S := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S * S := mul_le_mul_of_nonneg_right hσ hS
      _ = S ^ 2 := (sq S).symm
  exact ⟨hZImpl.H ▸ differentiableOnEqExp, differentiableOnEqExp⟩

end ArithmeticCondition
end ZeroFreeHalfPlane.Field

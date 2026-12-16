module
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import P.ResidueConePoints.PrimewiseSpans.InstNeZeroElim
public import P.ResidueConePoints.PrimewiseSpans.DistLeLog
public import P.GaloisPrimeEstimates.PrimeFamilies.LamMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace ArithmeticCondition

def submoduleZMod_75 {q q' : σ → ℕ} (Z : MixedSampleSpace → (α : σ) → ZMod (q α)) (X' : MixedSampleSpace → (α : σ) → ZMod (q' α)) :
    (β : σ ⊕ σ) → MixedSampleSpace → ZMod (Sum.elim q q' β)
  | Sum.inl α => fun o => Z o α
  | Sum.inr α => fun o => X' o α

variable {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

private theorem setoidKer_3 {Γ Δ : Type} {A : MixedSampleSpace → Γ} {B : MixedSampleSpace → Δ} (h : Setoid.ker A = Setoid.ker B) :
    IsDeterminedBy B A := fun ω ω' e => by
  have e' : (Setoid.ker A) ω ω' := e
  rw [h] at e'
  exact e'

private theorem measureRealMonoSubmoduleLe {A B : MixedSampleSpace → Prop} (h : ∀ o, A o → B o) : eventProbability A ≤ eventProbability B :=
  measureReal_mono fun o ho => h o ho

private theorem addBound_10 (A B : MixedSampleSpace → Prop) : eventProbability (fun o => A o ∨ B o) ≤ eventProbability A + eventProbability B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

private theorem sumBound_4 {ι : Type} [Fintype ι] (A : ι → MixedSampleSpace → Prop) :
    eventProbability (fun o => ∃ i, A i o) ≤ ∑ i, eventProbability (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold eventProbability
  rw [e]
  exact measureReal_biUnion_finset_le _ _

private theorem fEqZMod {n m : ℕ} [NeZero m] {z : ZMod n} {f : ZMod m} {k : ℕ}
    (h : ((z.val : ℕ) : ℤ) = ((f.val : ℕ) : ℤ) + (m : ℤ) * (k : ℤ)) : f = ((z.val : ℕ) : ZMod m) := by
  have h' : z.val = f.val + m * k := by exact_mod_cast h
  rw [h']
  push_cast
  simp

private theorem zEqZMod {n m : ℕ} [NeZero n] {z : ZMod n} {f : ZMod m} {k : ℕ}
    (h : ((z.val : ℕ) : ℤ) = ((f.val : ℕ) : ℤ) + (m : ℤ) * (k : ℤ)) : z = ((f.val + m * k : ℕ) : ZMod n) := by
  have h' : z.val = f.val + m * k := by exact_mod_cast h
  rw [← h', ZMod.natCast_zmod_val]

private theorem addLtN {n m : ℕ} [NeZero m] (f : ZMod m) (k : Fin (n / m)) : f.val + m * (k : ℕ) < n := by
  have h1 := ZMod.val_lt f
  have h2 : (k : ℕ) + 1 ≤ n / m := k.isLt
  calc f.val + m * (k : ℕ) < m * ((k : ℕ) + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ m * (n / m) := Nat.mul_le_mul_left _ h2
    _ ≤ n := Nat.mul_div_le n m

private theorem fIdentity_39 {n m : ℕ} [NeZero m] {f f' : ZMod m} {k k' : Fin (n / m)}
    (h : ((f.val + m * (k : ℕ) : ℕ) : ZMod n) = ((f'.val + m * (k' : ℕ) : ℕ) : ZMod n)) : f = f' ∧ k = k' := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (addLtN f k),
    Nat.mod_eq_of_lt (addLtN f' k')] at h
  have hm : 0 < m := Nat.pos_of_neZero m
  have e1 : f.val = f'.val := by
    have := congrArg (· % m) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt f), Nat.mod_eq_of_lt (ZMod.val_lt f')] using this
  refine ⟨ZMod.val_injective _ e1, Fin.ext ?_⟩
  rw [e1] at h
  exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel h)

private def zModElim (q q' : σ → ℕ) (m : ℕ) :
    ((β : σ ⊕ σ) → ZMod m × Fin (Sum.elim q q' β / m)) ≃
      ((σ → ZMod m) × ((α : σ) → Fin (q α / m))) × ((σ → ZMod m) × ((α : σ) → Fin (q' α / m))) where
  toFun g := ((fun α => (g (Sum.inl α)).1, fun α => (g (Sum.inl α)).2),
    (fun α => (g (Sum.inr α)).1, fun α => (g (Sum.inr α)).2))
  invFun p
    | Sum.inl α => (p.1.1 α, p.1.2 α)
    | Sum.inr α => (p.2.1 α, p.2.2 α)
  left_inv g := by funext β; cases β <;> rfl
  right_inv p := rfl

theorem pairwiseGtDisjoint (q q' : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] :
    ∃ (Z : MixedSampleSpace → (α : σ) → ZMod (q α)) (X' : MixedSampleSpace → (α : σ) → ZMod (q' α)) (I I' : Finset MixedAlphabetIndex),
      Disjoint I I' ∧ IsUniformLocal (pairVariables Z X') ∧ IsDeterminedBy Z (submoduleSize I) ∧ IsDeterminedBy (submoduleSize I) Z ∧ IsDeterminedBy X' (submoduleSize I') ∧ IsDeterminedBy (submoduleSize I') X' := by
  obtain ⟨Z, I, -, hZu, isNilpotentInProof_22⟩ := finsuppIdentity ((α : σ) → ZMod (q α)) ∅
  obtain ⟨X', I', hd, hXLeExp, hValuePos_32⟩ := finsuppIdentity ((α : σ) → ZMod (q' α)) I
  have hSetoidIdentity : Setoid.ker Z = Setoid.ker (submoduleSize I) := by rw [setoidIdentity]; exact ExportDependsOnTheory.setoidIff.1 isNilpotentInProof_22
  have kX : Setoid.ker X' = Setoid.ker (submoduleSize I') := by rw [setoidIdentity]; exact ExportDependsOnTheory.setoidIff.1 hValuePos_32
  exact ⟨Z, X', I, I', hd, indepIff.2 ⟨hZu, hXLeExp, indepInProof (ExportDependsOnTheory.dependsOnInProof_2 isNilpotentInProof_22)
    (ExportDependsOnTheory.dependsOnInProof_2 hValuePos_32) hd⟩, setoidKer_3 hSetoidIdentity.symm, setoidKer_3 hSetoidIdentity, setoidKer_3 kX.symm,
    setoidKer_3 kX⟩

theorem submoduleZModGt_9 {Z : MixedSampleSpace → (α : σ) → ZMod (q α)} {X' : MixedSampleSpace → (α : σ) → ZMod (q' α)} (h : IsUniformLocal (pairVariables Z X')) :
    IsUniformLocal fun o β => submoduleZMod_75 Z X' β o := by
  convert ExportDependsOnTheory.submoduleIndep h (Equiv.sumPiEquivProdPi fun β => ZMod (Sum.elim q q' β)).symm using 1
  funext o β
  cases β <;> rfl

theorem updateGt {Z : MixedSampleSpace → (α : σ) → ZMod (q α)} {X' : MixedSampleSpace → (α : σ) → ZMod (q' α)} (h : IsUniformLocal (pairVariables Z X')) :
    IsUniformLocal fun o α => mvPolynomialPolynomial_2 (fun o => Z o α) (lieLeNorm fun o => X' o α) o := by
  obtain ⟨hZImpl, -, hI⟩ := indepIff.1 h
  convert (Indep.mvPolynomialDvdAeval hZImpl hI fun x : (α : σ) → ZMod (q' α) =>
    Equiv.addRight fun α => (((x α).val : ℤ) : ZMod (q α))).1 using 1
  funext o α
  rfl

theorem addBound_100 {Z : MixedSampleSpace → (α : σ) → ZMod (q α)} {X' : MixedSampleSpace → (α : σ) → ZMod (q' α)}
    (hU : IsUniformLocal (pairVariables Z X')) {m : ℕ} [NeZero m] (hm : ∀ α, m ≤ q α) (hm' : ∀ α, m ≤ q' α) :
    ∃ (F F' : MixedSampleSpace → σ → ZMod m) (Q : MixedSampleSpace → (α : σ) → Fin (q α / m)) (Q' : MixedSampleSpace → (α : σ) → Fin (q' α / m)),
      IsUniformLocal (pairVariables (pairVariables F Q) (pairVariables F' Q')) ∧
        (∀ α, eventProbability (fun o => lieLeNorm (fun o => Z o α) o ≠ lieLeNorm (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
          (m : ℝ) / q α) ∧
        ∀ α, eventProbability (fun o => lieLeNorm (fun o => X' o α) o ≠ lieLeNorm (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ)) ≤
          (m : ℝ) / q' α := by
  have hJImpl := submoduleZModGt_9 hU
  obtain ⟨I, hI⟩ := hJImpl.1
  have hind : Indep (fun o β => submoduleZMod_75 Z X' β o) (fun _ : MixedSampleSpace => ()) :=
    indepInProof (I := I) (I' := ∅) hI (fun _ _ _ => rfl) (Finset.disjoint_empty_right I)
  obtain ⟨E, Q, hGt_9, -, hb⟩ := expIdentityLePow (q := Sum.elim q q') (X := fun β => submoduleZMod_75 Z X' β) hJImpl
    (Z := fun _ : MixedSampleSpace => ()) ⟨∅, fun _ _ _ => rfl⟩ hind (m := m) (fun β => by cases β <;> simp [hm, hm'])
  exact ⟨fun o α => (E (Sum.inl α) o), fun o α => (E (Sum.inr α) o), fun o α => Q (Sum.inl α) o,
    fun o α => Q (Sum.inr α) o, ExportDependsOnTheory.submoduleIndep hGt_9 (zModElim q q' m), fun α => hb (Sum.inl α),
    fun α => hb (Sum.inr α)⟩

theorem elimGt_13 {Z : MixedSampleSpace → (α : σ) → ZMod (q α)} {X' : MixedSampleSpace → (α : σ) → ZMod (q' α)} {m : ℕ} [NeZero m]
    {F F' : MixedSampleSpace → σ → ZMod m} {Q : MixedSampleSpace → (α : σ) → Fin (q α / m)} {Q' : MixedSampleSpace → (α : σ) → Fin (q' α / m)}
    (hU : IsUniformLocal (pairVariables (pairVariables F Q) (pairVariables F' Q')))
    (hZImpl : ∀ α, eventProbability (fun o => lieLeNorm (fun o => Z o α) o ≠ lieLeNorm (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α)
    (hX : ∀ α, eventProbability (fun o => lieLeNorm (fun o => X' o α) o ≠ lieLeNorm (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q' α)
    {t : ℝ} (ht : ∀ α, (m : ℝ) / q α ≤ t) (ht' : ∀ α, (m : ℝ) / q' α ≤ t) :
    SubmoduleCondition_2 t (fun β => Sum.elim (fun α o => F o α) (fun α o => F' o α) β) (fun β => lieLeNorm (submoduleZMod_75 Z X' β)) := by
  obtain ⟨hAevalEqDerivation, hIndepIffIdentity_2, hI⟩ := indepIff.1 hU
  have hP : IsUniformLocal (pairVariables F F') := indepIff.2 ⟨ExportDependsOnTheory.submoduleSubmoduleHA hAevalEqDerivation, ExportDependsOnTheory.submoduleSubmoduleHA hIndepIffIdentity_2,
    hI.mono (ExportDependsOnTheory.submoduleInjective F Q) (ExportDependsOnTheory.submoduleInjective F' Q')⟩
  refine ⟨?_, ?_⟩
  · convert ExportDependsOnTheory.submoduleIndep hP (Equiv.sumArrowEquivProdArrow σ σ (ZMod m)).symm using 1
    funext o β
    cases β <;> rfl
  · rintro (α | α)
    · refine (measureRealMonoSubmoduleLe ?_).trans ((hZImpl α).trans (ht α))
      intro o ho he
      apply ho
      show F o α = ((((Z o α).val : ℕ) : ℤ) : ZMod m)
      rw [Int.cast_natCast]
      exact fEqZMod he
    · refine (measureRealMonoSubmoduleLe ?_).trans ((hX α).trans (ht' α))
      intro o ho he
      apply ho
      show F' o α = ((((X' o α).val : ℕ) : ℤ) : ZMod m)
      rw [Int.cast_natCast]
      exact fEqZMod he

theorem zModGt_23 {Z : MixedSampleSpace → (α : σ) → ZMod (q α)} {m : ℕ} [NeZero m] {F : MixedSampleSpace → σ → ZMod m}
    {Q : MixedSampleSpace → (α : σ) → Fin (q α / m)}
    (hZImpl : ∀ α, eventProbability (fun o => lieLeNorm (fun o => Z o α) o ≠ lieLeNorm (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α) (α : σ) :
    eventProbability (fun o => F o α ≠ (fun (β : σ) (z : (α : σ) → ZMod (q α)) => (((z β).val : ℕ) : ZMod m)) α (Z o)) ≤
      (m : ℝ) / q α := by
  refine (measureRealMonoSubmoduleLe ?_).trans (hZImpl α)
  intro o ho he
  exact ho (fEqZMod he)

theorem distLog {K : Type} [Field K] (W : GaussianGeometry K) {Z : MixedSampleSpace → (α : σ) → ZMod (q α)} (hZu : IsUniformLocal Z)
    {m : ℕ} [NeZero m] {F : MixedSampleSpace → σ → ZMod m} {Q : MixedSampleSpace → (α : σ) → Fin (q α / m)} (hAevalEqDerivation : IsUniformLocal (pairVariables F Q))
    (hZImpl : ∀ α, eventProbability (fun o => lieLeNorm (fun o => Z o α) o ≠ lieLeNorm (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α) (h₁ : ∑ α, (m : ℝ) / q α ≤ 1) :
    dist (entropyFiltration W Z) (entropyFiltration W (pairVariables F Q)) ≤
      2 * toFunToLex (∑ α, (m : ℝ) / q α) (Real.log (Fintype.card ((α : σ) → ZMod (q α)))) := by
  set G : MixedSampleSpace → (α : σ) → ZMod (q α) := fun o α => (((F o α).val + m * (Q o α : ℕ) : ℕ) : ZMod (q α)) with hG
  have hkerImpl : Setoid.ker (pairVariables F Q) = Setoid.ker G := by
    ext a b
    show (F a, Q a) = (F b, Q b) ↔ G a = G b
    constructor
    · intro e
      simp only [Prod.mk.injEq] at e
      simp only [G, e.1, e.2]
    · intro e
      have e' := fun α => fIdentity_39 (congrFun e α)
      rw [Prod.mk.injEq]
      exact ⟨funext fun α => (e' α).1, funext fun α => (e' α).2⟩
  have logHeightInProof_10 : entropyFiltration W (pairVariables F Q) = entropyFiltration W G := by unfold entropyFiltration; rw [hkerImpl]
  rw [logHeightInProof_10]
  have monicInProof_37 : Loc G := hAevalEqDerivation.1.comp fun x : (σ → ZMod m) × ((α : σ) → Fin (q α / m)) =>
    fun α => (((x.1 α).val + m * (x.2 α : ℕ) : ℕ) : ZMod (q α))
  have hr : ∀ Y : MixedSampleSpace → (α : σ) → ZMod (q α), (Set.range Y).ncard ≤ Fintype.card ((α : σ) → ZMod (q α)) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have hs0 : 0 ≤ ∑ α, (m : ℝ) / q α := Finset.sum_nonneg fun _ _ => by positivity
  refine distLeLog_2 W hZu.1 monicInProof_37 (hr Z) (hr G) hs0 h₁ ?_
  refine le_trans (measureRealMonoSubmoduleLe (B := fun o => ∃ α, lieLeNorm (fun o => Z o α) o ≠
    lieLeNorm (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) fun o ho => ?_)
    ((sumBound_4 _).trans (Finset.sum_le_sum fun α _ => hZImpl α))
  by_contra hc
  push Not at hc
  exact ho (funext fun α => zEqZMod (hc α))

theorem submoduleLeAdd_3 {Z : MixedSampleSpace → (α : σ) → ZMod (q α)} {X' : MixedSampleSpace → (α : σ) → ZMod (q' α)} (setoidInProof_19 : IsUniformLocal (pairVariables Z X'))
    {m : ℕ} [NeZero m] {F F' : MixedSampleSpace → σ → ZMod m} {Q : MixedSampleSpace → (α : σ) → Fin (q α / m)}
    {Q' : MixedSampleSpace → (α : σ) → Fin (q' α / m)} (hU : IsUniformLocal (pairVariables (pairVariables F Q) (pairVariables F' Q')))
    (hZImpl : ∀ α, eventProbability (fun o => lieLeNorm (fun o => Z o α) o ≠ lieLeNorm (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α)
    (hX : ∀ α, eventProbability (fun o => lieLeNorm (fun o => X' o α) o ≠ lieLeNorm (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q' α) :
    (IsUniformLocal fun o α => F o α + F' o α) ∧
      ∀ α, eventProbability (fun o => F o α + F' o α ≠ submoduleInProof_2 m (lieLeNorm (mvPolynomialPolynomial_2 (fun o => Z o α) (lieLeNorm fun o => X' o α))) o) ≤
        (m : ℝ) / q α + (m : ℝ) / q' α + (q' α : ℝ) / q α := by
  obtain ⟨hAevalEqDerivation, hIndepIffIdentity_2, hI⟩ := indepIff.1 hU
  have hENNRealBound : Indep F' F :=
    (hI.mono (ExportDependsOnTheory.submoduleInjective F Q) (ExportDependsOnTheory.submoduleInjective F' Q')).symm
  refine ⟨?_, fun α => ?_⟩
  · convert (Indep.mvPolynomialDvdAeval (ExportDependsOnTheory.submoduleSubmoduleHA hIndepIffIdentity_2) hENNRealBound fun x => Equiv.addLeft x).1 using 1
    funext o
    rfl
  obtain ⟨hZ0, -, hIndepIff_4⟩ := indepIff.1 setoidInProof_19
  have hAlgebraMapEqBy : IsUniformLocal fun o => Z o α := ((iffCardSubmoduleIndep (E := fun α o => Z o α)).1 hZ0).1 α
  have overIndep_2 : Indep (fun o => Z o α) (lieLeNorm fun o => X' o α) :=
    hIndepIff_4.mono (fun o o' e => congrFun e α) fun o o' e => by
      show (((X' o α).val : ℕ) : ℤ) = (((X' o' α).val : ℕ) : ℤ)
      rw [e]
  have hw := submoduleZModLePow hAlgebraMapEqBy overIndep_2 (m := (q' α : ℝ)) fun o => by
    show |(((((X' o α).val : ℕ) : ℤ) : ℝ))| ≤ (q' α : ℝ)
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (ZMod.val_lt (X' o α)).le
  have key : ∀ o, lieLeNorm (fun o => Z o α) o = lieLeNorm (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ) →
      lieLeNorm (fun o => X' o α) o = lieLeNorm (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ) →
      lieLeNorm (mvPolynomialPolynomial_2 (fun o => Z o α) (lieLeNorm fun o => X' o α)) o = lieLeNorm (fun o => Z o α) o + lieLeNorm (fun o => X' o α) o →
      F o α + F' o α = submoduleInProof_2 m (lieLeNorm (mvPolynomialPolynomial_2 (fun o => Z o α) (lieLeNorm fun o => X' o α))) o := by
    intro o h1 h2 h3
    simp only [submoduleInProof_2]
    rw [h3, h1, h2]
    simp only [lieLeNorm]
    push_cast
    simp
  calc eventProbability (fun o => F o α + F' o α ≠ submoduleInProof_2 m (lieLeNorm (mvPolynomialPolynomial_2 (fun o => Z o α) (lieLeNorm fun o => X' o α))) o)
      ≤ eventProbability (fun o => (lieLeNorm (fun o => Z o α) o ≠ lieLeNorm (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ) ∨
          lieLeNorm (fun o => X' o α) o ≠ lieLeNorm (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ)) ∨
          lieLeNorm (mvPolynomialPolynomial_2 (fun o => Z o α) (lieLeNorm fun o => X' o α)) o ≠ lieLeNorm (fun o => Z o α) o + lieLeNorm (fun o => X' o α) o) :=
        measureRealMonoSubmoduleLe fun o ho => by
          by_contra hc
          push Not at hc
          exact ho (key o hc.1.1 hc.1.2 hc.2)
    _ ≤ _ := addBound_10 _ _
    _ ≤ _ := add_le_add (addBound_10 _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (hZImpl α) (hX α)) hw

theorem addBound_66 {Γ : Type} (A B C : MixedSampleSpace → Γ) :
    eventProbability (fun o => A o ≠ C o) ≤ eventProbability (fun o => A o ≠ B o) + eventProbability (fun o => C o ≠ B o) := by
  refine le_trans (measureRealMonoSubmoduleLe (B := fun o => A o ≠ B o ∨ C o ≠ B o) fun o ho => ?_) (addBound_10 _ _)
  by_contra hc
  push Not at hc
  exact ho (hc.1.trans hc.2.symm)

theorem zModLePow_4 {Z : MixedSampleSpace → (α : σ) → ZMod (q α)} (hZImpl : IsUniformLocal Z) {S : ℝ} (hS : 0 ≤ S)
    (hq : ∀ α, Real.log (q α) ≤ S) (hσ : (Fintype.card σ : ℝ) ≤ S) :
    H Z ≤ S ^ 2 ∧ Real.log (Fintype.card ((α : σ) → ZMod (q α))) ≤ S ^ 2 := by
  have differentiableOnEqExp : Real.log (Fintype.card ((α : σ) → ZMod (q α))) ≤ S ^ 2 := by
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun α _ => by simp [ZMod.card, NeZero.ne]]
    calc ∑ α, Real.log ((Fintype.card (ZMod (q α)) : ℕ) : ℝ) ≤ ∑ _α : σ, S :=
          Finset.sum_le_sum fun α _ => by rw [ZMod.card]; exact hq α
      _ = Fintype.card σ * S := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S * S := mul_le_mul_of_nonneg_right hσ hS
      _ = S ^ 2 := (sq S).symm
  exact ⟨hZImpl.H ▸ differentiableOnEqExp, differentiableOnEqExp⟩

end ArithmeticCondition
end ZeroFreeHalfPlane

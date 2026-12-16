module
public import P.GaloisPrimeEstimates.ResidueCoordinates.Split
public import P.GaloisPrimeEstimates.ResidueCoordinates.AddLeCard
public import P.ResidueConePoints.PrimewiseSpans.PolynomialIdentityIdentity
public import P.Framework.GaussianModelRealization.PartitionPaths.Renaming

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ResidueGeometry ExportDependsOnTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace SubLeftApplySubLeftTheory

theorem singleSumEqSingleGt {Γ : Type} [Fintype Γ] {Z : MixedSampleSpace → Γ} (h : IsUniformLocal Z) : IsUniformLocal fun o (_ : Unit) => Z o := by
  let e : Γ ≃ (Unit → Γ) :=
    { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
      right_inv := fun f => funext fun u => by cases u; rfl }
  exact ExportDependsOnTheory.submoduleIndep h e

theorem unfoldMeasureRealMonoLe_2 {A B : MixedSampleSpace → Prop} (h : ∀ o, A o → B o) : eventProbability A ≤ eventProbability B :=
  measureReal_mono fun o ho => h o ho

theorem valueNonneg_62 (A : MixedSampleSpace → Prop) : 0 ≤ eventProbability A := by
  unfold eventProbability
  exact measureReal_nonneg

theorem reprIdentity (b : Module.Basis D ℤ O) {q : ℕ} (x : expIdentity D q) (j : D) :
    b.repr (lieLeNorm b x) j = ((x j).val : ℤ) := by
  rw [lieLeNorm, map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem univSupLeMul (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q] (n : ℕ) (y : expIdentity D q) :
    univSup_2 b (((n : ℤ) : O) * lieLeNorm b y) ≤ n * q := by
  unfold univSup_2
  refine Finset.sup_le fun j _ => ?_
  rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, reprIdentity, smul_eq_mul, Int.natAbs_mul]
  simp only [Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (ZMod.val_lt _).le

end SubLeftApplySubLeftTheory

theorem existsSubmoduleExpIdentity (q₁ qYImpl : ℕ) [NeZero q₁] [NeZero qYImpl] :
    ∃ (X : MixedSampleSpace → expIdentity D q₁) (Y : MixedSampleSpace → expIdentity D qYImpl), IsUniformLocal (pairVariables X Y) ∧ Loc (pairVariables X Y) := by
  obtain ⟨E, J, -, hE, -⟩ := finsuppIdentity (expIdentity D q₁ × expIdentity D qYImpl) ∅
  exact ⟨fun ω => (E ω).1, fun ω => (E ω).2, hE, hE.1⟩

theorem expIdentityGt (b : Module.Basis D ℤ O) {q₁ qYImpl : ℕ} [NeZero q₁] [NeZero qYImpl] {X : MixedSampleSpace → expIdentity D q₁}
    {Y : MixedSampleSpace → expIdentity D qYImpl} (h : IsUniformLocal (pairVariables X Y)) (k : O) :
    IsUniformLocal (fun o => expIdentity_3 b (X o) (k * lieLeNorm b (Y o))) := by
  obtain ⟨hX, -, hXY⟩ := indepIff.mp h
  exact (Indep.mvPolynomialDvdAeval hX hXY fun y => Equiv.addRight (expIdentity_2 b q₁ (k * lieLeNorm b y))).1

theorem locGtExpIdentity (b : Module.Basis D ℤ O) {q₁ qYImpl : ℕ} {X : MixedSampleSpace → expIdentity D q₁} {Y : MixedSampleSpace → expIdentity D qYImpl}
    (h : Loc (pairVariables X Y)) (k : O) :
    Loc (fun o => lieLeNorm b (expIdentity_3 b (X o) (k * lieLeNorm b (Y o)))) := by
  obtain ⟨I, hI⟩ := h
  refine ⟨I, fun x y hxy => ?_⟩
  have he := hI hxy
  simp only [pairVariables, Prod.mk.injEq] at he
  simp only [he.1, he.2]

theorem zModBound_10 (b : Module.Basis D ℤ O) {q₁ qYImpl : ℕ} [NeZero q₁] [NeZero qYImpl]
    {X : MixedSampleSpace → expIdentity D q₁} {Y : MixedSampleSpace → expIdentity D qYImpl} (hXY : IsUniformLocal (pairVariables X Y)) {m : ℕ} [NeZero m]
    (ρ : O →+* ZMod m) (hρ : ∃ j, IsUnit (ρ (b j))) (hm₁ : m ≤ q₁) (hMBound_7 : m ≤ qYImpl) :
    ∃ E₆ E' : MixedSampleSpace → ZMod m, IsUniformLocal (pairVariables E₆ E') ∧
      Indep E' (pairVariables (fun o => lieLeNorm b (expIdentity_3 b (X o) (6 * lieLeNorm b (Y o)))) E₆) ∧
      eventProbability (fun ω => E₆ ω ≠ ρ (lieLeNorm b (expIdentity_3 b (X ω) (6 * lieLeNorm b (Y ω))))) ≤ (m : ℝ) / q₁ ∧
      eventProbability (fun ω => E' ω ≠ ρ (lieLeNorm b (Y ω))) ≤ (m : ℝ) / qYImpl := by
  classical
  obtain ⟨hX, hY, hIndepEqIndepIff⟩ := indepIff.mp hXY
  set Z : MixedSampleSpace → expIdentity D q₁ := fun o => expIdentity_3 b (X o) (6 * lieLeNorm b (Y o)) with spaceInProof_38
  have hZImpl : IsUniformLocal Z ∧ Indep Z Y := Indep.mvPolynomialDvdAeval hX hIndepEqIndepIff fun y => Equiv.addRight (expIdentity_2 b q₁ (6 * lieLeNorm b y))
  obtain ⟨Θ, _, _, _, E, Q, dec, -, hdec, hGt_9, hind, hErrBound⟩ :=
    expIdentityBound_2 (σ := Unit) b ρ hρ (q := fun _ => q₁) (X := fun _ => Z)
      (SubLeftApplySubLeftTheory.singleSumEqSingleGt hZImpl.1) hY.1 (hZImpl.2.mono (fun ω ω' e => funext fun _ => e) (ExportDependsOnTheory.submoduleInjectiveSubmodule Y))
      (fun _ => hm₁)
  have hModularFormDistinct : IsUniformLocal (E ()) := by
    have h1 := ExportDependsOnTheory.submoduleIndep hGt_9 (Equiv.funUnique Unit (ZMod m × Θ ()))
    exact (indepIff.mp h1).1
  have hYW : Indep Y (pairVariables Z (E ())) := by
    refine hind.symm.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule Y) ?_
    intro ω ω' e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (congrFun e.1 ()) (congrFun e.2.1 ())
  obtain ⟨carrierInProof, _, _, _, E', Q', bIdentity, -, bIdentity_56, hCarrierBIdentity, linearIndependentInProof_55, hErrLePow⟩ :=
    expIdentityBound_2 (σ := Unit) b ρ hρ (q := fun _ => qYImpl) (X := fun _ => Y)
      (SubLeftApplySubLeftTheory.singleSumEqSingleGt hY) (hZImpl.1.1.evalEqZero hModularFormDistinct.1)
      (hYW.mono (fun ω ω' e => funext fun _ => e) (ExportDependsOnTheory.submoduleInjectiveSubmodule _)) (fun _ => hMBound_7)
  have hEImpl : IsUniformLocal (E' ()) := by
    have h1 := ExportDependsOnTheory.submoduleIndep hCarrierBIdentity (Equiv.funUnique Unit (ZMod m × carrierInProof ()))
    exact (indepIff.mp h1).1
  have hAdjoinIdentity : IsDeterminedBy (E' ()) (fun o => ((fun _ : Unit => Y o), (fun α => E' α o), (fun α => Q' α o))) := by
    intro ω ω' e
    simp only [Prod.mk.injEq] at e
    exact congrFun e.2.1 ()
  have hIndepEqBy_4 : Indep (E' ()) (pairVariables (fun o => lieLeNorm b (Z o)) (E ())) := by
    refine linearIndependentInProof_55.mono hAdjoinIdentity ?_
    intro ω ω' e
    simp only [pairVariables, Prod.mk.injEq] at e ⊢
    exact ⟨by rw [e.1], e.2⟩
  have hMulLeOne_2 : Indep (E ()) (E' ()) :=
    (linearIndependentInProof_55.mono hAdjoinIdentity (ExportDependsOnTheory.submoduleInjective_2 Z (E ()))).symm
  refine ⟨E (), E' (), indepIff.mpr ⟨hModularFormDistinct, hEImpl, hMulLeOne_2⟩, hIndepEqBy_4, ?_, ?_⟩
  · refine le_trans (SubLeftApplySubLeftTheory.unfoldMeasureRealMonoLe_2 (B := fun o => Z o ≠ dec () (E () o, Q () o)) fun ω h he => h ?_) (hErrBound ())
    show E () ω = ρ (lieLeNorm b (Z ω))
    rw [he, hdec]
  · refine le_trans (SubLeftApplySubLeftTheory.unfoldMeasureRealMonoLe_2 (B := fun o => Y o ≠ bIdentity () (E' () o, Q' () o)) fun ω h he => h ?_) (hErrLePow ())
    rw [he, bIdentity_56]

theorem zModLeExpIdentity (b : Module.Basis D ℤ O) {q₁ qYImpl : ℕ} [NeZero q₁] [NeZero qYImpl]
    {X : MixedSampleSpace → expIdentity D q₁} {Y : MixedSampleSpace → expIdentity D qYImpl} (hXY : IsUniformLocal (pairVariables X Y)) {m : ℕ} [NeZero m]
    (ρ : O →+* ZMod m) {E₆ E' : MixedSampleSpace → ZMod m} (v : ℕ) (hvImpl : v ≤ 6) :
    eventProbability (fun ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠
             ρ (lieLeNorm b (expIdentity_3 b (X ω) (((v : ℤ) : O) * lieLeNorm b (Y ω))))) ≤
      eventProbability (fun ω => E₆ ω ≠ ρ (lieLeNorm b (expIdentity_3 b (X ω) (6 * lieLeNorm b (Y ω))))) +
        eventProbability (fun ω => E' ω ≠ ρ (lieLeNorm b (Y ω))) + 12 * Fintype.card D * (qYImpl : ℝ) / q₁ := by
  classical
  obtain ⟨hX, -, hIndepEqIndepIff⟩ := indepIff.mp hXY
  have hq : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
  have wrap : ∀ n : ℕ, n ≤ 6 → eventProbability (fun ω => lieLeNorm b (expIdentity_3 b (X ω) (((n : ℤ) : O) * lieLeNorm b (Y ω))) ≠
      lieLeNorm b (X ω) + ((n : ℤ) : O) * lieLeNorm b (Y ω)) ≤ 6 * Fintype.card D * (qYImpl : ℝ) / q₁ := by
    intro n hn
    refine (addLeCard_2 b hX (t := fun ω => ((n : ℤ) : O) * lieLeNorm b (Y ω))
      (hIndepEqIndepIff.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule X) fun ω ω' e => by simp only [e]) (B := n * qYImpl)
      fun ω => SubLeftApplySubLeftTheory.univSupLeMul b n (Y ω)).trans ?_
    rw [div_le_div_iff_of_pos_right hq]
    push_cast
    have hn' : (n : ℝ) ≤ 6 := by exact_mod_cast hn
    have h0 : (0 : ℝ) ≤ (Fintype.card D : ℝ) * qYImpl := by positivity
    nlinarith
  have h6Impl : (((6 : ℕ) : ℤ) : O) = 6 := by norm_num
  have mvPolynomialEval := wrap 6 le_rfl
  simp only [h6Impl] at mvPolynomialEval
  have sigmaInProof := wrap v hvImpl
  have key : ∀ ω, ¬(E₆ ω ≠ ρ (lieLeNorm b (expIdentity_3 b (X ω) (6 * lieLeNorm b (Y ω)))) ∨ E' ω ≠ ρ (lieLeNorm b (Y ω))) →
      ¬(lieLeNorm b (expIdentity_3 b (X ω) (6 * lieLeNorm b (Y ω))) ≠ lieLeNorm b (X ω) + 6 * lieLeNorm b (Y ω) ∨
        lieLeNorm b (expIdentity_3 b (X ω) (((v : ℤ) : O) * lieLeNorm b (Y ω))) ≠ lieLeNorm b (X ω) + ((v : ℤ) : O) * lieLeNorm b (Y ω)) →
      ¬(E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠ ρ (lieLeNorm b (expIdentity_3 b (X ω) (((v : ℤ) : O) * lieLeNorm b (Y ω))))) := by
    intro ω hBC hW
    push_neg at hBC hW ⊢
    rw [hW.2, hBC.1, hW.1, hBC.2]
    simp only [map_add, map_mul, map_intCast, map_ofNat]
    rw [Nat.cast_sub hvImpl]
    push_cast
    ring
  have h1 := ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.addBound_5 key
  have h2 := ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.addBound_5
    (A := fun ω => E₆ ω ≠ ρ (lieLeNorm b (expIdentity_3 b (X ω) (6 * lieLeNorm b (Y ω)))) ∨ E' ω ≠ ρ (lieLeNorm b (Y ω)))
    (B := fun ω => E₆ ω ≠ ρ (lieLeNorm b (expIdentity_3 b (X ω) (6 * lieLeNorm b (Y ω)))))
    (C := fun ω => E' ω ≠ ρ (lieLeNorm b (Y ω))) fun ω hb hc h => h.elim hb hc
  have h3 := ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.addBound_5
    (A := fun ω => lieLeNorm b (expIdentity_3 b (X ω) (6 * lieLeNorm b (Y ω))) ≠ lieLeNorm b (X ω) + 6 * lieLeNorm b (Y ω) ∨
        lieLeNorm b (expIdentity_3 b (X ω) (((v : ℤ) : O) * lieLeNorm b (Y ω))) ≠ lieLeNorm b (X ω) + ((v : ℤ) : O) * lieLeNorm b (Y ω))
    (B := fun ω => lieLeNorm b (expIdentity_3 b (X ω) (6 * lieLeNorm b (Y ω))) ≠ lieLeNorm b (X ω) + 6 * lieLeNorm b (Y ω))
    (C := fun ω => lieLeNorm b (expIdentity_3 b (X ω) (((v : ℤ) : O) * lieLeNorm b (Y ω))) ≠ lieLeNorm b (X ω) + ((v : ℤ) : O) * lieLeNorm b (Y ω))
    fun ω hb hc h => h.elim hb hc
  have e12Impl : 12 * (Fintype.card D : ℝ) * qYImpl / q₁ =
      6 * Fintype.card D * (qYImpl : ℝ) / q₁ + 6 * Fintype.card D * (qYImpl : ℝ) / q₁ := by ring
  linarith

theorem zModGt_32 (b : Module.Basis D ℤ O) {q₁ qYImpl : ℕ} [NeZero q₁] [NeZero qYImpl]
    {X : MixedSampleSpace → expIdentity D q₁} {Y : MixedSampleSpace → expIdentity D qYImpl} (hXY : IsUniformLocal (pairVariables X Y)) {m : ℕ} [NeZero m]
    (ρ : O →+* ZMod m) {E₆ E' : MixedSampleSpace → ZMod m} (hE : IsUniformLocal (pairVariables E₆ E')) {τ : ℝ}
    (hτ : eventProbability (fun ω => E₆ ω ≠ ρ (lieLeNorm b (expIdentity_3 b (X ω) (6 * lieLeNorm b (Y ω))))) +
      eventProbability (fun ω => E' ω ≠ ρ (lieLeNorm b (Y ω))) + 12 * Fintype.card D * (qYImpl : ℝ) / q₁ ≤ τ) (v : ℕ) (hvImpl : v ≤ 6) :
    DecCondition ρ τ (fun (_ : Unit) ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω)
      (fun _ ω => lieLeNorm b (expIdentity_3 b (X ω) (((v : ℤ) : O) * lieLeNorm b (Y ω)))) := by
  obtain ⟨h6Impl, -, hMulLeOne_2⟩ := indepIff.mp hE
  have hu := (Indep.mvPolynomialDvdAeval h6Impl hMulLeOne_2 fun e => Equiv.subRight (((6 - v : ℕ) : ZMod m) * e)).1
  exact ⟨SubLeftApplySubLeftTheory.singleSumEqSingleGt hu, fun _ => (zModLeExpIdentity b hXY ρ v hvImpl).trans hτ⟩

theorem elimGtExpIdentity (b : Module.Basis D ℤ O) {q₁ qYImpl : ℕ} [NeZero q₁] [NeZero qYImpl]
    {X : MixedSampleSpace → expIdentity D q₁} {Y : MixedSampleSpace → expIdentity D qYImpl} (hXY : IsUniformLocal (pairVariables X Y)) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ))
    (ρ : O →+* ZMod ((P : ℕ) ^ 1)) {E₆ E' : MixedSampleSpace → ZMod ((P : ℕ) ^ 1)} (hE : IsUniformLocal (pairVariables E₆ E'))
    (hind : Indep E' (pairVariables (fun o => lieLeNorm b (expIdentity_3 b (X o) (6 * lieLeNorm b (Y o)))) E₆)) {τ : ℝ}
    (hτ : eventProbability (fun ω => E₆ ω ≠ ρ (lieLeNorm b (expIdentity_3 b (X ω) (6 * lieLeNorm b (Y ω))))) +
      eventProbability (fun ω => E' ω ≠ ρ (lieLeNorm b (Y ω))) + 12 * Fintype.card D * (qYImpl : ℝ) / q₁ ≤ τ) :
    DecCondition ρ τ (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))
        (Sum.elim (fun (_ : Unit) ω => lieLeNorm b (expIdentity_3 b (X ω) (6 * lieLeNorm b (Y ω))))
          (fun (_ : Unit) ω => lieLeNorm b (expIdentity_3 b (X ω) ((((2 : ℕ) : ℤ) : O) * lieLeNorm b (Y ω))))) ∧
      Indep (fun o (_ : Unit) => E₆ o - 4 * E' o)
        (pairVariables (fun o (_ : Unit) => lieLeNorm b (expIdentity_3 b (X o) (6 * lieLeNorm b (Y o)))) (fun o (_ : Unit) => E₆ o)) := by
  have hcop : Nat.Coprime 4 ((P : ℕ) ^ 1) := by
    have h2 : Nat.Coprime 2 (P : ℕ) := (Nat.coprime_primes Nat.prime_two P.2).mpr (by omega)
    have h4 : Nat.Coprime (2 ^ 2) ((P : ℕ) ^ 1) := Nat.Coprime.pow 2 1 h2
    simpa using h4
  set u : (ZMod ((P : ℕ) ^ 1))ˣ := ZMod.unitOfCoprime 4 hcop with hu
  have hPowIdentity_10 : (u : ZMod ((P : ℕ) ^ 1)) = 4 := by
    rw [hu, ZMod.coe_unitOfCoprime]
    norm_num
  let e : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ (Unit ⊕ Unit → ZMod ((P : ℕ) ^ 1)) :=
    { toFun := fun x α => Sum.elim (fun _ => x.1) (fun _ => x.1 - 4 * x.2) α
      invFun := fun f => (f (Sum.inl ()), (u⁻¹ : (ZMod ((P : ℕ) ^ 1))ˣ) * (f (Sum.inl ()) - f (Sum.inr ())))
      left_inv := fun x => by
        obtain ⟨a, c⟩ := x
        simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, true_and]
        rw [← hPowIdentity_10, sub_sub_cancel, ← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun f => by
        funext α
        rcases α with ⟨⟩ | ⟨⟩
        · rfl
        · simp only [Sum.elim_inr]
          rw [← hPowIdentity_10, ← mul_assoc, Units.mul_inv, one_mul, sub_sub_cancel] }
  have hAlgebraMapIdentity_20 : (fun o α => Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω) α o) =
      fun ω => e (pairVariables E₆ E' ω) := by
    funext o α
    rcases α with ⟨⟩ | ⟨⟩ <;> rfl
  refine ⟨⟨?_, fun α => ?_⟩, ?_⟩
  · rw [hAlgebraMapIdentity_20]
    exact ExportDependsOnTheory.submoduleIndep hE e
  · rcases α with ⟨⟩ | ⟨⟩
    · have h1 := SubLeftApplySubLeftTheory.valueNonneg_62 (fun ω => E' ω ≠ ρ (lieLeNorm b (Y ω)))
      have h2 : (0 : ℝ) ≤ 12 * Fintype.card D * (qYImpl : ℝ) / q₁ := by positivity
      simp only [Sum.elim_inl]
      linarith
    · have h := (zModLeExpIdentity b hXY ρ (E₆ := E₆) (E' := E') 2 (by norm_num)).trans hτ
      simp only [Sum.elim_inr]
      have h42 : (((6 - 2 : ℕ) : ZMod ((P : ℕ) ^ 1))) = 4 := by norm_num
      rw [h42] at h
      exact h
  ·
    obtain ⟨-, h', -⟩ := indepIff.mp hE
    have hsh := (Indep.mvPolynomialDvdAeval h' hind fun w => (Units.mulLeft u).trans (Equiv.subLeft w.2)).2
    refine hsh.mono ?_ ?_
    · intro ω ω' h
      funext _
      simp only [Equiv.trans_apply, Units.mulLeft_apply, Equiv.subLeft_apply, hPowIdentity_10] at h
      exact h
    · intro ω ω' h
      simp only [pairVariables, Prod.mk.injEq] at h ⊢
      exact ⟨funext fun _ => h.1, funext fun _ => h.2⟩

theorem posGtInl {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {m : ℕ}
    [NeZero m] {f : O → ZMod m} {τ : ℝ} {E : σ → MixedSampleSpace → ZMod m} {E' : σ' → MixedSampleSpace → ZMod m}
    {V : σ → MixedSampleSpace → O} {V' : σ' → MixedSampleSpace → O} (h : DecCondition f τ (Sum.elim E E') (Sum.elim V V')) :
    DecCondition f τ E V :=
  ⟨posGt (i := Sum.inl) Sum.inl_injective h.1, fun α => h.2 (Sum.inl α)⟩

theorem locEqExpIdentity (b : Module.Basis D ℤ O) {q₀ q' : ℕ} [NeZero q₀] [NeZero q']
    {X : MixedSampleSpace → expIdentity D q₀} {Y : MixedSampleSpace → expIdentity D q'} (h : IsUniformLocal (pairVariables X Y)) (k : O) :
    ∃ g : mixedRenamingGroup, moveVar g X = (fun o => expIdentity_3 b (X o) (-k * lieLeNorm b (Y o))) ∧ moveVar g Y = Y := by
  obtain ⟨hX, -, hXY⟩ := indepIff.mp h
  obtain ⟨g, hg, hMulMemDep⟩ := locIdentity_5 hX hXY fun y => Equiv.addRight (expIdentity_2 b q₀ (-k * lieLeNorm b y))
  exact ⟨g, hg, hMulMemDep⟩

end ZeroFreeHalfPlane.Field

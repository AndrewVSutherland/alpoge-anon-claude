module

public import P.Framework.PrimePowerFiltrations.EquivariantRules.EquivPermSubtype

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory
open ExportDependsOnTheory (dependsOnGt submoduleInjective submoduleInjectiveSubmodule mulIdentity_56 bothInProof sumIdentity_27
  submoduleSubmoduleHA submoduleHASubmodule)

variable {Δ : Type} {q r m k : ℕ} [NeZero q] [NeZero r] [NeZero m] [NeZero k]

theorem submoduleZModLePow {X : MixedSampleSpace → ZMod q} {V : MixedSampleSpace → ℤ} (hX : IsUniformLocal X) (hi : Indep X V) {b : ℝ}
    (hb : ∀ ω, |(V ω : ℝ)| ≤ b) :
    eventProbability (fun ω => (((X ω + V ω).val : ℕ) : ℤ) ≠ (X ω).val + V ω) ≤ b / q := by
  classical
  refine (cardBound_36 hX hi (fun (v : ℤ) (x : ZMod q) => ((x + v).val : ℤ) ≠ x.val + v)
    fun ω => ?_).trans_eq (by rw [ZMod.card])
  convert (univFilter_3 q (V ω)).trans (hb ω)

theorem rangeIdentity_24 {X : MixedSampleSpace → ZMod q} {Z : MixedSampleSpace → Δ} (hX : IsUniformLocal X) (hi : Indep X Z) (c : ℤ)
    (P : Δ → ℤ → Prop) : eventProbability (fun ω => P (Z ω) ((X ω).val + c)) =
      𝔼 a ∈ Finset.Ico c (c + q), eventProbability fun ω => P (Z ω) a :=
  (sumIdentityLocGtGt hX hi fun z (x : ZMod q) => P z (x.val + c)).trans
    (zModEqIco q c fun a => eventProbability fun ω => P (Z ω) a)

theorem addEqIco {E : MixedSampleSpace → ZMod m} {K : MixedSampleSpace → ZMod k} {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal (pairVariables E K))
    (hi : Indep (pairVariables E K) Z) (c : ℤ) (P : Δ → ℤ → Prop) :
    eventProbability (fun ω => P (Z ω) ((E ω).val + m * (K ω).val + c)) =
      𝔼 a ∈ Finset.Ico c (c + m * k), eventProbability fun ω => P (Z ω) a :=
  (sumIdentityLocGtGt hE hi fun z (x : ZMod m × ZMod k) => P z (x.1.val + m * x.2.val + c)).trans
    (zModEqIco_2 m k c fun a => eventProbability fun ω => P (Z ω) a)

theorem expBound_5 (hk : q / m = k) {X : MixedSampleSpace → ZMod q} {Z : MixedSampleSpace → Δ} (hX : IsUniformLocal X)
    (hi : Indep X Z) : ∃ (E : MixedSampleSpace → ZMod m) (K : MixedSampleSpace → ZMod k), IsUniformLocal (pairVariables E K) ∧
      Indep (pairVariables E K) Z ∧ eventProbability (fun ω => ((X ω).val : ℤ) ≠ (E ω).val + m * (K ω).val) ≤ m / q := by
  classical
  have hN : m * k ≤ q := hk ▸ Nat.mul_div_le q m
  have hm := NeZero.pos m
  have := NeZero.ne (q : ℝ); have := NeZero.ne (m : ℝ); have := NeZero.ne (k : ℝ)
  let d : ℕ → ZMod m × ZMod k := fun n => (n, (n / m : ℕ))
  have hd : ∀ n < m * k, (d n).1.val + m * (d n).2.val = n := fun n hn => by
    simp [d, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hn), Nat.mod_add_div]
  have hc : ∀ c : ZMod m × ZMod k, c.1.val + m * c.2.val < m * k ∧ d (c.1.val + m * c.2.val) = c :=
    fun c => ⟨by nlinarith [ZMod.val_lt c.1, ZMod.val_lt c.2], by
      simp [d, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (ZMod.val_lt c.1)]⟩
  obtain ⟨U, hU, hIndepEqAlgebraicIndependent⟩ := isRatLeSqrt (ZMod m × ZMod k) (hX.1.evalEqZero hi.2.1)
  let W : MixedSampleSpace → ZMod m × ZMod k := fun ω => if (X ω).val < m * k then d (X ω).val else U ω
  have hS : Loc fun ω => (X ω).val < m * k := hX.1.comp fun x => x.val < m * k
  have hW : Loc W := (hX.1.evalEqZero hU.1).comp fun p => if p.1.val < m * k then d p.1.val else p.2
  have hcard : (Fintype.card (ZMod m × ZMod k) : ℝ) = m * k := by simp
  have h₁ : ∀ (B : Δ → Prop) c, eventProbability (fun ω => W ω = c ∧ B (Z ω) ∧ (X ω).val < m * k) =
      eventProbability (fun ω => B (Z ω)) / q := fun B c => by
    rw [propextSubmoduleEq (B := fun ω => X ω = ((c.1.val + m * c.2.val : ℕ) : ZMod q) ∧ B (Z ω)) fun ω => ?_,
      mulIdentity_56 hi (· = _) B, hX.2, ZMod.card, one_div_mul_eq_div]
    have e := ZMod.val_natCast_of_lt (n := q) ((hc c).1.trans_le hN)
    constructor
    · rintro ⟨rfl, hB, h⟩
      simp only [W, h, ite_true, hd _ h, ZMod.natCast_zmod_val, hB, and_self]
    · rintro ⟨e', hB⟩
      simp only [W, e', e, (hc c).1, ite_true, (hc c).2, hB, and_self]
  have h₂ : ∀ (B : Δ → Prop) c, eventProbability (fun ω => W ω = c ∧ B (Z ω) ∧ ¬(X ω).val < m * k) =
      eventProbability (fun ω => B (Z ω) ∧ ¬(X ω).val < m * k) / (m * k) := fun B c => by
    rw [propextSubmoduleEq (B := fun ω => U ω = c ∧ B (pairVariables X Z ω).2 ∧ ¬(pairVariables X Z ω).1.val < m * k)
      fun ω => by by_cases h : (X ω).val < m * k <;> simp [W, h],
      mulIdentity_56 hIndepEqAlgebraicIndependent (· = c) fun p => B p.2 ∧ ¬p.1.val < m * k, hU.2, hcard, one_div_mul_eq_div]
  have h₃ : ∀ B : Δ → Prop, eventProbability (fun ω => B (Z ω) ∧ (X ω).val < m * k) =
      m * k * (eventProbability (fun ω => B (Z ω)) / q) := fun B => by
    rw [← sumIdentity_27 (A := fun ω => B (Z ω) ∧ (X ω).val < m * k) hW
      ((hi.2.1.evalEqZero hX.1).comp fun p => B p.1 ∧ p.2.val < m * k) (s := .univ)
      fun _ _ => Finset.mem_univ _]
    simp only [h₁, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have key : ∀ (B : Δ → Prop) c, eventProbability (fun ω => W ω = c ∧ B (Z ω)) =
      eventProbability (fun ω => B (Z ω)) / (m * k) := fun B c => by
    have e := addIdentity_311 (fun ω => B (Z ω)) hS
    rw [addIdentity_311 _ hS]
    simp only [and_assoc, h₁, h₂]
    rw [show eventProbability (fun ω => B (Z ω) ∧ ¬(X ω).val < m * k) =
      eventProbability (fun ω => B (Z ω)) - m * k * (eventProbability (fun ω => B (Z ω)) / q) by linarith [h₃ B]]
    field_simp
    ring
  have hu : ∀ c, eventProbability (fun ω => W ω = c) = 1 / (m * k) := fun c => by
    simpa [oneIdentity_55] using key (fun _ => True) c
  refine ⟨fun ω => (W ω).1, fun ω => (W ω).2, ⟨hW, fun c => (hu c).trans (by rw [hcard])⟩,
    ⟨hW, hi.2.1, fun c z => (key (· = z) c).trans (by rw [hu c]; ring)⟩, ?_⟩
  have e := addIdentity_311 (fun _ => True) hS
  have h₄ := h₃ fun _ => True
  simp only [true_and, oneIdentity_55] at e h₄
  have hq' : (q : ℝ) ≤ m * k + m := by
    exact_mod_cast (hk ▸ Nat.lt_mul_div_succ q hm).le.trans_eq (by ring)
  refine (measureRealMonoSubmoduleLe (B := fun ω => ¬(X ω).val < m * k) fun ω hb h => hb (by
    simp only [W, h, ite_true]; exact_mod_cast (hd _ h).symm)).trans ?_
  calc _ = (1 : ℝ) - m * k * (1 / q) := by linarith
    _ = ((q : ℝ) - m * k) / q := by field_simp
    _ ≤ m / q := by gcongr; linarith

theorem subgroupEquivEqApp (hm : m ≤ q) {X : MixedSampleSpace → ZMod q} {Z : MixedSampleSpace → Δ} (hX : IsUniformLocal X) (hi : Indep X Z) :
    ∃ E : MixedSampleSpace → ZMod m, IsUniformLocal E ∧ Indep E Z ∧ eventProbability (fun ω => E ω ≠ (X ω).val) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hu, hi', h⟩ := expBound_5 (k := q / m) rfl hX hi
  refine ⟨E, submoduleSubmoduleHA hu, hi'.mono (submoduleInjective E K) (submoduleInjectiveSubmodule Z),
    h.trans' (measureRealMonoSubmoduleLe fun ω hE e => hE ?_)⟩
  simpa using (congrArg (Int.cast : ℤ → ZMod m) e).symm

theorem zModLeAdd_4 {Q : ℕ} [NeZero Q] (hk : q / Q = k) {X : MixedSampleSpace → ZMod q} {Y : MixedSampleSpace → ZMod r}
    (h : IsUniformLocal (pairVariables X Y)) : ∃ (E : MixedSampleSpace → ZMod Q) (Y' : MixedSampleSpace → ZMod r) (K : MixedSampleSpace → ZMod k),
      IsUniformLocal (pairVariables E Y') ∧ IsUniformLocal K ∧ Indep K (pairVariables E Y') ∧
      eventProbability (fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E ω).val + Q * (Y' ω).val) ≤
        Q / q + k / r ∧
      eventProbability (fun ω => ((Y' ω).val : ℤ) ≠ (Y ω).val + (K ω).val) ≤ k / r := by
  obtain ⟨-, hY, hXY⟩ := indepIff.1 h
  obtain ⟨E, K, hu, hi, h₁⟩ := expBound_5 hk (submoduleSubmoduleHA h) hXY
  obtain ⟨hE, hK, hBoundedDegreeMemUniv⟩ := indepIff.1 hu
  obtain ⟨hY', hi'⟩ := hi.symm.mvPolynomialDvdAeval hY fun p => Equiv.addRight (((p.2.val : ℤ)) : ZMod r)
  have equivPerm : ∀ {Γ Θ : Type} (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Θ), IsDeterminedBy (pairVariables Z Z') (pairVariables Z' Z) :=
    fun _ _ _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  have h₂ := submoduleZModLePow hY (hi.symm.mono (submoduleInjectiveSubmodule Y) (dependsOnGt _ fun p => (p.2.val : ℤ)))
    (b := k) fun ω => by rw [Int.cast_natCast, Nat.abs_cast]; exact_mod_cast (ZMod.val_lt _).le
  refine ⟨E, _, K, indepIff.2 ⟨hE, hY', (hi'.mono (submoduleInjectiveSubmodule _) (submoduleInjective E K)).symm⟩, hK,
    ((hi'.mono (submoduleInjectiveSubmodule _) (equivPerm _ _)).elimInProof hBoundedDegreeMemUniv.symm).2.mono (submoduleInjectiveSubmodule K) (equivPerm _ _),
    (addBound_5 fun ω hB hC e => e (by
      rw [not_not] at hB hC; simp only [Equiv.coe_addRight] at hC ⊢
      linear_combination hB - (Q : ℤ) * hC)).trans (add_le_add h₁ h₂), h₂⟩

section EvalPderivCondition_2
variable {A B Q : ℕ} [NeZero Q] {X : MixedSampleSpace → ZMod (2 * A + 1)} {Y : MixedSampleSpace → ZMod (2 * B + 1)}

open Classical in
theorem iccLeAdd (hk : (2 * A + 1) / Q = k) (h : IsUniformLocal (pairVariables X Y)) {M : ℕ} (h₁ : Q * B ≤ M)
    (h₂ : M ≤ Q * B + Q) (S : Set ℤ) :
    |eventProbability (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ∈ S) -
      𝔼 a ∈ Finset.Icc (-M : ℤ) M, if a ∈ S then (1 : ℝ) else 0| ≤
      Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ) + (2 * A + 3 * Q + 1) / (M + 1) := by
  obtain ⟨E, Y', K, hu, -, -, h₃, -⟩ := zModLeAdd_4 hk h
  have e := addEqIco hu (indepGt hu.1) (-(A + Q * B) : ℤ) fun _ a => a ∈ S
  have hb := icoIcc (A := A) (f := fun a => if a ∈ S then (1 : ℝ) else 0)
    (NeZero.pos Q) h₁ h₂ (fun a => by split_ifs <;> norm_num) fun a => by split_ifs <;> norm_num
  rw [← Finset.expect_congr rfl fun a _ => show eventProbability (fun _ => a ∈ S) = _ from by
    split_ifs with ha <;> simp [ha, oneIdentity_55, valueEqZero_28], ← e] at hb
  have := addDistinctNeComm (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ))
    (fun ω => (E ω).val + Q * (Y' ω).val + (-(A + Q * B) : ℤ)) (· ∈ S)
  rw [propextSubmoduleEq (B := fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E ω).val + Q * (Y' ω).val)
    fun ω => not_congr ⟨fun e => by linear_combination e, fun e => by linear_combination e⟩] at this
  exact (abs_sub_le _ _ _).trans (add_le_add (this.trans h₃) hb)

theorem zModLeAdd (hk : (2 * A + 1) / Q = k) (hm : m ≤ k) (h : IsUniformLocal (pairVariables X Y)) :
    ∃ E : MixedSampleSpace → ZMod m, IsUniformLocal E ∧ Indep E (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ)) ∧
      eventProbability (fun ω => E ω ≠ (((Y ω).val - B : ℤ) : ZMod m)) ≤
        m / k + k / (2 * B + 1 : ℕ) + 2 * (Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ)) := by
  obtain ⟨E₀, Y', K, -, hK, hi, h₁, h₂⟩ := zModLeAdd_4 hk h
  obtain ⟨E₁, hCoeffMemExpBound, hi₁, h₃⟩ := subgroupEquivEqApp hm hK hi
  obtain ⟨hE, hiE⟩ := hi₁.mvPolynomialDvdAeval hCoeffMemExpBound fun p => Equiv.subLeft (((p.2.val : ℤ) - B : ℤ) : ZMod m)
  obtain ⟨E, hEImpl, hHEIndepDistinct, h₄⟩ := indepDistinct
    (L := fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ))
    (L' := fun ω => (E₀ ω).val + Q * (Y' ω).val + (-(A + Q * B) : ℤ))
    (V := fun ω => (((Y ω).val - B : ℤ) : ZMod m))
    (h.1.comp fun p : ZMod (2 * A + 1) × ZMod (2 * B + 1) =>
      ((p.1.val : ℤ) - A + Q * ((p.2.val : ℤ) - B)))
    ((submoduleHASubmodule h).1.comp fun y : ZMod (2 * B + 1) =>
      (((y.val : ℤ) - B : ℤ) : ZMod m)) hE
    (hiE.mono (submoduleInjectiveSubmodule _) (dependsOnGt _
      fun p : ZMod Q × ZMod (2 * B + 1) => (p.1.val + Q * p.2.val + (-(A + Q * B)) : ℤ)))
  have h₅ := (addBound_5 (A := fun ω => Equiv.subLeft
    ((((pairVariables E₀ Y' ω).2.val : ℤ) - B : ℤ) : ZMod m) (E₁ ω) ≠ (((Y ω).val - B : ℤ) : ZMod m))
    fun ω hB hC e => e (by
      rw [not_not] at hB hC; simp only [Equiv.subLeft_apply, hB, hC]
      push_cast; ring)).trans (add_le_add h₃ h₂)
  have hL := (propextSubmoduleEq (A := fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ≠
      (E₀ ω).val + Q * (Y' ω).val + (-(A + Q * B) : ℤ))
    (B := fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E₀ ω).val + Q * (Y' ω).val) fun ω =>
    not_congr ⟨fun e => by linear_combination e, fun e => by linear_combination e⟩).trans_le h₁
  exact ⟨E, hEImpl, hHEIndepDistinct, by linarith⟩

theorem locLeAdd (h : IsUniformLocal (pairVariables X Y)) (v : ℤ) : ∃ g : mixedRenamingGroup,
    eventProbability (fun ω => moveVar g (fun ω => (((X ω).val - A : ℤ), ((Y ω).val - B : ℤ))) ω ≠
      (((X ω).val - A + v * ((Y ω).val - B) : ℤ), ((Y ω).val - B : ℤ))) ≤
        |(v : ℝ)| * B / (2 * A + 1 : ℕ) := by
  obtain ⟨hX, hY, hi⟩ := indepIff.1 h
  obtain ⟨hX', hi'⟩ := hi.mvPolynomialDvdAeval hX fun y => Equiv.addRight (((v * ((y.val : ℤ) - B)) : ℤ) : ZMod _)
  have hu := indepIff.2 ⟨hX', hY, hi'⟩
  obtain ⟨g, hg⟩ := conj' h.1 hu.1 (bothInProof h hu)
  refine ⟨g, (submoduleZModLePow hX (V := fun ω => v * ((Y ω).val - B))
    (hi.mono (submoduleInjectiveSubmodule X) (dependsOnGt Y fun y => v * ((y.val : ℤ) - B))) fun ω => ?_).trans'
    (measureRealMonoSubmoduleLe fun ω hω e => hω ?_)⟩
  · have hy : ((Y ω).val : ℝ) ≤ 2 * B := by exact_mod_cast Nat.lt_succ_iff.1 (ZMod.val_lt (Y ω))
    push_cast; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [(Y ω).val.cast_nonneg (α := ℝ)],
      by linarith⟩) (abs_nonneg _)
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj (congrFun hg _)
    simp only [moveVar, Function.comp_apply] at e₁ e₂ ⊢; rw [e₁, e₂, Equiv.coe_addRight]
    exact Prod.ext (by linear_combination e) rfl

end EvalPderivCondition_2

end ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory

import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.MvPolynomialInlCarrier
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.ValuationSubring

namespace ComputableAlgebraicNumbers.OneLeValIffCasesOnTheory

open Polynomial Filter

variable {Ω : Type} [Field Ω] {P O : Set Ω}

abbrev UltrafilterRepSecRepData (Ω : Type) := Germ (hyperfilter ℕ : Filter ℕ) Ω

def star (P : Set Ω) : Set (UltrafilterRepSecRepData Ω) := {x | x.LiftPred (· ∈ P)}

theorem evalInProof_27 (w : ℕ → ℕ → Ω) (t : VarNatNegPairCases) :
    (t.eval fun i => (w i : UltrafilterRepSecRepData Ω)) = ((fun m => t.eval fun i => w i m : ℕ → Ω) : UltrafilterRepSecRepData Ω) := by
  induction t with
  | var i => rfl
  | nat n => rfl
  | add a b h h' => rw [VarNatNegPairCases.eval, h, h']; rfl
  | mul a b h h' => rw [VarNatNegPairCases.eval, h, h']; rfl
  | neg a h => rw [VarNatNegPairCases.eval, h]; rfl
  | inv a h => rw [VarNatNegPairCases.eval, h]; rfl

omit [Field Ω] in
theorem casesOnInProof_3 (x : ℕ → Ω) (w : ℕ → ℕ → Ω) :
    (fun i => Nat.casesOn i (x : UltrafilterRepSecRepData Ω) fun i => (w i : UltrafilterRepSecRepData Ω) : ℕ → UltrafilterRepSecRepData Ω) =
      fun i => ((fun m => (Nat.casesOn i (x m) fun i => w i m : Ω) : ℕ → Ω) : UltrafilterRepSecRepData Ω) :=
  funext fun i => by cases i <;> rfl

theorem starIffHyperfilter (φ : BaseIntNotPairCases) (w : ℕ → ℕ → Ω) : (φ.ValuationConditionConjCondition (star P) (star O) fun i => (w i : UltrafilterRepSecRepData Ω)) ↔
    ∀ᶠ m in hyperfilter ℕ, φ.ValuationConditionConjCondition P O fun i => w i m := by
  induction φ generalizing w with
  | eq a b => rw [BaseIntNotPairCases.ValuationConditionConjCondition, evalInProof_27, evalInProof_27]; exact Germ.coe_eq
  | base a => rw [BaseIntNotPairCases.ValuationConditionConjCondition, evalInProof_27]; rfl
  | int a => rw [BaseIntNotPairCases.ValuationConditionConjCondition, evalInProof_27]; rfl
  | not φ ih => exact (not_congr (ih w)).trans Ultrafilter.eventually_not.symm
  | and φ ψ ih ih' => exact (and_congr (ih w) (ih' w)).trans eventually_and.symm
  | supportEqAlgebraMap l φ ih => exact ih _
  | ex φ ih =>
    constructor
    · rintro ⟨x, hx⟩
      induction x using Germ.inductionOn with | h x => ?_
      rw [casesOnInProof_3, ih] at hx
      exact hx.mono fun m k => ⟨_, k⟩
    · intro h
      obtain ⟨x, hx⟩ := Eventually.choice h
      exact ⟨x, by rwa [casesOnInProof_3, ih]⟩

omit [Field Ω] in
theorem idealBound_2 (v : ℕ → UltrafilterRepSecRepData Ω) : ∃ w : ℕ → ℕ → Ω, v = fun i => (w i : UltrafilterRepSecRepData Ω) := by
  choose w hw using fun i => Quotient.exists_rep (v i)
  exact ⟨w, funext fun i => (hw i).symm⟩

theorem starInProof_6 {p : ℕ} (h : IdealMvPolynomialCutMoveData p P O) : IdealMvPolynomialCutMoveData p (star P) (star O) := by
  obtain ⟨φ, -, k⟩ := submoduleInProof_296
  refine submoduleIff_51.1 fun n v => ?_
  obtain ⟨w, rfl⟩ := idealBound_2 v
  rw [k, starIffHyperfilter]
  exact Eventually.of_forall fun m => (k ..).1 (submoduleIff_51.2 h n _)

def HyperfilterCondition (S : UltrafilterRepSecRepData Ω → Prop) : Prop :=
  ∃ T : ℕ → Ω → Prop, ∀ x : ℕ → Ω, S x ↔ ∀ᶠ m in hyperfilter ℕ, T m (x m)

theorem starGt {R : ∀ (Ω : Type) [Field Ω], Set Ω → Set Ω → Ω → (ℕ → Ω) → Prop}
    (h : ContainsSpecialLinearCardCondition_3 fun (_ : ℕ) Ω _ P O v => R Ω P O (v 0) fun i => v (i + 1)) (v : ℕ → UltrafilterRepSecRepData Ω) :
    HyperfilterCondition fun x => R _ (star P) (star O) x v := by
  obtain ⟨φ, -, k⟩ := h
  obtain ⟨w, rfl⟩ := idealBound_2 v
  refine ⟨fun m y => (φ 0).ValuationConditionConjCondition P O fun i => Nat.casesOn i y fun i => w i m, fun x => ?_⟩
  rw [← starIffHyperfilter, ← casesOnInProof_3, ← k]
  rfl

theorem existsHyperfilterGerm {S : ℕ → UltrafilterRepSecRepData Ω → Prop} (hS : ∀ i, HyperfilterCondition (S i))
    (h : ∀ k, ∃ x, ∀ i < k, S i x) : ∃ x, ∀ i, S i x := by
  classical
  choose T hT using hS
  have h1 : ∀ k, ∀ᶠ m in hyperfilter ℕ, ∃ y, ∀ i < k, T i m y := fun k => by
    obtain ⟨x, hx⟩ := h k
    induction x using Germ.inductionOn with | h x => ?_
    exact ((eventually_all_finite (Set.finite_lt_nat k)).2 fun i hi => (hT i x).1 (hx i hi)).mono
      fun m e => ⟨_, e⟩
  choose y hy using fun m => Nat.findGreatest_spec (P := fun k => ∃ y, ∀ i < k, T i m y)
    m.zero_le ⟨0, by simp⟩
  exact ⟨y, fun i => (hT i y).2 (((h1 (i + 1)).and
    ((eventually_ge_atTop (i + 1)).filter_mono Nat.hyperfilter_le_atTop)).mono
      fun m e => hy m i (Nat.le_findGreatest e.2 e.1))⟩

def IsCMCondition_2 (N n : ℕ) (Ω : Type) [Field Ω] (P O : Set Ω) (x : Ω) (v : ℕ → Ω) : Prop :=
  x ∈ P ∧ (¬ ∃ a ∈ O, a * ∑ i ∈ Finset.range N, v (3 * i) * x ^ i =
    ∑ i ∈ Finset.range N, v (3 * i + 1) * x ^ i) ∧ ∃ y ∈ P, y ^ n = v 2 * x

theorem isCMConditionIffValuation (P : Subfield Ω) (O : ValuationSubring P) (g h : P[X]) (n : ℕ) (c : P) :
    ∃ N v, ∀ x : P, IsCMCondition_2 N n Ω P (Subtype.val '' (O : Set P)) x v ↔
      O.valuation (g.eval x) < O.valuation (h.eval x) ∧ ∃ y, y ^ n = c * x := by
  refine ⟨g.natDegree + h.natDegree + 1, fun i =>
    if i % 3 = 0 then g.coeff (i / 3) else if i % 3 = 1 then h.coeff (i / 3) else c, fun x => ?_⟩
  have e : ∀ i, (3 * i + 1) / 3 = i := fun i => by omega
  rw [eval_eq_sum_range' (p := g) (n := g.natDegree + h.natDegree + 1) (by omega),
    eval_eq_sum_range' (p := h) (n := g.natDegree + h.natDegree + 1) (by omega), ← not_le,
    O.valuation_le_iff]
  refine (and_iff_right x.2).trans (and_congr (not_congr ?_) ?_)
  · exact ⟨fun ⟨_, ⟨a, a1, rfl⟩, k⟩ => ⟨⟨a, a1⟩, Subtype.ext (by simpa [e] using k)⟩,
      fun ⟨a, k⟩ => ⟨_, ⟨a, a.2, rfl⟩, by simpa [e] using congrArg Subtype.val k⟩⟩
  · exact ⟨fun ⟨y, y1Impl, k⟩ => ⟨⟨y, y1Impl⟩, Subtype.ext k⟩, fun ⟨y, k⟩ => ⟨y, y.2, congrArg Subtype.val k⟩⟩

theorem starInProof_7 {p : ℕ} [Fact p.Prime] (h : IdealMvPolynomialCutMoveData p P O) : ExpVectorCondition p (star P) (star O) := by
  obtain ⟨h1, P', O', e1, e2, h2⟩ := starInProof_6 h
  refine ⟨h1, P', O', e1, e2, h2, fun g h n c k => ?_, fun a => ?_⟩
  · choose N v hvImpl using fun i => isCMConditionIffValuation P' O' (g i) (h i) (n i) (c i)
    obtain ⟨x, hx⟩ := existsHyperfilterGerm (S := fun i x => IsCMCondition_2 (N i) (n i) _ (star P) (star O) x (v i))
      (fun i => starGt (by unfold IsCMCondition_2; valuationLtOne) _) fun m => by
        obtain ⟨x, hx⟩ := k m
        rw [e1, e2]
        exact ⟨x, fun i hi => (hvImpl i x).2 (hx i hi)⟩
    rw [e1, e2] at hx
    exact ⟨⟨x, (hx 0).1⟩, fun i => (hvImpl i _).1 (hx i)⟩
  · obtain ⟨b, hb⟩ := existsIsAlgebraicSubfield P' a
    obtain ⟨x, hx⟩ := existsHyperfilterGerm (S := fun N x => ¬ MvPolynomialInlCarrier N (star P) b x)
      (fun N => starGt (O := O) (R := fun _ _ P _ x b => ¬ MvPolynomialInlCarrier N P b x) (by unfold MvPolynomialInlCarrier; valuationLtOne) _)
      (e1 ▸ existsRangeImage (charCastNeZero h2) b)
    rw [e1] at hx ⊢
    exact ⟨x, fun k => (hb x k).elim hx⟩

end ComputableAlgebraicNumbers.OneLeValIffCasesOnTheory

namespace ComputableAlgebraicNumbers

theorem valuationBound_53 {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] {P O : Set Ω}
    (h : IdealMvPolynomialCutMoveData p P O) : ∃ (Ω' : Type) (_ : Field Ω') (P' O' : Set Ω'), ExpVectorCondition p P' O' ∧
      ∀ φ : BaseIntNotPairCases, (φ.ValuationConditionConjCondition P O fun _ => 0) ↔ φ.ValuationConditionConjCondition P' O' fun _ => 0 := by
  exact ⟨_, _, _, _, OneLeValIffCasesOnTheory.starInProof_7 h,
    fun φ => Filter.eventually_const.symm.trans (OneLeValIffCasesOnTheory.starIffHyperfilter φ fun _ _ => 0).symm⟩

end ComputableAlgebraicNumbers

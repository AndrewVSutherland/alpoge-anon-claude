import P.TranscendenceValuations.NumberFieldDescent.UncurryAck
import P.TranscendenceValuations.NumberFieldDescent.RelativeInequalityAt
import P.TranscendenceValuations.DescentWindows.NatDegreeNeEval
import P.TranscendenceValuations.DescentWindows.DifferentiableOnGtEval
set_option autoImplicit false

namespace SmallPointsDescent.hMap_17
end SmallPointsDescent.hMap_17
namespace SmallPointsDescentNumberField.hMap_17
open SmallPointsDescent SmallPointsDescent.hMap_17
variable [matrixInProof_40]
open MvPolynomial SmallPointsDescentNumberField.M EffectiveElimination
open EffectiveElimination.C (vEqZero EqvAddSubmonoidCondition SubringMvPolynomialCarrier valuationSubringInProof)
open EffectiveElimination.C.SumAlgEquivSumAssocTheory (natDegreeNeEval_2 differentiableOnGtEval)
open Fintype (card)
attribute [local irreducible] EffectiveElimination.iteratedTower
variable {α γ τ τ' : Type} {B a j k κ : ℕ} {p q : C.subringInProof_4 α τ}

theorem bindEqEval {Ω : Type} [Field Ω] (x : τ → Ω) (P : MvPolynomial τ Ω) : bind₁ (fun t => (C (x t) : MvPolynomial Empty Ω)) P = C (eval x P) := by
  induction P using MvPolynomial.induction_on <;> simp [*]
theorem totalDegreeEqElim (h : valuationSubringInProof a p) (w : τ → α) : EqvAddSubmonoidCondition (a * (1 + 2)) fun Ω _ c => eval (c ∘ w) (p Ω c) = 0 :=
  differentiableOnGtEval.iff (fun Ω _ c => by rw [bindEqEval, C_eq_zero]; rfl) (differentiableOnGtEval.zero (natDegreeNeEval_2.bind h fun t => natDegreeNeEval_2.par (τ := Empty) (w t)))
theorem totalDegreeIffEval (h : valuationSubringInProof a p) (w : τ → α) : EqvAddSubmonoidCondition (a * (1 + 2) + card Empty + 2) fun Ω _ c => eval (c ∘ w) (p Ω c) ≠ 0 :=
  differentiableOnGtEval.iff (fun Ω _ c => by simp only [bindEqEval, eval_C, exists_const]; rfl) (differentiableOnGtEval.ne (natDegreeNeEval_2.bind h fun t => natDegreeNeEval_2.par (τ := Empty) (w t)))
theorem idealMembership {Ω : Type} [Field Ω] [IsAlgClosed Ω] {χ R : MvPolynomial (Fin κ) Ω} (h : ¬ ∃ w, eval w χ = 0 ∧ eval w R ≠ 0) :
    R ∈ (Ideal.span {χ}).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := Ω), mem_vanishingIdeal_iff]
  exact fun x m => by_contra fun n => h ⟨x, m χ (Ideal.mem_span_singleton_self χ), n⟩
theorem natDegreeBound {Ω : Type} [Field Ω] [IsAlgClosed Ω] {χ R : MvPolynomial (Fin κ) Ω} (i : Irreducible χ) :
    χ ∣ R ↔ ¬ ∃ w, eval w χ = 0 ∧ eval w R ≠ 0 :=
  ⟨fun ⟨s, e⟩ ⟨w, u, v⟩ => v (by rw [e, map_mul, u, zero_mul]), fun h => Ideal.mem_span_singleton.1
    (((Ideal.span_singleton_prime i.ne_zero).2 i.prime).radical ▸ idealMembership h)⟩
theorem isUnitIffEval {Ω : Type} [Field Ω] [IsAlgClosed Ω] {χ : MvPolynomial (Fin κ) Ω} : ¬ IsUnit χ ↔ ∃ w, eval w χ = 0 :=
  ⟨fun n => by_contra fun h => n (Ideal.span_singleton_eq_top.1 (Ideal.radical_eq_top.1 ((Ideal.eq_top_iff_one _).2
    (idealMembership fun ⟨w, u, _⟩ => h ⟨w, u⟩)))), fun ⟨w, u⟩ h => (h.map (eval w)).ne_zero u⟩

def Q (a : ℕ) (p : C.subringInProof_4 α τ) : Prop := ∀ (γ : Type) (ι : α → γ), valuationSubringInProof a fun Ω _ c => p Ω (c ∘ ι)
theorem mvPolynomialEqAeval [Fintype τ] (l : card τ + 2 ≤ a) (h : Q a p) (h' : Q a q) :
    EqvAddSubmonoidCondition (20 * a) fun Ω _ c => ∃ w, eval w (p Ω c) = 0 ∧ eval w (q Ω c) ≠ 0 :=
  have := differentiableOnGtEval.ex (differentiableOnGtEval.and (totalDegreeEqElim (h (α ⊕ τ) .inl) .inr) (totalDegreeIffEval (h' (α ⊕ τ) .inl) .inr))
  differentiableOnGtEval.mono (by simp only [Fintype.card_empty]; omega) (differentiableOnGtEval.iff (fun _ _ _ => exists_congr fun _ => Iff.rfl) this)
theorem cardEqAlgebraMap [Fintype τ] [Fintype γ] {r : C.subringInProof_4 γ τ} (l : card τ + 2 ≤ a) (l' : card γ ≤ a) (h : Q a p) (U : Q a r) :
    EqvAddSubmonoidCondition (20 * a) fun Ω _ c => ∃ u v, p Ω c = r Ω u * r Ω v ∧ (∃ w, eval w (r Ω u) = 0) ∧ ∃ w, eval w (r Ω v) = 0 :=
  have U := U (α ⊕ (γ ⊕ γ) ⊕ τ ⊕ τ)
  have := differentiableOnGtEval.ex (differentiableOnGtEval.and (differentiableOnGtEval.zero (natDegreeNeEval_2.sub (natDegreeNeEval_2.mono (a.le_add_left a) (h _ .inl)) (natDegreeNeEval_2.mul (U fun i => .inr (.inl (.inl i)))
    (U fun i => .inr (.inl (.inr i)))))) (differentiableOnGtEval.and (totalDegreeEqElim (U fun i => .inr (.inl (.inl i))) fun i => .inr (.inr (.inl i)))
    (totalDegreeEqElim (U fun i => .inr (.inl (.inr i))) fun i => .inr (.inr (.inr i)))))
  differentiableOnGtEval.mono (by simp only [Fintype.card_sum]; omega) (differentiableOnGtEval.iff (fun _ _ _ => ⟨fun ⟨_, e, x, y⟩ => ⟨_, _, sub_eq_zero.1 e, ⟨_, x⟩, _, y⟩,
    fun ⟨u, v, e, ⟨w, x⟩, w', y⟩ => ⟨Sum.elim (Sum.elim u v) (Sum.elim w w'), sub_eq_zero.2 e, x, y⟩⟩) this)
def G (B k : ℕ) (p : C.subringInProof_4 α τ) : Prop := 4 ≤ B → Q (B ^ k) p
theorem finrankEqSubmodule (h : 4 ≤ B) (j k : ℕ) : B ^ j + B ^ k + 2 ≤ B ^ (j + k + 1) ∧ B ^ j * (B ^ k + 2) ≤ B ^ (j + k + 1) := by
  have u := Nat.one_le_pow j B (by omega)
  have v := Nat.one_le_pow k B (by omega)
  have w := Nat.mul_le_mul_left (B ^ j * B ^ k) h
  rw [pow_succ, pow_add]
  exact ⟨by nlinarith, by nlinarith⟩
theorem up (h : G B j p) (l : j ≤ k := by decide) : G B k p := fun b γ ι => natDegreeNeEval_2.mono (Nat.pow_le_pow_right (by omega) l) (h b γ ι)
theorem existsArithmeticAbelianHeights (t : τ) : G (α := α) B 0 fun _ _ _ => X t := fun _ _ _ => natDegreeNeEval_2.var t
theorem evalIffAeval (i : α) : G (τ := τ) B 0 fun _ _ c => C (c i) := fun _ _ ι => natDegreeNeEval_2.par (ι i)
theorem ackMembership : G (α := α) (τ := τ) B 0 fun _ _ _ => 1 := fun _ _ _ => natDegreeNeEval_2.mono zero_le_one natDegreeNeEval_2.one
theorem mul (h : G B j p) (h' : G B k q) : G B (j + k + 1) fun Ω _ c => p Ω c * q Ω c := fun b γ ι =>
  natDegreeNeEval_2.mono (le_trans (by omega) (finrankEqSubmodule b j k).1) (natDegreeNeEval_2.mul (h b γ ι) (h' b γ ι))
theorem intermediateFieldGt (h : G B j p) (h' : G B k q) : G B (j + k + 1) fun Ω _ c => p Ω c - q Ω c := fun b γ ι =>
  natDegreeNeEval_2.mono (le_trans (by omega) (finrankEqSubmodule b j k).1) (natDegreeNeEval_2.sub (natDegreeNeEval_2.mono (Nat.le_add_right _ (B ^ k)) (h b γ ι)) (natDegreeNeEval_2.mono (Nat.le_add_left _ _) (h' b γ ι)))
theorem mprInProof {r : Fin a → C.subringInProof_4 α τ} (l : a ≤ B) (h : ∀ i, G B k (r i)) : G B (k + 1 + 1) fun Ω _ c => ∑ i, r i Ω c := fun b γ ι =>
  natDegreeNeEval_2.mono (le_trans (by rw [Fintype.card_fin, pow_one]; omega) (finrankEqSubmodule b k 1).1) (natDegreeNeEval_2.sum fun i => h i b γ ι)
theorem accCard {r : τ → C.subringInProof_4 α τ'} (h : G B j p) (h' : ∀ t, G B k (r t)) :
    G B (j + k + 1) fun Ω _ c => bind₁ (fun t => r t Ω c) (p Ω c) := fun b γ ι => natDegreeNeEval_2.mono (finrankEqSubmodule b j k).2 (natDegreeNeEval_2.bind (h b γ ι) fun t => h' t b γ ι)
theorem isHomogeneousIdentity {N e : ℕ} (l : (e + 2) ^ (N + 2) ≤ B) (i : matrixInProof_7 N e → α) : G B 1 fun _ _ c => vEqZero (c ∘ i) := fun _ _ ι =>
  natDegreeNeEval_2.mono (l.trans (pow_one B).ge) (natDegreeNeEval_2.vEqZero (ι ∘ i))
theorem addGt_88 {p : C.subringInProof_4 α (Fin (κ + 1 + 1))} (h : G B k p) : G B (k + 0 + 1) fun Ω _ c => detIsHomogeneous (p Ω c) :=
  accCard (k := 0) (r := fun t Ω _ _ => (Fin.cons 1 X : Fin (κ + 1 + 1) → MvPolynomial (Fin (κ + 1)) Ω) t) h (Fin.cases ackMembership fun t => existsArithmeticAbelianHeights t)
theorem addGt_86 {M δ : ℕ} (σ : submoduleInProof_7 M κ δ) (l : M + 1 ≤ B) {p : C.subringInProof_4 (Fin σ.s) (Fin (κ + 1 + 1))} (h : G B k p) :
    G B (k + 3 + 1) fun Ω _ c => σ.π c (p Ω c) :=
  accCard (r := fun t Ω _ c => (Fin.cons (X (σ.e 0)) (Fin.cons (∑ i, C (c (σ.n i)) * X i) fun j => X (σ.e j.succ)) :
    Fin (κ + 1 + 1) → MvPolynomial (Fin (M + 1)) Ω) t) h
    (Fin.cases (up (existsArithmeticAbelianHeights _)) (Fin.cases (mprInProof l fun i => mul (evalIffAeval (σ.n i)) (existsArithmeticAbelianHeights i)) fun _ => up (existsArithmeticAbelianHeights _)))

theorem hytImpl (pullIdentity : CharZeroIsAlgClosedCondition_3) (fr : MatrixIsHomogeneousCondition) : SubmoduleCharZeroCondition_7 := by
  intro M κ δ σ K F _ _ _ _ _ _ g β b le ty hy
  have km : κ + 1 ≤ M + 1 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding σ.e
  unfold submoduleInProof_7.Le at le
  have sz : ∀ e N, e ≤ g → N ≤ g + 1 → (e + 2) ^ (N + 2) ≤ T 2 g := fun e N u v =>
    cMFieldProperties 2 0 ((Le.subInProof_2 (le_trans (by omega) (xBound 0 _))).pow (Le.subInProof_2 (le_trans (by omega) (xBound 0 _))))
  have tr : ∀ {a} {P : SubringMvPolynomialCarrier (Fin σ.s)}, EqvAddSubmonoidCondition a P → a ≤ 20 * T 2 g ^ 59 → (P K β ↔ P F b) := fun d l =>
    pullIdentity _ K F _ β b _ ⟨ty.1, fun R r => have e := addBound_16 (j := 8) (l.trans (cMFieldProperties (n := 11) 3 2 ((Le.ackBound (a := 20)).mul ((Le.subInProof_2 le_rfl).pow Le.ackBound))))
      ty.2 R ⟨r.1.trans e, r.2.trans (Nat.pow_le_pow_right two_pos e)⟩⟩ d
  have gBImpl : g + 65536 ≤ T 2 g := xBound 2 _
  generalize T 2 g = B at sz tr gBImpl
  have MvPowerSeriesMonomialCondition : 4 ≤ B := by omega
  have Z : B ≤ B ^ 59 := Nat.le_self_pow (by omega) B
  have cf : card (Fin (κ + 1)) + 2 ≤ B ^ 59 := le_trans (by rw [Fintype.card_fin]; clear Z; omega) Z
  have z2Impl : B ^ 59 ≤ 20 * B ^ 59 := Nat.le_mul_of_pos_left _ (by decide)
  have sd := sz σ.d (κ + 1) (by omega) (by omega)
  have H := isHomogeneousIdentity sd σ.h
  have A := fun i => isHomogeneousIdentity sd (σ.a i)
  have Φ := fun i => isHomogeneousIdentity (sz δ M (by omega) (by omega)) (σ.f i)
  have χ := up (k := 59) (addGt_88 H) (by decide) MvPowerSeriesMonomialCondition
  have nd : ∀ {R : C.subringInProof_4 (Fin σ.s) (Fin (κ + 1))}, G B 59 R → ((∃ w, eval w (detIsHomogeneous (σ.H β)) = 0 ∧ eval w (R K β) ≠ 0) ↔
      ∃ w, eval w (detIsHomogeneous (σ.H b)) = 0 ∧ eval w (R F b) ≠ 0) := fun h =>
    have := tr (mvPolynomialEqAeval cf χ (h MvPowerSeriesMonomialCondition)) le_rfl; this
  have vanishingIdealEqIdeal : Irreducible (detIsHomogeneous (σ.H β)) := by
    have z := mt (tr (differentiableOnGtEval.zero (χ _ id)) z2Impl).1 hy.vanishingIdealEqIdeal.ne_zero
    refine ⟨isUnitIffEval.2 (((nd (up ackMembership)).2 ((isUnitIffEval.1 hy.vanishingIdealEqIdeal.1).imp fun w h => ⟨h, by simp⟩)).imp fun w h => h.1), fun u v e => by_contra fun n => ?_⟩
    have dg := ((fr K κ σ.d).2.2.2 (β ∘ σ.h)).1
    obtain ⟨u, rfl⟩ := (fr K κ σ.d).2.2.1 u ((totalDegree_le_of_dvd_of_isDomain ⟨v, e⟩ z).trans dg)
    obtain ⟨v, rfl⟩ := (fr K κ σ.d).2.2.1 v ((totalDegree_le_of_dvd_of_isDomain ⟨_, e.trans (mul_comm _ _)⟩ z).trans dg)
    have c : (σ.d + 1) ^ (κ + 1 + 1) ≤ B := ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans sd
    obtain ⟨x, y, y1Impl, y2, hRLeY⟩ := (tr (cardEqAlgebraMap cf (le_trans (by simpa only [Fintype.card_fun, Fintype.card_fin] using c) Z) χ
      (up (k := 59) (addGt_88 (isHomogeneousIdentity sd id)) (by decide) MvPowerSeriesMonomialCondition)) le_rfl).1 ⟨u, v, e, isUnitIffEval.1 (not_or.1 n).1, isUnitIffEval.1 (not_or.1 n).2⟩
    exact (hy.vanishingIdealEqIdeal.isUnit_or_isUnit y1Impl).elim (isUnitIffEval.2 y2) (isUnitIffEval.2 hRLeY)
  have ddImpl : ∀ {R : C.subringInProof_4 (Fin σ.s) (Fin (κ + 1))}, G B 59 R → (detIsHomogeneous (σ.H β) ∣ R K β ↔ detIsHomogeneous (σ.H b) ∣ R F b) := fun h =>
    (natDegreeBound vanishingIdealEqIdeal).trans ((not_congr (nd h)).trans (natDegreeBound hy.vanishingIdealEqIdeal).symm)
  have toSubmoduleInProof_2 : ∀ {R : C.subringInProof_4 (Fin σ.s) (Fin (M + 1))}, G B 50 R → (σ.SubalgebraCondition β (R K β) ↔ σ.SubalgebraCondition b (R F b)) := fun h =>
    ddImpl (up (accCard h fun i => addGt_88 (A i)))
  have π := fun i => addGt_86 σ (by omega) (A i)
  have o : β (σ.h σ.μ) = 1 := by
    simpa [sub_eq_zero, hy.one] using tr (totalDegreeEqElim (τ := Empty) (natDegreeNeEval_2.sub (natDegreeNeEval_2.par (σ.h σ.μ)) (natDegreeNeEval_2.mono zero_le_one natDegreeNeEval_2.one)) Empty.elim)
      (le_trans (le_trans (by decide) ((Nat.le_add_left 65536 g).trans gBImpl)) (Z.trans z2Impl))
  have normEqCastGt : ∀ i : Fin (M + 1), G (α := Fin σ.s) B 1 fun _ _ _ => X i ^ (σ.t + δ) := fun i _ _ _ =>
    natDegreeNeEval_2.mono (by rw [pow_one]; omega) (natDegreeNeEval_2.pow _ (natDegreeNeEval_2.var i))
  exact ⟨o, vanishingIdealEqIdeal, mt (toSubmoduleInProof_2 (up (existsArithmeticAbelianHeights _))).1 hy.del, fun j => (ddImpl (up (intermediateFieldGt (addGt_88 (A _)) (mul (addGt_88 (A _)) (existsArithmeticAbelianHeights _))))).2 (hy.isTranscendenceBasisEqTrdeg j),
    (toSubmoduleInProof_2 (up (accCard (addGt_86 σ (by omega) H) Φ))).2 hy.on, fun i => (toSubmoduleInProof_2 (up (accCard (intermediateFieldGt (mul (π i) (existsArithmeticAbelianHeights _)) (mul (π _) (existsArithmeticAbelianHeights i))) Φ))).2 (hy.eq i),
    mt (toSubmoduleInProof_2 (up (accCard (mul (existsArithmeticAbelianHeights _) (π _)) Φ))).1 hy.off, fun i => (toSubmoduleInProof_2 (up (intermediateFieldGt (normEqCastGt i) (mprInProof (by omega) fun l =>
      mul (isHomogeneousIdentity (sz σ.t M (by omega) (by omega)) (σ.c i l)) (Φ l))))).2 (hy.submoduleFgSpanIffFgSpanFinset i)⟩

end SmallPointsDescentNumberField.hMap_17

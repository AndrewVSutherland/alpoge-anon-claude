import P.ArithmeticMiyaokaYau.BranchFrames.ParFrame
import P.ArithmeticMiyaokaYau.BranchFrames.AuxNatCast

noncomputable section

namespace Arithmetic.EffectiveFormImpl.DefsEquivFunOnFiniteSymmApplyApplyTheory

open Module FunctionFieldCurves IntermediateField DynamicalSetting Parshin Parshin.DataImpl Parshin.UnivFilterCondition MvPolynomial
open scoped Classical

abbrev Box (n : ℕ) : Type := Fin (n + 1) × Fin (n + 1)

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem injectiveBox : Function.Injective (box (n := n)) := fun s t h => by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  simp only [box, Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

def starRingEndEqPadicAlgCl (a : Box n → k) : MvPolynomial (Fin 2) k := ∑ t, monomial (box t) (a t)

theorem minpolyEqAeval_2 (a : Box n → k) (t : Box n) : (starRingEndEqPadicAlgCl a).coeff (box t) = a t := by
  simp [starRingEndEqPadicAlgCl, coeff_monomial, injectiveBox.eq_iff]

theorem aevalEqSum_6 (a : Box n → k) (z : Fin 2 → K) :
    aeval z (starRingEndEqPadicAlgCl a) = ∑ t, a t • (z 0 ^ (t.1 : ℕ) * z 1 ^ (t.2 : ℕ)) := by
  simp [starRingEndEqPadicAlgCl, aeval_monomial, Finsupp.prod_fintype, box, Algebra.smul_def]

theorem valueNeZero_61 {a : Box n → k} (h : a ≠ 0) : starRingEndEqPadicAlgCl a ≠ 0 := fun e =>
  h (funext fun t => by rw [← minpolyEqAeval_2 a t, e]; rfl)

theorem cardIdentity {z : Fin 2 → K} {G : MvPolynomial (Fin 2) k} (h : SmoothCurve.CoeffConditionCondition n z G) :
    ModelInProof (fun t : Box n => G.coeff (box t)) z := by
  have e : starRingEndEqPadicAlgCl (fun t : Box n => G.coeff (box t)) = G := by
    ext m
    by_cases hm : ∃ t : Box n, box t = m
    · obtain ⟨t, rfl⟩ := hm
      exact minpolyEqAeval_2 _ t
    · have : G.coeff m = 0 := by
        by_contra h0
        have le (i) : m i ≤ n :=
          ((monomial_le_degreeOf i (mem_support_iff.2 h0)).trans (degreeOf_le_totalDegree _ _)).trans h.2.2.2
        exact hm (boxEqM m (le 0) (le 1))
      rw [this, starRingEndEqPadicAlgCl, coeff_sum]
      exact Finset.sum_eq_zero fun t _ => by rw [coeff_monomial, ite_eq_right fun e => hm ⟨t, e⟩]
  refine ⟨fun h0 => h.2.1 ?_, by rw [← aevalEqSum_6, e]; exact h.2.2.1⟩
  rw [← e, h0]
  simp [starRingEndEqPadicAlgCl]

def ArithmeticCondition_54 (X : Frame k K) {s M : ℕ} (b : Fin s → k) (L : ℕ) (ξ : Fin M → k) (Q : Fin M → PlaceImpl k K) : Prop :=
  Set.range Q = normLePow X b L ∧ ∀ j, ξ j = (Q j).val X.x

end

theorem valuationIdentity_6 {α β : Type} {T : Set β} (hT : T.Countable) {r : α → β → Prop} (h : ∀ b, {a | r a b}.Countable)
    (hr : ∀ a b, r a b → b ∈ T) : {a | ∃ b, r a b}.Countable :=
  (hT.biUnion fun b _ => h b).mono fun a ⟨b, hb⟩ => Set.mem_biUnion (hr a b hb) hb

theorem cardLeN_3 {α : Type} (G : Set α) (M : ℕ) : {Q : Fin M → α | Set.range Q = G}.Countable := by
  by_cases h : G.Finite
  · refine (Set.Finite.pi' fun _ : Fin M => h).countable.mono ?_
    rintro Q rfl j
    exact ⟨j, rfl⟩
  · exact Set.countable_empty.mono fun Q hQ => h (by rw [← show Set.range Q = G from hQ]; exact Set.finite_range Q)

variable {Γ Γ' : EtaleCoordinates}

theorem intermediateFieldGt {W W' : Γ.P → Type} {y} (h : ComapDistinctCondition Γ W y) (e : ∀ π, W' π → W π) :
    ComapDistinctCondition Γ W' fun π x j => y π x (e π j) := ComapDistinctCondition.intro fun _ ρ j => h.denumerableIdentity ρ fun π => e _ (j π)

theorem pull {C X s b} (h : EtaleCoordinatesFrameCurParData Γ C X s b) (ρ : Hom Γ' Γ) : EtaleCoordinatesFrameCurParData Γ' (ρ.expMemC C)
    (fun π x => X (ρ.par π) (ρ.pt x)) (fun π => s (ρ.par π)) fun π x => b (ρ.par π) (ρ.pt x) :=
  ⟨h.cur.pull ρ, h.x.pull ρ, h.card.comp ρ.powDvdIdeal, h.pts.pull ρ⟩

theorem boxGt_4 {P : Type} [CardNatAbsCondition P] {n : P → ℕ} (h : lamInProof n) : FormsNcardCondition fun π => Box (n π) :=
  (FormsNcardCondition.fin (h.add (.const 1))).inlMemInr (FormsNcardCondition.fin (h.add (.const 1)))

variable (minAnalyticAt : roleInProof)
include minAnalyticAt

theorem submoduleGt_42 (wl : SubCondition_3) {C X s b} {L M : Γ.P → ℕ} {ξ Q} (h : EtaleCoordinatesFrameCurParData Γ C X s b) (hL : lamInProof L) (hM : lamInProof M)
    (hξ : ComapDistinctCondition Γ (fun π => Fin (M π)) ξ) (hQ : ComapDistinctCondition_3 Γ C (fun π => Fin (M π)) Q) :
    submoduleInProof_43 Γ fun π x => ArithmeticCondition_54 (X π x) (b π x) (L π) (ξ π x) (Q π x) :=
  minAnalyticAt.defs.and (wl.normLePow h hL hM hQ) (minAnalyticAt.defs.encodeInProof (R := fun π x j => ξ π x j = (Q π x j).val (X π x).x) (.fin hM)
    fun _ ρ j => minAnalyticAt.matrixGtCoeff.eq (hξ.denumerableIdentity ρ j) (minAnalyticAt.pl.val (h.cur.pull ρ) (hQ.denumerableIdentity ρ j) (h.x.pull ρ)))

theorem submoduleIdentity_90 {C} {I J : Γ.P → Type} {A Q f} (h : submonoidEnd Γ C) (hI : FormsNcardCondition I) (hJImpl : FormsNcardCondition J)
    (hA : ComapDistinctCondition Γ (fun π => I π × J π) A) (hQ : ComapDistinctCondition_3 Γ C J Q) (hf : ComapDistinctCondition_2 Γ C I f) :
    submoduleInProof_43 Γ fun π x => ∀ t : I π × J π, A π x t = (Q π x t.2).val (f π x t.1) :=
  minAnalyticAt.defs.encodeInProof (R := fun π x (t : I π × J π) => A π x t = (Q π x t.2).val (f π x t.1)) (hI.inlMemInr hJImpl)
    fun _ ρ j => minAnalyticAt.matrixGtCoeff.eq (hA.denumerableIdentity ρ j)
      (minAnalyticAt.pl.val (h.pull ρ) (hQ.denumerableIdentity ρ fun π => (j π).2) (hf.denumerableIdentity ρ fun π => (j π).1))

theorem totalDegreeEqZero (wl : SubCondition_3) {P : Type} [CardNatAbsCondition P] {V κ : P → Type} {n : P → ℕ} (hn : lamInProof n) (a : ∀ π, κ π → V π)
    (co : ∀ π, Box (n π) → κ π) (S : ∀ π, (V π → ℂ) → FieldAlgTopParData → Prop)
    (hS : ∀ (Γ : EtaleCoordinates) (ρ : Γ.P → P) (y : ∀ π, Γ.X π → V (ρ π) → ℂ) C, lamInProof ρ → ComapDistinctCondition Γ (fun π => V (ρ π)) y →
      submonoidEnd Γ C → submoduleInProof_43 Γ fun π x => S (ρ π) (y π x) (C π x))
    (hc : ∀ π C, ValFrameCondition (a π) fun y => S π y C) :
    SubmoduleEtaleCoordinatesCondition V (fun π y => ∃ C : FieldAlgTopParData, C.TotalDegreeTopCondition (2 * n π) ∧ ModelInProof (fun t => y (a π (co π t))) C.z ∧ S π y C) ∧
      ∀ π, ValFrameCondition (a π) fun y => ∃ C : FieldAlgTopParData, C.TotalDegreeTopCondition (2 * n π) ∧ ModelInProof (fun t => y (a π (co π t))) C.z ∧ S π y C := by
  have d : EtaleCoordinatesSubmonoidEnd ((EtaleCoordinates.algebraMapIdentity P).ackBound V) fun π x C => S π x.2 C := fun Γ ρ C hC =>
    hS Γ ρ.par _ C ρ.powDvdIdeal ((minAnalyticAt.defs.var (Γ := .algebraMapIdentity P) V).pull ρ) hC
  refine ⟨minAnalyticAt.cur.ex (Γ := (EtaleCoordinates.algebraMapIdentity P).ackBound V)
    (R := fun π x C => ModelInProof (fun t => x.2 (a π (co π t))) C.z ∧ S π x.2 C) ((lamInProof.const 2).mul hn)
    fun Γ ρ C hC => minAnalyticAt.defs.and (wl.model hC (hn.comp ρ.powDvdIdeal)
      (intermediateFieldGt ((minAnalyticAt.defs.var (Γ := .algebraMapIdentity P) V).pull ρ) fun π t => a _ (co _ t))) (d Γ ρ C hC), fun π c => ?_⟩
  by_cases h0 : (fun t => c (co π t)) = 0
  · refine Set.countable_empty.mono ?_
    rintro y ⟨⟨C, -, h, -⟩, rfl⟩
    exact h.1 h0
  obtain ⟨m, T, hT⟩ := minAnalyticAt.cur.list _ (valueNeZero_61 h0)
  refine (Set.countable_iUnion fun i => hc π (T i) c).mono ?_
  rintro y ⟨⟨C, -, h, h'⟩, rfl⟩
  obtain ⟨i, hi⟩ := hT C ((aevalEqSum_6 _ _).trans h.2)
  exact Set.mem_iUnion.2 ⟨i, (hi _ _ d π (PUnit.unit, y)).1 h', rfl⟩

end Arithmetic.EffectiveFormImpl.DefsEquivFunOnFiniteSymmApplyApplyTheory

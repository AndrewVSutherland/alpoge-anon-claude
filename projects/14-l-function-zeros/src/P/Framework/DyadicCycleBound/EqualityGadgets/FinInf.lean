module

public import P.Framework.DyadicCycleBound.EqualityGadgets.Submodule
public import P.Framework.DyadicCycleBound.EqualityGadgets.OptSumUnivFive

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction.DualNumberInProof
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {D IsSymmSubCondition X Λ W : Type} [Fintype D] [Fintype IsSymmSubCondition] [Fintype X] {z : ℕ} [Fact (2 ≤ z)]

abbrev intermediateFieldInProof_6 (D IsSymmSubCondition : Type) := D × FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition

section cells
variable (cl : intermediateFieldInProof_6 D IsSymmSubCondition → Bool → Fin z → Λ) (g : TwoFamGenSymData D IsSymmSubCondition)
def ofNatCond : Fin 4 → Fin z → Λ := ![cl (toAffinePoint_6 g) false, cl (expIdentity_5 g) false, cl (toAffinePoint_6 g) true, cl (expIdentity_5 g) true]
def ofNatCond_2 (s : ℕ × ℕ) (v : Fin 4) (p : ℕ) : Λ :=
  ofNatCond cl g v (.ofNat z (p + (![s.1, s.2, s.1, s.2] v - toAffinePoint s * 4)))
def condInProof_7 (b : Bool) (p : Fin 5) (s : Bool) : Fin 4 :=
  cond s (![condSide (!b) false false, condSide (!b) true false, 2, 2, 3] p) (![0, 2, 0, 0, 1] p)
abbrev subalgebraMatrix (D IsSymmSubCondition Λ : Type) (z : ℕ) := Λ ⊕ (TwoFamGenSymData D IsSymmSubCondition × Fin 4) × Bool × Fin z
def ofRealIdentity_6 (b : Bool) (s : ℕ × ℕ) (p : Fin 5) (t : Bool) (j : Fin z) : subalgebraMatrix D IsSymmSubCondition Λ z :=
  let v := condInProof_7 b p t
  let u := cond t (.inl (ofNatCond_2 cl g s v j)) (.inr ((g, v), false, j))
  ![u, u, .inr ((g, v), true, j), .inl (ofNatCond cl g v j), .inl (ofNatCond cl g v j)] p
end cells

variable (π : D → Equiv.Perm X) (cl : intermediateFieldInProof_6 D IsSymmSubCondition → Bool → Fin z → Λ) (n : intermediateFieldInProof_6 D IsSymmSubCondition → X → ℕ)
def injectiveInjective_2 (g : TwoFamGenSymData D IsSymmSubCondition) (v : Fin 4) (o : X) : X × FrameCondition D IsSymmSubCondition := (mvPolynomialIdentity_8 π g v o, existsCastSubmatrix g v)
lemma injectiveInjectiveInjective (g : TwoFamGenSymData D IsSymmSubCondition) (v) : (injectiveInjective_2 π g v).Injective := by
  exact fun x y h => (mvPolynomialIdentity_8 π g v).injective (congrArg Prod.fst h)
def injectiveInjective (o : X) (g : TwoFamGenSymData D IsSymmSubCondition) : ℕ × ℕ := (n (toAffinePoint_6 g) o, n (expIdentity_5 g) o)
def sumMemSubmodule_2 (a : X × FrameCondition D IsSymmSubCondition → Λ → W) : Prop :=
  (∀ (k : isLeftIsRight D IsSymmSubCondition) o (j : Fin z), j < n k o →
    a (o, k.1.2.1) (cl k false j) = a (π k.1.1 o, k.1.2.2) (cl k true j)) ∧
  ∀ g o, (∀ j : Fin z, j < n (toAffinePoint_6 g) o - toAffinePoint (injectiveInjective n o g) * 4 →
      a (injectiveInjective_2 π g 0 o) (ofNatCond cl g 0 j) = a (injectiveInjective_2 π g 2 o) (ofNatCond cl g 2 j)) ∧
    ∀ j : Fin z, j < n (expIdentity_5 g) o - toAffinePoint (injectiveInjective n o g) * 4 →
      a (injectiveInjective_2 π g 1 o) (ofNatCond cl g 1 j) = a (injectiveInjective_2 π g 3 o) (ofNatCond cl g 3 j)
def uniformMordellCountSharpEqRoot (a : X × FrameCondition D IsSymmSubCondition → Λ → W) (g : TwoFamGenSymData D IsSymmSubCondition) (o : X) (j : ℕ) : Fin 4 → Fin 4 → W :=
  submoduleRow (ofNatCond_2 cl g (injectiveInjective n o g)) j fun v => a (injectiveInjective_2 π g v o)

variable {π cl n}
lemma ofNatStrictBound {a m : ℕ} (h : m ≤ a) (h' : a ≤ z) (P : Fin z → Prop) : (∀ j : Fin z, j < a → P j) ↔
    (∀ j : Fin z, j < a - m → P j) ∧ ∀ p < m, P (.ofNat z (p + (a - m))) := by
  refine ⟨fun H => ⟨fun j hj => H j (by omega),
    fun p hp => H _ ((Nat.mod_le _ _).trans_lt (by omega))⟩,
    fun ⟨H1, H2⟩ j hj => if h : (j : ℕ) < a - m then H1 j h else ?_⟩
  convert H2 (j - (a - m)) (by omega)
  ext; rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
lemma iffModAddDivDsimp {c : ℕ} (hc : c ≤ z) (P : ℕ → Prop) :
    (∀ p < c * 4, P p) ↔ ∀ j : Fin z, j < c → ∀ r : Fin 4, P (r + 4 * j) := by
  refine ⟨fun H j hj r => H _ (by omega), fun H p hp => ?_⟩
  have := H ⟨p / 4, by omega⟩ (show p / 4 < c by omega) ⟨p % 4, by omega⟩
  simpa [Nat.mod_add_div] using this
lemma injectiveInjectiveBound (o : X) (g : TwoFamGenSymData D IsSymmSubCondition) :
    toAffinePoint (injectiveInjective n o g) * 4 ≤ n (toAffinePoint_6 g) o ∧ toAffinePoint (injectiveInjective n o g) * 4 ≤ n (expIdentity_5 g) o := by
  exact le_min_iff.mp (mulLeMin _)

lemma condIffInjectiveInjective (hn : ∀ k o, n k o ≤ z) (a : X × FrameCondition D IsSymmSubCondition → Λ → W) :
    (∀ k o (j : Fin z), j < n k o → a (valuationLtOne_3 π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
      a (valuationLtOne_3 π k.1 true o, cond true k.2.2 k.2.1) (cl k true j)) ↔
    sumMemSubmodule_2 π cl n a ∧ ∀ u : (TwoFamGenSymData D IsSymmSubCondition × X) × Fin z, u.2 < toAffinePoint (injectiveInjective n u.1.2 u.1.1) →
      uniformMordellCountSharpEqRoot π cl n a u.1.1 u.1.2 u.2 0 = uniformMordellCountSharpEqRoot π cl n a u.1.1 u.1.2 u.2 2 ∧
      uniformMordellCountSharpEqRoot π cl n a u.1.1 u.1.2 u.2 1 = uniformMordellCountSharpEqRoot π cl n a u.1.1 u.1.2 u.2 3 := by
  simp only [elimSubtype.surjective.forall, Sum.forall, Sum.elim_inl, Sum.elim_inr, sumMemSubmodule_2, and_assoc,
    Prod.forall (β := Fin z), Prod.forall (β := X)]
  refine and_congr Iff.rfl (forall_and.symm.trans (Iff.trans (forall_congr' fun g =>
    forall_and.symm.trans (Iff.trans (forall_congr' fun o => ?_) forall_and)) forall_and))
  obtain ⟨h0, h1⟩ := injectiveInjectiveBound (n := n) o g
  have hc : toAffinePoint (injectiveInjective n o g) ≤ z := by have := hn (toAffinePoint_6 g) o; omega
  rw [ofNatStrictBound h0 (hn _ _), ofNatStrictBound h1 (hn _ _), and_and_and_comm]
  simp only [iffModAddDivDsimp hc, funext_iff, imp_and, forall_and]
  rfl

abbrev subringMvPolynomial_2 (D IsSymmSubCondition Λ : Type) (z : ℕ) := (FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition) × subalgebraMatrix D IsSymmSubCondition Λ z
variable (cl) in
def condInl (m : isLeftIsRight D IsSymmSubCondition → ℕ) (b b' : Bool) (k : isLeftIsRight D IsSymmSubCondition) (p : Fin 5) : Bd z (subringMvPolynomial_2 D IsSymmSubCondition Λ z) :=
  (if p = 0 then m (equivPermInvolutive b b' k) else 0, (false, true), fun t j =>
    (cond t (equivPerm b' k.1.2.2, k.1.2.2) (equivPerm b k.1.2.1, k.1.2.1), .inl (cl (equivPermInvolutive b b' k) t j)))
variable (cl) in
def condInProof_4 (μ : TwoFamGenSymData D IsSymmSubCondition → submoduleInProof_69) (b : Bool) (g : TwoFamGenSymData D IsSymmSubCondition) (p : Fin 5) : Bd z (subringMvPolynomial_2 D IsSymmSubCondition Λ z) :=
  (valuationLtOne_5 b (μ (numMemSpan b p g)) p, sd b p, fun t j =>
    ((existsCastSubmatrix (numMemSpan b p g) (condInProof_7 b p t), equivPerm b (existsCastSubmatrix (numMemSpan b p g) (condInProof_7 b p t))),
      ofRealIdentity_6 cl (numMemSpan b p g) b (μ (numMemSpan b p g)).1 p t j))
variable (π cl n) in
def valuationLePow (μ : X → TwoFamGenSymData D IsSymmSubCondition → submoduleInProof_69) (op : X → Bool) (q : isLeftIsRight D IsSymmSubCondition ⊕ TwoFamGenSymData D IsSymmSubCondition) (p : Fin 5) (o : X) :
    Bd z (subringMvPolynomial_2 D IsSymmSubCondition Λ z) :=
  q.elim (fun k => condInl cl (n · o) (op o) (op (π k.1.1 o)) k p) fun g => condInProof_4 cl (μ o) (op o) g p
variable (π) in
def subalgebraMatrixInl (b : Bool) (x : X × FrameCondition D IsSymmSubCondition) : X × FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition :=
  (degreeEqValuation π (equivPerm b x.2) x.1, x.2, equivPerm b x.2)
variable (π cl n) in
def InlInjectiveInjectiveCondition (μ : X → TwoFamGenSymData D IsSymmSubCondition → submoduleInProof_69) (op : X → Bool) (a : X × FrameCondition D IsSymmSubCondition → subalgebraMatrix D IsSymmSubCondition Λ z → W) : Prop :=
  sumMemSubmodule_2 π cl n (fun x l => a x (.inl l)) ∧
    ∀ g o, CondSideRowCondition (!op o) (toAffinePoint (μ o g).1) ((μ o g).2 !op o) (ofNatCond_2 cl g (μ o g).1)
    fun v l => a (injectiveInjective_2 π g v o) (l.map id ((g, v), ·))

variable {μ : X → TwoFamGenSymData D IsSymmSubCondition → submoduleInProof_69} {op : X → Bool}
lemma iffAndAssocAndCongr (hμ : ∀ o g, (μ o g).1 = injectiveInjective n o g) (a : X → subringMvPolynomial_2 D IsSymmSubCondition Λ z → W) :
    (∀ q o p (j : Fin z), j < (valuationLePow π cl n μ op q p o).1 →
      a (sumLeIsNonarchimedean π q (valuationLePow π cl n μ op q p o).2.1.1 o) ((valuationLePow π cl n μ op q p o).2.2 false j) =
        a (sumLeIsNonarchimedean π q (valuationLePow π cl n μ op q p o).2.1.2 o) ((valuationLePow π cl n μ op q p o).2.2 true j)) ↔
    InlInjectiveInjectiveCondition π cl n μ op fun x l => a (subalgebraMatrixInl π (op x.1) x).1 ((subalgebraMatrixInl π (op x.1) x).2, l) := by
  rw [Sum.forall, InlInjectiveInjectiveCondition, sumMemSubmodule_2, and_assoc]
  refine and_congr ?_ ?_
  · refine forall_swap.trans (Iff.trans (forall_congr' fun o => ?_) forall_swap)
    refine Iff.trans ?_ (involutiveGt (op o) fun d => op (π d o)).surjective.forall.symm
    simp [Fin.forall_fin_succ, equivPermInvolutive, sumLeIsNonarchimedean, valuationLePow, condInl, subalgebraMatrixInl]
  · refine Iff.trans ?_ ((forall_congr' fun g => forall_and).trans forall_and)
    refine forall_swap.trans (Iff.trans (forall_congr' fun o => ?_) forall_swap)
    rw [forall_swap, forall_congr' fun p => (involutiveInProof_2 (op o) p).surjective.forall, forall_swap]
    refine forall_congr' fun g => ?_
    simp only [valuationLePow, condInProof_4, Sum.elim_inr, involutiveInProof_2 _ _ g, CondSideRowCondition]
    cases hb : op o <;>
      simp [hb, hμ, Fin.forall_fin_succ, numMemSpan, sd, condInProof_7, existsCastSubmatrix, mvPolynomialIdentity_8, sumLeIsNonarchimedean, degreeEqValuation, toAffinePoint_6, expIdentity_5, ofRealIdentity_6, condSide, valuationLtOne_5, subalgebraMatrixInl,
        injectiveInjective_2, injectiveInjective] <;> simp [equivPerm] <;> tauto

lemma sumIdentity_117 {M : Type} [AddCommMonoid M] (f : intermediateFieldInProof_6 D IsSymmSubCondition → M) :
    ∑ k, f k = ∑ k : isLeftIsRight D IsSymmSubCondition, f k + (∑ g, f (toAffinePoint_6 g) + ∑ g, f (expIdentity_5 g)) := by
  simp [← elimSubtype.sum_comp f]

lemma expBound_10 {K : ℕ} (hμ : ∀ o g, (μ o g).1 = injectiveInjective n o g)
    (hr : ∀ o g row, (μ o g).2 row ≤ 8 * toAffinePoint (μ o g).1)
    (hn : ∀ k o, n k o ≤ K) (q p o) : (valuationLePow π cl n μ op q p o).1 ≤ 2 * K := by
  rcases q with k | g
  · simp only [valuationLePow, Sum.elim_inl, condInl]
    split_ifs
    exacts [(hn _ o).trans (by omega), Nat.zero_le _]
  · simp only [valuationLePow, Sum.elim_inr, condInProof_4]
    generalize numMemSpan (op o) p g = g'
    have h1 := hr o g' (!op o); have h2 := mulLeMin (μ o g').1
    have := hn (toAffinePoint_6 g') o; have := hn (expIdentity_5 g') o
    fin_cases p <;> simp [valuationLtOne_5, hμ, injectiveInjective] at h1 h2 ⊢ <;> omega

lemma boundedDegreeMembership_4 (hμ : ∀ o g, (μ o g).1 = injectiveInjective n o g)
    (hr : ∀ o g row, (μ o g).2 row ≤ 8 * toAffinePoint (μ o g).1) :
    ∑ q, ∑ o, ∑ p, (valuationLePow π cl n μ op q p o).1 ≤ 3 * ∑ k, ∑ o, n k o := by
  rw [sum_comm, sum_comm (f := n), mul_sum]
  refine sum_le_sum fun o _ => ?_
  have := sum_le_sum fun g (_ : g ∈ univ) =>
    show ∑ p, valuationLtOne_5 (op o) (μ o g) p ≤ 3 * (n (toAffinePoint_6 g) o + n (expIdentity_5 g) o) by
      have h1 := hr o g (!op o); have h2 := mulLeMin (μ o g).1
      simp [Fin.sum_univ_five, valuationLtOne_5, hμ, injectiveInjective] at h1 h2 ⊢; omega
  rw [sum_comm, ← sum_congr rfl fun p _ =>
    (involutiveInProof_2 (op o) p).bijective.sum_comp _, sum_comm,
    ← mul_sum, sum_add_distrib] at this
  rw [Fintype.sum_sum_type, sumIdentity_117,
    ← (involutiveGt (op o) fun d => op (π d o)).bijective.sum_comp fun k : isLeftIsRight D IsSymmSubCondition => n k o]
  simp [valuationLePow, condInl, condInProof_4]; omega

abbrev finInf (q : isLeftIsRight D IsSymmSubCondition ⊕ TwoFamGenSymData D IsSymmSubCondition) : ℕ := q.elim (fun _ => 640) fun _ => 1279

lemma finInfEqDim (o : X) : ∑ q, (∑ p, ((valuationLePow π cl n μ op q p o).valuationInProof_2 : ℝ)) ^ 2 / finInf q =
    (∑ k : isLeftIsRight D IsSymmSubCondition, (n k o : ℝ) ^ 2) / 640 + dimInProof (μ o) (op o) / 1279 := by
  rw [Fintype.sum_sum_type, dimInProof, sum_div, sum_div]
  congr 1
  simp [valuationLePow, condInl, Bd.valuationInProof_2]
  exact (involutiveGt (op o) fun d => op (π d o)).bijective.sum_comp
    fun k : isLeftIsRight D IsSymmSubCondition => (n k o : ℝ) ^ 2 / 640

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction.DualNumberInProof

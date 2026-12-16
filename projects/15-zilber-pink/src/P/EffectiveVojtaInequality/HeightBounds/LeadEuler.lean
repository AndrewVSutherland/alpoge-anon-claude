module
public import P.EffectiveVojtaInequality.HeightBounds.DualConditionCondition
public import P.EffectiveVojtaInequality.HeightBounds.ArithmeticValuation
public import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg
public import P.EffectiveVojtaInequality.HeightBounds.MvPolynomialInductionOn

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.HeightBounds
open IsWeightedHomogeneousLogHeightTheory NumberField Height MvPolynomial Module Arithmetic.V.EffectiveForm Arithmetic.V.valuationInProof System
open Fintype (card)

namespace SystemLeadCondition_5

variable {S : System} (lead : S.B → S.σ)

def algebraMapIdentity_9 : S.LeadInlCarrier lead ⊕ S.ν → S.σ ⊕ S.ν := Sum.map Subtype.val id

def pNeTotalDegree : S.σ ⊕ S.ν → MvPolynomial (S.LeadInlCarrier lead ⊕ S.ν) ℤ
  | .inl s => if h : lead (S.β (.inl s)) ≠ s then X (.inl ⟨s, h⟩) else 1
  | .inr j => X (.inr j)

theorem pderivEqLead (m : S.LeadInlCarrier lead ⊕ S.ν) (o : S.σ ⊕ S.ν) :
    pderiv m (pNeTotalDegree lead o) = if o = algebraMapIdentity_9 lead m then 1 else 0 := by
  rcases o with s | j
  · by_cases h : lead (S.β (.inl s)) ≠ s
    · simp only [pNeTotalDegree, dite_eq_left_of_eq_true (eq_true h), pderiv_X, Pi.single_apply]
      rcases m with t | j <;> simp [algebraMapIdentity_9, eq_comm, Subtype.ext_iff]
    · simp only [pNeTotalDegree, dite_eq_right_of_eq_false (eq_false h), pderiv_one]
      rcases m with t | j
      · have : s ≠ t.1 := fun e => t.2 (e ▸ not_not.mp h)
        simp [algebraMapIdentity_9, this]
      · simp [algebraMapIdentity_9]
  · simp only [pNeTotalDegree, pderiv_X, Pi.single_apply]
    rcases m with t | j' <;> simp [algebraMapIdentity_9, eq_comm]

variable {lead}

theorem aevalIdentity_70 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.InlLeadCondition lead x) (o : S.σ ⊕ S.ν) :
    aeval (x ∘ algebraMapIdentity_9 lead) (pNeTotalDegree lead o) = x o := by
  rcases o with s | j
  · by_cases h : lead (S.β (.inl s)) ≠ s
    · simp [pNeTotalDegree, h, algebraMapIdentity_9]
    · have h1 := hn.2 s
      rw [not_not.mp h] at h1
      simp [pNeTotalDegree, h, h1]
  · simp [pNeTotalDegree, algebraMapIdentity_9]

theorem aevalIdentity_300 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.InlLeadCondition lead x)
    (P : MvPolynomial (S.σ ⊕ S.ν) ℤ) : aeval (x ∘ algebraMapIdentity_9 lead) (aeval (pNeTotalDegree lead) P) = aeval x P := by
  rw [← AlgHom.comp_apply, comp_aeval]
  rw [show (fun o => aeval (x ∘ algebraMapIdentity_9 lead) (pNeTotalDegree lead o)) = x from funext (aevalIdentity_70 hn)]

theorem aevalIdentity_376 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.InlLeadCondition lead x)
    (P : MvPolynomial (S.σ ⊕ S.ν) ℤ) (m : S.LeadInlCarrier lead ⊕ S.ν) :
    aeval (x ∘ algebraMapIdentity_9 lead) (pderiv m (aeval (pNeTotalDegree lead) P)) = aeval x (pderiv (algebraMapIdentity_9 lead m) P) := by
  have h : pderiv m (aeval (pNeTotalDegree lead) P) =
      ∑ o, aeval (pNeTotalDegree lead) (pderiv o P) * pderiv m (pNeTotalDegree lead o) := by
    convert Arithmetic.WittVectorMethod.NumberFieldSide.mvPolynomialInductionOn_4 _ _ (pderiv m) (pNeTotalDegree lead) P <;> congr
  rw [h]
  simp only [pderivEqLead, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (algebraMapIdentity_9 lead m)]
  simp only [Finset.mem_univ, ↓reduceIte]
  exact aevalIdentity_300 hn _

theorem inlEqZero_2 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.OrderReductionHypotheses x v)
    (s : S.LeadInlCarrier lead) {t : S.σ} (ht : lead (S.β (.inl t)) = t) : v s.1 (.inl t) = 0 := by
  rw [hyp.2.2.1 s.1 t, ite_eq_right_iff]
  rintro rfl
  exact absurd ht s.2

variable (lead) in
theorem leadEqSum {M : Type} [AddCommMonoid M] (f : S.σ ⊕ S.ν → M)
    (hf : ∀ t, lead (S.β (.inl t)) = t → f (.inl t) = 0) : ∑ m, f (algebraMapIdentity_9 lead m) = ∑ o, f o := by
  simp only [Fintype.sum_sum_type, algebraMapIdentity_9, Sum.map_inl, Sum.map_inr, id]
  congr 1
  have h := Fintype.sum_subtype_add_sum_subtype (fun t => lead (S.β (.inl t)) ≠ t) (fun t => f (.inl t))
  rw [Finset.sum_eq_zero (s := Finset.univ)
    (fun (t : {t // ¬lead (S.β (.inl t)) ≠ t}) _ => hf t.1 (not_not.mp t.2)), add_zero] at h
  exact h

theorem leadIdentity_9 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.OrderReductionHypotheses x v)
    (s : S.LeadInlCarrier lead) (o : S.σ ⊕ S.ν) :
    ∑ m, v s.1 (algebraMapIdentity_9 lead m) * aeval (x ∘ algebraMapIdentity_9 lead) (pderiv m (pNeTotalDegree lead o)) = v s.1 o := by
  simp only [pderivEqLead, apply_ite (aeval _), map_one, map_zero, mul_ite, mul_one, mul_zero]
  rw [leadEqSum lead (fun o' => if o = o' then v s.1 o' else 0) fun t ht => by
    split_ifs <;> simp [inlEqZero_2 hyp s ht]]
  simp

variable (lead) in
def leadMvPolynomial (i : S.ν) : MvPolynomial (S.LeadInlCarrier lead ⊕ S.ν) ℤ := aeval (pNeTotalDegree lead) (S.ρ i)

theorem tangentGtLead {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.OrderReductionHypotheses x v)
    (hn : S.InlLeadCondition lead x) :
    TangentImpl (leadMvPolynomial lead) (x ∘ algebraMapIdentity_9 lead) fun s m => v s.1 (algebraMapIdentity_9 lead m) := by
  refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
  · rw [leadMvPolynomial, aevalIdentity_300 hn]
    exact hyp.1 i
  · have h : (Matrix.of fun i j => aeval (x ∘ algebraMapIdentity_9 lead) (pderiv (.inr j) (leadMvPolynomial lead i))) =
        Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i)) := by
      ext i j
      simp only [Matrix.of_apply, leadMvPolynomial, aevalIdentity_376 hn]
      rfl
    rw [h]
    exact hyp.2.1
  · simp only [algebraMapIdentity_9, Sum.map_inl]
    rw [hyp.2.2.1]
    simp [Subtype.ext_iff]
  · simp only [leadMvPolynomial, aevalIdentity_376 hn]
    rw [leadEqSum lead (fun o => v s.1 o * aeval x (pderiv o (S.ρ i))) fun t ht => by
      simp [inlEqZero_2 hyp s ht]]
    exact hyp.2.2.2 s.1 i

variable (S) in
abbrev LeadCarrier : Type := (S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3

def leadInProof_2 {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (k : LeadCarrier S) : F :=
  x k.1 / x k.2.1 + ((k.2.2 : ℕ) : F)

variable (lead) in
open Classical in
def mvPolynomialLead {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (k : LeadCarrier S) : MvPolynomial (S.LeadInlCarrier lead ⊕ S.ν) ℤ :=
  if x k.2.1 = 0 then C ((k.2.2 : ℕ) : ℤ) else pNeTotalDegree lead k.1 + C ((k.2.2 : ℕ) : ℤ) * pNeTotalDegree lead k.2.1

variable (lead) in
open Classical in
def mvPolynomialLead_2 {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (k : LeadCarrier S) : MvPolynomial (S.LeadInlCarrier lead ⊕ S.ν) ℤ :=
  if x k.2.1 = 0 then 1 else pNeTotalDegree lead k.2.1

def leadInProof {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (s : S.LeadInlCarrier lead)
    (k : LeadCarrier S) : F :=
  (v s.1 k.1 * x k.2.1 - x k.1 * v s.1 k.2.1) / x k.2.1 ^ 2

theorem aevalDistinct_9 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.InlLeadCondition lead x) (k : LeadCarrier S) :
    aeval (x ∘ algebraMapIdentity_9 lead) (mvPolynomialLead_2 lead x k) ≠ 0 ∧
      aeval (x ∘ algebraMapIdentity_9 lead) (mvPolynomialLead_2 lead x k) * leadInProof_2 x k = aeval (x ∘ algebraMapIdentity_9 lead) (mvPolynomialLead lead x k) := by
  by_cases h : x k.2.1 = 0
  · simp [mvPolynomialLead_2, mvPolynomialLead, leadInProof_2, h]
  · simp only [mvPolynomialLead_2, mvPolynomialLead, leadInProof_2, h, ↓reduceIte, map_add, map_mul, aeval_C, aevalIdentity_70 hn]
    refine ⟨h, ?_⟩
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast]
    field_simp

theorem aevalEqLead {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.OrderReductionHypotheses x v)
    (hn : S.InlLeadCondition lead x) (s : S.LeadInlCarrier lead) (k : LeadCarrier S) :
    aeval (x ∘ algebraMapIdentity_9 lead) (mvPolynomialLead_2 lead x k) * leadInProof x v s k =
      ∑ m, v s.1 (algebraMapIdentity_9 lead m) * (aeval (x ∘ algebraMapIdentity_9 lead) (pderiv m (mvPolynomialLead lead x k)) -
        aeval (x ∘ algebraMapIdentity_9 lead) (pderiv m (mvPolynomialLead_2 lead x k)) * leadInProof_2 x k) := by
  by_cases h : x k.2.1 = 0
  · simp [mvPolynomialLead_2, mvPolynomialLead, leadInProof, h]
  · have hA := leadIdentity_9 hyp s k.1
    have hB := leadIdentity_9 hyp s k.2.1
    simp only [mvPolynomialLead_2, mvPolynomialLead, h, ↓reduceIte, map_add, Derivation.leibniz, pderiv_C, smul_eq_mul, map_mul, aeval_C, aevalIdentity_70 hn]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have e2 : ∑ m, v s.1 (algebraMapIdentity_9 lead m) * (((k.2.2 : ℕ) : F) *
        aeval (x ∘ algebraMapIdentity_9 lead) (pderiv m (pNeTotalDegree lead k.2.1))) = ((k.2.2 : ℕ) : F) * v s.1 k.2.1 := by
      rw [← hB, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have e3Impl : ∑ m, v s.1 (algebraMapIdentity_9 lead m) * (aeval (x ∘ algebraMapIdentity_9 lead) (pderiv m (pNeTotalDegree lead k.2.1)) *
        leadInProof_2 x k) = v s.1 k.2.1 * leadInProof_2 x k := by
      rw [← hB, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [map_zero, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hA, e2, e3Impl]
    simp only [leadInProof, leadInProof_2]
    field_simp
    ring

variable (lead) in
def inlInProof_29 (k : S.Frame) (t : S.LeadInlCarrier lead) : LeadCarrier S := (k.2.1 t, k.1 (S.β (.inl t.1)), k.2.2 t)

theorem injectiveLead : Function.Injective (algebraMapIdentity_9 lead) :=
  Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩

theorem boundedDegree {ι : Type} {a b : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded a P) (hab : a ≤ b) :
    Bounded b P :=
  (Arithmetic.WittVectorMethod.NumberFieldSide.powLePowRightTotalDegreeNeg ι 2 a b P 0 le_rfl).1 h hab

theorem boundedDegreeMvPolynomial_4 {ι : Type} {c : ℤ} (hc : c.natAbs ≤ 2) : Bounded 1 (C c : MvPolynomial ι ℤ) := by
  refine ⟨(totalDegree_C c).trans_le (Nat.zero_le 1), ?_⟩
  change Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeff (monomial 0 c) ≤ 2 ^ 1
  rw [Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeffLeNatAbs]
  omega

theorem boundedDegreeMvPolynomial {ι : Type} (i : ι) : Bounded 1 (X i : MvPolynomial ι ℤ) := by
  refine ⟨by simp, ?_⟩
  change Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeff (monomial _ 1) ≤ 2 ^ 1
  rw [Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeffLeNatAbs]
  omega

variable (lead) in
theorem boundedDegreeLead (o : S.σ ⊕ S.ν) : Bounded 1 (pNeTotalDegree lead o) := by
  rcases o with s | j
  · by_cases h : lead (S.β (.inl s)) ≠ s
    · simp only [pNeTotalDegree, dite_eq_left_of_eq_true (eq_true h)]
      exact boundedDegreeMvPolynomial _
    · simp only [pNeTotalDegree, dite_eq_right_of_eq_false (eq_false h)]
      exact boundedDegreeMvPolynomial_4 (c := 1) (by norm_num)
  · exact boundedDegreeMvPolynomial _

theorem boundedDegree_22 {ι B : Type} [Fintype ι] [DecidableEq B] {β : ι → B} {n : ℕ} {P : MvPolynomial ι ℤ}
    (hP : IsWeightedHomogeneousLogHeightTheory.MatrixDerivationCondition β n P) (hι : card ι ≤ n) : Bounded ((n + 1) ^ 2) P := by
  classical
  refine ⟨hP.2.1.trans (by nlinarith), ?_⟩
  have hle : ∀ m ∈ P.support, ∀ i, m i ≤ n := fun m hm i =>
    (Arithmetic.WittVectorMethod.NumberFieldSide.sumBound_20 m i).trans ((le_totalDegree hm).trans hP.2.1)
  have hcard : P.support.card ≤ (n + 1) ^ n := by
    calc P.support.card ≤ (Finset.univ : Finset (ι → Fin (n + 1))).card := by
          refine Finset.card_le_card_of_injOn (fun a i => ⟨min (a i) n, by omega⟩) ?_ ?_
          · intro a _
            exact Finset.mem_univ _
          · intro a ha b hb hab
            ext i
            have h := congrFun hab i
            simp only [Fin.mk.injEq] at h
            rwa [min_eq_left (hle a ha i), min_eq_left (hle b hb i)] at h
      _ = (n + 1) ^ card ι := by simp
      _ ≤ (n + 1) ^ n := Nat.pow_le_pow_right (by omega) hι
  calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ ∑ _a ∈ P.support, n := Finset.sum_le_sum fun a _ => hP.2.2 a
    _ = P.support.card * n := by simp
    _ ≤ (n + 1) ^ n * (n + 1) := Nat.mul_le_mul hcard (by omega)
    _ = (n + 1) ^ (n + 1) := (pow_succ _ _).symm
    _ ≤ (2 ^ (n + 1)) ^ (n + 1) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ ((n + 1) ^ 2) := by rw [← pow_mul, sq]

theorem logHeightLeSum {F : Type} [Field F] [NumberField F] (euler : SystemOrderReductionHypotheses) (hl : S.InlLeadCondition_2 lead)
    {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.OrderReductionHypotheses x v) (hn : S.InlLeadCondition lead x)
    (o : S.σ ⊕ S.ν) : logHeight₁ (x o) ≤ ∑ b, logHeightInProof S.β x b := by
  rw [logHeight₁_eq_logHeight, logHeight_swap]
  refine arithmeticValuation (S.σ ⊕ S.ν) S.B F S.β x 1 ![1, x o] rfl ?_ ?_
  · intro j
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr ⟨o, rfl⟩
  · intro l hxl
    by_cases hs : ∃ s, S.β (.inl s) = S.β l
    · obtain ⟨s, hs⟩ := hs
      exact ⟨.inl (lead (S.β (.inl s))), (hl s).trans hs, hn.2 s⟩
    · push Not at hs
      exact absurd (euler S F x v hyp l hs) hxl

theorem mulLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

theorem addLeMul_2 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b + b ≤ G b ∧ b * b ≤ G b := by
  have h : (b + 2) ^ 2 ≤ G b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)
  constructor <;> nlinarith

theorem powBoundInProof_225 (m : ℕ) : 4 * (m + 1) ^ 2 ≤ (m + 2) ^ (m + 2) := by
  rcases m with _ | _ | m
  · norm_num
  · norm_num
  · have h : (m + 4) ^ 4 ≤ (m + 4) ^ (m + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 4 * (m + 3) ^ 2 ≤ (m + 4) ^ 4 := by
      have a : 4 ^ 2 ≤ (m + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have b : (m + 3) ^ 2 ≤ (m + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have e : (m + 4) ^ 4 = (m + 4) ^ 2 * (m + 4) ^ 2 := by ring
      rw [e]
      calc 4 * (m + 3) ^ 2 ≤ 4 ^ 2 * (m + 4) ^ 2 := Nat.mul_le_mul (by norm_num) b
        _ ≤ (m + 4) ^ 2 * (m + 4) ^ 2 := Nat.mul_le_mul_right _ a
    simpa [add_assoc] using h2.trans h

theorem leTransIterateAddApplyLe {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) : G (G (G b)) ≤ G' b := by
  refine le_trans ?_ (hG.2 b)
  rw [show 99 = 96 + 3 from rfl, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (mulLePow_3 hG.1) 96 (G^[3] b)

theorem cardLePow {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) : G (G (4 * (n + 1) ^ 2)) ≤ G' n := by
  have h : 4 * (n + 1) ^ 2 ≤ G n := (powBoundInProof_225 n).trans (hG.1.2 n)
  exact (hG.1.1 (hG.1.1 h)).trans (leTransIterateAddApplyLe hG n)

theorem logBound_5 {G G' : ℕ → ℕ} (hG : Lift G G') {N n : ℕ} (hN : N ≤ n) (d : ℕ) :
    G (4 * (n + 1) ^ 2 + d) + G N * d ≤ G' (n + d) := by
  have hm : 4 * (n + 1) ^ 2 + d ≤ G (n + d) :=
    (by nlinarith : 4 * (n + 1) ^ 2 + d ≤ 4 * (n + d + 1) ^ 2).trans
      ((powBoundInProof_225 (n + d)).trans (hG.1.2 (n + d)))
  have h1 : G (4 * (n + 1) ^ 2 + d) ≤ G (G (n + d)) := hG.1.1 hm
  have h2 : G N * d ≤ G (n + d) * G (n + d) :=
    Nat.mul_le_mul (hG.1.1 (by omega)) ((by omega : d ≤ n + d).trans (mulLePow_3 hG.1 _))
  have h3 := (addLeMul_2 hG.1 (G (n + d))).2
  have h4 := (addLeMul_2 hG.1 (G (G (n + d)))).1
  exact (Nat.add_le_add h1 (h2.trans h3)).trans (h4.trans (leTransIterateAddApplyLe hG _))

end SystemLeadCondition_5

open SystemLeadCondition_5 in
theorem eulerQuot : LiftCondition_23 := by
  intro euler G G' hG quot maximalIdealEqLog evalDistinct_2 S lead n hl hn hρ F _ _ x v hyp hnx
  classical
  have hCardIdentity_38 : card (S.LeadInlCarrier lead ⊕ S.ν) ≤ n :=
    (Fintype.card_le_of_injective _ injectiveLead).trans hn
  have hsize : card (S.LeadInlCarrier lead ⊕ S.ν) + card (LeadCarrier S) ≤ 4 * (n + 1) ^ 2 := by
    have h : card (LeadCarrier S) = card (S.σ ⊕ S.ν) * (card (S.σ ⊕ S.ν) * 3) := by
      simp [LeadCarrier, Fintype.card_prod]
    rw [h]
    have := Nat.mul_le_mul hn (Nat.mul_le_mul_right 3 hn)
    nlinarith
  have sliceInProof_18 : ∀ i, Bounded (4 * (n + 1) ^ 2) (leadMvPolynomial lead i) := fun i => by
    have h0 := boundedDegree_22 (hρ i) hn
    have h1 := (Arithmetic.WittVectorMethod.NumberFieldSide.powLePowRightTotalDegreeNeg _ 2 ((n + 1) ^ 2) 1 (S.ρ i) 0 le_rfl).2.2.2.2.2 _ (pNeTotalDegree lead) h0
      (boundedDegreeLead lead)
    exact boundedDegree h1 (by nlinarith)
  have hentry : ∀ k, Bounded (4 * (n + 1) ^ 2) (mvPolynomialLead lead x k) ∧
      Bounded (4 * (n + 1) ^ 2) (mvPolynomialLead_2 lead x k) := fun k => by
    have hc : Bounded 1 (C ((k.2.2 : ℕ) : ℤ) : MvPolynomial (S.LeadInlCarrier lead ⊕ S.ν) ℤ) := boundedDegreeMvPolynomial_4 (by omega)
    have h3 : (3 : ℕ) ≤ 4 * (n + 1) ^ 2 := by nlinarith
    by_cases h : x k.2.1 = 0
    · simp only [mvPolynomialLead, mvPolynomialLead_2, h, ↓reduceIte]
      exact ⟨boundedDegree hc (by omega), boundedDegree (boundedDegreeMvPolynomial_4 (c := 1) (by norm_num)) (by omega)⟩
    · simp only [mvPolynomialLead, mvPolynomialLead_2, h, ↓reduceIte]
      have hm := (Arithmetic.WittVectorMethod.NumberFieldSide.powLePowRightTotalDegreeNeg _ 2 1 1 _ _ le_rfl).2.2.2.1 hc (boundedDegreeLead lead k.2.1)
      have ha := (Arithmetic.WittVectorMethod.NumberFieldSide.powLePowRightTotalDegreeNeg _ 2 1 (1 + 1) _ _ le_rfl).2.2.1 (boundedDegreeLead lead k.1) hm
      exact ⟨boundedDegree ha (by omega), boundedDegree (boundedDegreeLead lead k.2.1) (by omega)⟩
  obtain ⟨a, b, ha, hb, hplImpl⟩ := maximalIdealEqLog S lead hl F x v hyp hnx
  rcases quot (4 * (n + 1) ^ 2) (S.LeadInlCarrier lead) S.ν (LeadCarrier S) (leadMvPolynomial lead) (mvPolynomialLead lead x) (mvPolynomialLead_2 lead x)
      hsize sliceInProof_18 hentry F (x ∘ algebraMapIdentity_9 lead) (fun s m => v s.1 (algebraMapIdentity_9 lead m)) (leadInProof_2 x) (leadInProof x v)
      (tangentGtLead hyp hnx) (aevalDistinct_9 hnx) (aevalEqLead hyp hnx) with hex | hfr
  · left
    have hσ : card S.σ ≤ G (4 * (n + 1) ^ 2) :=
      (Fintype.card_le_of_injective _ Sum.inl_injective).trans
        (hn.trans ((by nlinarith : n ≤ 4 * (n + 1) ^ 2).trans (mulLePow_3 hG.1 _)))
    obtain ⟨H, hH, hs, hx⟩ := evalDistinct_2 S lead _ hl hσ F x hnx hex
    exact ⟨H, hH, ⟨hs.1, hs.2.1.trans (cardLePow hG n), fun α => (hs.2.2 α).trans (cardLePow hG n)⟩, hx⟩
  · right
    have hf := hfr (fun w => inlInProof_29 lead (a w)) (fun w => inlInProof_29 lead (b w)) ha hb
    have heq : infinitePlaceMult (matrixDet_3 (leadInProof_2 x) (leadInProof x v)) (fun I s => leadInProof_2 x (I s))
        (fun w => inlInProof_29 lead (a w)) (fun w => inlInProof_29 lead (b w)) =
        infinitePlaceMult (S.matrixLead lead x v) (S.inlInProof_8 lead x) a b :=
      rfl
    rw [heq] at hf
    have hT : 0 ≤ ∑ b, logHeightInProof S.β x b := Finset.sum_nonneg fun _ _ => logHeight_nonneg _
    have hsum : ∑ l, logHeight₁ ((x ∘ algebraMapIdentity_9 lead) l) ≤ n * ∑ b, logHeightInProof S.β x b := by
      calc _ ≤ ∑ _l : S.LeadInlCarrier lead ⊕ S.ν, ∑ b, logHeightInProof S.β x b :=
            Finset.sum_le_sum fun l _ => logHeightLeSum euler hl hyp hnx _
        _ = card (S.LeadInlCarrier lead ⊕ S.ν) * ∑ b, logHeightInProof S.β x b := by simp
        _ ≤ n * ∑ b, logHeightInProof S.β x b := mul_le_mul_of_nonneg_right (by exact_mod_cast hCardIdentity_38) hT
    have hValuationIdentity : (1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1)) * (n * ∑ b, logHeightInProof S.β x b) ≤
        1 / ((n : ℝ) + 1) * ∑ b, logHeightInProof S.β x b := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h : (n : ℝ) * (n + 1) ≤ ((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1 := by
        push_cast
        nlinarith
      nlinarith
    have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
      apply Real.log_nonneg
      have h := Int.one_le_abs (discr_ne_zero F)
      exact_mod_cast h
    have hc : ((G (4 * (n + 1) ^ 2 + finrank ℚ F) : ℕ) : ℝ) + (G (card (S.σ ⊕ S.ν)) : ℝ) * finrank ℚ F ≤
        G' (n + finrank ℚ F) := by
      exact_mod_cast logBound_5 hG hn (finrank ℚ F)
    have hmono := mul_le_mul_of_nonneg_left hsum
      (by positivity : (0 : ℝ) ≤ 1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1))
    have hd : (finrank ℚ F : ℝ) ≤ finrank ℚ F * (1 + Real.log |(discr F : ℝ)|) := by
      nlinarith [(Nat.cast_nonneg (finrank ℚ F) : (0 : ℝ) ≤ finrank ℚ F)]
    have hG0Impl : (0 : ℝ) ≤ G (card (S.σ ⊕ S.ν)) := Nat.cast_nonneg _
    have hAlgebraMapLeT := mul_le_mul_of_nonneg_right hc (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    have differentiableAtInProof_33 := mul_le_mul_of_nonneg_left hd hG0Impl
    simp only [System.rhs]
    nlinarith

end Arithmetic.V.EffectiveForm.HeightBounds

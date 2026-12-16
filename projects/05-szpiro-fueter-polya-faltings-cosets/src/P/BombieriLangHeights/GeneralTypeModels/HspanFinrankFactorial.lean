module

public import P.BombieriLangHeights.GeneralTypeModels.BigDivisorial

@[expose] public section

noncomputable section

namespace Arithmetic.V.SchemeSetting.LengthLeEncodeMemZipIdxIffGetElemTheory

open MvPolynomial Encodable Arithmetic.V.EffectiveForm

section Values

variable {R : Type} [CommRing R]

lemma searchProcedureEqZero (x : ℕ → R) : SearchProcedure.val x [] = 0 := by simp [SearchProcedure.val]

lemma prodIdentity_12 (x : ℕ → R) (m : Bool × List ℕ) (p : SearchProcedure) :
    SearchProcedure.val x (m :: p) = (if m.1 then -1 else 1) * (m.2.map x).prod + SearchProcedure.val x p := by
  simp [SearchProcedure.val]

lemma searchProcedureIdentity_2 (x : ℕ → R) (p q : SearchProcedure) :
    SearchProcedure.val x (p ++ q) = SearchProcedure.val x p + SearchProcedure.val x q := by
  simp [SearchProcedure.val]

lemma aevalAevalIdentity_13 {S F : Type} [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (x : ℕ → R) (p : SearchProcedure) : f (SearchProcedure.val x p) = SearchProcedure.val (fun i => f (x i)) p := by
  induction p with
  | nil => simp [searchProcedureEqZero]
  | cons m p ih =>
    rw [prodIdentity_12, prodIdentity_12, map_add, map_mul, ih, map_list_prod, List.map_map]
    split_ifs <;> simp [Function.comp_def]

lemma labelEq {x x' : ℕ → R} {p : SearchProcedure} (h : ∀ m ∈ p, ∀ i ∈ m.2, x i = x' i) :
    SearchProcedure.val x p = SearchProcedure.val x' p := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    rw [prodIdentity_12, prodIdentity_12, List.map_congr_left (h m List.mem_cons_self),
      ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm')]

lemma aevalMvPolynomial (x : ℕ → R) (p : SearchProcedure) :
    SearchProcedure.val x p = aeval x (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) p) := by
  rw [aevalAevalIdentity_13]
  simp

lemma bGt (hL : SearchProcedureMvPolynomialCondition) (p q : SearchProcedure) :
    SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (p.intermediateFieldGt q) = SearchProcedure.val X p - SearchProcedure.val X q ∧
    SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (p.mul q) = SearchProcedure.val X p * SearchProcedure.val X q ∧
    (∀ l, SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (p.tendstoBound l) = pderiv l (SearchProcedure.val X p)) ∧
    (p.allCountP = true ↔ SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) p = 0) :=
  ⟨(hL p q).2.1, (hL p q).2.2.1, (hL p q).2.2.2.1, (hL p q).2.2.2.2.1⟩

lemma valuationBound_11 (hL : SearchProcedureMvPolynomialCondition) (x : ℕ → R) (p q : SearchProcedure) :
    SearchProcedure.val x (p.intermediateFieldGt q) = SearchProcedure.val x p - SearchProcedure.val x q := by
  rw [aevalMvPolynomial, (bGt hL p q).1, map_sub, ← aevalMvPolynomial, ← aevalMvPolynomial]

lemma algebraMapInProof_2 (hL : SearchProcedureMvPolynomialCondition) (x : ℕ → R) (p q : SearchProcedure) :
    SearchProcedure.val x (p.mul q) = SearchProcedure.val x p * SearchProcedure.val x q := by
  rw [aevalMvPolynomial, (bGt hL p q).2.1, map_mul, ← aevalMvPolynomial, ← aevalMvPolynomial]

lemma searchProcedureTendstoBound (hL : SearchProcedureMvPolynomialCondition) (x : ℕ → R) (p : SearchProcedure) (l : ℕ) :
    SearchProcedure.val x (p.tendstoBound l) = aeval x (pderiv l (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) p)) := by
  rw [aevalMvPolynomial, (bGt hL p p).2.2.1]

lemma searchProcedureEqZero_3 (hL : SearchProcedureMvPolynomialCondition) (x : ℕ → R) {p : SearchProcedure}
    (h : p.allCountP = true) : SearchProcedure.val x p = 0 := by
  rw [aevalMvPolynomial, (bGt hL p p).2.2.2.1 h, map_zero]

lemma mvPolynomialNeZero_78 (hL : SearchProcedureMvPolynomialCondition) {p : SearchProcedure} (h : p.allCountP = false) :
    SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) p ≠ 0 := fun h0 => by
  rw [← (bGt hL p p).2.2.2] at h0
  simp [h0] at h

lemma searchProcedureEqRange (hL : SearchProcedureMvPolynomialCondition) (x : ℕ → R) : ∀ p q : List SearchProcedure,
    SearchProcedure.val x (SearchProcedure.inlIdentity_2 p q) =
      ∑ l ∈ Finset.range p.length, SearchProcedure.val x (p.getD l []) * SearchProcedure.val x (q.getD l [])
  | [], q => by simp [SearchProcedure.inlIdentity_2, searchProcedureEqZero]
  | a :: p, [] => by simp [SearchProcedure.inlIdentity_2, searchProcedureEqZero]
  | a :: p, b :: q => by
    rw [show SearchProcedure.inlIdentity_2 (a :: p) (b :: q) = a.mul b ++ SearchProcedure.inlIdentity_2 p q by simp [SearchProcedure.inlIdentity_2],
      searchProcedureIdentity_2, algebraMapInProof_2 hL, searchProcedureEqRange hL x p q, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

lemma getDEqD {α : Type} (l : List α) (d : α) (k : ℕ) : l.getD k d ∈ l ∨ l.getD k d = d := by
  rcases lt_or_ge k l.length with h | h
  · exact Or.inl (List.getD_eq_getElem _ _ h ▸ List.getElem_mem h)
  · exact Or.inr (List.getD_eq_default _ _ h)

lemma searchProcedureEqZero_2 (hL : SearchProcedureMvPolynomialCondition) (x : ℕ → R) (p q : List SearchProcedure)
    (hq : ∀ b ∈ q, SearchProcedure.val x b = 0) : SearchProcedure.val x (SearchProcedure.inlIdentity_2 p q) = 0 := by
  rw [searchProcedureEqRange hL]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases getDEqD q [] l with h | h
  · rw [hq _ h, mul_zero]
  · rw [h, searchProcedureEqZero, mul_zero]

lemma searchProcedureIdentity_4 (hL : SearchProcedureMvPolynomialCondition) (x : ℕ → R) (l : List SearchProcedureCarrier_2) :
    SearchProcedure.val x (l.foldr (fun P q => P.1.mul q) [(false, [])]) =
      (l.map fun P => SearchProcedure.val x P.1).prod := by
  induction l with
  | nil => simp [SearchProcedure.val]
  | cons P l ih => rw [List.foldr_cons, algebraMapInProof_2 hL, ih, List.map_cons, List.prod_cons]

end Values

open Classical in
def mvPolynomialInProof_611 {ι : Type} (e : ι → ℕ) (i : ℕ) : MvPolynomial ι ℤ :=
  if h : ∃ t, e t = i then X h.choose else 0

lemma renameEqSearchProcedure {ι : Type} (e : ι → ℕ) (p : SearchProcedure)
    (hp : ∀ m ∈ p, ∀ i ∈ m.2, ∃ t, e t = i) :
    rename e (SearchProcedure.val (mvPolynomialInProof_611 e) p) = SearchProcedure.val X p := by
  rw [aevalAevalIdentity_13]
  exact labelEq fun m hm i hi => by
    rw [mvPolynomialInProof_611, dite_eq_left_of_eq_true (eq_true (hp m hm i hi)), rename_X,
      (hp m hm i hi).choose_spec]

lemma aevalEqSearchProcedure {ι R : Type} [CommRing R] (e : ι → ℕ) (p : SearchProcedure)
    (hp : ∀ m ∈ p, ∀ i ∈ m.2, ∃ t, e t = i) (z : ℕ → R) :
    aeval (fun t => z (e t)) (SearchProcedure.val (mvPolynomialInProof_611 e) p) = SearchProcedure.val z p := by
  rw [show (fun t => z (e t)) = z ∘ e from rfl, ← aeval_rename, renameEqSearchProcedure e p hp,
    ← aevalMvPolynomial]

section PairFilterLogUpdateCommData

variable {σ : Type}

def supportCoeff_12 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

lemma supportCoeffEqCoeff_12 {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    supportCoeff_12 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by
    rw [MvPolynomial.mem_support_iff, not_not] at ha
    simp [ha]

lemma supportCoeffBound_24 (P Q : MvPolynomial σ ℤ) :
    supportCoeff_12 (P + Q) ≤ supportCoeff_12 P + supportCoeff_12 Q := by
  classical
  rw [supportCoeffEqCoeff_12 (s := P.support ∪ Q.support) support_add,
    supportCoeffEqCoeff_12 (s := P.support ∪ Q.support) Finset.subset_union_left,
    supportCoeffEqCoeff_12 (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

lemma supportCoeffIdentity_7 (P : MvPolynomial σ ℤ) : supportCoeff_12 (-P) = supportCoeff_12 P := by
  simp [supportCoeff_12, support_neg]

lemma supportCoeffEqNatAbs_3 (d : σ →₀ ℕ) (c : ℤ) : supportCoeff_12 (monomial d c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [supportCoeff_12, hc]
  · simp [supportCoeff_12, support_monomial, hc]

lemma supportCoeffBound_20 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_12 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff_12 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeff_12]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_24 _ _).trans (by omega)

lemma supportCoeffBound_21 (P Q : MvPolynomial σ ℤ) :
    supportCoeff_12 (P * Q) ≤ supportCoeff_12 P * supportCoeff_12 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp
  rw [h]
  refine (supportCoeffBound_20 _ _).trans ?_
  calc ∑ a ∈ P.support, supportCoeff_12 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b))
      ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (supportCoeffBound_20 _ _).trans
          (by simp [supportCoeffEqNatAbs_3, Int.natAbs_mul])
    _ = supportCoeff_12 P * supportCoeff_12 Q := by rw [supportCoeff_12, supportCoeff_12, Finset.sum_mul_sum]

lemma supportCoeffEqOne_7 : supportCoeff_12 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', supportCoeffEqNatAbs_3]
  rfl

lemma supportCoeffLeRange {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_12 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, supportCoeff_12 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeffEqOne_7]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (supportCoeffBound_21 _ _).trans (Nat.mul_le_mul_left _ ih)

lemma detLeSupportHouse {s : ℕ} (M : Matrix (Fin s) (Fin s) (MvPolynomial σ ℤ)) {D B : ℕ}
    (hD : ∀ i j, (M i j).totalDegree ≤ D) (hB : ∀ i j, supportCoeff_12 (M i j) ≤ B) :
    M.det.totalDegree ≤ s * D ∧ supportCoeff_12 M.det ≤ s.factorial * B ^ s := by
  have hLtInProof_10 : ∀ (σ' : Equiv.Perm (Fin s)) (Q : MvPolynomial σ ℤ),
      (Equiv.Perm.sign σ' • Q).totalDegree = Q.totalDegree ∧
        supportCoeff_12 (Equiv.Perm.sign σ' • Q) = supportCoeff_12 Q := by
    intro σ' Q
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ') with h | h <;>
      simp [h, Units.smul_def, totalDegree_neg, supportCoeffIdentity_7]
  rw [Matrix.det_apply]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ' _ => ?_)
    rw [(hLtInProof_10 σ' _).1]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (σ' i) i).totalDegree ≤ ∑ _i : Fin s, D := Finset.sum_le_sum fun i _ => hD _ _
      _ = s * D := by simp
  · refine (supportCoeffBound_20 _ _).trans ?_
    calc ∑ σ' : Equiv.Perm (Fin s), supportCoeff_12 (Equiv.Perm.sign σ' • ∏ i, M (σ' i) i)
        ≤ ∑ equivPerm_61 : Equiv.Perm (Fin s), B ^ s := Finset.sum_le_sum fun σ' _ => by
          rw [(hLtInProof_10 σ' _).2]
          refine (supportCoeffLeRange _ _).trans ?_
          simpa using Finset.prod_le_pow_card Finset.univ _ B fun i _ => hB (σ' i) i
      _ = s.factorial * B ^ s := by simp [Fintype.card_perm]

lemma boundedDegree {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

lemma mvPolynomialLeSupportCoeff_11 (e : σ → ℕ) (L : List ℕ) :
    ((L.map (mvPolynomialInProof_611 e)).prod).totalDegree ≤ L.length ∧
      supportCoeff_12 (L.map (mvPolynomialInProof_611 e)).prod ≤ 1 := by
  induction L with
  | nil => simp [supportCoeffEqOne_7]
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons]
    have hi : (mvPolynomialInProof_611 e i).totalDegree ≤ 1 ∧ supportCoeff_12 (mvPolynomialInProof_611 e i) ≤ 1 := by
      unfold mvPolynomialInProof_611
      split_ifs
      · exact ⟨(totalDegree_X _).le, by rw [X, supportCoeffEqNatAbs_3]; rfl⟩
      · simp [supportCoeff_12]
    refine ⟨(totalDegree_mul _ _).trans ?_, (supportCoeffBound_21 _ _).trans ?_⟩
    · simp only [List.length_cons]; omega
    · simpa using Nat.mul_le_mul hi.2 ih.2

lemma searchProcedureLeSupportCoeff_2 (e : σ → ℕ) (E : ℕ) : ∀ p : SearchProcedure, (∀ m ∈ p, m.2.length ≤ E) →
    (SearchProcedure.val (mvPolynomialInProof_611 e) p).totalDegree ≤ E ∧ supportCoeff_12 (SearchProcedure.val (mvPolynomialInProof_611 e) p) ≤ p.length
  | [], _ => by simp [searchProcedureEqZero, supportCoeff_12]
  | m :: p, h => by
    obtain ⟨h1, h2⟩ := mvPolynomialLeSupportCoeff_11 e m.2
    obtain ⟨h3, h4⟩ := searchProcedureLeSupportCoeff_2 e E p fun m' hm' => h m' (List.mem_cons_of_mem _ hm')
    have hm := h m List.mem_cons_self
    have hs : ((if m.1 then -1 else 1) * (m.2.map (mvPolynomialInProof_611 e)).prod).totalDegree ≤ E ∧
        supportCoeff_12 ((if m.1 then -1 else 1) * (m.2.map (mvPolynomialInProof_611 e)).prod) ≤ 1 := by
      split_ifs
      · rw [neg_one_mul, totalDegree_neg, supportCoeffIdentity_7]; exact ⟨h1.trans hm, h2⟩
      · rw [one_mul]; exact ⟨h1.trans hm, h2⟩
    rw [prodIdentity_12]
    refine ⟨(totalDegree_add _ _).trans (max_le hs.1 h3), (supportCoeffBound_24 _ _).trans ?_⟩
    simp only [List.length_cons]; omega

end PairFilterLogUpdateCommData

lemma encodeBound_3 {α : Type} [Encodable α] {a : α} : ∀ {l : List α}, a ∈ l →
    encode a ≤ encode l
  | b :: l, h => by
    rw [encode_list_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact (Nat.left_le_pair _ _).trans (Nat.le_succ _)
    · exact (encodeBound_3 h).trans ((Nat.right_le_pair _ _).trans (Nat.le_succ _))

lemma encodeBound_5 {α β : Type} [Encodable α] [Encodable β] (p : α × β) :
    encode p.1 ≤ encode p := by
  rw [show p = (p.1, p.2) from rfl, encode_prod_val]; exact Nat.left_le_pair _ _

lemma encodeBound_4 {α β : Type} [Encodable α] [Encodable β] (p : α × β) :
    encode p.2 ≤ encode p := by
  rw [show p = (p.1, p.2) from rfl, encode_prod_val]; exact Nat.right_le_pair _ _

lemma searchProcedureLeSupportCoeff {σ : Type} (e : σ → ℕ) {p : SearchProcedure} {E : ℕ} (h : encode p ≤ E) :
    (SearchProcedure.val (mvPolynomialInProof_611 e) p).totalDegree ≤ E ∧ supportCoeff_12 (SearchProcedure.val (mvPolynomialInProof_611 e) p) ≤ E := by
  obtain ⟨h1, h2⟩ := searchProcedureLeSupportCoeff_2 e E p fun m hm =>
    (length_le_encode _).trans ((encodeBound_4 m).trans ((encodeBound_3 hm).trans h))
  exact ⟨h1, h2.trans ((length_le_encode p).trans h)⟩

lemma boundedDegreeSearchProcedure {σ : Type} (e : σ → ℕ) {p : SearchProcedure} {E : ℕ} (h : encode p ≤ E) :
    Bounded E (SearchProcedure.val (mvPolynomialInProof_611 e) p) :=
  ⟨(searchProcedureLeSupportCoeff e h).1, (searchProcedureLeSupportCoeff e h).2.trans Nat.lt_two_pow_self.le⟩

def hspanFinrankFactorial (E : ℕ) : ℕ := ((E + 2) ^ (E + 2)) ^ 2

lemma eBound_7 (E : ℕ) : E ≤ hspanFinrankFactorial E := by
  unfold hspanFinrankFactorial
  calc E ≤ E + 2 := by omega
    _ ≤ (E + 2) ^ (E + 2) := Nat.le_self_pow (by omega) _
    _ ≤ ((E + 2) ^ (E + 2)) ^ 2 := Nat.le_self_pow (by omega) _

lemma mulLeFactorial_2 {E s : ℕ} (hs : s ≤ E) :
    s * E ≤ hspanFinrankFactorial E ∧ s.factorial * E ^ s ≤ 2 ^ hspanFinrankFactorial E := by
  have hA : E ≤ (E + 2) ^ (E + 2) :=
    (show E ≤ E + 2 by omega).trans (Nat.le_self_pow (by omega) _)
  have h1 : s.factorial ≤ (E + 2) ^ (E + 2) :=
    (Nat.factorial_le_pow s).trans ((Nat.pow_le_pow_left (by omega) s).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have h2 : E ^ s ≤ (E + 2) ^ (E + 2) :=
    (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨?_, ?_⟩
  · unfold hspanFinrankFactorial; rw [sq]; exact Nat.mul_le_mul (hs.trans hA) hA
  · refine le_trans ?_ Nat.lt_two_pow_self.le
    unfold hspanFinrankFactorial; rw [sq]; exact Nat.mul_le_mul h1 h2

lemma explicitInequalities_4 {τ K : Type} [CommRing K] {g g' : ℕ} (h : g ≤ g') {w : τ → K} {x : K}
    (hx : QuotOfSize g w x) : QuotOfSize g' w x := by
  obtain ⟨p, q, hp, hq, h1, h2⟩ := hx
  exact ⟨p, q, boundedDegree h hp, boundedDegree h hq, h1, h2⟩

lemma allContainsIff {a : ℕ} {L : List ℕ} {p : SearchProcedure} :
    p.allContains a L = true ↔ ∀ m ∈ p, ∀ i ∈ m.2, i < a ∨ i ∈ L := by
  simp [SearchProcedure.allContains]

lemma aStrictBound_2 {a : ℕ} {p : SearchProcedure} (h : p.allContains a [] = true) :
    ∀ m ∈ p, ∀ i ∈ m.2, i < a := fun m hm i hi => by
  simpa using allContainsIff.1 h m hm i hi

lemma allContainsIff_2 {a : ℕ} {p : SearchProcedure} :
    p.allContainsSearchProcedure a = true ↔ p.allContains a [] = true ∧ p.allCountP = false := by
  simp [SearchProcedure.allContainsSearchProcedure]

lemma valuationNeZero (hL : SearchProcedureMvPolynomialCondition) {N : ℕ} {K : Type} [Field K] [CharZero K] {x : ℕ → K}
    (hx : AlgebraicIndependent ℚ fun i : Fin N => x i) {p : SearchProcedure}
    (hp : ∀ m ∈ p, ∀ i ∈ m.2, i < N) (hz : p.allCountP = false) : SearchProcedure.val x p ≠ 0 := by
  have hr : ∀ m ∈ p, ∀ i ∈ m.2, ∃ t : Fin N, (t : ℕ) = i := fun m hm i hi =>
    ⟨⟨i, hp m hm i hi⟩, rfl⟩
  have hQ : SearchProcedure.val (mvPolynomialInProof_611 (Fin.val : Fin N → ℕ)) p ≠ 0 := fun h =>
    mvPolynomialNeZero_78 hL hz (by rw [← renameEqSearchProcedure _ p hr, h, map_zero])
  rw [← aevalEqSearchProcedure _ p hr x]
  intro h0
  apply hQ
  have hm : MvPolynomial.map (algebraMap ℤ ℚ) (SearchProcedure.val (mvPolynomialInProof_611 (Fin.val : Fin N → ℕ)) p) = 0 :=
    algebraicIndependent_iff.1 hx _ (by rw [aeval_map_algebraMap]; exact h0)
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [hm, map_zero])

lemma aevalAevalMemGen {K : Type} [Field K] [CharZero K] (S : IntermediateField ℚ K) {x : ℕ → K} {p : SearchProcedure}
    (h : ∀ m ∈ p, ∀ i ∈ m.2, x i ∈ S) : SearchProcedure.val x p ∈ S := by
  induction p with
  | nil => rw [searchProcedureEqZero]; exact zero_mem S
  | cons m p ih =>
    rw [prodIdentity_12]
    refine add_mem (mul_mem ?_ (list_prod_mem ?_))
      (ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))
    · split_ifs
      · exact neg_mem (one_mem S)
      · exact one_mem S
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
      exact h m List.mem_cons_self i hi

lemma prodLeCard_5 {K : Type} [Field K] (O : ValuationSubring K) (x : ℕ → K)
    (L : List ℕ) (h : ∀ i ∈ L, O.valuation (x i) ≤ 1) : O.valuation (L.map x).prod ≤ 1 := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, map_mul]
    exact mul_le_one' (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

lemma valuationLtOne_137 {K : Type} [Field K] (O : ValuationSubring K) (x : ℕ → K)
    (L : List ℕ) (h : ∀ i ∈ L, O.valuation (x i) ≤ 1) (h' : ∃ i ∈ L, O.valuation (x i) < 1) :
    O.valuation (L.map x).prod < 1 := by
  induction L with
  | nil => obtain ⟨i, hi, _⟩ := h'; simp at hi
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, map_mul]
    have hL' : ∀ j ∈ L, O.valuation (x j) ≤ 1 := fun j hj => h j (List.mem_cons_of_mem _ hj)
    obtain ⟨j, hj, hjltImpl⟩ := h'
    rcases List.mem_cons.1 hj with rfl | hj
    · calc O.valuation (x j) * O.valuation (L.map x).prod ≤ O.valuation (x j) * 1 :=
            mul_le_mul_right (prodLeCard_5 O x L hL') _
        _ < 1 := by rwa [mul_one]
    · calc O.valuation (x i) * O.valuation (L.map x).prod ≤ 1 * O.valuation (L.map x).prod :=
            mul_le_mul_left (h i List.mem_cons_self) _
        _ < 1 := by rw [one_mul]; exact ih hL' ⟨j, hj, hjltImpl⟩

lemma valuationLtOne_67 {K : Type} [Field K] (O : ValuationSubring K) (x : ℕ → K) :
    ∀ p : SearchProcedure, (∀ m ∈ p, (∀ i ∈ m.2, O.valuation (x i) ≤ 1) ∧ ∃ i ∈ m.2, O.valuation (x i) < 1) →
      O.valuation (SearchProcedure.val x p) < 1
  | [], _ => by simp [searchProcedureEqZero]
  | m :: p, h => by
    rw [prodIdentity_12]
    refine Valuation.map_add_lt _ ?_
      (valuationLtOne_67 O x p fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))
    rw [map_mul]
    have h1 : O.valuation (if m.1 then (-1 : K) else 1) = 1 := by split_ifs <;> simp
    rw [h1, one_mul]
    exact valuationLtOne_137 O x m.2 (h m List.mem_cons_self).1 (h m List.mem_cons_self).2

lemma valuationLtOne_89 {K : Type} [Field K] (O : ValuationSubring K) {b c : K}
    (h : b * c = 1) (hb : b ∉ O) : O.valuation c < 1 := by
  have h1 : 1 < O.valuation b := lt_of_not_ge fun h' => hb ((O.valuation_le_one_iff b).1 h')
  by_contra h2'
  have h2 := not_lt.1 h2'
  have h3 : O.valuation b * O.valuation c = 1 := by rw [← map_mul, h, map_one]
  have h4 : O.valuation b ≤ O.valuation b * O.valuation c := le_mul_of_one_le_right' h2
  rw [h3] at h4
  exact absurd h1 (not_lt.2 h4)

lemma sectionsInProof {α : Type} (B : α → Prop) : ∀ L : List (List α),
    (∀ l ∈ L, ∃ t ∈ l, B t) → ∃ ch ∈ L.sections, ∀ t ∈ ch, B t
  | [], _ => ⟨[], by simp, by simp⟩
  | l :: L, h => by
    obtain ⟨t, ht, hB⟩ := h l List.mem_cons_self
    obtain ⟨ch, hch, hB'⟩ := sectionsInProof B L fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    refine ⟨t :: ch, List.mem_sections.2 (List.Forall₂.cons ht (List.mem_sections.1 hch)), ?_⟩
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    exacts [hB, hB' u hu]

lemma zipMembership {α β : Type} {l : List α} {l' : List β} (h : l.length = l'.length)
    {b : β} (hb : b ∈ l') : ∃ a, (a, b) ∈ l.zip l' := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
  exact ⟨l[k]'(h ▸ hk), List.mem_iff_getElem.2 ⟨k, by simp [h, hk], by simp⟩⟩

lemma zipIdxMembership {α : Type} {l : List α} {k : ℕ} (hk : k < l.length) :
    (l[k], k) ∈ l.zipIdx :=
  List.mem_zipIdx_iff_getElem?.2 (by simp [hk])

lemma addEqOne_13 {K : Type} [Field K] (C : SearchProcedureCarrier_3) {x' : ℕ → K}
    (hclImpl : ∀ q ∈ C.searchProcedure_2, SearchProcedure.val x' q = 0) {t : ℕ} (ht : t ∈ C.rangeEqTop) :
    x' t * x' (t + 1) = 1 := by
  have hm : [(false, [t, t + 1]), (true, [])] ∈ C.searchProcedure_2 := by
    simp only [SearchProcedureCarrier_3.searchProcedure_2, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (List.mem_map.2 ⟨t, ht, rfl⟩)))
  have h := hclImpl _ hm
  simp [SearchProcedure.val] at h
  linear_combination h

end Arithmetic.V.SchemeSetting.LengthLeEncodeMemZipIdxIffGetElemTheory

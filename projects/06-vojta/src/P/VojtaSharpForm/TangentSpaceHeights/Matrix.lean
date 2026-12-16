module
public import P.EffectiveVojtaInequality.SizeArithmetic.Germ

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition supportCoeff)

namespace DualConditionCondition_4

section Norm
variable {σ τ : Type}

theorem supportCoeffEqCoeff_2 (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    supportCoeff P = ∑ m ∈ s, (P.coeff m).natAbs := by
  unfold supportCoeff
  refine Finset.sum_subset h fun m _ hm => ?_
  simp [notMem_support_iff.mp hm]

theorem supportCoeffBound_3 (P Q : MvPolynomial σ ℤ) : supportCoeff (P + Q) ≤ supportCoeff P + supportCoeff Q := by
  classical
  rw [supportCoeffEqCoeff_2 (P + Q) (P.support ∪ Q.support) support_add,
    supportCoeffEqCoeff_2 P (P.support ∪ Q.support) Finset.subset_union_left,
    supportCoeffEqCoeff_2 Q (P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

theorem supportCoeffBound {κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    supportCoeff (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeff]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_3 _ _).trans (Nat.add_le_add_left ih _)

theorem supportCoeffLeNatAbs (m : σ →₀ ℕ) (c : ℤ) : supportCoeff (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, supportCoeff]
  · simp [supportCoeff, support_monomial, hc]

theorem supportCoeffBound_2 (P Q : MvPolynomial σ ℤ) : supportCoeff (P * Q) ≤ supportCoeff P * supportCoeff Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (supportCoeffBound _ _).trans ?_
  unfold supportCoeff
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun m _ => (supportCoeffBound _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [monomial_mul_monomial, supportCoeffLeNatAbs, Int.natAbs_mul]

theorem supportCoeffBound_5 {κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    supportCoeff (∏ i ∈ s, f i) ≤ ∏ i ∈ s, supportCoeff (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, ← C_1, ← monomial_zero', supportCoeffLeNatAbs]
    rfl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (supportCoeffBound_2 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem supportCoeffBound_7 (P : MvPolynomial σ ℤ) (n : ℕ) : supportCoeff (P ^ n) ≤ supportCoeff P ^ n := by
  simpa using supportCoeffBound_5 (Finset.range n) fun _ => P

theorem aevalLeSupportCoeff_3 {π : Type} (q : π → ℤ) {B d : ℕ} (hB : 1 ≤ B) (hq : ∀ k, (q k).natAbs ≤ B)
    (P : MvPolynomial (π ⊕ τ) ℤ) (hP : P.totalDegree ≤ d) :
    (aeval (Sum.elim (fun k => C (q k)) X) P).totalDegree ≤ d ∧
      supportCoeff (aeval (Sum.elim (fun k => C (q k)) X) P) ≤ supportCoeff P * B ^ d := by
  classical
  set f : π ⊕ τ → MvPolynomial τ ℤ := Sum.elim (fun k => C (q k)) X with hf
  have hfdegImpl : ∀ v, (f v).totalDegree ≤ 1 := by
    rintro (k | t)
    · show (C (q k)).totalDegree ≤ 1
      rw [totalDegree_C]
      exact Nat.zero_le 1
    · show (X t : MvPolynomial τ ℤ).totalDegree ≤ 1
      rw [totalDegree_X]
  have hSummableEqBy_2 : ∀ v, supportCoeff (f v) ≤ B := by
    rintro (k | t)
    · show supportCoeff (C (q k)) ≤ B
      rw [← monomial_zero', supportCoeffLeNatAbs]
      exact hq k
    · show supportCoeff (X t : MvPolynomial τ ℤ) ≤ B
      rw [X, supportCoeffLeNatAbs]
      exact hB
  have htermImpl : ∀ m ∈ P.support, (aeval f (monomial m (P.coeff m))).totalDegree ≤ d ∧
      supportCoeff (aeval f (monomial m (P.coeff m))) ≤ (P.coeff m).natAbs * B ^ d := by
    intro m hm
    have hdegImpl : ∑ v ∈ m.support, m v ≤ d := (le_totalDegree hm).trans hP
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    constructor
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun v _ => ?_).trans hdegImpl)
      refine (totalDegree_pow _ _).trans ?_
      simpa using Nat.mul_le_mul_left (m v) (hfdegImpl v)
    · refine (supportCoeffBound_2 _ _).trans ?_
      rw [← monomial_zero', supportCoeffLeNatAbs]
      refine Nat.mul_le_mul_left _ ?_
      refine (supportCoeffBound_5 _ _).trans ?_
      calc ∏ v ∈ m.support, supportCoeff (f v ^ m v) ≤ ∏ v ∈ m.support, B ^ m v :=
            Finset.prod_le_prod fun v _ => (supportCoeffBound_7 _ _).trans (Nat.pow_le_pow_left (hSummableEqBy_2 v) _)
        _ = B ^ ∑ v ∈ m.support, m v := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ B ^ d := Nat.pow_le_pow_right hB hdegImpl
  have hsum : aeval f P = ∑ m ∈ P.support, aeval f (monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    exact map_sum _ _ _
  rw [hsum]
  constructor
  · exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => (htermImpl m hm).1)
  · refine (supportCoeffBound _ _).trans ?_
    rw [supportCoeff, Finset.sum_mul]
    exact Finset.sum_le_sum fun m hm => (htermImpl m hm).2

end Norm

section FilterCondition
variable {κ ι : Type} (φ : κ → MvPolynomial ι ℤ)

abbrev supportInProof_2 := Σ o : κ, (φ o).support

def specIdentity (o : κ) : MvPolynomial (supportInProof_2 φ ⊕ ι) ℤ :=
  ∑ m ∈ (φ o).support.attach, X (Sum.inl ⟨o, m⟩) * rename Sum.inr (monomial (m : ι →₀ ℕ) 1)

def matrixInProof_74 (k : supportInProof_2 φ) : ℤ := (φ k.1).coeff k.2

theorem matrixEqCastRingHom (o : κ) :
    subst (fun k => (matrixInProof_74 φ k : ℚ)) (specIdentity φ o) = map (Int.castRingHom ℚ) (φ o) := by
  conv_rhs => rw [as_sum (φ o), map_sum, ← Finset.sum_attach (φ o).support]
  rw [specIdentity, subst, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, Sum.elim_inl, aeval_monomial, map_monomial,
    monomial_eq (s := (m : ι →₀ ℕ))]
  simp [matrixInProof_74, Finsupp.prod]

theorem inlEqMonomial (k : supportInProof_2 φ) (m : ι →₀ ℕ) :
    (X (Sum.inl k) * rename Sum.inr (monomial m 1) : MvPolynomial (supportInProof_2 φ ⊕ ι) ℤ) =
      monomial (Finsupp.single (Sum.inl k) 1 + m.mapDomain Sum.inr) 1 := by
  rw [rename_monomial, X, monomial_mul_monomial, one_mul]

theorem supportCoeffLeCard_6 {α σ : Type} (t : Finset α) (e : α → σ →₀ ℕ) :
    supportCoeff (∑ j ∈ t, monomial (e j) (1 : ℤ)) ≤ t.card := by
  refine (supportCoeffBound _ _).trans ?_
  simp [supportCoeffLeNatAbs]

theorem supportLeTotalDegree [Fintype ι] {D : ℕ} (P : MvPolynomial ι ℤ) (h : P.totalDegree ≤ D) :
    P.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ m ∈ P.support, ∀ v, m v < D + 1 := by
    intro m hm v
    have h1 := le_totalDegree hm
    have h2 : m v ≤ m.sum fun _ e => e := by
      show m v ≤ ∑ v ∈ m.support, m v
      by_cases hvImpl : v ∈ m.support
      · exact Finset.single_le_sum (f := fun v => m v) (fun _ _ => Nat.zero_le _) hvImpl
      · simp [Finsupp.notMem_support_iff.mp hvImpl]
    omega
  calc P.support.card = Fintype.card P.support := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (ι → Fin (D + 1)) := Fintype.card_le_of_injective
        (fun m v => ⟨(m : ι →₀ ℕ) v, key m m.2 v⟩) (by
          intro m m' h
          apply Subtype.ext
          ext v
          simpa using congrArg Fin.val (congrFun h v))
    _ = (D + 1) ^ Fintype.card ι := by simp

theorem specIdentityLeSupportCoeff (o : κ) {D : ℕ} (hD : (φ o).totalDegree ≤ D) :
    (specIdentity φ o).totalDegree ≤ D + 1 ∧ supportCoeff (specIdentity φ o) ≤ (φ o).support.card := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ?_) 1
    rw [totalDegree_monomial _ one_ne_zero]
    exact (le_totalDegree m.2).trans hD
  · have h : specIdentity φ o = ∑ m ∈ (φ o).support.attach,
        monomial (Finsupp.single (Sum.inl ⟨o, m⟩) 1 + (m : ι →₀ ℕ).mapDomain Sum.inr) (1 : ℤ) :=
      Finset.sum_congr rfl fun m _ => inlEqMonomial φ _ _
    rw [h]
    exact (supportCoeffLeCard_6 _ _).trans (Finset.card_attach).le

theorem specIdentityBound [Fintype ι] (a D : ℕ) (hι : Fintype.card ι ≤ 2 ^ (a + 2)) (o : κ)
    (hD : (φ o).totalDegree ≤ D) : Bounded ((D + 1) * 2 ^ (a + 2)) (specIdentity φ o) := by
  obtain ⟨h1, h2⟩ := specIdentityLeSupportCoeff φ o hD
  have hpos : 1 ≤ 2 ^ (a + 2) := Nat.one_le_two_pow
  refine ⟨h1.trans (Nat.le_mul_of_pos_right _ hpos), ?_⟩
  change supportCoeff (specIdentity φ o) ≤ _
  calc supportCoeff (specIdentity φ o) ≤ (D + 1) ^ Fintype.card ι := h2.trans (supportLeTotalDegree _ hD)
    _ ≤ (D + 1) ^ 2 ^ (a + 2) := Nat.pow_le_pow_right (Nat.succ_pos D) hι
    _ ≤ (2 ^ (D + 1)) ^ 2 ^ (a + 2) := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    _ = 2 ^ ((D + 1) * 2 ^ (a + 2)) := (pow_mul _ _ _).symm

theorem mvPolynomialIdentity_7 {π τ : Type} (q : π → ℤ) (P : MvPolynomial (π ⊕ τ) ℤ) :
    map (Int.castRingHom ℚ) (aeval (Sum.elim (fun k => C (q k)) X) P) = subst (fun k => (q k : ℚ)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [subst]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, subst, subst, subst, map_add]
  | mul_X P n hP =>
    rw [map_mul, map_mul, hP]
    simp only [subst, map_mul, aeval_X]
    cases n <;> simp

end FilterCondition

section Growth

theorem yLeTower (n : ℕ) : n ≤ 2 ^ 2 ^ n :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le)

theorem monotoneTower {p q : ℕ} (h : p ≤ q) : 2 ^ 2 ^ p ≤ 2 ^ 2 ^ q :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

theorem towerIdentity_2 (p : ℕ) : 2 ^ 2 ^ (p + 1) = 2 ^ 2 ^ p * 2 ^ 2 ^ p := by
  rw [pow_succ, pow_mul, sq]

theorem towerIdentity {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x + y ≤ 2 ^ 2 ^ (p + 1) := by
  rw [towerIdentity_2]
  have : 2 ≤ 2 ^ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ p := Nat.pow_le_pow_right two_pos Nat.one_le_two_pow
  nlinarith

theorem mulLePow_14 {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x * y ≤ 2 ^ 2 ^ (p + 1) := by
  rw [towerIdentity_2]
  exact Nat.mul_le_mul hx hy

theorem powBoundInProof_198 {x e p q : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (he : e ≤ 2 ^ q) : x ^ e ≤ 2 ^ 2 ^ (p + q) := by
  calc x ^ e ≤ (2 ^ 2 ^ p) ^ e := Nat.pow_le_pow_left hx e
    _ ≤ (2 ^ 2 ^ p) ^ 2 ^ q := Nat.pow_le_pow_right (by positivity) he
    _ = 2 ^ 2 ^ (p + q) := by rw [← pow_mul, ← pow_add]

theorem rankLePow (hcastInProof : GrowthSteps.MonotoneConditionCondition) (a L : ℕ) :
    (size L + 1) * (GrowthSteps.arithmeticInProof (2 ^ (a + 1)))^[81] ((size L + 1) * 2 ^ (a + 2)) ≤ size (L + 900 * (a + 1)) := by
  have hD : size L + 1 ≤ 2 ^ 2 ^ (L + 1) := towerIdentity le_rfl Nat.one_le_two_pow
  have hD' : size L + 1 ≤ 2 ^ 2 ^ (L + a + 2) := hD.trans (monotoneTower (by omega))
  have hA : 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + a + 2) :=
    (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le).trans (monotoneTower (by omega))
  have hg : (size L + 1) * 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + a + 3) := mulLePow_14 hD' hA
  have ha : 2 ^ (a + 1) ≤ 2 ^ 2 ^ (L + a + 3) :=
    (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le).trans (monotoneTower (by omega))
  have hsum : 2 ^ (a + 1) + (size L + 1) * 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + a + 4) := towerIdentity ha hg
  have htwo : 2 ≤ 2 ^ 2 ^ (L + a + 4) := (yLeTower 2).trans (monotoneTower (by omega))
  have hbase : 2 ^ (a + 1) + (size L + 1) * 2 ^ (a + 2) + 2 ≤ 2 ^ 2 ^ (L + a + 5) := towerIdentity hsum htwo
  have hexpImpl : (2 ^ (a + 1) + 11) ^ (2 * 81) ≤ 2 ^ ((a + 5) * 162) := by
    rw [pow_mul (2 : ℕ) (a + 5) 162]
    refine Nat.pow_le_pow_left ?_ _
    have : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
    have h : 2 ^ (a + 5) = 16 * 2 ^ (a + 1) := by rw [show a + 5 = (a + 1) + 4 by omega, pow_add]; ring
    omega
  have hitImpl := ((hcastInProof _).2.1 81 ((size L + 1) * 2 ^ (a + 2))).trans (powBoundInProof_198 hbase hexpImpl)
  have hD'' : size L + 1 ≤ 2 ^ 2 ^ (L + a + 5 + (a + 5) * 162) := hD.trans (monotoneTower (by omega))
  exact (mulLePow_14 hD'' hitImpl).trans (monotoneTower (by omega))

end Growth

end DualConditionCondition_4

open DualConditionCondition_4 in
theorem hcastMvPolynomial : DualConditionCondition_4 := by
  classical
  intro hcastInProof numInProof_6 a X L K ι _ _ _ T ρ h x hι hALeL hX hρ hh hEt
  have hcast : ∀ {σ : Type} (P : MvPolynomial σ ℤ) (y : σ → K), aeval y (map (Int.castRingHom ℚ) P) = aeval y P := by
    intro σ P y
    rw [← algebraMap_int_eq, aeval_map_algebraMap]
  let φ : Option ι → MvPolynomial ι ℤ := fun o => o.elim h ρ
  have hdegImpl : ∀ o, (φ o).totalDegree ≤ size L := by
    rintro (_ | i)
    · exact hh.1
    · exact (hρ i).1
  have hnorm : ∀ o, supportCoeff (φ o) ≤ X ^ size L := by
    rintro (_ | i)
    · exact hh.2
    · exact (hρ i).2
  have hb := fun o => specIdentityBound φ a (size L) hι o (hdegImpl o)
  have hUniv : AevalPderivCondition T (fun i => subst (fun k => (matrixInProof_74 φ k : ℚ)) (specIdentity φ (some i))) x := by
    simp only [matrixEqCastRingHom]
    refine ⟨fun i hi => ?_, fun v hvImpl hrel => hEt.2 v hvImpl fun i hi => ?_⟩
    · rw [hcast]
      exact hEt.1 i hi
    · have := hrel i hi
      simpa [φ, pderiv_map, hcast] using this
  have hcard : Fintype.card ι ≤ 2 * 2 ^ (a + 1) := by
    rw [← pow_succ']
    exact hι
  obtain ⟨P, hPb, hP0, hPz⟩ := numInProof_6 (2 ^ (a + 1)) ((size L + 1) * 2 ^ (a + 2)) ℚ K (supportInProof_2 φ) ι
    (fun k => (matrixInProof_74 φ k : ℚ)) T (fun i => specIdentity φ (some i)) (specIdentity φ none) x hcard (fun i => hb (some i))
    (hb none) hUniv
  set N := (GrowthSteps.arithmeticInProof (2 ^ (a + 1)))^[81] ((size L + 1) * 2 ^ (a + 2)) with hN
  have hmapImpl := mvPolynomialIdentity_7 (matrixInProof_74 φ) P
  have hB : ∀ k, (matrixInProof_74 φ k).natAbs ≤ X ^ size L := fun k =>
    (Finset.single_le_sum (f := fun m => ((φ k.1).coeff m).natAbs) (fun _ _ => Nat.zero_le _) k.2.2).trans
      (hnorm k.1)
  have hX1 : 1 ≤ X ^ size L := Nat.one_le_pow _ _ (by omega)
  obtain ⟨hNatDegreeLeN_2, hNatDegreeEqLeAntisymm⟩ := aevalLeSupportCoeff_3 (matrixInProof_74 φ) hX1 hB P hPb.1
  have hBornologyLeLog := rankLePow hcastInProof a L
  rw [← hN] at hBornologyLeLog
  refine ⟨aeval (Sum.elim (fun k => C (matrixInProof_74 φ k)) MvPolynomial.X) P, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro hAevalGtElim
    apply hP0
    rw [← hmapImpl, hAevalGtElim, map_zero]
  · exact hNatDegreeLeN_2.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hBornologyLeLog)
  · calc _ ≤ supportCoeff P * (X ^ size L) ^ N := hNatDegreeEqLeAntisymm
      _ ≤ 2 ^ N * (X ^ size L) ^ N := Nat.mul_le_mul_right _ hPb.2
      _ ≤ X ^ N * (X ^ size L) ^ N := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hX _)
      _ = X ^ ((size L + 1) * N) := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ X ^ size (L + 900 * (a + 1)) := Nat.pow_le_pow_right (by omega) hBornologyLeLog
  · have hh' : aeval x (subst (fun k => (matrixInProof_74 φ k : ℚ)) (specIdentity φ none)) = aeval x h := by
      rw [matrixEqCastRingHom]
      exact hcast _ _
    rw [hh', ← hmapImpl, hcast] at hPz
    exact hPz

end Arithmetic.V.SharpForm

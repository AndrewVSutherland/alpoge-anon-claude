module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.CoeToRingHomAeval
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AlgOfSizeGtAlgebraMap3
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.LiftCondition
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace PointConditionCondition_2
open MvPolynomial Arithmetic.V.EffectiveForm

theorem fEqG_7 {b : ℕ} : ∀ {n : ℕ} {f g : Fin n → ℕ}, (∀ i, f i < b) → (∀ i, g i < b) →
    ∑ i, f i * b ^ (i : ℕ) = ∑ i, g i * b ^ (i : ℕ) → f = g
  | 0, _, _, _, _, _ => funext fun i => i.elim0
  | n + 1, f, g, hf, hg, h => by
    have e : ∀ u : Fin (n + 1) → ℕ, ∑ i, u i * b ^ (i : ℕ) = u 0 + b * ∑ i : Fin n, u i.succ * b ^ (i : ℕ) := by
      intro u
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
    rw [e f, e g] at h
    have hb : 0 < b := (Nat.zero_le _).trans_lt (hf 0)
    have h0 : f 0 = g 0 := by
      have := congrArg (· % b) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] using this
    have h1 := fEqG_7 (f := fun i => f i.succ) (g := fun i => g i.succ) (fun _ => hf _) (fun _ => hg _) (by
      have := congrArg (· / b) h
      simpa [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hf 0), Nat.div_eq_of_lt (hg 0)] using this)
    funext i
    exact Fin.cases h0 (fun j => congrFun h1 j) i

theorem sumLtPow {b : ℕ} : ∀ {n : ℕ} {f : Fin n → ℕ}, (∀ i, f i < b) → ∑ i, f i * b ^ (i : ℕ) < b ^ n
  | 0, _, _ => by simp
  | n + 1, f, hf => by
    rw [Fin.sum_univ_succ, Finset.sum_congr rfl fun (i : Fin n) _ =>
      show f i.succ * b ^ ((i.succ : Fin (n + 1)) : ℕ) = b * (f i.succ * b ^ (i : ℕ)) by
        rw [Fin.val_succ, pow_succ]; ring, ← Finset.mul_sum]
    have h := sumLtPow (f := fun i => f i.succ) fun _ => hf _
    have h0 := hf 0
    have := Nat.mul_le_mul_left b (Nat.succ_le_of_lt h)
    rw [pow_succ, mul_comm (b ^ n)]
    simp only [Fin.val_zero, pow_zero, mul_one]
    nlinarith

variable {E σ : Type} [Field E] [Fintype σ] {s : ℕ}

def equivFinInProof_4 (b : ℕ) (e : σ ≃ Fin s) (α : σ →₀ ℕ) (k : ℕ) : ℕ := ∑ j, α j * b ^ (e j : ℕ) + k * b ^ s

def supportLeCard (b : ℕ) (e : σ ≃ Fin s) : Polynomial (MvPolynomial σ E) →+* Polynomial E :=
  Polynomial.eval₂RingHom (eval₂Hom Polynomial.C fun j => Polynomial.X ^ b ^ (e j : ℕ)) (Polynomial.X ^ b ^ s)

theorem equivFinEqLastCases (b : ℕ) (e : σ ≃ Fin s) (α : σ →₀ ℕ) (k : ℕ) :
    equivFinInProof_4 b e α k = ∑ i : Fin (s + 1), Fin.lastCases k (fun i => α (e.symm i)) i * b ^ (i : ℕ) := by
  rw [Fin.sum_univ_castSucc, equivFinInProof_4, Fin.lastCases_last, Fin.val_last]
  simp only [Fin.lastCases_castSucc, Fin.val_castSucc]
  congr 1
  rw [← e.sum_comp]
  simp

theorem mIdentity_6 {b : ℕ} (e : σ ≃ Fin s) {α β : σ →₀ ℕ} {k l : ℕ} (hα : ∀ j, α j < b) (hβ : ∀ j, β j < b)
    (hk : k < b) (hl : l < b) (h : equivFinInProof_4 b e α k = equivFinInProof_4 b e β l) : α = β ∧ k = l := by
  rw [equivFinEqLastCases, equivFinEqLastCases] at h
  have hd := fEqG_7 (b := b) (f := fun i : Fin (s + 1) => Fin.lastCases k (fun i => α (e.symm i)) i)
    (g := fun i : Fin (s + 1) => Fin.lastCases l (fun i => β (e.symm i)) i)
    (fun i => by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hk, hα])
    (fun i => by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hl, hβ]) h
  refine ⟨Finsupp.ext fun j => ?_, by simpa using congrFun hd (Fin.last s)⟩
  simpa using congrFun hd (e j).castSucc

theorem equivFinLtCard {b : ℕ} (e : σ ≃ Fin s) {α : σ →₀ ℕ} (k : ℕ) (hα : ∀ j, α j < b) :
    equivFinInProof_4 b e α k < (k + 1) * b ^ s := by
  have h : ∑ j, α j * b ^ (e j : ℕ) < b ^ s := by
    rw [← e.symm.sum_comp]
    simpa using sumLtPow (f := fun i => α (e.symm i)) fun i => hα _
  rw [equivFinInProof_4, add_mul, one_mul]
  omega

theorem supportIdentity_30 (b : ℕ) (e : σ ≃ Fin s) (F : Polynomial (MvPolynomial σ E)) :
    supportLeCard b e F = ∑ k ∈ F.support, ∑ α ∈ (F.coeff k).support,
      Polynomial.C ((F.coeff k).coeff α) * Polynomial.X ^ equivFinInProof_4 b e α k := by
  rw [supportLeCard, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coe_eval₂Hom, eval₂_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [mul_assoc, equivFinInProof_4, pow_add]
  congr 1
  simp only [← pow_mul, Finset.prod_pow_eq_pow_sum]
  congr 2
  · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · exact mul_comm _ _

theorem coeffEqSupport_13 (b : ℕ) (e : σ ≃ Fin s) (F : Polynomial (MvPolynomial σ E)) (n : ℕ) :
    (supportLeCard b e F).coeff n = ∑ k ∈ F.support, ∑ α ∈ (F.coeff k).support,
      if n = equivFinInProof_4 b e α k then (F.coeff k).coeff α else 0 := by
  simp only [supportIdentity_30, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]

def NatDegreeCoeffCondition_27 (b : ℕ) (F : Polynomial (MvPolynomial σ E)) : Prop :=
  F.natDegree < b ∧ ∀ k, ∀ α ∈ (F.coeff k).support, ∀ j, α j < b

theorem coeffIdentity_374 {b : ℕ} (e : σ ≃ Fin s) {F : Polynomial (MvPolynomial σ E)} (hF : NatDegreeCoeffCondition_27 b F)
    {k : ℕ} {α : σ →₀ ℕ} (h : (F.coeff k).coeff α ≠ 0) :
    (supportLeCard b e F).coeff (equivFinInProof_4 b e α k) = (F.coeff k).coeff α := by
  classical
  have hk : k ∈ F.support := Polynomial.mem_support_iff.2 fun h' => h (by simp [h'])
  have hα : α ∈ (F.coeff k).support := mem_support_iff.2 h
  have hlt : ∀ k' ∈ F.support, k' < b := fun k' hk' => (Polynomial.le_natDegree_of_mem_supp k' hk').trans_lt hF.1
  rw [coeffEqSupport_13, Finset.sum_eq_single_of_mem k hk, Finset.sum_eq_single_of_mem α hα, ite_eq_left rfl]
  · intro β hβ hNeInProof
    exact ite_eq_right fun h' => hNeInProof (mIdentity_6 e (hF.2 k α hα) (hF.2 k β hβ) (hlt k hk) (hlt k hk) h').1.symm
  · intro k' hk' hNeInProof
    refine Finset.sum_eq_zero fun β hβ => ite_eq_right fun h' => hNeInProof ?_
    exact (mIdentity_6 e (hF.2 k α hα) (hF.2 k' β hβ) (hlt k hk) (hlt k' hk') h').2.symm

omit [Fintype σ] in
theorem coeffIdentity_340 {b : ℕ} (e : σ ≃ Fin s) {F : Polynomial (MvPolynomial σ E)} (hF : NatDegreeCoeffCondition_27 b F)
    (n : ℕ) :
    (supportLeCard b e F).coeff n = 0 ∨ ∃ k α, (supportLeCard b e F).coeff n = (F.coeff k).coeff α := by
  classical
  let : Fintype σ := Fintype.ofEquiv _ e.symm
  by_cases h : ∃ k ∈ F.support, ∃ α ∈ (F.coeff k).support, n = equivFinInProof_4 b e α k
  · obtain ⟨k, -, α, hα, rfl⟩ := h
    exact Or.inr ⟨k, α, coeffIdentity_374 e hF (mem_support_iff.1 hα)⟩
  · push Not at h
    refine Or.inl ?_
    rw [coeffEqSupport_13]
    exact Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun α hα => ite_eq_right (h k hk α hα)

omit [Fintype σ] in
theorem monicEqNatDegree_12 {b : ℕ} (e : σ ≃ Fin s) {F : Polynomial (MvPolynomial σ E)} (hF : F.Monic)
    (hb : NatDegreeCoeffCondition_27 b F) : (supportLeCard b e F).Monic ∧ (supportLeCard b e F).natDegree = F.natDegree * b ^ s := by
  classical
  let : Fintype σ := Fintype.ofEquiv _ e.symm
  have h0 : equivFinInProof_4 b e 0 F.natDegree = F.natDegree * b ^ s := by simp [equivFinInProof_4]
  have h1 : (F.coeff F.natDegree).coeff 0 ≠ 0 := by simp [hF.coeff_natDegree]
  have htop : (supportLeCard b e F).coeff (F.natDegree * b ^ s) = 1 := by
    rw [← h0, coeffIdentity_374 e hb h1, hF.coeff_natDegree, AddMonoidAlgebra.coeff_one_zero]
  have hle : ∀ k ∈ F.support, ∀ α ∈ (F.coeff k).support, equivFinInProof_4 b e α k ≤ F.natDegree * b ^ s := by
    intro k hk α hα
    rcases (Polynomial.le_natDegree_of_mem_supp k hk).lt_or_eq with factorialInProof_2 | rfl
    · exact (equivFinLtCard e k (hb.2 k α hα)).le.trans (Nat.mul_le_mul_right _ factorialInProof_2)
    · rw [hF.coeff_natDegree, ← C_1, support_C, ite_eq_right one_ne_zero, Finset.mem_singleton] at hα
      rw [hα, h0]
  have hdegImpl : (supportLeCard b e F).natDegree = F.natDegree * b ^ s := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [htop]; exact one_ne_zero)
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_
    rw [coeffEqSupport_13]
    exact Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun α hα =>
      ite_eq_right (by have := hle k hk α hα; omega)
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdegImpl, htop], hdegImpl⟩

omit [Fintype σ] in
theorem optionEquivLeftLeD {F : Polynomial (MvPolynomial σ E)} {D : ℕ}
    (h : ∀ k ∈ F.support, k + (F.coeff k).totalDegree ≤ D) :
    ((optionEquivLeft E σ).symm F).totalDegree ≤ D := by
  conv_lhs => rw [F.as_sum_support_C_mul_X_pow]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
  rw [map_mul, map_pow]
  refine (totalDegree_mul _ _).trans ?_
  have e1 : (optionEquivLeft E σ).symm (Polynomial.C (F.coeff k)) = rename some (F.coeff k) := by
    simp [optionEquivLeft]
  rw [e1, optionEquivLeft_symm_X, totalDegree_X_pow]
  have := totalDegree_rename_le some (F.coeff k)
  have := h k hk
  omega

theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, h0, hb, hH⟩ := hx
  exact ⟨H, h0, ValuationConditionPointCondition.boundedDegree h hb, hH⟩

theorem algOfSize_2 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : AlgOfSize g y 0 :=
  ⟨X none, X_ne_zero _, ValuationConditionPointCondition.boundedDegree hg (ValuationConditionPointCondition.boundedDegreeMvPolynomial _), by simp⟩

theorem boundedDegreeMvPolynomial_16 (N j : ℕ) : Bounded (N + 2 ^ N) (esymm (Fin N) ℤ j) := by
  have h := LiftCondition_7.boundedDegreeMembership_2 (g := N) (Finset.powersetCard j (Finset.univ : Finset (Fin N)))
    (fun t => ∏ i ∈ t, (X i : MvPolynomial (Fin N) ℤ)) fun t _ =>
      ValuationConditionPointCondition.boundedDegree (by simpa using t.card_le_univ)
        (ValuationConditionPointCondition.boundedDegreeMembership_3 t (fun i => (X i : MvPolynomial (Fin N) ℤ)) fun i _ => ValuationConditionPointCondition.boundedDegreeMvPolynomial i)
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h
  exact ValuationConditionPointCondition.boundedDegree (by have := Nat.choose_le_two_pow N j; omega) h

theorem natDegreeLeCoeff_3 {G : ℕ → ℕ} (hG : SizeCalculus.ModelCondition G) (hG' : ValuationCondition G) (B : FieldCharZeroCharZeroQuotData) {E σ : Type} [Field E] [IsAlgClosed E]
    [Algebra E B.K] [Fintype σ] {m : ℕ} {P Q : Polynomial (MvPolynomial σ E)} (hP : P.Monic) (hQ : Q.Monic)
    (hPQ : P ∣ Q) (hτ : Fintype.card B.τ ≤ m) (hσ : Fintype.card σ ≤ m) (hNatDegreeLeN_2 : Q.natDegree ≤ m)
    (hQc : ∀ k, (Q.coeff k).totalDegree ≤ m)
    (hQs : ∀ k α, AlgOfSize m B.y (algebraMap E B.K ((Q.coeff k).coeff α))) :
    P.natDegree ≤ m ∧ (∀ k, (P.coeff k).totalDegree ≤ 2 * m) ∧
      ∀ k α, AlgOfSize (factorialInProof_17 G m) B.y (algebraMap E B.K ((P.coeff k).coeff α)) := by
  classical
  have hAevalGtElim : Q ≠ 0 := hQ.ne_zero
  have hNatDegreeLeN : P.natDegree ≤ m := (Polynomial.natDegree_le_of_dvd hPQ hAevalGtElim).trans hNatDegreeLeN_2
  have hPc : ∀ k, (P.coeff k).totalDegree ≤ 2 * m := by
    have elimInProof_170 : ((optionEquivLeft E σ).symm Q).totalDegree ≤ 2 * m :=
      optionEquivLeftLeD fun k hk => by
        have := Polynomial.le_natDegree_of_mem_supp k hk
        have := hQc k
        omega
    have hle := totalDegree_le_of_dvd_of_isDomain (map_dvd (optionEquivLeft E σ).symm hPQ)
      ((map_ne_zero_iff _ (optionEquivLeft E σ).symm.injective).2 hAevalGtElim)
    intro k
    have := totalDegree_coeff_optionEquivLeft_le E σ ((optionEquivLeft E σ).symm P) k
    rw [AlgEquiv.apply_symm_apply] at this
    omega
  refine ⟨hNatDegreeLeN, hPc, fun k α => ?_⟩
  set m' := (2 * m + 1) ^ (m + 1) with hm'
  have hHmIdentity_2 : 2 * m + 1 ≤ m' := Nat.le_self_pow (by omega) _
  have hBNotMemRoots : NatDegreeCoeffCondition_27 (2 * m + 1) P := ⟨by omega, fun k α hα j =>
    ((monomial_le_degreeOf j hα).trans (degreeOf_le_totalDegree _ _)).trans_lt (by have := hPc k; omega)⟩
  have hBMemRoots : NatDegreeCoeffCondition_27 (2 * m + 1) Q := ⟨by omega, fun k α hα j =>
    ((monomial_le_degreeOf j hα).trans (degreeOf_le_totalDegree _ _)).trans_lt (by have := hQc k; omega)⟩
  set e := Fintype.equivFin σ
  obtain ⟨hSubringGtMvPolynomial, hSumMemRange⟩ := monicEqNatDegree_12 e hP hBNotMemRoots
  obtain ⟨isMaximalInProof_12, hNatDegreeEqLeAntisymm⟩ := monicEqNatDegree_12 e hQ hBMemRoots
  have hpowImpl : ∀ d ≤ m, d * (2 * m + 1) ^ Fintype.card σ ≤ m' := fun d hd =>
    (Nat.mul_le_mul (hd.trans (by omega : m ≤ 2 * m + 1)) (Nat.pow_le_pow_right (by omega) hσ)).trans
      (le_of_eq (pow_succ' _ _).symm)
  have hPN : (supportLeCard (2 * m + 1) e P).natDegree ≤ m' := hSumMemRange ▸ hpowImpl _ hNatDegreeLeN
  have polynomialCondition_12 : (supportLeCard (2 * m + 1) e Q).natDegree ≤ m' := hNatDegreeEqLeAntisymm ▸ hpowImpl _ hNatDegreeLeN_2
  have hfb : 1 ≤ factorialInProof_17 G m := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (hG'.valuationStrictBound_2 _))
  by_cases h0 : (P.coeff k).coeff α = 0
  · rw [h0, map_zero]
    exact algOfSize_2 _ hfb
  have oneLeExpExp : ∀ ρ ∈ (supportLeCard (2 * m + 1) e P).roots,
      AlgOfSize (G (2 * m' + 2)) B.y (algebraMap E B.K ρ) := by
    intro ρ hρ
    refine algOfSizeGtAlgebraMap_2 hG.2.2.2.2.2.2.2.2.1 B (R := (supportLeCard (2 * m + 1) e Q).map (algebraMap E B.K))
      (isMaximalInProof_12.map _).ne_zero (Polynomial.natDegree_map_le.trans polynomialCondition_12) (fun i => ?_) ?_
    · rw [Polynomial.coeff_map]
      rcases coeffIdentity_340 e hBMemRoots i with h | ⟨k', α', h⟩
      · rw [h, map_zero]
        exact algOfSize_2 _ (by omega)
      · rw [h]
        exact algOfSize (by omega) (hQs k' α')
    · have := ((Polynomial.mem_roots'.1 hρ).2.dvd (map_dvd (supportLeCard (2 * m + 1) e) hPQ)).eq_zero
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, this, map_zero]
  have hn : equivFinInProof_4 (2 * m + 1) e α k ≤ (supportLeCard (2 * m + 1) e P).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [coeffIdentity_374 e hBNotMemRoots h0]; exact h0)
  rw [← coeffIdentity_374 e hBNotMemRoots h0,
    Polynomial.coeff_eq_esymm_roots_of_card IsAlgClosed.card_roots_eq_natDegree hn, hSubringGtMvPolynomial.leadingCoeff, one_mul]
  set j := (supportLeCard (2 * m + 1) e P).natDegree - equivFinInProof_4 (2 * m + 1) e α k
  set l := (supportLeCard (2 * m + 1) e P).roots.toList with hl
  have hlen : l.length ≤ m' := by rw [hl, Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree]; exact hPN
  let f : Fin l.length → B.K := fun i => algebraMap E B.K (l.get i)
  have hf : ∀ i, AlgOfSize (G (2 * m' + 2) + m') B.y (f i) := fun i =>
    algOfSize (by omega) (oneLeExpExp _ (Multiset.mem_toList.1 (List.get_mem l i)))
  have hx : aeval f (C ((-1) ^ j) * esymm (Fin l.length) ℤ j) =
      algebraMap E B.K ((-1) ^ j * (supportLeCard (2 * m + 1) e P).roots.esymm j) := by
    have hfl : f = algebraMap E B.K ∘ l.get := rfl
    simp only [map_mul, map_pow, map_neg, map_one]
    congr 1
    rw [hfl, MvPolynomial.aeval_algebraMap_apply, aeval_esymm_eq_multiset_esymm, Fin.univ_val_map,
      List.ofFn_get, hl, Multiset.coe_toList]
  have h2 : 2 ^ l.length ≤ G (2 * m' + 2) :=
    ((Nat.pow_le_pow_right (by norm_num) (by omega : l.length ≤ 2 * m' + 2 + 2)).trans
      (Nat.pow_le_pow_left (by omega) _)).trans (hG'.2 _)
  refine (hG.2.1 B _ (Fin l.length)).1 f _ hf ⟨C ((-1) ^ j) * esymm (Fin l.length) ℤ j, 1, ?_, ?_, by simp, ?_⟩
  · have hr : G (2 * m' + 2) = G (2 * (2 * m + 1) ^ (m + 1) + 2) := rfl
    exact ValuationConditionPointCondition.boundedDegree (by omega)
      (LiftCondition_7.boundedDegree_3 (ValuationConditionPointCondition.boundedDegreeMvPolynomial_4 (g := 0) _ (by simp)) (boundedDegreeMvPolynomial_16 l.length j))
  · simpa using ValuationConditionPointCondition.boundedDegreeMvPolynomial_4 (σ := Fin l.length) (g := G (2 * m' + 2) + m') 1
      (by simpa using Nat.one_le_two_pow)
  · rw [map_one, one_mul, hx]

end PointConditionCondition_2
end Corollaries.LogCotangent

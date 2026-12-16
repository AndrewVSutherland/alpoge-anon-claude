module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.NcardConditionCardConditionCondition
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction2

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.CharPAuxiliary
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem ltOfLtOfLe_5 {n m : ℕ} {w : WittVector p S} (h : n ≤ m) (hw : WittVectorDegrees.ToIMulGeomSumTheory.Z m w) :
    WittVectorDegrees.ToIMulGeomSumTheory.Z n w :=
  fun l hl => hw l (lt_of_lt_of_le hl h)

def addSubgroupWittVector_2 (n : ℕ) : AddSubgroup (WittVector p S) where
  carrier := {w | WittVectorDegrees.ToIMulGeomSumTheory.Z n w}
  add_mem' hx hy := (WittVectorDegrees.subsemiringDep.coeffIdentity_17 hx hy).1
  zero_mem' l _ := by simp
  neg_mem' {w} hw := by
    have e := WittVector.eq_iterate_verschiebung hw
    intro l hl
    show (-w).coeff l = 0
    rw [e, ← iterate_map_neg]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hl

variable (p S) in
def wittVector_85 [CharP S p] : WittVectorDegrees.MulCompatibleAddSubgroups (WittVector p S) where
  F x := addSubgroupWittVector_2 (-x).toNat
  one l hl := by simp at hl
  mul {x y a b} ha hb := ltOfLtOfLe_5 (by omega) (WittVectorDegrees.ToIMulGeomSumTheory.Z.mul ha hb)

theorem monotoneWittVector_6 [CharP S p] : Monotone (wittVector_85 p S).F :=
  fun _ _ hxy _ hw => ltOfLtOfLe_5 (by omega) hw

theorem coeffIdentity_214 {n : ℕ} (x y : WittVector p S) (hy : WittVectorDegrees.ToIMulGeomSumTheory.Z n y) :
    (x + y).coeff n = x.coeff n + y.coeff n := by
  have selImpl : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have e := WittVector.select_add_select_not (fun l => l < n) x
  have h2 : WittVectorDegrees.ToIMulGeomSumTheory.Z n (WittVector.select (fun l => ¬ l < n) x) := fun l hl => by
    rw [selImpl, if_neg (not_not.2 hl)]
  have hs := WittVectorDegrees.subsemiringDep.coeffIdentity_17 h2 hy
  have ex : x + y = WittVector.select (fun l => l < n) x +
      (WittVector.select (fun l => ¬ l < n) x + y) := by
    rw [← add_assoc, e]
  have hd : ∀ l, (WittVector.select (fun l => l < n) x).coeff l = 0 ∨
      (WittVector.select (fun l => ¬ l < n) x + y).coeff l = 0 := by
    intro l
    by_cases hl : l < n
    · exact Or.inr (hs.1 l hl)
    · left; rw [selImpl, if_neg hl]
  rw [ex, WittVector.coeff_add_of_disjoint (h := hd), hs.2, selImpl, selImpl, if_neg (lt_irrefl n),
    if_pos (lt_irrefl n), zero_add]

theorem coeffIdentity_215 {ι : Type} (s : Finset ι) (f : ι → WittVector p S) (n : ℕ)
    (h : ∀ i ∈ s, WittVectorDegrees.ToIMulGeomSumTheory.Z n (f i)) :
    WittVectorDegrees.ToIMulGeomSumTheory.Z n (∑ i ∈ s, f i) ∧ (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun l _ => by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hs := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    have ha := WittVectorDegrees.subsemiringDep.coeffIdentity_17 (h i (Finset.mem_insert_self i s)) hs.1
    exact ⟨ha.1, by rw [ha.2, hs.2]⟩

theorem coeffIdentity_139 [CharP S p] {n : ℕ} (z w : WittVector p S) (hw : WittVectorDegrees.ToIMulGeomSumTheory.Z n w) :
    (z * w).coeff n = z.coeff 0 ^ p ^ n * w.coeff n := by
  have e := WittVector.eq_iterate_verschiebung hw
  set u := w.shift n
  have hu : w.coeff n = u.coeff 0 := by
    rw [e]; simpa using WittVector.iterate_verschiebung_coeff u n 0
  have hm := WittVector.iterate_verschiebung_mul z u 0 n
  simp only [Function.iterate_zero, id_eq, zero_add] at hm
  have hc := WittVector.iterate_verschiebung_coeff
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[n] z * u) n 0
  rw [zero_add] at hc
  rw [hu, e, hm, hc, WittVector.mul_coeff_zero, WittVector.iterate_frobenius_coeff]

theorem evalIdentity_179 {Λ σ : Type} [CommRing Λ] (c : Λ →+* WittVector p S) (a : σ → WittVector p S)
    (Q : MvPolynomial σ Λ) (j : ℕ) :
    (eval₂ c (fun i => WittVectorDegrees.subsemiringDep.algebraicIndependentEqZero j (a i)) Q).coeff 0 = (eval₂ c a Q).coeff 0 := by
  have h : WittVector.truncate (j + 1) (eval₂ c (fun i => WittVectorDegrees.subsemiringDep.algebraicIndependentEqZero j (a i)) Q) =
      WittVector.truncate (j + 1) (eval₂ c a Q) := by
    rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
    congr 1
    funext i
    exact WittVectorDegrees.subsemiringDep.wittVectorIdentity_26 j (a i)
  exact WittVectorDegrees.wittVectorIffCoeff.1 h 0 (Nat.zero_le j)

theorem subsemiringDepEqCoeff_2 (a : WittVector p S) (j : ℕ) :
    WittVectorDegrees.ToIMulGeomSumTheory.Z (j + 1) (a - WittVectorDegrees.subsemiringDep.algebraicIndependentEqZero j a) ∧ (a - WittVectorDegrees.subsemiringDep.algebraicIndependentEqZero j a).coeff (j + 1) = a.coeff (j + 1) := by
  have selImpl : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have htrImpl : WittVectorDegrees.subsemiringDep.algebraicIndependentEqZero j a = WittVector.select (fun l => l ≤ j) a := by
    ext l
    rw [selImpl]
    simp [WittVectorDegrees.subsemiringDep.algebraicIndependentEqZero]
  have e := WittVector.select_add_select_not (fun l => l ≤ j) a
  have hd : a - WittVectorDegrees.subsemiringDep.algebraicIndependentEqZero j a = WittVector.select (fun l => ¬ l ≤ j) a := by
    rw [htrImpl]
    calc a - WittVector.select (fun l => l ≤ j) a
        = (WittVector.select (fun l => l ≤ j) a + WittVector.select (fun l => ¬ l ≤ j) a) -
            WittVector.select (fun l => l ≤ j) a := by rw [e]
      _ = WittVector.select (fun l => ¬ l ≤ j) a := add_sub_cancel_left _ _
  rw [hd]
  refine ⟨fun l hl => ?_, ?_⟩
  · rw [selImpl, if_neg (by omega)]
  · rw [selImpl, if_pos (by omega)]

end Arithmetic.WittVectorMethod.CharPAuxiliary

open MvPolynomial Arithmetic.WittVectorMethod.CharPAuxiliary in
theorem Arithmetic.WittVectorMethod.CharPAuxiliary.primeArithmetic_4 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.WittVectorMethod.CharPAuxiliary.ArithmeticSubmoduleMatrixCondition_17 p := by
  intro p _
  unfold Arithmetic.WittVectorMethod.CharPAuxiliary.ArithmeticSubmoduleMatrixCondition_17 Arithmetic.WittVectorMethod.CharPAuxiliary.CharPWittVectorCondition
  intro hT Λ S σ _ _ _ _ _ c a P j
  set t : σ → WittVector p S := fun i => WittVectorDegrees.subsemiringDep.algebraicIndependentEqZero j (a i) with ht
  set h : σ → WittVector p S := fun i => a i - t i with hh
  have hZImpl : ∀ i, WittVectorDegrees.ToIMulGeomSumTheory.Z (j + 1) (h i) := fun i => (subsemiringDepEqCoeff_2 (a i) j).1
  have hT' := (hT Λ (WittVector p S) σ c (wittVector_85 p S) 0 (j + 1) P.totalDegree t h P monotoneWittVector_6
    (fun x l hl => by simp at hl) (fun i => ⟨fun l hl => by simp at hl,
      ltOfLtOfLe_5 (by simp) (hZImpl i)⟩) le_rfl).2
  have hAevalIdentity_67 : t + h = a := by funext i; simp [hh]
  rw [hAevalIdentity_67] at hT'
  set R := eval₂ c a P - eval₂ c t P - ∑ i, eval₂ c t (pderiv i P) * h i with hR
  have hGt_15 : WittVectorDegrees.ToIMulGeomSumTheory.Z (j + 2) R := ltOfLtOfLe_5 (by simp; omega) hT'
  have htermImpl : ∀ i ∈ (Finset.univ : Finset σ), WittVectorDegrees.ToIMulGeomSumTheory.Z (j + 1) (eval₂ c t (pderiv i P) * h i) :=
    fun i _ => ltOfLtOfLe_5 (by simp) (WittVectorDegrees.ToIMulGeomSumTheory.Z.mul (i := 0) (fun l hl => absurd hl (Nat.not_lt_zero l)) (hZImpl i))
  have hsum := coeffIdentity_215 Finset.univ _ (j + 1) htermImpl
  have hY := WittVectorDegrees.subsemiringDep.coeffIdentity_17 hsum.1 (ltOfLtOfLe_5 (by omega) hGt_15)
  have ePImpl : eval₂ c a P = eval₂ c t P + ((∑ i, eval₂ c t (pderiv i P) * h i) + R) := by
    rw [hR]; ring
  rw [ePImpl, coeffIdentity_214 _ _ hY.1, hY.2, hsum.2, hGt_15 (j + 1) (by omega), add_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeffIdentity_139 _ _ (hZImpl i), ht, evalIdentity_179, (subsemiringDepEqCoeff_2 (a i) j).2]

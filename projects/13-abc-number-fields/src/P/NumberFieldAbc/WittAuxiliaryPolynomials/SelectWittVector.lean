import P.NumberFieldAbc.WittAuxiliaryPolynomials.Count
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction2
import Q.WittVectorsAndTensors.FilteredWittVectors.AddGeMul

section

noncomputable section
open scoped ENNReal

namespace Arithmetic.WittVectorMethod.CharPAuxiliary.TsumMulRightTsumMulLeftTheory

variable (p : ℕ) [Fact p.Prime]

open Classical in
def finsuppWeight_11 {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop)
    (b : Fin s × Fin m →₀ ℕ) : ℝ≥0∞ :=
  if A b then x ^ Finsupp.weight (analyticAtMatrix p) b else 0

theorem eNNRealEqFinsuppWeight {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    eNNReal_3 p x A = ∑' b, finsuppWeight_11 p x A b := rfl

theorem valueNeZero_236 {s m : ℕ} (v : Fin s × Fin m) : analyticAtMatrix p v ≠ 0 := by
  simp [analyticAtMatrix, (Fact.out : p.Prime).ne_zero]

theorem finsuppBound_2 {s m : ℕ} (w : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w}.Finite := by
  refine ((Set.Finite.pi (t := fun _ : Fin s × Fin m => Set.Iic w) fun _ =>
      Set.finite_Iic w).preimage
    Finsupp.equivFunOnFinite.injective.injOn).subset ?_
  intro b hb
  simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Iic]
  intro v
  exact (Finsupp.le_weight _ (valueNeZero_236 p v) b).trans hb

theorem countEqENNReal {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    ∑' w : ℕ, x ^ w * countImpl {b | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧ A b} =
        eNNReal_3 p x A * (1 - x)⁻¹ := by
  simp only [countImpl, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm, eNNRealEqFinsuppWeight, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun b => ?_
  by_cases hA : A b
  · rw [finsuppWeight_11, if_pos hA, ← sumEqPow_2]
    refine tsum_congr fun w => ?_
    by_cases h : Finsupp.weight (analyticAtMatrix p) b ≤ w <;> simp [Set.indicator_apply, h, hA]
  · simp [finsuppWeight_11, Set.indicator_apply, hA]

end Arithmetic.WittVectorMethod.CharPAuxiliary.TsumMulRightTsumMulLeftTheory

end

end

section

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

theorem evalIdentity_179 {Λ σ : Type} [CommRing Λ] (c : Λ →+* WittVector p S)
    (a : σ → WittVector p S)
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
    WittVectorDegrees.ToIMulGeomSumTheory.Z (j + 1) (a - WittVectorDegrees.subsemiringDep.algebraicIndependentEqZero j a) ∧ (a - WittVectorDegrees.subsemiringDep.algebraicIndependentEqZero j a).coeff (j + 1) =
        a.coeff (j + 1) := by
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
theorem Arithmetic.WittVectorMethod.CharPAuxiliary.primeArithmetic_4 : ∀ (p : ℕ) [Fact p.Prime],
    Arithmetic.WittVectorMethod.CharPAuxiliary.ArithmeticSubmoduleMatrixCondition_17 p := by
  intro p _
  unfold Arithmetic.WittVectorMethod.CharPAuxiliary.ArithmeticSubmoduleMatrixCondition_17 Arithmetic.WittVectorMethod.CharPAuxiliary.CharPWittVectorCondition
  intro hT Λ S σ _ _ _ _ _ c a P j
  set t : σ → WittVector p S := fun i => WittVectorDegrees.subsemiringDep.algebraicIndependentEqZero j (a i) with ht
  set h : σ → WittVector p S := fun i => a i - t i with hh
  have hZImpl : ∀ i, WittVectorDegrees.ToIMulGeomSumTheory.Z (j + 1) (h i) := fun i => (subsemiringDepEqCoeff_2 (a i) j).1
  have hT' := (hT Λ (WittVector p S) σ c (wittVector_85 p S) 0
      (j + 1) P.totalDegree t h P monotoneWittVector_6
    (fun x l hl => by simp at hl) (fun i => ⟨fun l hl => by simp at hl,
      ltOfLtOfLe_5 (by simp) (hZImpl i)⟩) le_rfl).2
  have hAevalIdentity_67 : t + h = a := by funext i; simp [hh]
  rw [hAevalIdentity_67] at hT'
  set R := eval₂ c a P - eval₂ c t P - ∑ i, eval₂ c t (pderiv i P) * h i with hR
  have hGt_15 : WittVectorDegrees.ToIMulGeomSumTheory.Z (j + 2) R := ltOfLtOfLe_5 (by simp; omega) hT'
  have htermImpl : ∀ i ∈ (Finset.univ : Finset σ), WittVectorDegrees.ToIMulGeomSumTheory.Z (j + 1) (eval₂ c t (pderiv i P) * h i) :=
    fun i _ => ltOfLtOfLe_5 (by simp) (WittVectorDegrees.ToIMulGeomSumTheory.Z.mul (i := 0)
        (fun l hl => absurd hl (Nat.not_lt_zero l)) (hZImpl i))
  have hsum := coeffIdentity_215 Finset.univ _ (j + 1) htermImpl
  have hY := WittVectorDegrees.subsemiringDep.coeffIdentity_17 hsum.1 (ltOfLtOfLe_5 (by omega) hGt_15)
  have ePImpl : eval₂ c a P = eval₂ c t P + ((∑ i, eval₂ c t (pderiv i P) * h i) + R) := by
    rw [hR]; ring
  rw [ePImpl, coeffIdentity_214 _ _ hY.1, hY.2, hsum.2, hGt_15 (j + 1) (by omega), add_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeffIdentity_139 _ _ (hZImpl i), ht, evalIdentity_179, (subsemiringDepEqCoeff_2 (a i) j).2]

end

end

section

noncomputable section

namespace Arithmetic.WittVectorMethod.CharPAuxiliary

open MvPolynomial WittVectorDegrees

variable {Λ W σ : Type*} [CommRing Λ] [CommRing W] [Fintype σ] [DecidableEq σ]

def mvPolynomialInProof_421 (c : Λ →+* W) (a h : σ → W) : MvPolynomial σ Λ →+ W where
  toFun P := eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i
  map_zero' := by simp
  map_add' P Q := by
    simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]
    abel

theorem mvPolynomialEqEval_14 (c : Λ →+* W) (a h : σ → W) (P : MvPolynomial σ Λ) :
    mvPolynomialInProof_421 c a h P = eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i :=
  rfl

def EvalPderivCondition_3 (c : Λ →+* W) (Ψ : MulCompatibleAddSubgroups W) (κ δ : ℕ) (a h : σ → W) (d : ℕ)
    (P : MvPolynomial σ Λ) :
    Prop :=
  eval₂ c a P ∈ Ψ.F (κ * d) ∧ (∀ k, eval₂ c a (pderiv k P) ∈ Ψ.F (κ * d - κ)) ∧
    mvPolynomialInProof_421 c a h P ∈ Ψ.F (κ * d - 2 * δ)

variable {c : Λ →+* W} {Ψ : MulCompatibleAddSubgroups W} {κ δ : ℕ} {a h : σ → W}

theorem EvalPderivCondition_3.add {d : ℕ} {P Q : MvPolynomial σ Λ}
    (hP : EvalPderivCondition_3 c Ψ κ δ a h d P)
    (hQ : EvalPderivCondition_3 c Ψ κ δ a h d Q) : EvalPderivCondition_3 c Ψ κ δ a h d (P + Q) := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [eval₂_add]; exact add_mem hP.1 hQ.1
  · rw [map_add, eval₂_add]; exact add_mem (hP.2.1 k) (hQ.2.1 k)
  · rw [map_add]; exact add_mem hP.2.2 hQ.2.2

theorem EvalPderivCondition_3.aevalIff (d : ℕ) : EvalPderivCondition_3 c Ψ κ δ a h d 0 := by
  refine ⟨?_, fun k => ?_, ?_⟩ <;> simp

theorem EvalPderivCondition_3.mono (hΨ : Monotone Ψ.F) {d e : ℕ} (hde : d ≤ e) {P : MvPolynomial σ Λ}
    (hP : EvalPderivCondition_3 c Ψ κ δ a h d P) : EvalPderivCondition_3 c Ψ κ δ a h e P := by
  have hle : (κ : ℤ) * d ≤ κ * e := mul_le_mul_of_nonneg_left (by exact_mod_cast hde)
      (by positivity)
  exact ⟨hΨ hle hP.1, fun k => hΨ (by linarith) (hP.2.1 k), hΨ (by linarith) hP.2.2⟩

theorem arithmeticSubmoduleMatrix_39 (hc : ∀ x, c x ∈ Ψ.F 0) (r : Λ) :
    EvalPderivCondition_3 c Ψ κ δ a h 0 (C r) := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · simpa using hc r
  · simp
  · simp [mvPolynomialEqEval_14]

theorem EvalPderivCondition_3.genMvPolynomial (hΨ : Monotone Ψ.F) (integerInProof_19 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ)))
    {d : ℕ} {Q : MvPolynomial σ Λ} (hQ : EvalPderivCondition_3 c Ψ κ δ a h d Q) (i : σ) :
    EvalPderivCondition_3 c Ψ κ δ a h (d + 1) (X i * Q) := by
  obtain ⟨hE, hD, hR⟩ := hQ
  have ha := (integerInProof_19 i).1
  have hh : ∀ k, h k ∈ Ψ.F (-(δ : ℤ)) := fun k => (integerInProof_19 k).2
  have hκ : (0 : ℤ) ≤ κ := Nat.cast_nonneg κ
  have hδ : (0 : ℤ) ≤ δ := Nat.cast_nonneg δ
  have up : ∀ {x : W} {m n : ℤ}, x ∈ Ψ.F m → m ≤ n → x ∈ Ψ.F n := fun hx hmn => hΨ hmn hx
  have hderiv : ∀ k, eval₂ c a (pderiv k (X i * Q)) =
      (if k = i then eval₂ c a Q else 0) + a i * eval₂ c a (pderiv k Q) := by
    intro k
    rw [Derivation.leibniz, eval₂_add, smul_eq_mul, smul_eq_mul, eval₂_mul, eval₂_mul, eval₂_X]
    by_cases hki : k = i
    · subst hki; simp [pderiv_X, add_comm]
    · simp [pderiv_X, Pi.single_apply, hki, Ne.symm hki, add_comm]
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [eval₂_mul, eval₂_X]
    exact up (Ψ.mul ha hE) (by push_cast; linarith)
  · rw [hderiv k]
    refine add_mem ?_ (up (Ψ.mul ha (hD k)) (by push_cast; linarith))
    split_ifs
    · exact up hE (by push_cast; linarith)
    · exact zero_mem _
  · have hsum : ∑ k, eval₂ c a (pderiv k (X i * Q)) * h k =
        eval₂ c a Q * h i + a i * ∑ k, eval₂ c a (pderiv k Q) * h k := by
      simp only [hderiv, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]
    have hrem : mvPolynomialInProof_421 c a h (X i * Q) =
        (a i + h i) * mvPolynomialInProof_421 c a h Q + h i * ∑ k, eval₂ c a (pderiv k Q) * h k := by
      rw [mvPolynomialEqEval_14, mvPolynomialEqEval_14, hsum, eval₂_mul, eval₂_mul, eval₂_X,
          eval₂_X,
        Pi.add_apply]
      ring
    rw [hrem]
    refine add_mem (up (Ψ.mul (add_mem ha (up (hh i) (by linarith))) hR)
        (by push_cast; linarith)) ?_
    exact up (Ψ.mul (hh i) (sum_mem fun k _ => Ψ.mul (hD k) (hh k))) (by push_cast; linarith)

theorem EvalPderivCondition_3.succPowSucc_4 (hΨ : Monotone Ψ.F)
    (integerInProof_19 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ)))
    {d : ℕ} {Q : MvPolynomial σ Λ} (hQ : EvalPderivCondition_3 c Ψ κ δ a h d Q) (i : σ) (b : ℕ) :
    EvalPderivCondition_3 c Ψ κ δ a h (d + b) (X i ^ b * Q) := by
  induction b with
  | zero => simpa using hQ
  | succ b ih =>
    rw [pow_succ', mul_assoc, ← add_assoc]
    exact ih.genMvPolynomial hΨ integerInProof_19 i

theorem sumGtMonomial (hΨ : Monotone Ψ.F) (hc : ∀ x, c x ∈ Ψ.F 0)
    (integerInProof_19 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ))) (m : σ →₀ ℕ) (r : Λ) :
    EvalPderivCondition_3 c Ψ κ δ a h (m.sum fun _ e => e) (monomial m r) := by
  induction m using Finsupp.induction
  next =>
    rw [Finsupp.sum_zero_index, ← C_apply]
    exact arithmeticSubmoduleMatrix_39 hc r
  next x b f _ _ ih =>
    rw [monomial_single_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, add_comm b]
    exact ih.succPowSucc_4 hΨ integerInProof_19 x b

theorem asSumSumInduction : MvPolynomialMonotoneCondition := by
  intro Λ W σ _ _ _ _ c Ψ κ δ g a h P hΨ hc integerInProof_19 hg
  have hP : EvalPderivCondition_3 c Ψ κ δ a h g P := by
    rw [P.as_sum]
    refine Finset.sum_induction _ (EvalPderivCondition_3 c Ψ κ δ a h g) (fun _ _ => EvalPderivCondition_3.add)
      (EvalPderivCondition_3.aevalIff g) fun m hm => ?_
    exact (sumGtMonomial hΨ hc integerInProof_19 m _).mono hΨ ((le_totalDegree hm).trans hg)
  obtain ⟨h1, -, h2⟩ := hP
  rw [mvPolynomialEqEval_14] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

end Arithmetic.WittVectorMethod.CharPAuxiliary

end

end

section

noncomputable section
namespace Arithmetic.WittVectorMethod.CharPAuxiliary
open scoped ENNReal

theorem eNNReal_6 (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞) :
    eNNReal_3 p (s := s) (m := m) x (fun _ => True) = ∏ v : Fin s × Fin m, (1 - x ^ analyticAtMatrix p v)⁻¹ := by
  rw [← WittVectorDegrees.prodIdentity_9]
  unfold eNNReal_3
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin m) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  rw [if_pos trivial, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul]
  rw [← pow_mul, mul_comm]

theorem eNNReal_14 (p : ℕ) [Fact p.Prime] {s m : ℕ} {x : ℝ≥0∞} (hx : x < 1) :
    eNNReal_3 p (s := s) (m := m) x (fun _ => True) ≠ 0 ∧
      eNNReal_3 p (s := s) (m := m) x (fun _ => True) ≠ ⊤ := by
  rw [eNNReal_6]
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ =>
    ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top),
    ENNReal.prod_ne_top fun v _ => ENNReal.inv_ne_top.2 ?_⟩
  have hw : analyticAtMatrix p v ≠ 0 :=
    mul_ne_zero (Nat.succ_ne_zero _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact (tsub_pos_of_lt (pow_lt_one₀ zero_le hx hw)).ne'

def arithmeticSubmoduleMatrix_67 (N : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((N : ℝ)⁻¹)

theorem powIdentity_246 {N : ℕ} (hN : N ≠ 0) : arithmeticSubmoduleMatrix_67 N ^ N = 2⁻¹ := by
  unfold arithmeticSubmoduleMatrix_67
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN),
    ENNReal.rpow_one]

theorem valuePos_106 (N : ℕ) : 0 < arithmeticSubmoduleMatrix_67 N :=
  ENNReal.rpow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) (ENNReal.inv_ne_top.2 two_ne_zero)

theorem oneStrictBound_27 {N : ℕ} (hN : N ≠ 0) : arithmeticSubmoduleMatrix_67 N < 1 := by
  by_contra h
  have h1 : 1 ≤ arithmeticSubmoduleMatrix_67 N ^ N := one_le_pow₀ (not_lt.1 h)
  rw [powIdentity_246 hN] at h1
  exact absurd h1 (by norm_num)

end Arithmetic.WittVectorMethod.CharPAuxiliary

theorem Arithmetic.WittVectorMethod.CharPAuxiliary.primeArithmetic_2 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.WittVectorMethod.CharPAuxiliary.ENNRealENNRealCondition_4 p := by
  intro p _ s l _
  have hN : p ^ 2 ^ l ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hx := Arithmetic.WittVectorMethod.CharPAuxiliary.oneStrictBound_27 hN
  exact ⟨_, Arithmetic.WittVectorMethod.CharPAuxiliary.valuePos_106 _, hx, Arithmetic.WittVectorMethod.CharPAuxiliary.powIdentity_246 hN,
    Arithmetic.WittVectorMethod.CharPAuxiliary.eNNReal_14 p hx⟩

end

end

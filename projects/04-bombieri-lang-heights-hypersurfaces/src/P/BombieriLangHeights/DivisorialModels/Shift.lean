module
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.LiftCondition
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.BombieriLangHeights.DivisorialModels.AlgOfSizeMatrixDet

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.LiftLangCondition_3
open AbcStatement NumberField Height Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl Arithmetic.V.SchemeSetting Variety
open MvPolynomial

def indepInProof_4 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) : FieldCharZeroCharZeroQuotData where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

def shift {P : Pair} {s : ℕ} (t : Fin s → P.K) (I : Fin P.n → Fin s) (S : Finset (Fin P.n)) : Fin P.n → P.K :=
  fun i => if i ∈ S then 1 + t (I i) else t (I i)

private theorem algOfSize_4 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem algOfSize_2 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize g y (0 : K) := by
  classical
  refine ⟨X none, X_ne_zero _, ⟨by rw [totalDegree_X]; exact hg, ?_⟩, by simp⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem algOfSize_5 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize g y (1 : K) := by
  classical
  have hNeInProof : (Finsupp.single none 1 : Option τ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hs : (X none - 1 : MvPolynomial (Option τ) ℤ).support ⊆ {Finsupp.single none 1, 0} := by
    refine (support_sub _ _ _).trans ?_
    rw [support_X, support_one]
    intro a ha
    simp only [Finset.mem_union, Finset.mem_singleton] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ha
  have hc1 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff (Finsupp.single none 1) = 1 := by
    rw [coeff_sub, coeff_X_same, coeff_one, ite_eq_right hNeInProof.symm, sub_zero]
  have hc0 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff 0 = -1 := by
    rw [coeff_sub, coeff_zero_X, coeff_one, ite_eq_left rfl, zero_sub]
  refine ⟨X none - 1, fun h => by simp [h] at hc1, ⟨?_, ?_⟩, by simp⟩
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    omega
  · rw [Finset.sum_subset hs fun a _ ha => by rw [notMem_support_iff.mp ha]; rfl,
      Finset.sum_pair hNeInProof, hc1, hc0]
    calc (1 : ℤ).natAbs + (-1 : ℤ).natAbs = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ g := Nat.pow_le_pow_right two_pos hg

private theorem powLePowRightTwoPos_3 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : AlgebraicIndependentAlgOfSize g P T) : AlgebraicIndependentAlgOfSize g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => algOfSize_4 h (hP.2.2.1 b),
    fun j => ⟨(hP.2.2.2 j).1.trans h, (hP.2.2.2 j).2.trans (Nat.pow_le_pow_right two_pos h)⟩⟩

theorem sqrtBound {G G' : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {s : ℕ} {t : Fin s → P.K} {b : P.K}
    (hG : Lift G G') (hS : SizeCalculus.ModelCondition G) (hP : AlgebraicIndependentAlgOfSize g P T) (hD : HeightBounds.ArithmeticEffectiveFormCondition P T) (hs : s ≤ g)
    (ht : ∀ j, AlgOfSize g (P.x ∘ T) (t j)) (hb : AlgOfSize g (P.x ∘ T) b) :
    (indepInProof_4 P T hP.2.1).FamImpl (G^[3] g) t ∧
      (indepInProof_4 P T hP.2.1).FamImpl (G^[3] g) (fun I : Fin P.n → Fin s => b * arithmeticEqMvPolynomial P.aevalEqPolynomial (t ∘ I)) ∧
      G (G^[3] g) + (P.n + 1) * g ≤ G' g ∧ AlgOfSize (G' g) (P.x ∘ T) b ∧
      (∀ j, AlgOfSize (G' g) (P.x ∘ T) (t j)) ∧
      ∀ (I : Fin P.n → Fin s) (S : Finset (Fin P.n)), (∀ i, AlgOfSize (G' g) (P.x ∘ T) (shift t I S i)) ∧
        AlgOfSize (G' g) (P.x ∘ T) (arithmeticEqMvPolynomial P.aevalEqPolynomial (t ∘ I)) ∧
        AlgOfSize (G' g) (P.x ∘ T) (P.matrixDet (shift t I S)) := by
  classical
  have hgood := hG.1
  have hn : P.n ≤ g := LangCondition_3.gBound_2 hP
  have hg : 1 ≤ g := by obtain ⟨j, -⟩ := P.proper; have := j.pos; have := hP.1; omega
  have hlift : ∀ {i x}, x ≤ G^[i] g → i ≤ 99 → x ≤ G' g := fun hx hi => hG.le hx hi
  have hupImpl : ∀ i, g ≤ G^[i] g := fun i => hgood.bLePow i g
  set E := indepInProof_4 P T hP.2.1
  have hcard : Fintype.card E.τ = P.n := Fintype.card_fin _
  have hfam : ∀ l, E.FamImpl g fun i => P.aevalEqPolynomial l (E.y i) := by
    intro l
    refine ⟨by rw [hcard]; exact hn, by rw [hcard]; exact hn, fun i => ?_⟩
    change AlgOfSize g (P.x ∘ T) (P.aevalEqPolynomial l (P.x (T i)))
    rw [hD i l]
    split_ifs
    · exact algOfSize_5 _ hg
    · exact algOfSize_2 _ hg
  have hjacImpl : ∀ I : Fin P.n → Fin s, AlgOfSize (G^[2] g) (P.x ∘ T) (arithmeticEqMvPolynomial P.aevalEqPolynomial (t ∘ I)) := by
    intro I
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact (hS.2.1 E (G g) (Fin P.n)).2 _ (by rw [Fintype.card_fin]; exact hn.trans (hupImpl 1))
      fun i l => hS.2.2.2.2.2.2.2.1 E g (P.aevalEqPolynomial l) (t (I i)) (hfam l) (ht (I i))
  have hAlgOfSizeEqBy_41 : ∀ I : Fin P.n → Fin s, AlgOfSize (G^[3] g) (P.x ∘ T) (b * arithmeticEqMvPolynomial P.aevalEqPolynomial (t ∘ I)) := by
    intro I
    rw [Function.iterate_succ_apply']
    exact (hS.1 E (G^[2] g) _ _ (algOfSize_4 (hupImpl 2) hb) (hjacImpl I)).2.1
  have hshift : ∀ I S i, AlgOfSize (G g) (P.x ∘ T) (shift t I S i) := by
    intro I S i
    unfold shift
    split_ifs
    · exact (hS.1 E g _ _ (algOfSize_5 _ hg) (ht (I i))).1
    · exact algOfSize_4 (hupImpl 1) (ht (I i))
  refine ⟨⟨by rw [hcard]; exact hn.trans (hupImpl 3), by rw [Fintype.card_fin]; exact hs.trans (hupImpl 3),
    fun j => algOfSize_4 (hupImpl 3) (ht j)⟩, ⟨by rw [hcard]; exact hn.trans (hupImpl 3), ?_, hAlgOfSizeEqBy_41⟩, ?_,
    algOfSize_4 (hlift (hupImpl 0) (by norm_num)) hb, fun j => algOfSize_4 (hlift (hupImpl 0) (by norm_num)) (ht j),
    fun I S => ⟨fun i => algOfSize_4 (hlift (i := 1) (by rw [Function.iterate_one]) (by norm_num)) (hshift I S i),
      ?_, ?_⟩⟩
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact hgood.up (hgood.derivIdealSheafIterate_pow_le (i := 0) (by simpa using hs) (by simpa using hn)) (by norm_num)
  · have h4 : G (G^[3] g) ≤ G^[4] g := by rw [← Function.iterate_succ_apply' G 3]
    have h2 : (P.n + 1) * g ≤ G^[2] g :=
      hgood.mulLeMax (i := 1) (by have := hgood.valuationStrictBound_2 g; simp only [Function.iterate_one]; omega) (hupImpl 1)
    exact hlift (hgood.add_memInProof h4 (hgood.up h2 (by norm_num))) (by norm_num)
  · exact algOfSize_4 (hlift le_rfl (by norm_num)) (hjacImpl I)
  · have h := (LangCondition_3.algOfSizeMatrixDet hgood hS (powLePowRightTwoPos_3 (hupImpl 1) hP) hD
      (algOfSize_4 (hupImpl 1) hb) (hshift I S)).1
    rw [← Function.iterate_add_apply] at h
    exact algOfSize_4 (hlift le_rfl (by norm_num)) h

end Arithmetic.CompleteVarieties.LiftLangCondition_3

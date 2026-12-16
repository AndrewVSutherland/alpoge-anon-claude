module
public import P.EffectiveFunctionFields.PrimitiveElementModels.ValuationConditionArithmetic
public import P.EffectiveFunctionFields.PrimitiveElementModels.HpqPrim

public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_3

open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra

private lemma boundedDegreeMvPolynomial_100 : Bounded 1 (X () : MvPolynomial Unit ℤ) := by
  refine ⟨by rw [totalDegree_X], ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  norm_num

theorem iterateSuccApply : ValuationConditionArithmetic_5 := by
  intro G hG hT E g r t x hFtImpl ht hx hxi M monicInProof_38 hM
  classical
  obtain ⟨⟨⟨phiInProof_4, toSInProof, integralNormalizationInProof, -, quotInProof_4, spanInProof_20, -, -, -, -, hInt, -⟩, -⟩, -, -, -, -, errInProof_14⟩ := hT
  have it : ∀ k, G (G^[k] g) = G^[k + 1] g := fun k => (Function.iterate_succ_apply' G k g).symm
  have xLePow_2 : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => ValuationCondition.powLeSize hG h le_rfl
  have subalgebraBound_2 : ∀ k, g ≤ G^[k] g := fun k => ValuationCondition.bLePow hG k g
  have pos : ∀ k, 1 ≤ G^[k + 1] g := fun k => by
    rw [← it]; have := ValuationCondition.addBound_4 hG (G^[k] g); omega
  have hr : r ≤ g := by simpa using hFtImpl.2.1
  have hFamIdentity_7 : ∀ k, E.FamImpl (G^[k] g) t := fun k => FieldCharZeroCharZeroQuotData.FamImpl.mono' hFtImpl (subalgebraBound_2 k)
  have hx' : ∀ k, AlgOfSize (G^[k] g) E.y x := fun k => algOfSize (subalgebraBound_2 k) hx
  obtain ⟨N, P, inlInr, -, hP⟩ := polynomialEqZero_4 hG hInt quotInProof_4 E (G^[1] g) r t (hFamIdentity_7 1)
    (fun _ : Unit => x) (by simpa using pos 0) (fun _ => hx' 1) fun _ => hxi
  have hm : M.natDegree ≤ G^[10] g := by
    refine (natDegreeBound_9 t M x hM (P ()) (hP ()).1 N inlInr.ne' (hP ()).2.2).trans ?_
    have := (hP ()).2.1.1
    rw [← Function.iterate_add_apply] at this
    simpa using this
  have hpowImpl : ∀ j, j ≤ G^[10] g → AlgOfSize (G^[12] g) E.y (x ^ j) := fun j hj => by
    have hb : Bounded (G^[11] g) ((X () : MvPolynomial Unit ℤ) ^ j) :=
      boundedDegree_15 (by rw [mul_one]; exact hj.trans (xLePow_2 (by norm_num)))
        (boundedDegree_28 boundedDegreeMvPolynomial_100 j)
    rw [← it]
    refine (toSInProof E (G^[11] g) Unit).1 (fun _ => x) _ (fun _ => hx' 11)
      ⟨X () ^ j, 1, hb, ?_, by simp, by simp⟩
    simpa using boundedDegreeMvPolynomial_22 (σ := Unit) (g := G^[11] g) 1 (by simp [Nat.one_le_two_pow])
  have hDepPos_3 : ∀ z : E.K, AlgOfSize (G^[12] g) E.y z →
      IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range t)) z →
      AlgOfSize (G^[13] g) t z := fun z hz hzi => by
    rw [← it]
    refine integralNormalizationInProof E (G^[12] g) (Option (Fin r)) (fun o => o.elim z t) ⟨(hFamIdentity_7 12).1, ?_, ?_⟩
      (algebraicIndependentGtElim hzi)
    · simpa using ValuationCondition.add_memInProof hG (hr.trans (subalgebraBound_2 11)) (pos 10)
    · rintro (_ | k)
      · exact hz
      · exact (hFamIdentity_7 12).2.2 k
  let E' : FieldCharZeroCharZeroQuotData := { K := E.K, τ := Fin r, y := t, indep := ht }
  have hCardEqBy_99 : Fintype.card E'.τ ≤ G^[13] g := by
    simp only [E', Fintype.card_fin]; exact hr.trans (subalgebraBound_2 13)
  have hTopIdentity_9 : E'.FamImpl (G^[13] g) E'.y :=
    ⟨hCardEqBy_99, hCardEqBy_99, fun k => algOfSize (pos 12) (algOfSize_3 t k)⟩
  have hAevalEqAlgebraMap_10 : E'.FamImpl (G^[13] g) fun j : Fin M.natDegree => x ^ (j : ℕ) :=
    ⟨hTopIdentity_9.1, by simpa using hm.trans (xLePow_2 (i := 10) (j := 13) (by norm_num)), fun j =>
      hDepPos_3 _ (hpowImpl j (by have := j.2; omega)) (hxi.pow _)⟩
  have hAevalEqZero : M.eval₂ (aeval t).toRingHom x = 0 := (hM M).2 dvd_rfl
  have hmem : ∀ z ∈ IntermediateField.adjoin (gen t) {x},
      z ∈ Submodule.span (gen t) (Set.range fun j : Fin M.natDegree => x ^ (j : ℕ)) :=
    fun z hz => submoduleMembership_19 t M monicInProof_38 x hAevalEqZero 1 one_ne_zero x (by simp) z hz
  obtain ⟨a, p, q, hxa, hNatDegree_3⟩ := mvPolynomialEqAlgOfSize hG spanInProof_20 quotInProof_4 E' (G^[13] g) M.natDegree x
    (x ^ M.natDegree) hAevalEqAlgebraMap_10 hTopIdentity_9 (hDepPos_3 _ (hpowImpl M.natDegree hm) (hxi.pow _))
    (hmem _ (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _))
  have ha : ∀ j, a j = -aeval t (M.coeff j) := by
    have h0 := valueEqZero_188 t M monicInProof_38 x hM (fun j => a j + aeval t (M.coeff j))
      (fun j => p j + q j * M.coeff j) q (fun j => (hNatDegree_3 j).2.2.2.1)
      (fun j => by
        have h := (hNatDegree_3 j).2.2.2.2
        change aeval t (q j) * a j = aeval t (p j) at h
        rw [map_add, map_mul, ← h]; ring) (by
        simp only [add_mul, Finset.sum_add_distrib]
        rw [← hxa, natDegreeIdentity_8 t M monicInProof_38 x hAevalEqZero]
        ring)
    exact fun j => eq_neg_of_add_eq_zero_left (h0 j)
  have hMc : ∀ j : Fin M.natDegree, Bounded (G^[16] g) (M.coeff j) := fun j => by
    have h1 : AlgOfSize (G^[15] g) E'.y (-a j) := by
      rw [← it]; exact (phiInProof_4 E' (G^[14] g) (a j) (a j) (by rw [← it]; exact (hNatDegree_3 j).1)
        (by rw [← it]; exact (hNatDegree_3 j).1)).2.2.1
    rw [← it]
    refine errInProof_14 E' (G^[15] g) (M.coeff j) (hCardEqBy_99.trans (xLePow_2 (by norm_num))) ?_
    simpa [E', ha] using h1
  refine ⟨hm.trans (xLePow_2 (by norm_num)), fun k => ?_⟩
  rcases lt_trichotomy k M.natDegree with hk | hk | hk
  · exact boundedDegree_15 (xLePow_2 (by norm_num)) (hMc ⟨k, hk⟩)
  · rw [hk, monicInProof_38.coeff_natDegree]
    exact boundedDegreeMvPolynomial_22 1 (Nat.one_le_two_pow)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
    exact ⟨by simp, by simp⟩

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_3

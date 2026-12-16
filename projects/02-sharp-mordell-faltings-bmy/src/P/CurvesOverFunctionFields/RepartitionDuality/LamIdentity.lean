import P.CurvesOverFunctionFields.RepartitionDuality.Polynomial
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli.CoprimePoleTheory

open Arithmetic.FunctionFieldCurves

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem negZero [IrreducibleSubmoduleCondition k F] (hL : CardInjectiveSupportMonomialPrimes) {P : PlaceImpl k F} {E : EqnLocallyOpensToBaseData k F}
    (hE : ∀ Q, Q ≠ P → E Q = 0) {h : F} (hh : h ∈ pImpl k E) {Q : PlaceImpl k F} (hQ : Q ≠ P) :
    Q.oneLeFinrank 0 h := by
  have := (hL.placeCondition k F E h).mp hh Q
  rwa [hE Q hQ, neg_zero] at this

theorem iffAlgebraMapUnfoldVAdd [IrreducibleSubmoduleCondition k F] (hL : CardInjectiveSupportMonomialPrimes) (Q : PlaceImpl k F) {h : F} (hh : Q.oneLeFinrank 1 h) :
    Q.val h = 0 :=
  Q.aevalEqC hL.unfoldVAdd hL.addValuationWithTop hL.ratFunc hL.ratFunc_2 (by simpa using hh)

theorem algebraMapLeTrans [IrreducibleSubmoduleCondition k F] (hL : CardInjectiveSupportMonomialPrimes) (Q : PlaceImpl k F) {h : F} {c : k} {m : ℤ}
    (hm : 0 ≤ m) (hh : Q.oneLeFinrank m (h - algebraMap k F c)) : Q.oneLeFinrank 0 h := by
  have e : h = (h - algebraMap k F c) + algebraMap k F c := by ring
  rw [e]
  exact hL.addValuationWithTop k F Q 0 _ _ (Q.leTransInProof hm hh) (Q.algebraMapInProof_4 hL.ratFunc c)

theorem unfoldMapMul [IrreducibleSubmoduleCondition k F] (hL : CardInjectiveSupportMonomialPrimes) (Q : PlaceImpl k F) {z h : F} (hz : Q.valuationIdentity z = 1) {m : ℤ}
    (hh : Q.oneLeFinrank (m + 1) h) : Q.oneLeFinrank m (h / z) := by
  have hz0Impl : z ≠ 0 := by
    rintro rfl
    rw [Q.valuationEqWithZero] at hz
    exact absurd hz (by norm_num)
  have hi : Q.oneLeFinrank (-1) z⁻¹ := Or.inr (by rw [Q.orderIdentity hL.unfoldVAdd hz0Impl, hz])
  have := Q.algebraMapInProof_3 hL.unfoldVAdd hh hi
  rw [div_eq_mul_inv]
  simpa using this

theorem lamIdentity_44 [IrreducibleSubmoduleCondition k F] (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) (v : Fin 2 → F) (p : Fin 2 → k)
    (valuationAlgebraMap_5 : (∃ Q : PlaceImpl k F, ∀ i, Q.oneLeFinrank 1 (v i - algebraMap k F (p i))) ∧
      ∀ Q : PlaceImpl k F, (∀ i, Q.oneLeFinrank 1 (v i - algebraMap k F (p i))) →
        (∀ Q' : PlaceImpl k F, (∀ i, Q'.oneLeFinrank 1 (v i - algebraMap k F (p i))) → Q' = Q) →
        ∀ i, Q.oneLeFinrank 2 (v i - algebraMap k F (p i)))
    (hP : ∀ Q : PlaceImpl k F, (∀ i, Q.oneLeFinrank 1 (v i - algebraMap k F (p i))) → Q ≠ P) :
    ∃ (S : Finset (PlaceImpl k F)) (τ : PlaceImpl k F → F),
      (∀ Q ∈ S, ∀ i, Q.oneLeFinrank 1 (v i - algebraMap k F (p i))) ∧ (∀ Q ∈ S, Q.oneLeFinrank 0 (τ Q)) ∧
      ∀ E : EqnLocallyOpensToBaseData k F, (∀ Q, Q ≠ P → E Q = 0) → ∃ lam : pImpl k E →ₗ[k] k,
        (∀ h : pImpl k E, (∃ g : MvPolynomial (Fin 2) k, (h : F) = MvPolynomial.aeval v g) →
          lam h = 0) ∧
        (∀ h : pImpl k E, (∀ Q ∈ S, Q.oneLeFinrank 2 (h : F)) → lam h = 0) ∧
        (∀ h : pImpl k E, (∀ Q ∈ S, Q.oneLeFinrank 2 ((h : F) - τ Q)) → lam h = 1) := by
  classical
  obtain ⟨⟨Q, hQ⟩, huniq⟩ := valuationAlgebraMap_5
  have hM := hL.unfoldVAdd
  have hA := hL.addValuationWithTop
  have hC := hL.ratFunc
  have hV := hL.ratFunc_2
  have aevalEqEvalEval : ∀ R : PlaceImpl k F, (∀ i, R.oneLeFinrank 1 (v i - algebraMap k F (p i))) →
      ∀ g : MvPolynomial (Fin 2) k, R.val (MvPolynomial.aeval v g) = MvPolynomial.eval p g :=
    fun R hR g => R.aevalEqC hM hA hC hV
      (mvPolynomialAeval_30 hL R v p (fun i => algebraMapLeTrans hL R zero_le_one (hR i)) hR g)
  by_cases h2 : ∃ Q' : PlaceImpl k F, (∀ i, Q'.oneLeFinrank 1 (v i - algebraMap k F (p i))) ∧ Q' ≠ Q
  · obtain ⟨Q', hQ', hNeInProof⟩ := h2
    refine ⟨{Q, Q'}, fun R => if R = Q then 1 else 0, ?_, ?_, ?_⟩
    · intro R hR
      rcases Finset.mem_insert.mp hR with rfl | hR
      · exact hQ
      · rw [Finset.mem_singleton.mp hR]; exact hQ'
    · intro R _
      show R.oneLeFinrank 0 (if R = Q then (1 : F) else 0)
      split_ifs
      · simpa using R.algebraMapInProof_4 hC 1
      · exact Or.inl rfl
    intro E hE
    have hreg : ∀ R : PlaceImpl k F, (∀ i, R.oneLeFinrank 1 (v i - algebraMap k F (p i))) →
        ∀ h : pImpl k E, R.oneLeFinrank 0 (h : F) := fun R hR h => negZero hL hE h.2 (hP R hR)
    refine ⟨{ toFun := fun h => Q.val (h : F) - Q'.val (h : F), map_add' := ?_, map_smul' := ?_ },
      ?_, ?_, ?_⟩
    · intro h h'
      simp only [Submodule.coe_add]
      rw [Q.addNePadicValRat hM hA hC hV (hreg Q hQ h) (hreg Q hQ h'),
        Q'.addNePadicValRat hM hA hC hV (hreg Q' hQ' h) (hreg Q' hQ' h')]
      ring
    · intro c h
      simp only [Submodule.coe_smul, Algebra.smul_def, RingHom.id_apply]
      rw [Q.algebraMapInProof_2 hM hA hC hV (Q.algebraMapInProof_4 hC c) (hreg Q hQ h),
        Q'.algebraMapInProof_2 hM hA hC hV (Q'.algebraMapInProof_4 hC c) (hreg Q' hQ' h),
        Q.algebraMapEqC hM hA hC hV, Q'.algebraMapEqC hM hA hC hV]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      ring
    · rintro h ⟨g, hg⟩
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hg, aevalEqEvalEval Q hQ g, aevalEqEvalEval Q' hQ' g, sub_self]
    · intro h hh
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [iffAlgebraMapUnfoldVAdd hL Q (Q.leTransInProof (by norm_num) (hh Q (by simp))),
        iffAlgebraMapUnfoldVAdd hL Q' (Q'.leTransInProof (by norm_num) (hh Q' (by simp))), sub_self]
    · intro h hh
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 := hh Q (by simp)
      have h0 := hh Q' (by simp)
      simp only [ite_true] at h1
      simp only [hNeInProof, ite_false, sub_zero] at h0
      rw [Q.aevalEqC hM hA hC hV (c := 1) (by simpa using Q.leTransInProof (by norm_num) h1),
        iffAlgebraMapUnfoldVAdd hL Q' (Q'.leTransInProof (by norm_num) h0), sub_zero]
  · push Not at h2
    have hQ2Impl := huniq Q hQ h2
    have hz := Q.evalIdentity_6 hL.ratFunc_3
    have hz0Impl := Q.aevalIffNeZero hL.ratFunc_3
    refine ⟨{Q}, fun _ => Q.aevalIff_4, ?_, ?_, ?_⟩
    · intro R hR
      rw [Finset.mem_singleton.mp hR]
      exact hQ
    · intro R hR
      rw [Finset.mem_singleton.mp hR]
      show Q.oneLeFinrank 0 Q.aevalIff_4
      exact Or.inr (by rw [hz]; norm_num)
    intro E hE
    have hreg : ∀ h : pImpl k E, Q.oneLeFinrank 0 (h : F) := fun h => negZero hL hE h.2 (hP Q hQ)
    have hq : ∀ h : F, Q.oneLeFinrank 0 h → Q.oneLeFinrank 0 ((h - algebraMap k F (Q.val h)) / Q.aevalIff_4) :=
      fun h hh => unfoldMapMul hL Q hz (by simpa using Q.algebraMapInProof_8 hV hh)
    let periodPairDerivWeierstrassP_2 : F → k := fun h => Q.val ((h - algebraMap k F (Q.val h)) / Q.aevalIff_4)
    refine ⟨{ toFun := fun h => periodPairDerivWeierstrassP_2 h, map_add' := ?_, map_smul' := ?_ }, ?_, ?_, ?_⟩
    · intro h h'
      simp only [Submodule.coe_add, periodPairDerivWeierstrassP_2]
      have e : ((h : F) + h' - algebraMap k F (Q.val ((h : F) + h'))) / Q.aevalIff_4 =
          ((h : F) - algebraMap k F (Q.val h)) / Q.aevalIff_4 +
            ((h' : F) - algebraMap k F (Q.val h')) / Q.aevalIff_4 := by
        rw [Q.addNePadicValRat hM hA hC hV (hreg h) (hreg h'), map_add]
        ring
      rw [e, Q.addNePadicValRat hM hA hC hV (hq _ (hreg h)) (hq _ (hreg h'))]
    · intro c h
      simp only [Submodule.coe_smul, Algebra.smul_def, RingHom.id_apply, periodPairDerivWeierstrassP_2]
      have e : (algebraMap k F c * h - algebraMap k F (Q.val (algebraMap k F c * h))) / Q.aevalIff_4 =
          algebraMap k F c * (((h : F) - algebraMap k F (Q.val h)) / Q.aevalIff_4) := by
        rw [Q.algebraMapInProof_2 hM hA hC hV (Q.algebraMapInProof_4 hC c) (hreg h), Q.algebraMapEqC hM hA hC hV, map_mul]
        ring
      rw [e, Q.algebraMapInProof_2 hM hA hC hV (Q.algebraMapInProof_4 hC c) (hq _ (hreg h)), Q.algebraMapEqC hM hA hC hV]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
    · rintro h ⟨g, hg⟩
      simp only [LinearMap.coe_mk, AddHom.coe_mk, periodPairDerivWeierstrassP_2]
      rw [hg, aevalEqEvalEval Q hQ g]
      refine iffAlgebraMapUnfoldVAdd hL Q (unfoldMapMul hL Q hz ?_)
      simpa using mvPolynomialAeval_30 hL Q v p (fun i => algebraMapLeTrans hL Q zero_le_one (hQ i)) hQ2Impl g
    · intro h hh
      simp only [LinearMap.coe_mk, AddHom.coe_mk, periodPairDerivWeierstrassP_2]
      have h2' := hh Q (by simp)
      rw [iffAlgebraMapUnfoldVAdd hL Q (Q.leTransInProof (by norm_num) h2'), map_zero, sub_zero]
      exact iffAlgebraMapUnfoldVAdd hL Q (unfoldMapMul hL Q hz (by simpa using h2'))
    · intro h hh
      simp only [LinearMap.coe_mk, AddHom.coe_mk, periodPairDerivWeierstrassP_2]
      have h2' := hh Q (by simp)
      have hz1Impl : Q.oneLeFinrank 1 Q.aevalIff_4 := Or.inr (by rw [hz])
      have h1 : Q.oneLeFinrank 1 (h : F) := by
        have e : (h : F) = ((h : F) - Q.aevalIff_4) + Q.aevalIff_4 := by ring
        rw [e]
        exact hA k F Q 1 _ _ (Q.leTransInProof (by norm_num) h2') hz1Impl
      rw [iffAlgebraMapUnfoldVAdd hL Q h1, map_zero, sub_zero]
      apply Q.aevalEqC hM hA hC hV
      have e : (h : F) / Q.aevalIff_4 - algebraMap k F 1 = ((h : F) - Q.aevalIff_4) / Q.aevalIff_4 := by
        rw [map_one, sub_div, div_self hz0Impl]
      rw [e]
      exact unfoldMapMul hL Q hz (by simpa using h2')

end Arithmetic.FunctionFieldCurves.FieldOfModuli.CoprimePoleTheory

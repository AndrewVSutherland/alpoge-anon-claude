module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.PolynomialMvPolynomial
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.NatDegreeCoeffCondition
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.Specialise
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.ExceptionalGtC
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.NormLeEval

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic.V.EffectiveForm PointConditionCondition_2

theorem hcardCharZero : PointConditionCondition_2 := by
  intro G G' hJImpl hT hN _ g ι τ E Ω _ _ _ _ _ _ _ _ v w hcard hvImpl hw
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have logHeightInProof_12 : SizeCalculus.ModelCondition G := hT.1
  obtain ⟨-, toSInProof, -, -, -, spanInProof_20, -, -, -, -, hInt, -⟩ := hT.1
  have hG : ValuationCondition G := hJImpl.1
  obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof, phiInProof_2, aclInProof, reindexFromBlocks, hMulEqMulLeMul_2, artinLSeriesFilter_4, valueEqZero_94, matrixInProof_154⟩ := normLeEval hJImpl g
  have monicInProof_33 : ∀ {a b : ℕ}, a ≤ b → G a ≤ G b := fun h => hG.1 h
  have mono : ∀ {a b : ℕ} {x : Ω}, a ≤ b → AlgOfSize a v x → AlgOfSize b v x :=
    fun hab h => GConditionCondition_2.exceptionalInProof h hab
  have hι : Fintype.card ι ≤ g := by omega
  have hτ : Fintype.card τ ≤ g := by omega
  have hValuationLtOne_3 : AlgebraicIndependent ℚ v := (algebraicIndependentIff v).1 hvImpl
  let B : FieldCharZeroCharZeroQuotData := { K := Ω, τ := τ, y := v, indep := hValuationLtOne_3 }
  let c : Empty → Ω := Empty.elim
  have hFamEqElim : ∀ m, g ≤ m → B.FamImpl m c := fun m hm => ⟨by simp only [B]; omega, by simp, fun l => l.elim⟩
  have hFamEqMono : ∀ m, g ≤ m → B.FamImpl m w := fun m hm => ⟨by simp only [B]; omega, by omega, fun l => mono hm (hw l)⟩
  obtain ⟨r, primesInProof_25, hEmptyLeRfl, hEmptyLeRfl_2, hEmptyLeRfl_3⟩ := hN B g Empty ι c w (hFamEqElim g le_rfl) (hFamEqMono g le_rfl)
  set y : Fin r → Ω := fun k => ∑ i, (primesInProof_25 k i : Ω) * w i
  have hr : r ≤ G g := by simpa using hEmptyLeRfl.2.1
  have hyQ : AlgebraicIndependent ℚ y := algebraicIndependent_23 hEmptyLeRfl_2
  have isAlgebraicInProof_148 : AlgebraicIndependent E y := (algebraicIndependentIff y).2 hyQ
  obtain ⟨ρ, hρ⟩ := algebraMapEqA_9 E Ω
  have hspanImpl : ∀ k, ∃ a : ι → Ω, (∀ j, a j ∈ gen c ∧ AlgOfSize (G (G g)) v (a j)) ∧ y k = ∑ j, a j * w j := by
    intro k
    refine spanInProof_20 B (G g) Empty ι c w (y k) (hFamEqElim _ b1Impl) (hFamEqMono _ b1Impl) (hEmptyLeRfl.2.2 k) ?_
    have e : y k = ∑ i, ((primesInProof_25 k i : gen c)) • w i := by
      simp [y, Algebra.smul_def]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  choose a ha hya using hspanImpl
  let ℓ : Fin r → ι → E := fun k j => ρ ⟨a k j, (ha k j).1⟩
  have hℓ : ∀ k, y k = ∑ i, algebraMap E Ω (ℓ k i) * w i := fun k => by
    rw [hya k]
    simp [ℓ, hρ]
  have hAlgOfSizeIdentity_22 : ∀ k i, AlgOfSize (G (G g)) v (algebraMap E Ω (ℓ k i)) := fun k i => by
    simpa [ℓ, hρ] using (ha k i).2
  have hAevalIdentity_230 : ∀ p : MvPolynomial (Fin r) (gen c), aeval (R := E) y (MvPolynomial.map ρ p) = aeval y p := by
    intro p
    rw [aeval_def, aeval_def, eval₂_map]
    congr 1
    exact RingHom.ext hρ
  have hPolynomialMvPolynomial : ∀ (W : Polynomial (MvPolynomial (Fin r) (gen c))) (x : Ω),
      (W.map (MvPolynomial.map ρ)).eval₂ (aeval (R := E) y).toRingHom x = W.eval₂ (aeval y).toRingHom x := by
    intro W x
    rw [Polynomial.eval₂_map]
    congr 1
    exact RingHom.ext hAevalIdentity_230
  have liftInProof_38 : G g ≤ G (G g) := monicInProof_33 b1Impl
  have hFamIdentity_18 : B.FamImpl (G (G g)) y := ⟨by simp only [B]; omega, by simp; omega,
    fun k => mono (monicInProof_33 b1Impl) (hEmptyLeRfl.2.2 k)⟩
  have hint : ∀ i, ∃ W : Polynomial (MvPolynomial (Fin r) E), W.Monic ∧ W.natDegree ≤ totalDegreeNatDegree G g ∧
      W.eval₂ (aeval y).toRingHom (w i) = 0 := by
    intro i
    obtain ⟨W, maximalIdealValuation_2, hWEqPolynomial, -, hPolynomialGtAlgebraMap⟩ := hInt B (G (G g)) Empty (Fin r) c y (w i) (hFamEqElim _ (b1Impl.trans (monicInProof_33 b1Impl)))
      hFamIdentity_18 (mono (b1Impl.trans (monicInProof_33 b1Impl)) (hw i)) (hEmptyLeRfl_3 i)
    exact ⟨W.map (MvPolynomial.map ρ), maximalIdealValuation_2.map _, Polynomial.natDegree_map_le.trans hWEqPolynomial,
      (hPolynomialMvPolynomial W (w i)).trans hPolynomialGtAlgebraMap⟩
  let u : (ι → ℕ) → Ω := fun t => ∑ i, (t i : Ω) * w i
  have hIsIntegralIdentity_38 : ∀ t, IsIntegral (Algebra.adjoin (gen c) (Set.range y)) (u t) := fun t =>
    IsIntegral.sum _ fun i _ => by rw [← nsmul_eq_mul]; exact (hEmptyLeRfl_3 i).nsmul _
  let : Algebra (MvPolynomial (Fin r) E) Ω := (aeval (R := E) y).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin r) E) Ω) :=
    algebraicIndependent_iff_injective_aeval.1 isAlgebraicInProof_148
  have : Module.IsTorsionFree (MvPolynomial (Fin r) E) Ω := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have hIsIntegralEqBy_24 : ∀ t, IsIntegral (MvPolynomial (Fin r) E) (u t) := by
    intro t
    obtain ⟨p, hm, hp⟩ := hIsIntegralIdentity_38 t
    refine ⟨(p.map hEmptyLeRfl_2.aevalEquiv.symm.toRingHom).map (MvPolynomial.map ρ), (hm.map _).map _, ?_⟩
    rw [show algebraMap (MvPolynomial (Fin r) E) Ω = (aeval (R := E) y).toRingHom from rfl, hPolynomialMvPolynomial,
      Polynomial.eval₂_map]
    convert hp
    ext s
    exact congrArg Subtype.val (hEmptyLeRfl_2.aevalEquiv.apply_symm_apply s)
  let P : (ι → ℕ) → Polynomial (MvPolynomial (Fin r) E) := fun t => minpoly (MvPolynomial (Fin r) E) (u t)
  have hP : ∀ t, (P t).Monic ∧ (P t).eval₂ (aeval y).toRingHom (∑ i, (t i : Ω) * w i) = 0 ∧
      ∀ Q : Polynomial (MvPolynomial (Fin r) E), Q.eval₂ (aeval y).toRingHom (∑ i, (t i : Ω) * w i) = 0 →
        P t ∣ Q := fun t =>
    ⟨minpoly.monic (hIsIntegralEqBy_24 t), by
      have := minpoly.aeval (MvPolynomial (Fin r) E) (u t)
      rw [Polynomial.aeval_def] at this
      exact this,
      fun Q hQ => minpoly.isIntegrallyClosed_dvd (hIsIntegralEqBy_24 t) (by rw [Polynomial.aeval_def]; exact hQ)⟩
  have prodMulDistribHprod : ∀ t : ι → ℕ, (∀ i, t i ≤ resultantIffRoots G g) → (hNeBoundedDegree ℓ (P t) t).totalDegree ≤ 2 * cardInProof_41 G g ∧
      ∀ β, Exceptional (cardInProof_29 G g) fun _ : Unit => (hNeBoundedDegree ℓ (P t) t).coeff β := by
    intro t ht
    have hMBound : resultantIffRoots G g + 1 + Fintype.card ι ≤ resultantIffRoots G g * g + totalDegreeNatDegree G g := by
      have h1 : g < G g := by have := hG.2 g; nlinarith [Nat.lt_pow_self (show 1 < g + 2 by omega) (n := g + 2)]
      rcases Nat.eq_zero_or_pos g with h0 | h0
      · subst h0
        have : resultantIffRoots G 0 = 1 := by simp [resultantIffRoots]
        have h2 : G 0 < G (G 0) := by have := hG.2 (G 0); nlinarith [Nat.lt_pow_self (show 1 < G 0 + 2 by omega) (n := G 0 + 2)]
        omega
      · have : resultantIffRoots G g ≤ resultantIffRoots G g * g := Nat.le_mul_of_pos_right _ h0
        omega
    have hb : Bounded (resultantIffRoots G g + 1 + Fintype.card ι) (∑ i, C (t i : ℤ) * X i : MvPolynomial ι ℤ) := by
      have := LiftCondition_7.boundedDegreeMembership_2 (g := resultantIffRoots G g + 1) Finset.univ (fun i => (C (t i : ℤ) * X i : MvPolynomial ι ℤ))
        fun i _ => LiftCondition_7.boundedDegree_3 (ValuationConditionPointCondition.boundedDegreeMvPolynomial_4 _ (by
          simpa using (ht i).trans (Nat.lt_two_pow_self).le)) (ValuationConditionPointCondition.boundedDegreeMvPolynomial i)
      simpa using this
    have hq : QuotOfSize (resultantIffRoots G g * g + totalDegreeNatDegree G g) w (u t) :=
      ⟨_, 1, ValuationConditionPointCondition.boundedDegree hMBound hb, ValuationConditionPointCondition.boundedDegreeMvPolynomial_4 1 (by simpa using Nat.one_le_two_pow), by simp, by simp [u]⟩
    have hu : AlgOfSize (arithmeticAllDegreesForm_5 G g) v (u t) := (toSInProof B _ ι).1 w (u t) (fun l => mono b4Impl (hw l)) hq
    have hFamIdentity_21 : B.FamImpl (arithmeticAllDegreesForm_5 G g) y := ⟨by simp only [B]; omega, by simp; omega,
      fun k => mono (by omega) (hEmptyLeRfl.2.2 k)⟩
    obtain ⟨Q, isMaximalInProof_12, hNatDegreeLeN_2, hQc, hAevalGtElim⟩ := hInt B (arithmeticAllDegreesForm_5 G g) Empty (Fin r) c y (u t) (hFamEqElim _ (by omega)) hFamIdentity_21 hu
      (hIsIntegralIdentity_38 t)
    obtain ⟨hNatDegreeLeN, hPc, hPs⟩ := natDegreeLeCoeff_3 logHeightInProof_12 hG B (σ := Fin r) (m := coeToRingHomInProof G g) (P := P t)
      (Q := Q.map (MvPolynomial.map ρ)) (hP t).1 (isMaximalInProof_12.map _) ((hP t).2.2 _ (by rw [hPolynomialMvPolynomial]; exact hAevalGtElim))
      (by simp only [B]; omega) (by simp; omega) (Polynomial.natDegree_map_le.trans hNatDegreeLeN_2)
      (fun k => by rw [Polynomial.coeff_map]; exact (GConditionCondition_2.algebraMapLeTotalDegree _ _).trans (hQc k).1)
      (fun k α => by rw [Polynomial.coeff_map, MvPolynomial.coeff_map, hρ]; exact (hQc k).2 α)
    obtain ⟨hdegImpl, heightLeFinrank⟩ := totalDegreeLeAlgOfSize toSInProof B ℓ (P t) t (m := cardInProof_41 G g) (by omega) (by omega)
      (fun i => (ht i).trans aclInProof) (by omega) (fun k => (hPc k).trans reindexFromBlocks) (fun k i => mono hMulEqMulLeMul_2 (hAlgOfSizeIdentity_22 k i)) hPs
    exact ⟨hdegImpl, fun β => exceptionalGtC hvImpl (heightLeFinrank β)⟩
  have hD1 : 1 ≤ totalDegreeNatDegree G g := b3Impl
  have hCardEqPowLePowRight : totalDegreeNatDegree G g ^ Fintype.card ι ≤ resultantIffRoots G g := Nat.pow_le_pow_right hD1 hι
  let box : Finset (ι → ℕ) := Fintype.piFinset fun _ => Finset.range (totalDegreeNatDegree G g ^ Fintype.card ι + 1)
  have hCardEqHY : ∀ t ∈ box, ∀ i, t i ≤ resultantIffRoots G g := fun t ht i =>
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 ht i))).trans hCardEqPowLePowRight
  let d := 2 * cardInProof_41 G g
  let evalIdentity_65 : Finset (ι → ℕ) := Fintype.piFinset fun _ => Finset.range (d + 1)
  let V : Finset E := insert 0 (box.biUnion fun t =>
    evalIdentity_65.image fun e => (hNeBoundedDegree ℓ (P t) t).coeff (Finsupp.equivFunOnFinite.symm e))
  let s : Finset (MvPolynomial ι E) := box.image fun t => hNeBoundedDegree ℓ (P t) t
  have hOneBound_40 : 1 ≤ G' g := by omega
  have hBoxEqBy_2 : box.card ≤ (resultantIffRoots G g + 1) ^ g := by
    simp only [box, Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hι)
  have hEvalIdentityEqBy : evalIdentity_65.card ≤ (2 * cardInProof_41 G g + 1) ^ g := by
    simp only [evalIdentity_65, d, Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ]
    exact Nat.pow_le_pow_right (by omega) hι
  have hRangeEqOneLePow : 1 ≤ (2 * cardInProof_41 G g + 1) ^ g := Nat.one_le_pow _ _ (by omega)
  refine ⟨V, s, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · refine (Finset.card_insert_le _ _).trans ?_
    refine le_trans (Nat.add_le_add_right (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ =>
      Finset.card_image_le)) 1) ?_
    rw [Finset.sum_const, smul_eq_mul]
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul hBoxEqBy_2 hEvalIdentityEqBy) 1) matrixInProof_154
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact GConditionCondition_2.exceptionalInProof ⟨X (), X_ne_zero _, ValuationConditionPointCondition.boundedDegreeMvPolynomial (), by simp⟩ hOneBound_40
    · obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hx
      exact GConditionCondition_2.exceptionalInProof ((prodMulDistribHprod t (hCardEqHY t ht)).2 _) artinLSeriesFilter_4
  · exact Finset.card_image_le.trans (hBoxEqBy_2.trans (le_trans (Nat.le_mul_of_pos_right _ hRangeEqOneLePow) (by omega)))
  · intro q hq
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    refine ⟨(prodMulDistribHprod t (hCardEqHY t ht)).1.trans valueEqZero_94, fun α => ?_⟩
    by_cases hα : α ∈ (hNeBoundedDegree ℓ (P t) t).support
    · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image.2 ⟨α, ?_, by simp⟩⟩)
      refine Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
      exact (Finsupp.le_degree i α).trans ((le_totalDegree hα).trans (prodMulDistribHprod t (hCardEqHY t ht)).1)
    · rw [notMem_support_iff.1 hα]
      exact Finset.mem_insert_self _ _
  · intro L _ _ x
    constructor
    · intro hx
      refine algebraicClosureCharZero hℓ hint P hP fun t ht => hx _ (Finset.mem_image_of_mem _ ?_)
      exact Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le (ht i))
    · intro hspImpl q hq
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hq
      refine hspImpl _ ?_
      rw [aevalEqInr]
      have e : (fun k => ∑ i, algebraMap E Ω (ℓ k i) * w i) = y := funext fun k => (hℓ k).symm
      rw [e]
      exact (hP t).2.1

end Corollaries.LogCotangent

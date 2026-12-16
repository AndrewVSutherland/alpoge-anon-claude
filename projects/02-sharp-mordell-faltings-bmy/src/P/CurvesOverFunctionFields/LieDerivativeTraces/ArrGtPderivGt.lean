import P.CurvesOverFunctionFields.PluriformReduction.Isomorphic

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open scoped Classical NNReal

theorem arrGtPderivGt : RedConditionDerivationCondition := by
  intro cl arrGt co lo pderivGt rc fractionRingAlgebraMap ratFuncEqTop L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a D N hI hf n hn e r q τ hq hon he ⟨m, hm, hτ⟩
  have aevalEqPolynomial := fun i => (fractionRingAlgebraMap L Ω F t ht hg X b S M hM d a i hI.log hf hI.lift (hI.size i)).2 n
  have submoduleMatrix_20 : ∀ j i, M.mvPolynomialEqEval_2 X n i (q j) ≤ 1 := fun j => (univBound hM arrGt ht hg hn (hq j) 1).1 ((sumBound_8 hon).1 j).le
  have isOpenMemTarget : ∀ x ∈ D, ∀ h, (∀ i, M.mvPolynomialEqEval_2 X n i h ≤ 1) → (∀ y ∉ D, y.oneLeFinrank (-(n * X.K y)) h) → ∀ j,
      CondSuccCondition b.1 (prodGt X n (cenImpl M x) x j (lieSub X n a h))
        (prodGt_12 S n (redPar M) (M.sp x) j (lieSubValuationIdentity S n (redInProof_2 M a) (M.ratFuncEqTop X n h))) := fun x hx h hvImpl hr j => by
    rw [← show M.ratFuncEqTop X n (lieSub X n a h) = _ from funext fun i => (aevalEqPolynomial i h (hvImpl i)).2]
    refine (rc L Ω F t ht hg X b S M hM x (hI.marks.2.1 x hx)).2.2.2.2.2 n _ (aevalEqPolynomial _ h (hvImpl _)).1 (fun y hy e => ?_) j
    have hyDImpl : y ∉ D := fun hyDImpl => hy (hI.marks.1 hyDImpl hx e)
    exact (((lo Ω F X d a hI.lift).2 y _ (y.evalIdentity_6 cl.ratFunc_3)).2.1 (hI.rangeMemNonunits.2 y hyDImpl) h).2 n (hr y hyDImpl)
  have instValuationSubringMax := fun x hx j => isOpenMemTarget x hx (q j) (submoduleMatrix_20 j) fun y _ => by simpa using (coeffIff_2 cl).1 (hq j) y
  have tail := fun j i => sumIdentity_92 hM (n := n) (i := i) D fun x hx => sumIdentity_92 hM (Finset.range N) fun l _ =>
    etaleCoordinatesSmulDivAssocLe hM (instValuationSubringMax x hx j (valuationSubringInProof_2 l)) ((he x hx).2 l i)
  have auxTerm : ∀ j j', ∃ l : L, CondSuccCondition b.1 (m j j') l := fun j j' => by
    refine ((pderivGt L Ω F t ht hg X b S M hM).1 _).1 (((sumBound_8 hon).2 (m j) j').trans ?_)
    rw [univBound hM arrGt ht hg hn (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hq l)),
      ← sub_eq_iff_eq_add.2 (hm j)]
    exact fun i => (subIdentity_79 hM (aevalEqPolynomial i _ (submoduleMatrix_20 j i)).1 (tail j i).1).1
  choose m' hm' using auxTerm
  refine ⟨_, ?_, Matrix.of m', fun j => funext fun i => ?_, rfl⟩
  · rw [hτ]
    refine (sumMembership_18 _ fun j _ => hm' j j).add (sumMembership_18 _ fun x hx => sumMembership_18 _ fun j _ =>
      (isOpenMemTarget x hx _ ((he x hx).2 j) (fun y hy => ?_) _).intermediateFieldGt
        (((ratFuncEqTop L Ω F t ht hg X b S M hM d a D N hI hf).2.1 x hx).mul (arithmeticInProof_90 _)))
    have hNeInProof : y ≠ x := fun h => hy (h ▸ hx)
    simpa [Finsupp.single_eq_of_ne hNeInProof] using (coeffIff_2 cl).1 ((he x hx).1 j).1 y
  · have hd := sumIdentity_92 hM (n := n) (i := i) Finset.univ fun l _ => etaleCoordinatesSmulDivAssocLe hM (hm' j l) (submoduleMatrix_20 l i)
    have := (addIdentity_345 hM hd.1 (tail j i).1).2
    rw [hd.2, (tail j i).2, ← hm j, (aevalEqPolynomial i _ (submoduleMatrix_20 j i)).2] at this
    simpa [Finset.sum_apply] using this

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces

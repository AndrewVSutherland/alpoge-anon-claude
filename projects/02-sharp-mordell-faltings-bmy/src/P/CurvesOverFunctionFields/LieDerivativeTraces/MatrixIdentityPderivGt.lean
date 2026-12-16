import P.CurvesOverFunctionFields.PluriformReduction.Isomorphic

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open scoped Classical NNReal

theorem matrixIdentityPderivGt : RedConditionCondition_2 := by
  intro cl matrixIdentity_5 co lo pderivGt rc fractionRingAlgebraMap L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a D N hI hf
  have le := fun i => hM.aevalEqPolynomial i a (fun c => by rw [hI.lift c, hM.ext]; exact hI.log c) (hI.size i)
  have aevalEqPolynomial := fun i => (fractionRingAlgebraMap L Ω F t ht hg X b S M hM d a i hI.log hf hI.lift (hI.size i)).1
  have reg : ∀ y ∉ D, ∀ h, y.oneLeFinrank 0 h → y.oneLeFinrank 0 (a h) := fun y hy h =>
    (((lo Ω F X d a hI.lift).2 y _ (y.evalIdentity_6 cl.ratFunc_3)).2.1 (hI.rangeMemNonunits.2 y hy) h).1
  have cbImpl := fun β : S.endInProof => co L _ (S.X _) β.2 (redPar M β) (hM.par β).2.1
  have logLeLogHeight : ∀ x ∈ D, ∀ j, CondSuccCondition b.1 (x.aevalEqZero_4 (cenImpl M x) j (a (cenImpl M x))) ((M.sp x).2.aevalEqZero_4 (redPar M (M.sp x)) j
      (redInProof_2 M a (M.sp x).1 * (S.X _).D (redPar M (M.sp x)))) := fun x hx j => by
    obtain ⟨-, -, h1, h2, h3, -⟩ := rc L Ω F t ht hg X b S M hM x (hI.marks.2.1 x hx)
    have := h3 _ ((le _ _).trans h1.le) (fun y hy e => reg y (fun hyDImpl => hy (hI.marks.1 hyDImpl hx e)) _
      (y.subEqAddNeg cl.unfoldVAdd cl.addValuationWithTop ((hM.par _).1.1 y (Or.inl e)) (y.algebraMapInProof_4 cl.ratFunc _))) j
    rwa [aevalEqPolynomial _ _ h1.le, h2] at this
  have node : ∀ β ∈ S.rangeBound, a (M.par β) / M.par β ∈ M.idealMvPowerSeries β ∧
      M.red β.1 (a (M.par β) / M.par β) = redPar M β ^ (-1 : ℤ) * (redInProof_2 M a β.1 * (S.X _).D (redPar M β)) := by
    intro β hβ
    obtain ⟨c, c0, -, hc⟩ := (hM.par β).2.2 hβ
    obtain ⟨p0, hValueNeZero_39⟩ := mul_ne_zero_iff.1 (hc ▸ (map_ne_zero (algebraMap Ω F)).2 c0)
    have v1 : ∀ i, M.v i (a (M.par β) / M.par β) ≤ 1 := fun i => by
      rw [map_div₀]
      exact div_le_one_of_le₀ (le i _) (by simp)
    refine ⟨⟨fun y hy => ?_, v1 _, v1 _⟩, ?_⟩
    · have hyDImpl : y ∉ D := fun h => hI.marks.2.1 y h (hy.elim (· ▸ hβ) (· ▸ S.topMemRangeBound.2 hβ))
      have h1 := (hM.par β).1.1 y hy
      have h2 := (y.valuationIdentityIff hValueNeZero_39).1 ((hM.par (S.topInProof β)).1.1 y (M.overIff.2 hy))
      have h3 := cl.unfoldVAdd Ω F y _ _ p0 hValueNeZero_39
      rw [hc, cl.ratFunc Ω F y c c0] at h3
      have h4 := (y.valuationIdentityIff p0).1 h1
      simpa [div_eq_mul_inv] using y.algebraMapInProof_3 cl.unfoldVAdd (reg y hyDImpl _ h1) (y.inrOrderIdentity cl p0 (by omega))
    · rw [hM.toValuationAlgebraMapInjRedData.redIdentity_3 ((le _ _).trans (hM.par β).1.2.1) (matrixIdentity_5.coord L Ω F t ht X b S M hM.pre β).2.2.1,
        aevalEqPolynomial _ _ (hM.par β).1.2.1, zpow_neg_one, div_eq_inv_mul, redPar]
  have val : ∀ β ∈ S.rangeBound, ∀ y, M.Over y β →
      CondSuccCondition b.1 (y.val (a (M.par β) / M.par β)) (hkjInProof S (redInProof_2 M a) (redPar M) β) := fun β hβ y hy => by
    obtain ⟨h1, h2⟩ := hM.value β _ (node β hβ).1
    have := h2 y hy
    rwa [(cbImpl β).2.2.2.2.2.2.1 _ h1, (node β hβ).2, (cbImpl β).2.2.1] at this
  refine ⟨fun β => ⟨(hM.par β).2.1, ?_⟩, fun x hx => logLeLogHeight x hx 1, fun β hβ c hc => ?_⟩
  · split_ifs with c1 c2
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 c1
      refine ((cbImpl _).2.2.2.2.1 _ _).2 fun l hl => (logLeLogHeight x hx l).isomorphicImpl ?_
      rw [((co Ω F X x _ (hI.rangeMemNonunits.1 x hx).1).2.2.2.2.1 _ _).1 (hI.rangeMemNonunits.1 x hx).2 l hl]
      simp [CondSuccCondition]
    · refine ((cbImpl _).2.2.2.2.1 _ _).2 fun l hl => ?_
      have := ((cbImpl _).2.2.2.2.1 _ _).1 (hM.value β _ (node β c2).1).1 (l - 1) (by omega)
      rw [(node β c2).2, (cbImpl β).2.2.1] at this
      simpa using this
    · rw [redPar, ← aevalEqPolynomial _ _ (hM.par β).1.2.1]
      refine (hM.value β _ ⟨fun y hy => reg y (fun h => c1 (Finset.mem_image.2 ⟨y, h, ?_⟩)) _ ((hM.par β).1.1 y hy),
        (le _ _).trans (hM.par β).1.2.1, (le _ _).trans (hM.par β).1.2.2⟩).1
      exact hy.elim id fun h => h.trans (S.rangeBoundIffTop.1 c2)
  · obtain ⟨y, hy⟩ := hM.hitImpl β
    have hβ' := S.topMemRangeBound.2 hβ
    have := (val β hβ y hy).add (val _ hβ' y (M.overIff.2 hy))
    obtain ⟨c', c0, -, hc'⟩ := (hM.par β).2.2 hβ
    obtain ⟨p0, hValueNeZero_39⟩ := mul_ne_zero_iff.1 (hc' ▸ (map_ne_zero (algebraMap Ω F)).2 c0)
    have e : a (M.par β) / M.par β + a (M.par (S.topInProof β)) / M.par (S.topInProof β) = algebraMap Ω F (d c / c) := by
      rw [map_div₀, ← hI.lift c, ← show _ = algebraMap Ω F c from hc, a.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    rwa [← y.addNePadicValRat cl.unfoldVAdd cl.addValuationWithTop cl.ratFunc cl.ratFunc_2 ((node β hβ).1.1 y hy)
      ((node _ hβ').1.1 y (M.overIff.2 hy)), e, y.algebraMapEqC cl.unfoldVAdd cl.addValuationWithTop cl.ratFunc cl.ratFunc_2] at this

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces

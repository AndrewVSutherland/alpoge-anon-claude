import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

theorem hMRangeBound : ArithmeticLocCondition_11 := by
  intro T hI hm L Ω F _ _ _ _ _ _ t₀ hB X b S M hM E c C I sp p hE hc hs hM'
  have hC := T.evalEqPow.aevalEqAlgebraMap
  refine ⟨fun β => ?_, fun e a ha => ?_⟩
  · refine congrArg₂ (· / ·) ?_ (congrArg X.D (hs.toLexIdentity β))
    by_cases h : β ∈ S.rangeBound
    · exact ((if_pos ((hs.nodes.1 β).mpr h)).trans (hs.toLexIdentity β)).trans (if_pos h).symm
    · exact (if_neg (mt (hs.nodes.1 β).mp h)).trans (if_neg h).symm
  have n1 := (hE _ e.2).1
  have n2Impl := (hs.nodes.1 _).mpr n1
  obtain ⟨-, -, j1Impl, j2Impl, hValuationSubringGtPowerSeries, -⟩ := hI L Ω F t₀ hB X b _ _ hM' (S.toLexIdentity C e.1)
  have op : I.topPos.topInProof (S.toLexIdentity C e.1) = S.placeInlInr C e none := I.head e
  have polynomialMvPolynomial := (hc e).idealMembership.2 n1
  have cbImpl : b.1 (c e.1) ≠ 0 := (zero_le.trans_lt polynomialMvPolynomial).ne'
  have c0 : c e.1 ≠ 0 := (map_ne_zero _).mp cbImpl
  have c1 : algebraMap Ω F (c e.1) ≠ 0 := (map_ne_zero _).mpr c0
  have x0 : M.par e.1 ≠ 0 := fun h => by simpa [h] using (T.loc.coord L Ω F t₀ hB X b S M hM e.1).2.2.1
  have pxImpl : (M.isIntegralAdjoin I sp p).par (S.toLexIdentity C e.1) = M.par e.1 := hs.toLexIdentity _
  have pyImpl : (M.isIntegralAdjoin I sp p).par (I.topPos.topInProof (S.toLexIdentity C e.1)) = algebraMap Ω F (c e.1) / M.par e.1 := by
    rw [op]
    exact (hs.inf e).trans (by rw [(hc e).coord, inv_div])
  have morGt : (M.isIntegralAdjoin I sp p).v (I.topPos.topInProof (S.toLexIdentity C e.1)).1 = (C e).m := by rw [op]; rfl
  have sub : ∀ a ∈ M.idealMvPowerSeries e.1, a ∈ (M.isIntegralAdjoin I sp p).ring hC (S.toLexIdentity C e.1) := fun a h =>
    ⟨fun x hx => h.1 x ((hs.cut e none x).mp (op ▸ (M.isIntegralAdjoin I sp p).overIff.mpr hx)).1, h.2.1,
      morGt ▸ (hc e).mid.2 a h⟩
  have cs : ∀ e₀, b.1 e₀ ≤ b.1 (c e.1) → algebraMap Ω F (e₀ / c e.1) ∈ (M.isIntegralAdjoin I sp p).ring hC (S.toLexIdentity C e.1) :=
    fun e₀ h => (M.isIntegralAdjoin I sp p).algebraMapMembership_3 hC hM'.toValuationAlgebraMapInjRedData _ (by
      rw [map_div₀]
      exact div_le_one_of_le₀ h zero_le)
  have up : ∀ a, ParTopCondition M e.1 a → ParTopCondition (M.isIntegralAdjoin I sp p) (S.toLexIdentity C e.1) a := by
    rintro _ ⟨u, hu, v, hvImpl, rfl⟩
    obtain ⟨d, -, -, d2⟩ := (hM.par e.1).2.2 n1
    have d3 := congrArg (M.v (S.topInProof e.1).1) d2
    rw [map_mul, (T.loc.coord L Ω F t₀ hB X b S M hM _).2.2.1, mul_one, hM.ext] at d3
    refine ⟨u, sub u hu, _, mul_mem (cs d (d3 ▸ polynomialMvPolynomial.le)) (sub v hvImpl), ?_⟩
    rw [pxImpl, pyImpl, map_div₀, ← d2]
    field_simp
  obtain ⟨l, l1, l2Impl⟩ := hm L Ω F t₀ hB X b _ _ hM' _ n2Impl
  have addBound_2 : ∀ e₀, b.1 e₀ ≤ 1 → (ParTopCondition (M.isIntegralAdjoin I sp p) (S.toLexIdentity C e.1) (algebraMap Ω F e₀) ↔ b.1 e₀ ≤ b.1 (c e.1)) :=
    fun e₀ h => by
    have := (hc e).mid.1.algebraMapEqMax c0 0
    rw [map_zero, sub_zero, map_zero, max_eq_left zero_le] at this
    rw [(l2Impl _ ((M.isIntegralAdjoin I sp p).algebraMapMembership_3 hC hM'.toValuationAlgebraMapInjRedData _ h)).2, pxImpl, morGt, this, Algebra.algebraMap_eq_smul_one,
      map_smul, l1, smul_eq_mul, mul_one]
  constructor
  · intro h
    obtain ⟨e₀, h0, u, hu, v, hvImpl, e1⟩ := (T.loc.split L Ω F t₀ hB X b S M hM e.1).2 a ha
    have h2 : ParTopCondition M e.1 (a - algebraMap Ω F e₀) := ⟨u, hu, v, hvImpl, by rw [e1]; ring⟩
    refine ⟨e₀, (addBound_2 e₀ h0).mp ?_, h2⟩
    convert j1Impl _ _ h (j2Impl _ (neg_mem (one_mem ((M.isIntegralAdjoin I sp p).ring hC _))) _ (up _ h2)) using 1
    ring
  · rintro ⟨e₀, h0, h⟩
    simpa using j1Impl _ _ (up _ h) ((addBound_2 e₀ (h0.trans (hc e).idealMembership.1.le)).mpr h0)

end Arithmetic.Parshin.Loc

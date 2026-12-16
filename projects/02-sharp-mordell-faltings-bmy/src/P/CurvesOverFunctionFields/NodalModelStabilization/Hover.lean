import P.CurvesOverFunctionFields.NodalModelStabilization.CenterInvariant

noncomputable section

namespace Arithmetic.FunctionFieldCurves.SkelParTheory

open scoped Classical

open InjOnOfInjectiveInjIffTheory in
theorem hoverInProof : CanonConditionSpanConditionCondition := by
  intro _ _ polynomialInProof_117 hDS hDL L Ω F _ _ _ _ _ _ t hB X b S M hM T hT
  obtain ⟨D, hcov, hspImpl⟩ := hDS L Ω F S T hT
  obtain ⟨sp, hoverImpl⟩ := hspImpl M
  obtain ⟨p, hp⟩ := polynomialInProof_117 L Ω F t hB X b S M hM T hT
  obtain ⟨equationInProof, hRangeInclusion⟩ := hDL L Ω F t hB X b S M hM T D sp p hT hcov (hoverImpl p)
  have hExpIdentity_5 := hM.toValuationAlgebraMapInjRedData
  have hParEqToExt : ∀ β : D.topPos.endInProof, (S.topInProof (S.toExtInProof_4 T β)).1 ∈ T → (M.endInProof_2 D sp p).par β = p (S.toExtInProof_4 T β) :=
    fun β h => if_pos h
  have hParIdentity_4 : ∀ β : D.topPos.endInProof, (S.topInProof (S.toExtInProof_4 T β)).1 ∉ T → (M.endInProof_2 D sp p).par β = M.par (S.toExtInProof_4 T β) :=
    fun β h => if_neg h
  have hfv : ∀ η : S.endInProof, η ∈ S.rangeBound → (S.topInProof η).1 ∈ T → S.signIdentity η ≠ η → ∃ c : Ω, M.v (S.signIdentity η).1 (p η) = b.1 c ∧
      c ≠ 0 ∧ b.1 c < 1 ∧ logLeNatAbs (b.1 c) = M.differentialEqAevalAeval η ∧ p η * p (S.signIdentity η) = algebraMap Ω F c := by
    intro η hη hj hNeInProof
    obtain ⟨c, hc0, hc1, hlg, hpc⟩ := (hp η hη hj).2 hNeInProof
    have hfnImpl : S.signIdentity η ∈ S.rangeBound := (signIdentityIdentity_2 S η).resolve_left hNeInProof
    have hFEqMvPolynomial : (S.topInProof (S.signIdentity η)).1 ∈ T := by rw [topIdentity_34]; exact hj
    have h1 : M.v (S.signIdentity η).1 (p (S.signIdentity η)) = 1 := ((hp _ hfnImpl hFEqMvPolynomial).1).2.1
    refine ⟨c, ?_, hc0, hc1, hlg, hpc⟩
    have := congrArg (M.v (S.signIdentity η).1) hpc
    rw [Valuation.map_mul, h1, mul_one, hExpIdentity_5.ext] at this
    exact this
  have hExpEqBy_33 : ∀ β : D.topPos.endInProof, (S.topInProof (S.toExtInProof_4 T β)).1 ∈ T →
      (β ∈ D.topPos.rangeBound ↔ S.signIdentity (S.toExtInProof_4 T β) ≠ S.toExtInProof_4 T β) := by
    intro β hj
    have hf : S.toExtInProof_4 T (D.topInProof β) = S.signIdentity (S.toExtInProof_4 T β) := (D.spec β).trans (signIdentityIdentity hj)
    rw [D.topPos.rangeBoundIffOnePoint]
    constructor
    · intro h e; apply h; apply injectiveInProof_96; exact hf.trans e
    · intro h e; apply h; rw [← hf]; exact congrArg (S.toExtInProof_4 T) e
  have hTopPosEqBy : ∀ β : D.topPos.endInProof, (S.topInProof (S.toExtInProof_4 T β)).1 ∉ T → (β ∈ D.topPos.rangeBound ↔ S.toExtInProof_4 T β ∈ S.rangeBound) := by
    intro β hj
    have hf : S.toExtInProof_4 T (D.topInProof β) = S.topInProof (S.toExtInProof_4 T β) := (D.spec β).trans (topIdentity_31 hj)
    rw [D.topPos.rangeBoundIffOnePoint, S.rangeBoundIffOnePoint]
    constructor
    · intro h e; apply h; apply injectiveInProof_96; exact hf.trans e
    · intro h e; apply h; rw [← hf]; exact congrArg (S.toExtInProof_4 T) e
  let e : (M.endInProof_2 D sp p).RankMatrixCondition M :=
    { ι := ⟨Subtype.val, Subtype.val_injective⟩
      up := ⟨S.toExtInProof_4 T, injectiveInProof_96⟩
      fst := fun _ => rfl
      gEqInl := by
        intro β' i h
        obtain ⟨j, P⟩ := β'
        obtain ⟨i, hi⟩ := i
        change j = i at h
        subst h
        exact ⟨⟨⟨_, hi⟩, P⟩, rfl⟩
      genusImpl := fun _ => rfl
      v := fun _ => rfl
      ord := fun _ _ => rfl }
  have hPar_4 : ValuationAlgebraMapInjRedData b.1 (M.endInProof_2 D sp p).toValuationRedRedData :=
    { ext := fun i c => hExpIdentity_5.ext i.1 c
      inj := fun i j h => Subtype.ext (hExpIdentity_5.inj (h : M.v i.1 = M.v j.1))
      polynomialIdentityIdentity_2 := fun i => hExpIdentity_5.polynomialIdentityIdentity_2 i.1
      polynomialIdentityIdentity := fun i => hExpIdentity_5.polynomialIdentityIdentity i.1
      polynomialIdentityEqAlgebraMap := fun i => hExpIdentity_5.polynomialIdentityEqAlgebraMap i.1
      polynomialIdentityEqZero := fun i => hExpIdentity_5.polynomialIdentityEqZero i.1
      hRedEqY := fun i => hExpIdentity_5.hRedEqY i.1
      frame := fun i => hExpIdentity_5.frame i.1 }
  have hparImpl : ∀ β : D.topPos.endInProof, (M.endInProof_2 D sp p).par β ∈ (M.endInProof_2 D sp p).idealMvPowerSeries β ∧
      β.2.valuationIdentity ((M.endInProof_2 D sp p).red β.1 ((M.endInProof_2 D sp p).par β)) = 1 ∧
      (β ∈ D.topPos.rangeBound → ∃ c, c ≠ 0 ∧ b.1 c < 1 ∧
        (M.endInProof_2 D sp p).par β * (M.endInProof_2 D sp p).par (D.topPos.topInProof β) = algebraMap Ω F c) := by
    intro β
    by_cases hj : (S.topInProof (S.toExtInProof_4 T β)).1 ∈ T
    · have hf : S.toExtInProof_4 T (D.topInProof β) = S.signIdentity (S.toExtInProof_4 T β) := (D.spec β).trans (signIdentityIdentity hj)
      have hη := rangeBoundMembership (η := S.toExtInProof_4 T β) β.1.2 hj
      obtain ⟨⟨hs1, hs2Impl, hEquivIdentity⟩, -⟩ := hp _ hη hj
      have hOneIdentity_14 : M.v (S.signIdentity (S.toExtInProof_4 T β)).1 (p (S.toExtInProof_4 T β)) ≤ 1 := by
        by_cases hNeInProof : S.signIdentity (S.toExtInProof_4 T β) = S.toExtInProof_4 T β
        · rw [hNeInProof, hs2Impl]
        · obtain ⟨c, hc, -, hc1, -⟩ := hfv _ hη hj hNeInProof
          rw [hc]; exact hc1.le
      rw [hParEqToExt β hj]
      refine ⟨⟨fun x hx => hs1 x (((hoverImpl p β x).trans (iff_of_eq (if_pos hj))).mp hx), hs2Impl.le, ?_⟩, hEquivIdentity, ?_⟩
      · change M.v (S.toExtInProof_4 T (D.topInProof β)).1 (p (S.toExtInProof_4 T β)) ≤ 1
        rw [hf]; exact hOneIdentity_14
      · intro hb
        obtain ⟨c, -, hc0, hc1, -, hpc⟩ := hfv _ hη hj ((hExpEqBy_33 β hj).mp hb)
        have hj2 : (S.topInProof (S.toExtInProof_4 T (D.topInProof β))).1 ∈ T := by rw [hf, topIdentity_34]; exact hj
        refine ⟨c, hc0, hc1, ?_⟩
        change p (S.toExtInProof_4 T β) * (M.endInProof_2 D sp p).par (D.topInProof β) = _
        rw [hParEqToExt _ hj2, hf]
        exact hpc
    · have hf : S.toExtInProof_4 T (D.topInProof β) = S.topInProof (S.toExtInProof_4 T β) := (D.spec β).trans (topIdentity_31 hj)
      obtain ⟨⟨hs1, hs2Impl, hEquivIdentity⟩, hSBound_4, absDiv⟩ := hM.par (S.toExtInProof_4 T β)
      rw [hParIdentity_4 β hj]
      refine ⟨⟨fun x hx => hs1 x (((hoverImpl p β x).trans (iff_of_eq (if_neg hj))).mp hx), hs2Impl, ?_⟩, hSBound_4, ?_⟩
      · change M.v (S.toExtInProof_4 T (D.topInProof β)).1 (M.par (S.toExtInProof_4 T β)) ≤ 1
        rw [hf]; exact hEquivIdentity
      · intro hb
        obtain ⟨c, hc0, hc1, hpc⟩ := absDiv ((hTopPosEqBy β hj).mp hb)
        have hj2 : (S.topInProof (S.toExtInProof_4 T (D.topInProof β))).1 ∉ T := by rw [hf, S.hTopIdentity]; exact β.1.2
        refine ⟨c, hc0, hc1, ?_⟩
        change M.par (S.toExtInProof_4 T β) * (M.endInProof_2 D sp p).par (D.topInProof β) = _
        rw [hParIdentity_4 _ hj2, hf]
        exact hpc
  refine ⟨D.topPos, M.endInProof_2 D sp p, e, ⟨hPar_4, equationInProof, hparImpl, hRangeInclusion⟩, ?_, ?_, fun β => D.spec β, ?_⟩
  · intro i
    constructor
    · intro h; exact ⟨⟨i, h⟩, rfl⟩
    · rintro ⟨i', rfl⟩; exact i'.2
  · show Fintype.card {i // i ∉ T} + T.ncard = Fintype.card S.ι
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Set.ncard_add_ncard_compl T, add_comm]
    congr 1
  · intro β hb
    change logLeNatAbs (M.v (S.toExtInProof_4 T (D.topInProof β)).1 ((M.endInProof_2 D sp p).par β)) =
      if (S.topInProof (S.toExtInProof_4 T β)).1 ∈ T then M.differentialEqAevalAeval (S.toExtInProof_4 T β) else M.lengthInProof (S.toExtInProof_4 T β)
    by_cases hj : (S.topInProof (S.toExtInProof_4 T β)).1 ∈ T
    · have hf : S.toExtInProof_4 T (D.topInProof β) = S.signIdentity (S.toExtInProof_4 T β) := (D.spec β).trans (signIdentityIdentity hj)
      have hη := rangeBoundMembership (η := S.toExtInProof_4 T β) β.1.2 hj
      obtain ⟨c, hc, -, -, hlg, -⟩ := hfv _ hη hj ((hExpEqBy_33 β hj).mp hb)
      rw [if_pos hj, hf, hParEqToExt β hj, hc, hlg]
    · have hf : S.toExtInProof_4 T (D.topInProof β) = S.topInProof (S.toExtInProof_4 T β) := (D.spec β).trans (topIdentity_31 hj)
      rw [if_neg hj, hf, hParIdentity_4 β hj]
      rfl

end Arithmetic.FunctionFieldCurves.SkelParTheory

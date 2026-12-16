import P.CanonicalClassInequality.NodeLengthInequality.Points
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality.LamFramesCondition_2

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S : FintFieldAlgRedData L}
  (X : Frame Ω F) (M : EtaleCoordinates Ω F S)

def genPar (β : S.endInProof) : F := M.gen X β / (M.par β * (M.par β - M.par (S.topInProof β)))

def algebraMapGen_2 (D : Finset (PlaceImpl Ω F)) (cs : PlaceImpl Ω F → Ω) (β : S.endInProof) : F :=
  ∑ y ∈ D with M.sp y = β,
    algebraMap Ω F (cs y) * (M.gen X β / (M.par β - algebraMap Ω F (y.val (M.par β))))

def rangeWittVector {ρ : ℕ} (P : Finset S.endInProof) (io : S.endInProof → Fin ρ) (D : Finset (PlaceImpl Ω F))
    (cs : Fin ρ → PlaceImpl Ω F → Ω) (β : S.endInProof) (j : Fin ρ) : F :=
  (if (β ∈ P ∨ S.topInProof β ∈ P) ∧ j = io β then genPar X M β else 0) + algebraMapGen_2 X M D (cs j) β

theorem valueEqZero_1175 {D : Finset (PlaceImpl Ω F)} (hD : ∀ y ∈ D, M.sp y ∉ S.rangeBound) (cs : PlaceImpl Ω F → Ω)
    {β : S.endInProof} (hβ : β ∈ S.rangeBound) : algebraMapGen_2 X M D cs β = 0 := by
  refine Finset.sum_eq_zero fun y hy => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
  rw [← h2] at hβ
  exact (hD y h1 hβ).elim

theorem algebraMapIdentity_336 {D : Finset (PlaceImpl Ω F)} (hinj : Set.InjOn M.sp D) (cs : PlaceImpl Ω F → Ω)
    {y : PlaceImpl Ω F} (hy : y ∈ D) : algebraMapGen_2 X M D cs (M.sp y) = algebraMap Ω F (cs y) *
      (M.gen X (M.sp y) / (M.par (M.sp y) - algebraMap Ω F (y.val (M.par (M.sp y))))) := by
  unfold algebraMapGen_2
  rw [Finset.sum_filter, Finset.sum_eq_single_of_mem y hy]
  · simp
  · intro y' hy' hNeInProof
    simp only [ite_eq_right_iff]
    exact fun e => absurd (hinj hy' hy e) hNeInProof

theorem genParIdentity {β : S.endInProof} (hg : M.gen X (S.topInProof β) = -M.gen X β) (hx : M.par β ≠ 0)
    (hy : M.par (S.topInProof β) ≠ 0) (hxy : M.par β - M.par (S.topInProof β) ≠ 0) :
    genPar X M (S.topInProof β) = genPar X M β + M.gen X β / (M.par β * M.par (S.topInProof β)) := by
  unfold genPar
  rw [S.hTopIdentity, hg]
  have hyx : M.par (S.topInProof β) - M.par β ≠ 0 := fun h => hxy (by linear_combination -h)
  field_simp
  ring

theorem topIdentity_59 {ρ : ℕ} {P : Finset S.endInProof} (hsub : P ⊆ S.rangeBound) {io : S.endInProof → Fin ρ}
    (inlInProof_59 : ∀ β, io (S.topInProof β) = io β) {D : Finset (PlaceImpl Ω F)} (hD : ∀ y ∈ D, M.sp y ∉ S.rangeBound)
    (cs : Fin ρ → PlaceImpl Ω F → Ω)
    (hn : ∀ β ∈ S.rangeBound, M.gen X (S.topInProof β) = -M.gen X β ∧ M.par β ≠ 0 ∧ M.par (S.topInProof β) ≠ 0 ∧
      M.par β - M.par (S.topInProof β) ≠ 0) (β : S.endInProof) (j : Fin ρ) :
    rangeWittVector X M P io D cs (S.topInProof β) j = rangeWittVector X M P io D cs β j +
      if (β ∈ P ∨ S.topInProof β ∈ P) ∧ j = io β then M.gen X β / (M.par β * M.par (S.topInProof β)) else 0 := by
  by_cases hβ : β ∈ S.rangeBound
  · have hβ' : S.topInProof β ∈ S.rangeBound := S.topMemRangeBound.2 hβ
    obtain ⟨hg, hx, hy, hxy⟩ := hn β hβ
    have hc : ((S.topInProof β ∈ P ∨ S.topInProof (S.topInProof β) ∈ P) ∧ j = io (S.topInProof β)) ↔
        ((β ∈ P ∨ S.topInProof β ∈ P) ∧ j = io β) := by
      rw [S.hTopIdentity, inlInProof_59, or_comm]
    unfold rangeWittVector
    rw [valueEqZero_1175 X M hD _ hβ, valueEqZero_1175 X M hD _ hβ']
    by_cases h : (β ∈ P ∨ S.topInProof β ∈ P) ∧ j = io β
    · rw [ite_eq_left (hc.2 h), ite_eq_left h,
        ite_eq_left h, genParIdentity X M hg hx hy hxy]
      ring
    · rw [ite_eq_right (mt hc.1 h), ite_eq_right h,
        ite_eq_right h]
      ring
  · have ho : S.topInProof β = β := S.rangeBoundIffTop.1 hβ
    have h : ¬((β ∈ P ∨ S.topInProof β ∈ P) ∧ j = io β) := fun h => hβ (by
      rw [ho, or_self] at h
      exact hsub h.1)
    rw [ite_eq_right h, add_zero, ho]

theorem genNeZero_2 {β : S.endInProof} (h : M.mvPolynomialEqEval_2 X (-1) β.1 (M.gen X β) = 1) : M.gen X β ≠ 0 := by
  intro h0
  rw [EtaleCoordinates.mvPolynomialEqEval_2, h0, zero_div, map_zero] at h
  exact zero_ne_one h

structure DualDualConeConditionFreeRingData (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (M : EtaleCoordinates Ω F S) : Prop where
  rangeEqTop : ∀ β x, M.Over x β → x.valuationIdentity (M.gen X β) = X.K x
  aevalEqZero_8 : ∀ β, M.gen X β ≠ 0
  clear : ∀ β ∈ S.rangeBound, ∀ x, M.Over x β → x.valuationIdentity (M.par β) = 0
  coord : ∀ β x, M.Over x β → x.valuationIdentity (M.par β - algebraMap Ω F (x.val (M.par β))) = 1
  uniq : ∀ β x x', M.Over x β → M.Over x' β → x.val (M.par β) = x'.val (M.par β) → x = x'
  node : ∀ β ∈ S.rangeBound, M.gen X (S.topInProof β) = -M.gen X β ∧ M.par β ≠ 0 ∧ M.par (S.topInProof β) ≠ 0 ∧
    M.par β - M.par (S.topInProof β) ≠ 0
  hParMembership : ∀ β, M.par β ∈ M.idealMvPowerSeries β
  hParEqOne : ∀ β, M.v β.1 (M.par β) = 1
  hParLtOne : ∀ β ∈ S.rangeBound, M.v β.1 (M.par (S.topInProof β)) < 1
  mid : ∀ β x, M.Over x β → b (x.val (M.par β)) < 1
  ext : ∀ i c, M.v i (algebraMap Ω F c) = b c

theorem algebraMapMapRingHom [Algebra L Ω] [IrreducibleSubmoduleCondition Ω F] (k : SchemeBranchSmoothCurveIntegralData) {t : Ω} (hB : ElimInrCondition L t) (X : Frame Ω F) (b : FieldPointAbsoluteValueStrictData L t)
    (M : EtaleCoordinates Ω F S) (hM : IdealMvPolynomialCutMoveData X b.1 M) : DualDualConeConditionFreeRingData X b.1 M := by
  have hpre := hM.pre
  have hLocIdentity_55 := k.loc.rangeEqTop L Ω F t hB X b S M hpre
  have hLocIdentity_73 := k.loc.coord L Ω F t hB X b S M hpre
  have elimNode : ∀ β ∈ S.rangeBound, M.par β * M.par (S.topInProof β) ≠ 0 ∧ M.v β.1 (M.par (S.topInProof β)) < 1 := by
    intro β hβ
    obtain ⟨c, hc0, hcb, hpc⟩ := (hpre.par β).2.2 hβ
    have h1 : M.v β.1 (M.par β) * M.v β.1 (M.par (S.topInProof β)) = b.1 c := by
      rw [← map_mul, hpc, hpre.ext]
    rw [(hLocIdentity_73 β).2.2.1, one_mul] at h1
    refine ⟨?_, h1 ▸ hcb⟩
    rw [hpc]
    exact (map_ne_zero _).2 hc0
  refine ⟨fun β x hx => (hLocIdentity_55 β).1 x hx, fun β => genNeZero_2 X M (hLocIdentity_55 β).2.1,
    fun β hβ => ((k.loc.clear L Ω F t hB X b S M hpre) β).2.1 hβ, fun β x hx => ((hLocIdentity_73 β).1 x hx).2,
    fun β x x' hx hx' e => ?_, fun β hβ => ?_, fun β => (hpre.par β).1, fun β => (hLocIdentity_73 β).2.2.1,
    fun β hβ => (elimNode β hβ).2, fun β x hx => ((hLocIdentity_73 β).1 x hx).1.1, hpre.ext⟩
  · obtain ⟨z, -, hz⟩ := (hLocIdentity_73 β).2.1 _ ((hLocIdentity_73 β).1 x hx).1
    exact (hz x ⟨hx, rfl⟩).trans (hz x' ⟨hx', e.symm⟩).symm
  · obtain ⟨hp, hlt⟩ := elimNode β hβ
    refine ⟨(k.loc.parInProof L Ω F t hB X b S M hpre β hβ).1, left_ne_zero_of_mul hp, right_ne_zero_of_mul hp,
      fun h => ?_⟩
    rw [← sub_eq_zero.1 h, (hLocIdentity_73 β).2.2.1] at hlt
    exact lt_irrefl _ hlt

variable [Algebra L Ω] [IrreducibleSubmoduleCondition Ω F]

theorem rangeBoundElim (hC : CardInjectiveSupportMonomialPrimes) {b : Valuation Ω ℝ≥0} (hF : DualDualConeConditionFreeRingData X b M) {ρ : ℕ} {P : Finset S.endInProof} (hsub : P ⊆ S.rangeBound)
    {io : S.endInProof → Fin ρ} {D : Finset (PlaceImpl Ω F)} (cs : Fin ρ → PlaceImpl Ω F → Ω) {Y Y' : S.endInProof → PlaceImpl Ω F}
    (hY : ∀ β ∈ P, ∀ x, M.Over x β →
      x.valuationIdentity (M.par β - M.par (S.topInProof β)) = if x = Y β ∨ x = Y' β then 1 else 0)
    (x : PlaceImpl Ω F) (hx : ∀ β ∈ P, x ≠ Y β ∧ x ≠ Y' β) (hxD : x ∉ D) (j : Fin ρ) :
    x.oneLeFinrank (X.K x) (rangeWittVector X M P io D cs (M.sp x) j) := by
  have hM := hC.unfoldVAdd
  refine hC.addValuationWithTop Ω F x _ _ _ ?_ ?_
  · split_ifs with h
    · have hβ : M.sp x ∈ S.rangeBound := h.1.elim (fun h => hsub h) fun h => S.topMemRangeBound.1 (hsub h)
      obtain ⟨-, hpx, -, hxy⟩ := hF.node _ hβ
      have hd : x.valuationIdentity (M.par (M.sp x) - M.par (S.topInProof (M.sp x))) = 0 := by
        rcases h.1 with h1 | h1
        · rw [hY _ h1 x (M.overInProof x), ite_eq_right (by simpa using hx _ h1)]
        · have e : M.par (M.sp x) - M.par (S.topInProof (M.sp x)) =
              -(M.par (S.topInProof (M.sp x)) - M.par (S.topInProof (S.topInProof (M.sp x)))) := by
            rw [S.hTopIdentity]
            ring
          rw [e, x.valuationIdentityIdentity_6 hM, hY _ h1 x (M.overIff.2 (M.overInProof x)),
            ite_eq_right (by simpa using hx _ h1)]
      have hNeInProof : M.par (M.sp x) * (M.par (M.sp x) - M.par (S.topInProof (M.sp x))) ≠ 0 := mul_ne_zero hpx hxy
      rw [genPar, x.valuationIdentityIff (div_ne_zero (hF.aevalEqZero_8 _) hNeInProof), x.valuationIdentityIdentity_2 hM (hF.aevalEqZero_8 _) hNeInProof,
        hM Ω F x _ _ hpx hxy, hF.rangeEqTop _ x (M.overInProof x), hF.clear _ hβ x (M.overInProof x), hd]
      simp
    · exact x.inlInProof_5 _
  · refine x.sumMembership hC.addValuationWithTop _ _ _ fun y hy => ?_
    obtain ⟨hyDImpl, hspImpl⟩ := Finset.mem_filter.1 hy
    have hov : M.Over y (M.sp x) := by
      rw [← hspImpl]
      exact M.overInProof y
    have hNeInProof : x.val (M.par (M.sp x)) - y.val (M.par (M.sp x)) ≠ 0 := fun e => hxD (by
      rw [hF.uniq _ x y (M.overInProof x) hov (sub_eq_zero.1 e)]
      exact hyDImpl)
    have ez : M.par (M.sp x) - algebraMap Ω F (y.val (M.par (M.sp x))) =
        algebraMap Ω F (x.val (M.par (M.sp x)) - y.val (M.par (M.sp x))) +
          (M.par (M.sp x) - algebraMap Ω F (x.val (M.par (M.sp x)))) := by
      rw [map_sub]
      ring
    have hc0 := hC.ratFunc Ω F x _ hNeInProof
    have hz : x.valuationIdentity (M.par (M.sp x) - algebraMap Ω F (y.val (M.par (M.sp x)))) = 0 := by
      rw [ez, x.valuationIdentityIdentity_9 hC ((map_ne_zero _).2 hNeInProof) (by rw [hc0, hF.coord _ x (M.overInProof x)]; norm_num),
        hc0]
    by_cases hz0Impl : M.par (M.sp x) - algebraMap Ω F (y.val (M.par (M.sp x))) = 0
    · rw [hz0Impl, div_zero, mul_zero]
      exact x.inlInProof_5 _
    have h2 : x.oneLeFinrank (X.K x)
        (M.gen X (M.sp x) / (M.par (M.sp x) - algebraMap Ω F (y.val (M.par (M.sp x))))) := by
      rw [x.valuationIdentityIff (div_ne_zero (hF.aevalEqZero_8 _) hz0Impl), x.valuationIdentityIdentity_2 hM (hF.aevalEqZero_8 _) hz0Impl, hF.rangeEqTop _ x (M.overInProof x),
        hz, sub_zero]
    simpa using x.algebraMapInProof_3 hM (x.algebraMapInProof_4 hC.ratFunc (cs j y)) h2

theorem finrankBoundEqGen (hC : CardInjectiveSupportMonomialPrimes) {b : Valuation Ω ℝ≥0} (hF : DualDualConeConditionFreeRingData X b M) {ρ : ℕ} {P : Finset S.endInProof} (hsub : P ⊆ S.rangeBound)
    {io : S.endInProof → Fin ρ} {D : Finset (PlaceImpl Ω F)} (hD : ∀ y ∈ D, M.sp y ∉ S.rangeBound) (hinj : Set.InjOn M.sp D)
    (cs : Fin ρ → PlaceImpl Ω F → Ω) {y : PlaceImpl Ω F} (hy : y ∈ D) (j : Fin ρ) {q : F}
    (hq : y.oneLeFinrank (-(2 * X.K y)) q) :
    X.finrankBound y (rangeWittVector X M P io D cs (M.sp y) j * q) = cs j y * y.val (q * M.gen X (M.sp y) ^ 2) := by
  have hM := hC.unfoldVAdd
  have hβ := hD y hy
  have hc : ¬((M.sp y ∈ P ∨ S.topInProof (M.sp y) ∈ P) ∧ j = io (M.sp y)) := by
    rw [S.rangeBoundIffTop.1 hβ, or_self]
    exact fun h => hβ (hsub h.1)
  unfold rangeWittVector
  rw [ite_eq_right hc, zero_add, algebraMapIdentity_336 X M hinj _ hy, mul_assoc,
    (hC.ratFunc_13 Ω F X y _ 0 (cs j y)).2]
  congr 1
  have hz1Impl := hF.coord _ y (M.overInProof y)
  have hz0Impl : M.par (M.sp y) - algebraMap Ω F (y.val (M.par (M.sp y))) ≠ 0 := fun h => by
    rw [h, y.valuationEqWithZero] at hz1Impl
    exact zero_ne_one hz1Impl
  have h1 : y.oneLeFinrank (X.K y - 1)
      (M.gen X (M.sp y) / (M.par (M.sp y) - algebraMap Ω F (y.val (M.par (M.sp y))))) := by
    rw [y.valuationIdentityIff (div_ne_zero (hF.aevalEqZero_8 _) hz0Impl), y.valuationIdentityIdentity_2 hM (hF.aevalEqZero_8 _) hz0Impl, hF.rangeEqTop _ y (M.overInProof y), hz1Impl]
  rw [hC.ratFunc_18 Ω F X y _ _ hz1Impl (y.leTransInProof (le_of_eq (by ring)) (y.algebraMapInProof_3 hM h1 hq))]
  have hg : M.gen X (M.sp y) = 1 / X.D (M.par (M.sp y)) := by simp [EtaleCoordinates.gen, hβ]
  have hd : X.D (M.par (M.sp y)) ≠ 0 := fun h => hF.aevalEqZero_8 (M.sp y) (by rw [hg, h, div_zero])
  congr 1
  rw [map_sub, Derivation.map_algebraMap, sub_zero, hg]
  field_simp

theorem finrankBoundIdentity_17 (hC : CardInjectiveSupportMonomialPrimes) {b : Valuation Ω ℝ≥0} (hF : DualDualConeConditionFreeRingData X b M) {ρ : ℕ} {P : Finset S.endInProof} (hsub : P ⊆ S.rangeBound)
    {io : S.endInProof → Fin ρ} (inlInProof_59 : ∀ β, io (S.topInProof β) = io β) {D : Finset (PlaceImpl Ω F)}
    (hD : ∀ y ∈ D, M.sp y ∉ S.rangeBound) (cs : Fin ρ → PlaceImpl Ω F → Ω) {β : S.endInProof} (hβ : β ∈ P) {y : PlaceImpl Ω F}
    (hy : M.Over y β) (j : Fin ρ) {q : F} (hq : y.oneLeFinrank (-(2 * X.K y)) q) :
    X.finrankBound y (rangeWittVector X M P io D cs (M.sp y) j * q) = if j = io β then X.finrankBound y (genPar X M β * q) else 0 := by
  have hM := hC.unfoldVAdd
  have hPowBound_87 := hsub hβ
  have hPowEqAlgebraMap_4 := S.topMemRangeBound.2 hPowBound_87
  have hzeroImpl : X.finrankBound y 0 = 0 := by simpa using (hC.ratFunc_13 Ω F X y 0 0 0).2
  rcases M.qIdentity_2 hy (M.overInProof y) with e | e
  · unfold rangeWittVector
    rw [e, valueEqZero_1175 X M hD _ hPowBound_87, add_zero]
    by_cases hj : j = io β
    · rw [ite_eq_left ⟨Or.inl hβ, hj⟩, ite_eq_left hj]
    · rw [ite_eq_right (fun h => hj h.2), ite_eq_right hj, zero_mul, hzeroImpl]
  · have hc : ((S.topInProof β ∈ P ∨ S.topInProof (S.topInProof β) ∈ P) ∧ j = io (S.topInProof β)) ↔ j = io β := by
      rw [S.hTopIdentity, inlInProof_59]
      exact ⟨fun h => h.2, fun h => ⟨Or.inr hβ, h⟩⟩
    unfold rangeWittVector
    rw [e, valueEqZero_1175 X M hD _ hPowEqAlgebraMap_4, add_zero]
    by_cases hj : j = io β
    · obtain ⟨hg, hx, hy', hxy⟩ := hF.node β hPowBound_87
      have hxy0 : M.par β * M.par (S.topInProof β) ≠ 0 := mul_ne_zero hx hy'
      have h1 : y.oneLeFinrank (X.K y) (M.gen X β / (M.par β * M.par (S.topInProof β))) := by
        rw [y.valuationIdentityIff (div_ne_zero (hF.aevalEqZero_8 β) hxy0), y.valuationIdentityIdentity_2 hM (hF.aevalEqZero_8 β) hxy0, hM Ω F y _ _ hx hy',
          hF.rangeEqTop β y hy, hF.clear β hPowBound_87 y hy, hF.clear _ hPowEqAlgebraMap_4 y (M.overIff.2 hy)]
        simp
      rw [ite_eq_left (hc.2 hj), ite_eq_left hj, genParIdentity X M hg hx hy' hxy, add_mul,
        (hC.ratFunc_13 Ω F X y _ _ 0).1,
        hC.ratFunc_16 Ω F X y _ (y.leTransInProof (le_of_eq (by ring)) (y.algebraMapInProof_3 hM h1 hq)), add_zero]
    · rw [ite_eq_right (mt hc.1 hj), ite_eq_right hj, zero_mul, hzeroImpl]

end Arithmetic.Parshin.CanonicalClassInequality.LamFramesCondition_2

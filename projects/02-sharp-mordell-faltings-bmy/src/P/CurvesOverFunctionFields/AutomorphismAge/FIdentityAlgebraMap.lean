import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

theorem fIdentityAlgebraMap : SchemeSettingIsCMConditionCondition := by
  intro hC hS hB hF L _ S primInProof
  obtain ⟨hd, hcu, hgen, hfarImpl, hPar_8, hsecImpl, -⟩ := hS L S
  have mem : ∀ i E y, y ∈ (S.X i).R 2 E ↔ ∀ P : PlaceImpl L (S.K i), P.oneLeFinrank (-(2 * (S.X i).K P + E P)) y := fun i E y => by
    simp [Frame.R, hC.placeCondition L _ _ y]
  have hLtInProof_14 : ∀ i P, S.wittVectorRangeBound i P = 0 ∨ S.wittVectorRangeBound i P = 1 := fun i P => by rw [hcu]; split_ifs <;> simp
  have c1 : ∀ β ∈ S.rangeBound, S.wittVectorRangeBound β.1 β.2 = 1 := fun β h => by rw [hcu, if_pos h]
  have sh : ∀ β ∈ S.rangeBound, ∀ n y, β.2.oneLeFinrank n (y * S.gen β ^ (2 : ℤ)) ↔ β.2.oneLeFinrank (n - (2 * (S.X β.1).K β.2 + 2)) y := by
    intro β h n y
    rcases eq_or_ne y 0 with rfl | h0
    · simp [PlaceImpl.oneLeFinrank]
    have g0Impl := zpow_ne_zero 2 (hgen β).1
    rw [β.2.valuationIdentityIff h0, β.2.valuationIdentityIff (mul_ne_zero h0 g0Impl), hC.unfoldVAdd _ _ _ _ _ h0 g0Impl,
      β.2.valuationIdentityIdentity hC.unfoldVAdd (hgen β).1, (hgen β).2, c1 β h]
    omega
  let U : Submodule L (∀ i, S.K i) := .pi Set.univ fun i => (S.X i).R 2 ((2 : ℤ) • S.wittVectorRangeBound i)
  have reg : ∀ q ∈ U, ∀ β ∈ S.rangeBound, β.2.oneLeFinrank 0 (q β.1 * S.gen β ^ (2 : ℤ)) := fun q hq β h => by
    rw [sh β h]
    simpa [c1 β h] using (mem _ _ _).1 (hq β.1 trivial) β.2
  obtain ⟨r, hr⟩ : ∃ r : (∀ i, S.K i) →ₗ[L] (S.endInProof → L), ∀ q ∈ U, ∀ β ∈ S.rangeBound,
      r q β = β.2.val (q β.1 * S.gen β ^ (2 : ℤ)) := by
    obtain ⟨r, hr⟩ := LinearMap.exists_extend (p := U) (V' := S.endInProof → L)
      ⟨⟨fun q β => if β ∈ S.rangeBound then β.2.val (q.1 β.1 * S.gen β ^ (2 : ℤ)) else 0, fun q q' => funext fun β => by
        rw [Pi.add_apply]
        split_ifs with h
        · rw [← β.2.addNePadicValRat hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (reg _ q.2 β h) (reg _ q'.2 β h), ← add_mul]
          rfl
        · rw [add_zero]⟩, fun c q => funext fun β => by
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs with h
        · rw [← β.2.algebraMapIdentity_12 hC c (reg _ q.2 β h), ← smul_mul_assoc]
          rfl
        · rw [mul_zero]⟩
    exact ⟨r, fun q hq β h => (congrFun (LinearMap.congr_fun hr ⟨q, hq⟩) β).trans (if_pos h)⟩
  have sec : ∀ q, q ∈ S.mvPowerSeries_2 2 0 ↔ q ∈ U ∧ ∀ β ∈ S.rangeBound, r q β = r q (S.topInProof β) := fun q => by
    rw [hsecImpl 2 0 q fun _ _ => rfl]
    simp only [Pi.zero_apply, add_zero, show (-1 : L) ^ (2 : ℤ) = 1 by norm_num, one_mul]
    refine ⟨fun h => ⟨fun i _ => h.1 i, fun β hβ => ?_⟩, fun h => ⟨fun i => h.1 i trivial, fun β hβ => ?_⟩⟩
    · rw [hr q (fun i _ => h.1 i) β hβ, hr q (fun i _ => h.1 i) _ (S.topMemRangeBound.2 hβ), h.2 β hβ]
    · rw [← hr q h.1 β hβ, ← hr q h.1 _ (S.topMemRangeBound.2 hβ), h.2 β hβ]
  have zero : ∀ q ∈ U, ∀ β ∈ S.rangeBound, r q β = 0 ↔ β.2.oneLeFinrank (-(2 * (S.X β.1).K β.2 + 1)) (q β.1) := fun q hq β h => by
    rw [hr q hq β h, β.2.iffAlgebraMap hC (reg q hq β h), sh β h]
    congr! 1
    ring
  have elimInProof_7 : ∀ i (E : EqnLocallyOpensToBaseData L (S.K i)), (∀ P, E P ≤ 2 * S.wittVectorRangeBound i P) → ∀ y ∈ (S.X i).R 2 E, Pi.single i y ∈ U ∧
      ∀ γ ∈ S.rangeBound, (∀ P, γ = ⟨i, P⟩ → E P ≤ 1) → r (Pi.single i y) γ = 0 := fun i E hE y hy => by
    have hU : Pi.single i y ∈ U := fun j _ => by
      rcases eq_or_ne j i with rfl | h
      · rw [Pi.single_eq_same]
        exact (mem _ _ _).2 fun P => P.leTransInProof (by simpa using hE P) ((mem _ _ _).1 hy P)
      · rw [Pi.single_eq_of_ne h]
        exact zero_mem _
    refine ⟨hU, fun ⟨j, P⟩ hγ h => (zero _ hU _ hγ).2 ?_⟩
    rcases eq_or_ne j i with rfl | h'
    · rw [Pi.single_eq_same]
      exact P.leTransInProof (by simpa using h P rfl) ((mem _ _ _).1 hy P)
    · rw [Pi.single_eq_of_ne h']
      exact .inl rfl
  have g2 : ∀ β ∈ S.rangeBound, S.gen β ^ (2 : ℤ) = (β.2.aevalIff_4 / (S.X β.1).D β.2.aevalIff_4) ^ 2 := fun β h => by
    rw [FintFieldAlgRedData.gen, if_pos h, zpow_ofNat]
  have hn : ∀ β ∈ S.topIdentity, β ∈ S.rangeBound := fun β h => (mem_filter.1 h).1
  have hf := fun β h => hfarImpl β (hn β h) ((hPar_8 primInProof β (hn β h)).2 h).1
  have hfe := fun β h => ((hPar_8 primInProof β (hn β h)).2 h).2
  have one : ∀ β ∈ S.topIdentity, ∃ q ∈ U, ∀ γ ∈ S.rangeBound, r q γ = if γ = β then 1 else 0 := fun ⟨i, P⟩ h => by
    have h1 := c1 _ (hn _ h)
    obtain ⟨y, y1Impl, y2⟩ := hF L _ (S.X i) (S.wittVectorRangeBound i) (hLtInProof_14 i) (mem_filter.1 h).2 P h1
    obtain ⟨s1, s2⟩ := elimInProof_7 i _ (fun Q => by
      rcases eq_or_ne Q P with rfl | h
      · simp [show S.wittVectorRangeBound i Q = 1 from h1]
      · rcases hLtInProof_14 i Q with c | c <;> simp [c, h]) y y1Impl
    refine ⟨_, s1, fun γ hγ => ?_⟩
    split_ifs with e
    · rw [e, hr _ s1 _ (hn _ h), g2 _ (hn _ h), Pi.single_eq_same, y2]
    · refine s2 γ hγ fun Q hQ => ?_
      have : Q ≠ P := fun h => e (h ▸ hQ)
      rcases hLtInProof_14 i Q with c | c <;> simp [c, this]
  have colIdentity : ∀ β ∈ S.topIdentity, (∀ q ∈ U, r q (S.topInProof β) = r q (S.topInProof (S.signIdentity β))) ∧
      ∃ q ∈ U, ∀ γ ∈ S.rangeBound, r q γ = if γ = S.topInProof β ∨ γ = S.topInProof (S.signIdentity β) then 1 else 0 := fun β h => by
    obtain ⟨a1, a2, -, a4Impl⟩ := hf β h
    have n1 := S.topMemRangeBound.2 (hn β h)
    have n2Impl := S.topMemRangeBound.2 a1
    have hw := (a4Impl _ n2Impl).2 (.inr rfl)
    have d0 := (primInProof.2 _ n1).2 (by rw [S.hTopIdentity]; exact (mem_filter.1 h).2)
    have ne : S.topInProof β ≠ S.topInProof (S.signIdentity β) := fun h => a2 (S.injectiveTop h).symm
    generalize S.topInProof β = A, S.topInProof (S.signIdentity β) = B at *
    obtain ⟨w, P⟩ := A
    obtain ⟨w', Q⟩ := B
    obtain rfl : w' = w := hw
    have ne' : P ≠ Q := fun h => ne (h ▸ rfl)
    obtain ⟨y, y1Impl, y2, hRLeY⟩ := (hB L _ (S.X w') P Q ((primInProof.1 _).2 d0) ne').2
    have e : Finsupp.single P 2 + Finsupp.single Q 2 = (2 : ℤ) • S.wittVectorRangeBound w' := Finsupp.ext fun R => by
      have : ⟨w', R⟩ ∈ S.rangeBound ↔ R = P ∨ R = Q :=
        ⟨fun h => by simpa using (a4Impl _ h).1 rfl, by rintro (rfl | rfl) <;> assumption⟩
      rw [Finsupp.add_apply, Finsupp.smul_apply, hcu, if_congr this rfl rfl]
      by_cases h1 : R = P
      · simp [h1, ne']
      · by_cases h2 : R = Q
        · simp [h2, ne'.symm]
        · simp [h1, h2]
    rw [e] at y1Impl
    obtain ⟨s1, s2⟩ := elimInProof_7 w' _ (fun _ => le_rfl) y (y1Impl ▸ Submodule.mem_span_singleton_self y)
    have r1 := reg _ s1 _ n1
    have r2 := reg _ s1 _ n2Impl
    rw [← g2 _ n1] at y2
    rw [← g2 _ n2Impl] at hRLeY
    rw [Pi.single_eq_same] at r1 r2
    refine ⟨fun q hq => ?_, _, s1, fun γ hγ => ?_⟩
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (y1Impl.le (hq w' trivial))
      rw [hr q hq _ n1, hr q hq _ n2Impl, ← hc, smul_mul_assoc, smul_mul_assoc, P.algebraMapIdentity_12 hC c r1, Q.algebraMapIdentity_12 hC c r2,
        y2, hRLeY]
    · split_ifs with e
      · rcases e with rfl | rfl <;> rwa [hr _ s1 _ hγ, Pi.single_eq_same]
      · exact s2 γ hγ fun R hR => (e ((a4Impl γ hγ).1 (by rw [hR]))).elim
  let f : (∀ i, S.K i) →ₗ[L] (S.endInProof → L) := .pi fun β => if β ∈ S.topIdentity then .proj β ∘ₗ r else 0
  have ringHomEqMatrix : ∀ q β, f q β = if β ∈ S.topIdentity then r q β else 0 := fun q β => by
    rw [LinearMap.pi_apply]
    split_ifs <;> rfl
  refine ⟨f, fun q hq β => ?_, le_antisymm ?_ (iSup_le ?_), le_antisymm ?_ (Submodule.span_le.2 ?_),
    fun i hi => ?_⟩
  · rw [ringHomEqMatrix]
    exact if_ctx_congr Iff.rfl (fun h => hr q ((sec q).1 hq).1 β (hn β h)) fun _ => rfl
  · rintro q ⟨h1, h2⟩
    obtain ⟨u, m⟩ := (sec q).1 h1
    have z1Impl : ∀ β ∈ S.topIdentity, r q β = 0 := fun β h => by simpa [ringHomEqMatrix, h] using congrFun (LinearMap.mem_ker.1 h2) β
    rw [← univ_sum_single q]
    refine sum_mem fun i _ => Submodule.mem_iSup_of_mem i ⟨q i, (mem _ _ _).2 fun P => ?_, rfl⟩
    by_cases h : ⟨i, P⟩ ∈ S.rangeBound
    · rw [c1 _ h]
      refine (zero q u _ h).1 ((em _).elim (z1Impl _) fun h' => (m _ h).trans (z1Impl _ ?_))
      exact by_contra fun h'' => h' ((hPar_8 primInProof _ h).1.2 h'')
    · simpa [hcu, h] using (mem _ _ _).1 (u i trivial) P
  · rintro i _ ⟨y, hy, rfl⟩
    obtain ⟨s1, s2⟩ := elimInProof_7 i _ (fun P => by have := hLtInProof_14 i P; omega) y hy
    have s3Impl := fun γ hγ => s2 γ hγ fun P _ => by have := hLtInProof_14 i P; omega
    refine ⟨(sec _).2 ⟨s1, fun β h => (s3Impl β h).trans (s3Impl _ (S.topMemRangeBound.2 h)).symm⟩, funext fun β => ?_⟩
    exact (ringHomEqMatrix _ β).trans (ite_eq_right_iff.2 fun h => s3Impl β (hn β h))
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨u, m⟩ := (sec q).1 hq
    have := (S.aevalEqAlgebraMap S.pos.some).charZeroInProof
    have e1 : ∑ β ∈ S.topIdentity, r q β • Pi.single β (1 : L) = f q := funext fun γ => by
      simp [ringHomEqMatrix, Finset.sum_apply, Pi.single_apply]
    have e2 : ∑ β ∈ S.topIdentity, r q β • Pi.single (S.signIdentity β) (1 : L) = f q := by
      rw [← e1]
      exact sum_nbij' S.signIdentity S.signIdentity hfe hfe (fun β h => (hf β h).2.2.1) (fun β h => (hf β h).2.2.1) fun β h => by
        rw [m β (hn β h), (colIdentity β h).1 q u, ← m _ (hf β h).1]
    rw [← Submodule.smul_mem_iff _ (two_ne_zero (α := L)), two_smul]
    nth_rw 1 [← e1]
    rw [← e2, ← sum_add_distrib]
    refine sum_mem fun β h => ?_
    rw [← smul_add]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, h, by congr!⟩)
  · rintro _ ⟨β, h, rfl⟩
    obtain ⟨q1Impl, u1, r1⟩ := one β h
    obtain ⟨q2Impl, primrecGtUnpair, r2⟩ := one _ (hfe β h)
    obtain ⟨q3Impl, wittVector, addBound⟩ := (colIdentity β h).2
    have ne := (hf β h).2.1
    have sp : ∀ γ A B : S.endInProof, B ≠ A →
        (if γ = A ∨ γ = B then (1 : L) else 0) = (if γ = A then 1 else 0) + if γ = B then 1 else 0 := by
      intro γ A B h
      by_cases h1 : γ = A
      · simp [h1, h.symm]
      · simp [h1]
    refine ⟨q1Impl + q2Impl + q3Impl, (sec _).2 ⟨add_mem (add_mem u1 primrecGtUnpair) wittVector, fun γ hγ => ?_⟩, funext fun γ => ?_⟩
    · have h' := S.topMemRangeBound.2 hγ
      have equivPerm : ∀ A, S.topInProof γ = A ↔ γ = S.topInProof A := fun A => S.involutiveTop.eq_iff
      simp only [map_add, Pi.add_apply, r1 _ hγ, r2 _ hγ, addBound _ hγ, r1 _ h', r2 _ h', addBound _ h', equivPerm, S.hTopIdentity,
        sp _ _ _ ne, sp _ _ _ (S.injectiveTop.ne ne)]
      ring
    · rw [ringHomEqMatrix]
      split_ifs with hγ
      · have oneMemPow : γ ≠ S.topInProof β := fun e => (hPar_8 primInProof β (hn β h)).1.1 h (e ▸ hγ)
        have powBoundInProof : γ ≠ S.topInProof (S.signIdentity β) := fun e => (hPar_8 primInProof _ (hf β h).1).1.1 (hfe β h) (e ▸ hγ)
        simp [r1 _ (hn _ hγ), r2 _ (hn _ hγ), addBound _ (hn _ hγ), oneMemPow, powBoundInProof, Pi.single_apply]
        congr!
      · have oneMemPow : γ ≠ β := fun e => hγ (e ▸ h)
        have powBoundInProof : γ ≠ S.signIdentity β := fun e => hγ (e ▸ hfe β h)
        simp [oneMemPow, powBoundInProof]
  · have g0Impl := (primInProof.1 i).2 hi
    rw [FintFieldAlgRedData.d, EqnLocallyOpensToBaseData.mLeAdd, hC.ratFunc_7, g0Impl] at hi
    rw [zMemRange, Frame.R, hC.arithmeticCondition_5 _ _ _ (by rw [EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.minpolyLeNatDegree, hC.ratFunc_7, g0Impl]; omega),
      Submodule.map_bot]

end Arithmetic.FunctionFieldCurves.AutomorphismAge

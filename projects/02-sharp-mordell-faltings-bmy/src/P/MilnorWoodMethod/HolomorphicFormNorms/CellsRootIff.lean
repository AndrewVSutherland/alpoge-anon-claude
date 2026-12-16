import P.MilnorWoodMethod.HolomorphicFormNorms.MapMulAlgEquivEq
import P.MilnorWoodMethod.HolomorphicFormNorms.CellsTop

noncomputable section

namespace Arithmetic.MilnorWood.MarkedCurves.SubmoduleMvPolynomialCondition_3

open GenusImpl.MetricBallCondition
open GenusImpl.MetricBallCondition Set Cone GenusImpl
open scoped LaurentSeries

namespace cellsRootIff_3

open Filter Topology Metric

theorem hIdentity {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}
    (C : GenusImpl.MvPolynomialPolynomialConstBallData R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [GenusImpl.MvPolynomialPolynomialConstBallData.map, GenusImpl.MvPolynomialPolynomialConstBallData.mk.injEq, true_and]
  funext j
  ext n
  simp

theorem evalIdentityIdentity_4 {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (M : CellData R g n)
    (ρ : R →+* R') (p : CardCarrier n) : (M.map ρ).evalIdentity_2 p = ρ (M.evalIdentity_2 p) := by
  rcases p with p | q <;> rfl

theorem isUnitToSubring_2 {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (n : ℕ)
    (hn : n ≠ 0) : IsUnit (n : S.toSubring) := by
  have hK : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hmem : (n : K)⁻¹ ∈ S.toSubring := by
    rw [Subalgebra.mem_toSubring]
    have h : (n : K)⁻¹ = algebraMap ℚ K ((n : ℚ)⁻¹) := by simp
    rw [h]
    exact S.algebraMap_mem _
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  simp [hK]

theorem isUnitInProof_11 {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (n : ℕ)
    (hn : n ≠ 0) : IsUnit (n : S) := by
  have h := (Ne.isUnit (Nat.cast_ne_zero.2 hn : (n : ℚ) ≠ 0)).map (algebraMap ℚ S)
  simpa using h

theorem filterGermNe {f h : ℂ → ℂ}
    (H : (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) = (h : Germ (𝓝[≠] (0 : ℂ)) ℂ)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t = h t :=
  Filter.Germ.coe_eq.1 H

theorem ballMembership_5 {p : ℂ → Prop} (H : ∀ᶠ t in 𝓝[≠] (0 : ℂ), p t) :
    ∃ r > (0 : ℝ), ∀ t ∈ ball (0 : ℂ) r \ {0}, p t := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 H)
  exact ⟨r, hr, fun t ht => h t ht.1 ht.2⟩

theorem algHomExtOfAdjoinEqTopEq {R B : Type} [CommRing R] [Algebra ℚ R] [CommRing B] [Algebra ℚ B]
    {t : Set R} (ht : Algebra.adjoin ℚ t = ⊤) (φ₁ φ₂ : R →+* B) (h : ∀ a ∈ t, φ₁ a = φ₂ a) :
    φ₁ = φ₂ := by
  have H := AlgHom.ext_of_adjoin_eq_top ht (φ₁ := φ₁.toRatAlgHom) (φ₂ := φ₂.toRatAlgHom) h
  ext x
  exact DFunLike.congr_fun H x

theorem ballEqU (G : FieldCharCharZeroMeromorphicAtData) {R S : Type} [CommRing R] [CommRing S]
    (t : Finset R) (hMap_300 : R →+* S) (ιS : S →+* G.K) (E : ℂ → S →+* ℂ) (ρ : ℂ → R →+* ℂ) (N : ℕ)
    (modularFormEta : S) (hE : ∀ a, G.ι (ιS a) = (fun s => E s a : ℂ → ℂ))
    (extraInProof : ∀ a, G.ι (ιS (hMap_300 a)) = (fun s => ρ (s ^ N) a : ℂ → ℂ))
    (hs : G.ι (ιS modularFormEta) = (id : ℂ → ℂ)) :
    ∃ r > (0 : ℝ), ∀ u ∈ ball (0 : ℂ) r \ {0},
      (∀ a ∈ t, E u (hMap_300 a) = ρ (u ^ N) a) ∧ E u modularFormEta = u := by
  refine ballMembership_5 (Filter.Eventually.and
    ((Filter.eventually_all_finset t).2 fun a _ => ?_) ?_)
  · refine filterGermNe ?_
    rw [← hE (hMap_300 a)]
    exact extraInProof a
  · refine filterGermNe ?_
    rw [← hE modularFormEta]
    exact hs

end cellsRootIff_3

theorem cellsRootIff_3 : ArithmeticGeneratorsCondition_17 := by
  intro aevalEqZero_7 G g n N e R _ _ _ M ρ ρ' D Φ hg hN hM extraInProof hD hDn hiso
  classical
  have cells := aevalEqZero_7.cells
  have MonoSubringValuationSubringData := aevalEqZero_7.freeRingFilterCondition
  have CharZeroGeneralTypeCondition := cells.rootIff.genusInProof
  have SubfieldSubringCondition := cells.rootIff.generate
  have IsDomainHenselianLocalRingCondition := cells.rootIff.genusInProof_2
  have finsuppSingle_53 : small g ≠ 0 := Nat.factorial_ne_zero _
  have algebraMapInProof_152 := (CharZeroGeneralTypeCondition G.O g D.toMvPolynomialPolynomialConstBallData hD.1).2.2.2.2.2.1 G.K G.O.subtype
  have hWittVectorEqUnitSpec : (D.toMvPolynomialPolynomialConstBallData.map G.O.subtype).IsAdmissibleImpl := algebraMapInProof_152.1
  have hSubtypeIdentity_6 : (D.toMvPolynomialPolynomialConstBallData.map G.O.subtype).SubMatrixLowRelEqCases := algebraMapInProof_152.2.2.1 hDn
  have lieInProof_141 : (M.toMvPolynomialPolynomialConstBallData.map ρ').IsAdmissibleImpl := ((CharZeroGeneralTypeCondition R g M.toMvPolynomialPolynomialConstBallData hM.1).2.2.2.2.2.1 G.K ρ').1
  obtain ⟨T, hT⟩ := aevalEqZero_7.cellsInProof_4 G.K g (M.toMvPolynomialPolynomialConstBallData.map ρ') (D.toMvPolynomialPolynomialConstBallData.map G.O.subtype)
    (G.s ^ e) Φ hg hiso.1 hSubtypeIdentity_6.1
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℚ R).FG)
  let extra : Finset G.K := T ∪ {(G.s : G.K), ((G.s⁻¹ : G.Kˣ) : G.K)} ∪
    (GenusImpl.rangeIccInProof g).image (fun p => ((D.c p.1 p.2 : G.O) : G.K))
  let S : Subalgebra ℚ G.K := (⊤ : Subalgebra ℚ R).map ρ'.toRatAlgHom ⊔
    Algebra.adjoin ℚ (extra : Set G.K)
  have hSubalgebraIdentity_21 : S.FG := (Subalgebra.FG.map _ ⟨t, ht⟩).sup (Subalgebra.fg_adjoin_finset _)
  have realInProof_79 : ∀ a, ρ' a ∈ S := fun a =>
    (le_sup_left : _ ≤ S) (Subalgebra.mem_map.2 ⟨a, Algebra.mem_top, rfl⟩)
  have hex : ∀ x ∈ extra, x ∈ S := fun x hx =>
    (le_sup_right : _ ≤ S) (Algebra.subset_adjoin (Finset.mem_coe.2 hx))
  have hsS : (G.s : G.K) ∈ S := hex _ (by simp [extra])
  have hsiS : ((G.s⁻¹ : G.Kˣ) : G.K) ∈ S := hex _ (by simp [extra])
  let ιS : S →+* G.K := (S.val : S →+* G.K)
  have hInjectiveEqSubtype_3 : Function.Injective ιS := Subtype.val_injective
  let hMap_300 : R →+* S := ρ'.codRestrict S realInProof_79
  have hAlgebraMapNeRoot_3 : ιS.comp hMap_300 = ρ' := by ext x; rfl
  let modularFormEta : Sˣ := ⟨⟨G.s, hsS⟩, ⟨_, hsiS⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
  let μ₀ : Sˣ := modularFormEta ^ e
  have hUnitsIdentity_5 : Units.map (ιS : S →* G.K) modularFormEta = G.s := Units.ext rfl
  have hμ₀ : ιS (μ₀ : S) = ((G.s ^ e : G.Kˣ) : G.K) := by
    rw [← hUnitsIdentity_5, ← map_zpow]
    rfl
  let C₀ : GenusImpl.MvPolynomialPolynomialConstBallData S g := M.toMvPolynomialPolynomialConstBallData.map hMap_300
  have hIsAdmissibleIdentity : C₀.IsAdmissibleImpl := ((CharZeroGeneralTypeCondition R g M.toMvPolynomialPolynomialConstBallData hM.1).2.2.2.2.2.1 S hMap_300).1
  have hExtra : C₀.map ιS = M.toMvPolynomialPolynomialConstBallData.map ρ' := by
    simp only [C₀, cellsRootIff_3.hIdentity, hAlgebraMapNeRoot_3]
  have hSubtypeEqBy : ∀ j w, (D.toMvPolynomialPolynomialConstBallData.map G.O.subtype).c j w ∈ S.toSubring := by
    refine (SubfieldSubringCondition G.K S.toSubring g (D.toMvPolynomialPolynomialConstBallData.map G.O.subtype) hg
      (cellsRootIff_3.isUnitToSubring_2 S _ finsuppSingle_53) hWittVectorEqUnitSpec).2 hSubtypeIdentity_6 ?_
    intro p hp
    rw [Subalgebra.mem_toSubring]
    exact hex _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, hp, rfl⟩))
  obtain ⟨hExtra_7, hExtra_5, hExtra_6, -, -⟩ :=
    (CharZeroGeneralTypeCondition G.K g (D.toMvPolynomialPolynomialConstBallData.map G.O.subtype) hWittVectorEqUnitSpec).2.2.2.2.2.2 S ιS hInjectiveEqSubtype_3
      (fun j w => ⟨⟨_, hSubtypeEqBy j w⟩, rfl⟩)
  obtain ⟨Φ₀, pointIsOfFinAddOrder⟩ := hT S ιS C₀ hExtra_7 μ₀ hInjectiveEqSubtype_3
    (fun x hx => ⟨⟨x, hex x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))⟩, rfl⟩)
    (cellsRootIff_3.isUnitInProof_11 S _ finsuppSingle_53) hIsAdmissibleIdentity hExtra_5 hExtra hExtra_6 hμ₀
  obtain ⟨Φ', hExtra_3, hExtra_4⟩ := (((IsDomainHenselianLocalRingCondition S).2 μ₀).2 Φ₀ pointIsOfFinAddOrder.1).2.2.1 G.K ιS
  have hUnitsIdentity_2 : Units.map (ιS : S →* G.K) μ₀ = G.s ^ e := Units.ext hμ₀
  have hSubsemiringDepEqBy_5 : (M.toMvPolynomialPolynomialConstBallData.map ρ').subsemiringDep (D.toMvPolynomialPolynomialConstBallData.map G.O.subtype) (G.s ^ e) Φ' := by
    have H := ((CharZeroGeneralTypeCondition S g C₀ hIsAdmissibleIdentity).2.2.2.2.2.1 G.K ιS).2.2.2.2 hExtra_7 μ₀ Φ₀ Φ' hExtra_5 pointIsOfFinAddOrder hExtra_3 hExtra_4
    rw [hExtra, hExtra_6, hUnitsIdentity_2] at H
    exact H
  have hRootIffIdentity : Φ' = Φ := (cells.genusInProof_3 G.K g (M.toMvPolynomialPolynomialConstBallData.map ρ') (G.s ^ e) lieInProof_141).1 _ Φ' Φ hg
    (Nat.cast_ne_zero.2 finsuppSingle_53) hSubsemiringDepEqBy_5 hiso.1
  have hptImpl : ∀ i, ∃! p' : ℕ → S, MarkedCurves.IsPointInProof hExtra_7 p' ∧
      ∀ j, (hMap_300 ∘ M.val i) j = MarkedCurves.valueImpl p' (Φ₀ (C₀.f j)) := by
    intro i
    have hp := (((MonoSubringValuationSubringData R g M.toMvPolynomialPolynomialConstBallData hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.1 S hMap_300).1
    exact (((MonoSubringValuationSubringData S g C₀ hIsAdmissibleIdentity).2 (hMap_300 ∘ M.val i) hp).2.2.2.2.2 hExtra_7 μ₀ Φ₀ hExtra_5 pointIsOfFinAddOrder).1
  choose idealSpan hpvImpl _ using hptImpl
  let D₀ : CellData S g n := ⟨hExtra_7, idealSpan⟩
  have hAevalEqAlgebraMap_3 : ∀ i, ιS ∘ idealSpan i = G.O.subtype ∘ D.val i := by
    intro i
    have mulRingNorm := (((MonoSubringValuationSubringData R g M.toMvPolynomialPolynomialConstBallData hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.1 G.K ρ').1
    have hU := (((MonoSubringValuationSubringData G.K g (M.toMvPolynomialPolynomialConstBallData.map ρ') lieInProof_141).2 (ρ' ∘ M.val i) mulRingNorm).2.2.2.2.2
      (D.toMvPolynomialPolynomialConstBallData.map G.O.subtype) (G.s ^ e) Φ hWittVectorEqUnitSpec hiso.1).1
    refine hU.unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · have h := (((MonoSubringValuationSubringData S g hExtra_7 hExtra_5).2 (idealSpan i) (hpvImpl i).1).2.2.2.2.1 G.K ιS).1
      rwa [hExtra_6] at h
    · intro j
      have h1 := (hpvImpl i).2 j
      have h2 := (((MonoSubringValuationSubringData S g hExtra_7 hExtra_5).2 (idealSpan i) (hpvImpl i).1).2.2.2.2.1 G.K ιS).2 (Φ₀ (C₀.f j))
      rw [← hRootIffIdentity, ← hExtra]
      show ρ' (M.val i j) = MarkedCurves.valueImpl (ιS ∘ idealSpan i) (Φ' ((C₀.f j).map ιS))
      rw [hExtra_4, h2, ← h1]
      rfl
    · exact (((MonoSubringValuationSubringData G.O g D.toMvPolynomialPolynomialConstBallData hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 G.K G.O.subtype).1
    · exact hiso.2 i
  have hNormLeX : ∀ p, ((D₀.evalIdentity_2 p : S) : G.K) = ((D.evalIdentity_2 p : G.O) : G.K) := by
    intro p
    rcases p with ⟨j, w⟩ | ⟨i, j⟩
    · exact congrArg (fun K => GenusImpl.MvPolynomialPolynomialConstBallData.c K j w) hExtra_6
    · exact congrFun (hAevalEqAlgebraMap_3 i) j
  obtain ⟨r₀, hr₀, E, hE⟩ := aevalEqZero_7.cellsInProof_5 G S hSubalgebraIdentity_21
  obtain ⟨r₁, hr₁, hr₁'⟩ := cellsRootIff_3.ballEqU G t hMap_300 ιS E ρ N (modularFormEta : S)
    (fun a => (hE a).2.1) (fun a => extraInProof a) G.coord
  set r := min r₀ r₁
  have hCompletionIdentityEqUnfold : 0 < r := lt_min hr₀ hr₁
  have hball : Metric.ball (0 : ℂ) r ⊆ Metric.ball 0 r₀ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have logHeightInProof_13 : ∀ u ∈ Metric.ball (0 : ℂ) r \ {0}, (E u).comp hMap_300 = ρ (u ^ N) := by
    intro u hu
    have hu' : u ∈ Metric.ball (0 : ℂ) r₁ \ {0} :=
      ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩
    exact cellsRootIff_3.algHomExtOfAdjoinEqTopEq ht _ _ fun a ha => (hr₁' u hu').1 a ha
  have hkeyImpl : ∀ u ∈ Metric.ball (0 : ℂ) r \ {0}, C₀.map (E u) = M.toMvPolynomialPolynomialConstBallData.map (ρ (u ^ N)) := by
    intro u hu
    simp only [C₀, cellsRootIff_3.hIdentity, logHeightInProof_13 u hu]
  have hsuImpl : ∀ u ∈ Metric.ball (0 : ℂ) r \ {0}, E u (modularFormEta : S) = u := fun u hu =>
    (hr₁' u ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩).2
  let complexInProof_29 := fun u : ℂ => ((IsDomainHenselianLocalRingCondition S).2 μ₀).2 Φ₀ pointIsOfFinAddOrder.1 |>.2.2.1 ℂ (E u)
  let M' : ℂ → CellData ℂ g n := fun u => if u = 0 then D.map G.ev else D₀.map (E u)
  let Ψ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩ := fun u => if u = 0 then AlgEquiv.refl else (complexInProof_29 u).choose
  have hOrderDistinct : hExtra_7.cardLeDistBound = D.cardLeDistBound := congrArg GenusImpl.MvPolynomialPolynomialConstBallData.cardLeDistBound hExtra_6
  refine ⟨M', ⟨hN, r, hCompletionIdentityEqUnfold, ?_, ?_, Ψ, ?_, ?_⟩, by simp [M']⟩
  · intro p
    have hmem : (D₀.evalIdentity_2 p : S).1 ∈ G.O := by rw [hNormLeX]; exact (D.evalIdentity_2 p).2
    refine (((hE (D₀.evalIdentity_2 p)).2.2 hmem).mono hball).congr fun u _ => ?_
    by_cases hu : u = 0
    · subst hu
      simp only [M', ↓reduceIte, cellsRootIff_3.evalIdentityIdentity_4, Function.update_self]
      exact congrArg G.ev (Subtype.ext (hNormLeX p).symm)
    · simp only [M', hu, ↓reduceIte, cellsRootIff_3.evalIdentityIdentity_4, Function.update_of_ne hu]
  · intro u _
    by_cases hu : u = 0
    · subst hu
      simp only [M', ↓reduceIte]
      refine ⟨trivial, ((CharZeroGeneralTypeCondition G.O g D.toMvPolynomialPolynomialConstBallData hD.1).2.2.2.2.2.1 ℂ G.ev).1, fun i => ?_⟩
      exact (((MonoSubringValuationSubringData G.O g D.toMvPolynomialPolynomialConstBallData hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 ℂ G.ev).1
    · simp only [M', hu, ↓reduceIte]
      refine ⟨hOrderDistinct, ((CharZeroGeneralTypeCondition S g hExtra_7 hExtra_5).2.2.2.2.2.1 ℂ (E u)).1, fun i => ?_⟩
      exact (((MonoSubringValuationSubringData S g hExtra_7 hExtra_5).2 (idealSpan i) (hpvImpl i).1).2.2.2.2.1 ℂ (E u)).1
  · intro j l
    refine ((hE ((Φ₀ (C₀.f j)).coeff l)).1.continuousOn.mono
      (Set.sdiff_subset_sdiff_left hball)).congr fun u hu => ?_
    have hu0 : u ≠ 0 := hu.2
    simp only [Ψ, hu0, ↓reduceIte]
    show ((complexInProof_29 u).choose ((M.toMvPolynomialPolynomialConstBallData.map (ρ (u ^ N))).f j)).coeff l = _
    rw [← hkeyImpl u hu]
    show ((complexInProof_29 u).choose ((C₀.f j).map (E u))).coeff l = _
    rw [(complexInProof_29 u).choose_spec.2]
    rfl
  · intro u hu
    have hu' : (u : ℂ) ∈ Metric.ball (0 : ℂ) r \ {0} := ⟨mem_ball_zero_iff.2 hu, u.ne_zero⟩
    have hspec := (complexInProof_29 u).choose_spec
    have H := ((CharZeroGeneralTypeCondition S g C₀ hIsAdmissibleIdentity).2.2.2.2.2.1 ℂ (E u)).2.2.2.2 hExtra_7 μ₀ Φ₀ (complexInProof_29 u).choose hExtra_5 pointIsOfFinAddOrder
      hspec.1 hspec.2
    have hvalImpl : ∀ i j, ρ ((u : ℂ) ^ N) (M.val i j) =
        MarkedCurves.valueImpl (E u ∘ idealSpan i) ((complexInProof_29 u).choose ((C₀.f j).map (E u))) := by
      intro i j
      have h1 := (hpvImpl i).2 j
      have h2 := (((MonoSubringValuationSubringData S g hExtra_7 hExtra_5).2 (idealSpan i) (hpvImpl i).1).2.2.2.2.1 ℂ (E u)).2 (Φ₀ (C₀.f j))
      rw [hspec.2, h2, ← h1, ← logHeightInProof_13 u hu']
      rfl
    have measurableSetInProof_34 : Units.map ((E u) : S →* ℂ) μ₀ = u ^ e := by
      have h1 : Units.map ((E u) : S →* ℂ) modularFormEta = u := Units.ext (hsuImpl u hu')
      simp only [μ₀, map_zpow, h1]
    simp only [Ψ, M', u.ne_zero, ↓reduceIte]
    generalize (complexInProof_29 u).choose = extraInProof_3 at H hvalImpl ⊢
    rw [measurableSetInProof_34, hkeyImpl u hu'] at H
    refine ⟨H, fun i j => ?_⟩
    show ρ ((u : ℂ) ^ N) (M.val i j) =
      MarkedCurves.valueImpl (E u ∘ idealSpan i) (extraInProof_3 ((M.toMvPolynomialPolynomialConstBallData.map (ρ ((u : ℂ) ^ N))).f j))
    rw [← hkeyImpl u hu']
    exact hvalImpl i j

end Arithmetic.MilnorWood.MarkedCurves.SubmoduleMvPolynomialCondition_3

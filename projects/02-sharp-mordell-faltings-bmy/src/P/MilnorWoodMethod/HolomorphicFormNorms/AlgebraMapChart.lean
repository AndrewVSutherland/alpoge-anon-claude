import P.MilnorWoodMethod.HolomorphicFormNorms.MapMulAlgEquivEq
import P.MilnorWoodMethod.HolomorphicFormNorms.BirationalData

noncomputable section

namespace Arithmetic.MilnorWood.GenusImpl.MetricBallCondition

open NormalForms (TopIntSmulSubData)
open RootMonodromy (MonicNatDegreeCondition AnalyticAtSeparableCondition)
open NormalForms (TopIntSmulSubData)
open RootMonodromy (MonicNatDegreeCondition AnalyticAtSeparableCondition)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace algebraMapChart

theorem hIdentity {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}
    (C : MvPolynomialPolynomialConstBallData R g) (ρ : R →+* R') (σ : R' →+* R'') : (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [MvPolynomialPolynomialConstBallData.map, MvPolynomialPolynomialConstBallData.mk.injEq, true_and]
  funext j
  ext n
  simp

theorem arithmeticGenusEq_3 {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (C : MvPolynomialPolynomialConstBallData R g) (ρ : R →+* R')
    (j : ℕ) (w : ℤ) : (C.map ρ).c j w = ρ (C.c j w) := rfl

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

theorem isUnitInProof_11 {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (n : ℕ) (hn : n ≠ 0) :
    IsUnit (n : S) := by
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

end algebraMapChart

theorem algebraMapChart : ArithmeticGenusCondition_4 := by
  intro cells arithmeticCondition_7 reps descend G g N e R _ _ _ C ρ ρ' D Φ hg hN hC extraInProof hD hDn hiso
  classical
  have CharZeroGeneralTypeCondition := cells.rootIff.genusInProof
  have SubfieldSubringCondition := cells.rootIff.generate
  have IsDomainHenselianLocalRingCondition := cells.rootIff.genusInProof_2
  have finsuppSingle_53 : small g ≠ 0 := Nat.factorial_ne_zero _
  have algebraMapInProof_152 := (CharZeroGeneralTypeCondition G.O g D hD).2.2.2.2.2.1 G.K G.O.subtype
  have hWittVectorEqUnitSpec : (D.map G.O.subtype).IsAdmissibleImpl := algebraMapInProof_152.1
  have hSubtypeIdentity_6 : (D.map G.O.subtype).SubMatrixLowRelEqCases := algebraMapInProof_152.2.2.1 hDn
  obtain ⟨T, hT⟩ := descend G.K g (C.map ρ') (D.map G.O.subtype) (G.s ^ e) Φ hg hiso hSubtypeIdentity_6.1
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℚ R).FG)
  let extra : Finset G.K := T ∪ {(G.s : G.K), ((G.s⁻¹ : G.Kˣ) : G.K)} ∪
    (rangeIccInProof g).image (fun p => ((D.c p.1 p.2 : G.O) : G.K))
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
  let C₀ : MvPolynomialPolynomialConstBallData S g := C.map hMap_300
  have hIsAdmissibleIdentity : C₀.IsAdmissibleImpl := ((CharZeroGeneralTypeCondition R g C hC).2.2.2.2.2.1 S hMap_300).1
  have hExtra : C₀.map ιS = C.map ρ' := by
    simp only [C₀, algebraMapChart.hIdentity, hAlgebraMapNeRoot_3]
  have hSubtypeEqBy : ∀ j w, (D.map G.O.subtype).c j w ∈ S.toSubring := by
    refine (SubfieldSubringCondition G.K S.toSubring g (D.map G.O.subtype) hg
      (algebraMapChart.isUnitToSubring_2 S _ finsuppSingle_53) hWittVectorEqUnitSpec).2 hSubtypeIdentity_6 ?_
    intro p hp
    rw [Subalgebra.mem_toSubring]
    exact hex _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, hp, rfl⟩))
  obtain ⟨D₀, hExtra_5, hExtra_6, -, -⟩ := (CharZeroGeneralTypeCondition G.K g (D.map G.O.subtype) hWittVectorEqUnitSpec).2.2.2.2.2.2 S ιS hInjectiveEqSubtype_3
    (fun j w => ⟨⟨_, hSubtypeEqBy j w⟩, rfl⟩)
  obtain ⟨Φ₀, pointIsOfFinAddOrder⟩ := hT S ιS C₀ D₀ μ₀ hInjectiveEqSubtype_3
    (fun x hx => ⟨⟨x, hex x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))⟩, rfl⟩)
    (algebraMapChart.isUnitInProof_11 S _ finsuppSingle_53) hIsAdmissibleIdentity hExtra_5 hExtra hExtra_6 hμ₀
  obtain ⟨r₀, hr₀, E, hE⟩ := reps G S hSubalgebraIdentity_21
  have hgerm : ∀ᶠ u in 𝓝[≠] (0 : ℂ), (∀ a ∈ t, E u (hMap_300 a) = ρ (u ^ N) a) ∧ E u (modularFormEta : S) = u := by
    refine Filter.Eventually.and ((Filter.eventually_all_finset t).2 fun a _ => ?_) ?_
    · refine algebraMapChart.filterGermNe ?_
      rw [← (hE (hMap_300 a)).2.1]
      exact extraInProof a
    · refine algebraMapChart.filterGermNe ?_
      rw [← (hE (modularFormEta : S)).2.1]
      exact G.coord
  obtain ⟨r₁, hr₁, hr₁'⟩ := algebraMapChart.ballMembership_5 hgerm
  have hkeyImpl : ∀ u ∈ ball (0 : ℂ) (min r₀ r₁) \ {0}, C₀.map (E u) = C.map (ρ (u ^ N)) := by
    intro u hu
    have hu' : u ∈ ball (0 : ℂ) r₁ \ {0} :=
      ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩
    have hh : (E u).comp hMap_300 = ρ (u ^ N) :=
      algebraMapChart.algHomExtOfAdjoinEqTopEq ht _ _ fun a ha => (hr₁' u hu').1 a ha
    simp only [C₀, algebraMapChart.hIdentity, hh]
  have hsuImpl : ∀ u ∈ ball (0 : ℂ) (min r₀ r₁) \ {0}, E u (modularFormEta : S) = u := fun u hu =>
    (hr₁' u ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩).2
  set r := min r₀ r₁
  have hCompletionIdentityEqUnfold : 0 < r := lt_min hr₀ hr₁
  have hball : ball (0 : ℂ) r ⊆ ball 0 r₀ := Metric.ball_subset_ball (min_le_left _ _)
  let complexInProof_29 := fun u : ℂ => ((IsDomainHenselianLocalRingCondition S).2 μ₀).2 Φ₀ pointIsOfFinAddOrder.1 |>.2.2.1 ℂ (E u)
  let C' : ℂ → MvPolynomialPolynomialConstBallData ℂ g := fun u => if u = 0 then D.map G.ev else D₀.map (E u)
  let Ψ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩ := fun u => if u = 0 then AlgEquiv.refl else (complexInProof_29 u).choose
  have hOrderDistinct : D₀.cardLeDistBound = D.cardLeDistBound := congrArg MvPolynomialPolynomialConstBallData.cardLeDistBound hExtra_6
  have hComputableGt : ∀ j w, ((D₀.c j w : S) : G.K) = ((D.c j w : G.O) : G.K) := fun j w =>
    congrArg (fun K => MvPolynomialPolynomialConstBallData.c K j w) hExtra_6
  refine ⟨C', ⟨hN, r, hCompletionIdentityEqUnfold, ?_, ?_, Ψ, ?_, ?_⟩, by simp [C']⟩
  · intro j w
    have hmem : (D₀.c j w : S).1 ∈ G.O := by rw [hComputableGt]; exact (D.c j w).2
    refine (((hE (D₀.c j w)).2.2 hmem).mono hball).congr fun u _ => ?_
    by_cases hu : u = 0
    · subst hu
      simp only [C', ↓reduceIte, algebraMapChart.arithmeticGenusEq_3, Function.update_self]
      exact congrArg G.ev (Subtype.ext (hComputableGt j w).symm)
    · simp only [C', hu, ↓reduceIte, algebraMapChart.arithmeticGenusEq_3, Function.update_of_ne hu]
  · intro u _
    by_cases hu : u = 0
    · subst hu
      simp only [C', ↓reduceIte]
      exact ⟨trivial, ((CharZeroGeneralTypeCondition G.O g D hD).2.2.2.2.2.1 ℂ G.ev).1⟩
    · simp only [C', hu, ↓reduceIte]
      exact ⟨hOrderDistinct, ((CharZeroGeneralTypeCondition S g D₀ hExtra_5).2.2.2.2.2.1 ℂ (E u)).1⟩
  · intro j l
    refine ((hE ((Φ₀ (C₀.f j)).coeff l)).1.continuousOn.mono
      (Set.sdiff_subset_sdiff_left hball)).congr fun u hu => ?_
    have hu0 : u ≠ 0 := hu.2
    simp only [Ψ, hu0, ↓reduceIte]
    rw [← hkeyImpl u hu]
    show ((complexInProof_29 u).choose ((C₀.f j).map (E u))).coeff l = _
    rw [(complexInProof_29 u).choose_spec.2]
    rfl
  · intro u hu
    have hu' : (u : ℂ) ∈ ball (0 : ℂ) r \ {0} := ⟨mem_ball_zero_iff.2 hu, u.ne_zero⟩
    have hspec := (complexInProof_29 u).choose_spec
    have H := ((CharZeroGeneralTypeCondition S g C₀ hIsAdmissibleIdentity).2.2.2.2.2.1 ℂ (E u)).2.2.2.2 D₀ μ₀ Φ₀ (complexInProof_29 u).choose hExtra_5 pointIsOfFinAddOrder
      hspec.1 hspec.2
    have measurableSetInProof_34 : Units.map ((E u) : S →* ℂ) μ₀ = u ^ e := by
      have h1 : Units.map ((E u) : S →* ℂ) modularFormEta = u := Units.ext (hsuImpl u hu')
      simp only [μ₀, map_zpow, h1]
    simp only [Ψ, C', u.ne_zero, ↓reduceIte]
    generalize (complexInProof_29 u).choose = extraInProof_3 at H ⊢
    rw [measurableSetInProof_34, hkeyImpl u hu'] at H
    exact H

end Arithmetic.MilnorWood.GenusImpl.MetricBallCondition

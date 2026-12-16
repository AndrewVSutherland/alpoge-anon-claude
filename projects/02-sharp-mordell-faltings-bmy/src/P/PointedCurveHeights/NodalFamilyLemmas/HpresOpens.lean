import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



open CategoryTheory AlgebraicGeometry Module

theorem arithmeticSmoothCurve_19 {E L : Type} [Field E] [Field L] [Algebra E L] {b b' : Set L}
    {m : ℕ} {s : L} {z : L × L × E} (h : SignIdentityWittVectorCondition b m s z) (hb : b ⊆ b') : SignIdentityWittVectorCondition b' m s z :=
  ⟨hb h.1, hb h.2.1, hb h.2.2⟩

theorem cardCondition_55 {E L : Type} [Field E] [NumberField E] [Field L] [Algebra E L]
    {τ : L} {M M' : ℕ} {H H' : ℝ} {z : L × L × E} (h : CardCondition_8 τ M H z) (hM : M ≤ M')
    (hH : H ≤ H') : CardCondition_8 τ M' H' z :=
  ⟨h.1, h.2.1, h.2.2.1.trans hM, h.2.2.2.1, h.2.2.2.2.trans hH⟩

theorem schemeCompApplyEq {Φ : NodalFamily} {E : Type} [Field E] (φ : Φ.ModelValuationSubringFieldAdjoinData E)
    (w : φ.C.X) : Φ.π (φ.i w) = comapAlgebraMap φ.t := by
  rw [← Scheme.Hom.comp_apply, φ.isPullback.w, Scheme.Hom.comp_apply]
  congr 1
  exact Subsingleton.elim _ _

theorem valueNonneg_433 {E : Type} [Field E] [NumberField E]
    (G : MvPolynomial (Fin 2) E) : 0 ≤ supportLogHeight G :=
  Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _

theorem hpresOpens : ArithmeticSmoothCurveCondition_44 := by
  classical
  intro _ hU hV hB2 hR hIntermediateFieldIdentity hSLImpl hA flatAlgebraMap leMaxRight hPCImpl qParamInProof_5 hpresInProof_5 Φ ν ν' s r k n hgen hfm hpres
  have hIdealIdentity_4 : ArithmeticConeCondition Φ.c := fun y => (hSLImpl Φ y).2.1
  have hpc : ∀ y : Φ.X, ∃ (O : Φ.X.Opens) (j : Fin ν'), y ∈ O ∧ r j ≠ 0 ∧
      ∀ z ∈ O, ∀ (m : ℕ) η i, IsUnitAt z (η / Φ.c z ^ m) →
        s i ^ m / (r j ^ m * η ^ k) ∈ localRing z :=
    hPCImpl Φ.X ν ν' Φ.c s r k hIdealIdentity_4 hpres
  choose O j hyO hrj hO using hpc
  have : CompactSpace Φ.T := QuasiCompact.compactSpace_of_compactSpace Φ.b
  have : CompactSpace Φ.X := QuasiCompact.compactSpace_of_compactSpace Φ.π
  obtain ⟨m, hm, ν₁, W, V, η, hWNeTop, coeffReverse⟩ := leMaxRight Φ.X Φ.T Φ.π Φ.c O hIdealIdentity_4 hgen hyO
  choose hWO hWV hVaff hVaff_3 hVaff_2 using coeffReverse
  choose y hy using hWO
  obtain ⟨instProperSpaceMatrix, P, hPtop⟩ := hA Φ
  have hS' : ∀ (i : Fin ν₁) (l : Fin instProperSpaceMatrix), IsAffineOpen (P l).U ∧
      (insert (η i / (P l).e ^ m) (P l).submoduleField_2).Finite ∧
      ∀ f ∈ insert (η i / (P l).e ^ m) (P l).submoduleField_2,
        IsRegularOnImpl ((P l).U ⊓ Φ.π ⁻¹ᵁ V i) f := by
    intro i l
    refine ⟨(P l).affine, Set.Finite.insert _ ?_, ?_⟩
    · exact Set.Finite.image _ (((Set.finite_range _).union (Set.finite_range _)).union
        ((P l).finite.image2 _ Set.finite_univ))
    · rintro f hf w ⟨hwUImpl, hwV⟩
      rcases hf with rfl | ⟨a, -, rfl⟩
      · have h1 := hVaff_3 i w hwV
        have hu := (P l).unit w hwUImpl
        have hc := (hSLImpl Φ w).1
        have he : (P l).e ≠ 0 := fun h => hu.1 (by rw [h, zero_div])
        have : η i / (P l).e ^ m = η i / Φ.c w ^ m * ((P l).e / Φ.c w)⁻¹ ^ m := by
          rw [inv_div, div_pow, div_mul_div_comm, mul_comm (Φ.c w ^ m) ((P l).e ^ m),
            mul_div_mul_right _ _ (pow_ne_zero _ hc)]
        rw [this]
        exact Subring.mul_mem _ h1 (Subring.pow_mem _ hu.2.2 m)
      · exact ((hU Φ.X).2.2 (P l).U (P l).mem a w hwUImpl).1
  obtain ⟨N₀, hN₀⟩ := hB2 Φ (Fin ν₁) (Fin instProperSpaceMatrix) W V (fun l => (P l).U)
    (fun i => Set.range fun i' => s i' ^ m / (r (j (y i)) ^ m * η i ^ k))
    (fun i l => insert (η i / (P l).e ^ m) (P l).submoduleField_2) hWNeTop hPtop
    (fun i => ⟨hWV i, hVaff i, Set.finite_range _, by
      rintro f ⟨i', rfl⟩ w hw
      exact hO (y i) w (hy i hw) m (η i) i' (hVaff_2 i w hw)⟩) hS'
  have hpat := fun l => hpresInProof_5 Φ (P l) n m N₀ hfm
  choose M' c' N' hpat using hpat
  refine ⟨m, hm, ∑ l, M' l, ∑ l, c' l, N₀ * ∏ l, N' l, ?_⟩
  intro E _ _ φ x z G a b onePoint_33 ha hb
  obtain ⟨τ, κ, l₀, hτ, hl₀, hform, hsecImpl⟩ := flatAlgebraMap Φ E φ x
  obtain ⟨l₁, hl₁, hidImpl⟩ := qParamInProof_5 Φ.X ν ν' Φ.c s r k hIdealIdentity_4 hpres E (x.1 ≫ φ.i) a b m ha hb
  have hZImpl := fun l => hpat l E φ τ κ z G hform onePoint_33
  choose subringInProof_37 hCardEqPow_2 subringInProof_527 subringInProof_524 using hZImpl
  have hptImpl : ∀ w : φ.C.X, Φ.π (φ.i w) = comapAlgebraMap φ.t := schemeCompApplyEq φ
  have hq : comapAlgebraMap φ.q = φ.i (genericPoint φ.C.X) := (hR φ.C.X Φ.X φ.i).1
  have hp : comapAlgebraMap (x.1 ≫ φ.i) = φ.i (x.1 (IsLocalRing.closedPoint E)) := Scheme.Hom.comp_apply _ _ _
  have hFilterIdentity : ∀ i, comapAlgebraMap (x.1 ≫ φ.i) ∈ W i → comapAlgebraMap φ.t ∈ V i := by
    intro i hi
    have h1 : Φ.π (comapAlgebraMap (x.1 ≫ φ.i)) ∈ V i := hWV i hi
    rwa [hp, hptImpl] at h1
  obtain ⟨⟨hHpres_13, hAevalIdentity_45, hHpres_12⟩, -, -⟩ := hV Φ.X E (x.1 ≫ φ.i)
  obtain ⟨⟨derivationIdentity_7, hIdealIdentity_7, -⟩, -, -⟩ := hV Φ.X φ.C.field φ.q
  have hvalImpl : ∀ i, comapAlgebraMap (x.1 ≫ φ.i) ∈ W i → ∃ (η' : φ.C.field) (α : E),
      Value φ.q (η i / Φ.c (comapAlgebraMap φ.q) ^ m) η' ∧
      Value (x.1 ≫ φ.i) (η i / Φ.c (comapAlgebraMap (x.1 ≫ φ.i)) ^ m) α ∧ α ≠ 0 := by
    intro i hi
    have hu := hVaff_2 i _ hi
    have hreg : η i / Φ.c (comapAlgebraMap φ.q) ^ m ∈ localRing (comapAlgebraMap φ.q) := by
      rw [hq]
      exact hVaff_3 i _ (by rw [hptImpl]; exact hFilterIdentity i hi)
    exact ⟨derivationIdentity_7 ⟨_, hreg⟩, hHpres_13 ⟨_, hu.2.1⟩, (hIdealIdentity_7 _ _).2 ⟨hreg, rfl⟩, (hAevalIdentity_45 _ _).2 ⟨hu.2.1, rfl⟩,
      (hHpres_12 _).2 hu⟩
  choose η' α existsCongr hα hα0 using hvalImpl
  refine ⟨τ, l₁ * l₀ ^ (m * k), Set.range fun i : {i // comapAlgebraMap (x.1 ≫ φ.i) ∈ W i} =>
      (η' i.1 i.2 * κ ^ m, α i.1 i.2 * l₀ ^ m), Finset.univ.biUnion subringInProof_37, hτ,
      mul_ne_zero hl₁ (pow_ne_zero _ hl₀), Set.finite_range _, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨i, hi⟩, rfl⟩
    exact hsecImpl ∅ m (η i) (η' i hi) (α i hi)
      (fun w _ => hVaff_3 i _ (by rw [hptImpl]; exact hFilterIdentity i hi)) (existsCongr i hi) (hα i hi) (hα0 i hi)
  · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun l _ => hCardEqPow_2 l)
  · intro w hw
    obtain ⟨l, -, hwl⟩ := Finset.mem_biUnion.1 hw
    have h0 : 0 ≤ supportLogHeight G + (finrank ℚ E : ℝ) := by
      have := valueNonneg_433 G
      positivity
    refine cardCondition_55 (subringInProof_527 l w hwl)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
      (mul_le_mul_of_nonneg_right ?_ h0)
    exact Nat.cast_le.mpr (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  · intro β hβ
    obtain ⟨i, ⟨hi, hSb⟩, h2⟩ := hN₀ E (x.1 ≫ φ.i) β hβ
    refine ⟨_, ⟨⟨i, hi⟩, rfl⟩, ⟨j (y i), fun i' => ?_⟩, fun β' hβ' hmaps => ?_⟩
    · obtain ⟨G', hHpres_11, hHpres_5⟩ := hSb _ ⟨i', rfl⟩
      refine ⟨G', hβ.mono N₀ _ hHpres_11, ?_⟩
      have hValueNonneg_21 : η i ≠ 0 := fun h => (hVaff_2 i _ hi).1 (by rw [h, zero_div])
      have hr0 := hrj (y i)
      have key := hidImpl (η i) (s i' ^ m / (r (j (y i)) ^ m * η i ^ k)) (α i hi) G' i' (j (y i))
        (by field_simp) hHpres_5 (hα i hi)
      rw [mul_pow, ← pow_mul]
      linear_combination l₀ ^ (m * k) * key
    · have hcomm : φ.q ≫ Φ.π = spec (algebraMap E φ.C.field) ≫ (x.1 ≫ φ.i) ≫ Φ.π := by
        simp only [Category.assoc, φ.isPullback.w]
        rw [← Category.assoc (specFunctionField _), (hIntermediateFieldIdentity E φ.C).1, ← Category.assoc x.1, x.2,
          Category.id_comp]
      obtain ⟨l, hbdImpl⟩ := h2 φ.C.field (algebraMap E φ.C.field) φ.q β' hβ' hmaps hcomm
      obtain ⟨w, complexInProof_13, elimSym_2⟩ := subringInProof_524 l β' (η i) (η' i hi) hβ' hbdImpl (existsCongr i hi)
      obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem N' (Finset.mem_univ l)
      refine ⟨w, Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, complexInProof_13⟩,
        arithmeticSmoothCurve_19 elimSym_2 ?_⟩
      rw [hd, ← mul_assoc]
      exact hβ'.mono _ _

end Arithmetic.SmoothCurve.NodalFamilyLemmas

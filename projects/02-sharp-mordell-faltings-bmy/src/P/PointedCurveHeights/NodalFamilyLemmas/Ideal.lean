import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



namespace NumberFieldFieldCondition_2
open CategoryTheory AlgebraicGeometry

theorem zIdentity_11 (nonUnitalNonAssocRingLeftDistrib : DerivationValuationCondition) {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L]
    {p : Spec (.of L) ⟶ X} {f : X.functionField} {z z' : L} (h : Value p f z) (h' : Value p f z') :
    z = z' := by
  obtain ⟨⟨ψ, hψ, -⟩, -⟩ := nonUnitalNonAssocRingLeftDistrib X L p
  obtain ⟨a, rfl⟩ := (hψ f z).1 h
  obtain ⟨b, rfl⟩ := (hψ f z').1 h'
  rfl

theorem transcendentalField (hG : PowersChainRestrictData) {E : Type} [Field E] [NumberField E] (C : SmoothCurve E) :
    Algebra.Transcendental E C.field := by
  obtain ⟨⟨x, hx, -⟩, -⟩ := (hG.words' E C).1
  exact Algebra.transcendental_def.mpr ⟨x, hx⟩

theorem finiteTypeInProof_3 {Φ : NodalFamily} (P : Φ.cardCharZero) : Algebra.FiniteType P.A P.B :=
  HasRingHomProperty.appLE @LocallyOfFiniteType Φ.π inferInstance ⟨P.V, P.isAffineOpen⟩
    ⟨P.U, P.affine⟩ P.le

theorem tendstoDistinct {K : Type} [Field K] (x y d ε κ : K) (m : ℕ) (hd : d ≠ 0) (hε : ε ≠ 0)
    (hκ : κ ≠ 0) :
    x * κ ^ m * (y / (d * ε * κ)) ^ m = x * ε⁻¹ ^ m * (y / d) ^ m := by
  rw [div_pow, div_pow, mul_pow, mul_pow, inv_pow]
  field_simp

end NumberFieldFieldCondition_2

theorem idealInProof_32 : ArithmeticSmoothCurveCondition_23 := by
  intro hG hCD infinitePlaceInProof_45 hL hVMemL hField hSLImpl hSubMemIdeal hNS logHeightInProof_9 Φ P n m N hFLeM_2
  classical
  have hdegImpl : ∀ l, ∃ idealInProof_8, SpaceMvPolynomialCondition_2 P.A (P.u l) (P.δ (P.u l)) idealInProof_8 :=
    fun l => hCD P.A P.B P.δ P.functionFieldInProof_3 (P.u l)
  choose argInProof_2 hNdImpl using hdegImpl
  have dualNumber_35 : ∀ a : P.g, ProjectiveVarietiesGeneralTypeCase P.B (a : P.A) := fun a => logHeightInProof_9 Φ P.tocardCharZero a hFLeM_2 fun τ hτ =>
    (P.smooth τ (Φ.T.basicOpen_le _ hτ)).2 ⟨a, a.2, hτ⟩
  have hFinrankIdentity := fun (l : Fin P.n) (a : P.g) => infinitePlaceInProof_45 P.A P.B a a (P.u l) (P.δ (P.u l)) (argInProof_2 l) n
    (NumberFieldFieldCondition_2.finiteTypeInProof_3 P.tocardCharZero) (hNdImpl l) (dualNumber_35 a)
  choose ch hch using hFinrankIdentity
  obtain ⟨M', hM'⟩ := hL P.n m N
  have : Fintype P.g := P.finite.fintype
  refine ⟨P.n * Fintype.card P.g + ∑ l, argInProof_2 l, ∑ l, ∑ a : P.g, ch l a, M', ?_⟩
  intro E _ _ φ τ κ z G hform onePoint_33
  by_cases hU : comapAlgebraMap φ.q ∈ P.U
  swap
  · refine ⟨∅, by simp, by simp, ?_⟩
    intro β η η' _ hb _
    exact absurd hb.1 hU
  obtain ⟨t, ρ, hres⟩ := (hSubMemIdeal Φ E φ P.tocardCharZero).1 hU
  obtain ⟨hgen, -⟩ := (hSubMemIdeal Φ E φ P.tocardCharZero).2 t ρ hres
  obtain ⟨⟨ψ, hψ, hIsUnitEqMatrix⟩, -⟩ := hVMemL Φ.X φ.C.field φ.q
  have hc : Φ.c (comapAlgebraMap φ.q) ≠ 0 := (hSLImpl Φ _).1
  have maxInProof_112 : IsUnitAt (comapAlgebraMap φ.q) (P.e / Φ.c (comapAlgebraMap φ.q)) := P.unit _ hU
  set ε := ψ ⟨P.e / Φ.c (comapAlgebraMap φ.q), maxInProof_112.2.1⟩ with univErase_21
  have hε : ε ≠ 0 := (hIsUnitEqMatrix _).2 maxInProof_112
  have hκ : κ ≠ 0 := by
    rintro rfl
    exact hform.1 (zero_smul _ _)
  have hvImpl : ∀ b, ∃ h, ψ ⟨P.ι b, h⟩ = ρ b := fun b => (hψ _ _).1 (hres.2.2 b)
  have hD : ∀ l, KaehlerDifferential.D E φ.C.field (ρ (P.u l)) =
      (ρ (P.δ (P.u l)) * ε * κ) • KaehlerDifferential.D E φ.C.field τ := by
    intro l
    obtain ⟨h1, e1⟩ := hvImpl (P.δ (P.u l))
    have equationInProof : Φ.SubgroupEquivBoxPminData (Φ.c (comapAlgebraMap φ.q)) (P.ι (P.u l))
        (P.ι (P.δ (P.u l)) * (P.e / Φ.c (comapAlgebraMap φ.q))) := by
      unfold NodalFamily.SubgroupEquivBoxPminData
      rw [P.slope (P.u l)]
      congr 1
      field_simp
    have hvalImpl : Value φ.q (P.ι (P.δ (P.u l)) * (P.e / Φ.c (comapAlgebraMap φ.q))) (ρ (P.δ (P.u l)) * ε) :=
      (hψ _ _).2 ⟨mul_mem h1 maxInProof_112.2.1, by
        rw [show (⟨_, mul_mem h1 maxInProof_112.2.1⟩ : localRing (comapAlgebraMap φ.q)) =
          ⟨_, h1⟩ * ⟨_, maxInProof_112.2.1⟩ from rfl, map_mul, e1]⟩
    rw [hform.2 _ _ _ _ equationInProof (hres.2.2 _) hvalImpl, smul_smul]
  have htrImpl := NumberFieldFieldCondition_2.transcendentalField hG φ.C
  let cell : Fin P.n × P.g → φ.C.field × φ.C.field × E := fun p =>
    (ρ (P.u p.1), ρ (P.δ (P.u p.1)) * ε * κ, t p.2)
  let S := (Finset.univ : Finset (Fin P.n × P.g)).filter
    (fun p => ρ (P.δ (P.u p.1)) ≠ 0 ∧ t p.2 ≠ 0)
  refine ⟨S.image cell, ?_, ?_, ?_⟩
  · refine (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_add_right _ _
  · intro w hw
    obtain ⟨⟨l, a⟩, hp, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨-, hd, addBoundCls⟩ := Finset.mem_filter.1 hp
    refine ⟨hD l, mul_ne_zero (mul_ne_zero hd hε) hκ, ?_, addBoundCls, ?_⟩
    · refine ((hNdImpl l E φ.C.field t ρ hgen hd).2).trans ?_
      refine (Finset.single_le_sum (f := argInProof_2) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)).trans ?_
      exact Nat.le_add_left _ _
    · refine (hch l a E φ.C.field t ρ z G htrImpl hgen hd addBoundCls onePoint_33).trans ?_
      have h0 : (0 : ℝ) ≤ supportLogHeight G + Module.finrank ℚ E := by
        unfold supportLogHeight
        have := Finset.sum_nonneg (s := G.support) fun m _ => Height.zero_le_logHeight₁ (G.coeff m)
        positivity
      refine mul_le_mul_of_nonneg_right ?_ h0
      have : ch l a ≤ ∑ l, ∑ a : P.g, ch l a :=
        (Finset.single_le_sum (f := fun a => ch l a) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ a)).trans
          (Finset.single_le_sum (f := fun l => ∑ a : P.g, ch l a) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ l))
      exact_mod_cast this
  · intro β η η' hβ hb existsCongr
    obtain ⟨w, hValuationIdentity_13, hw⟩ := hb.2 _ (Set.mem_insert _ _)
    have hbdImpl : ∀ b, P.ι b ∈ P.submoduleField_2 → ρ b ∈ β N := by
      intro b hb'
      obtain ⟨y, hy, hvy⟩ := hb.2 _ (Set.mem_insert_of_mem _ hb')
      rwa [NumberFieldFieldCondition_2.zIdentity_11 hVMemL (hres.2.2 b) hvy]
    have hwe : w = η' * ε⁻¹ ^ m := by
      obtain ⟨h1, e1⟩ := (hψ _ _).1 existsCongr
      obtain ⟨h2, e2⟩ := (hψ _ _).1 hw
      have he : P.e ≠ 0 := by
        intro h0
        exact maxInProof_112.1 (by rw [h0, zero_div])
      have hinv : ψ ⟨(P.e / Φ.c (comapAlgebraMap φ.q))⁻¹, maxInProof_112.2.2⟩ = ε⁻¹ := by
        refine eq_inv_of_mul_eq_one_right ?_
        rw [univErase_21, ← map_mul, ← map_one ψ]
        congr 1
        exact Subtype.ext (mul_inv_cancel₀ maxInProof_112.1)
      have hsplit : (⟨η / P.e ^ m, h2⟩ : localRing (comapAlgebraMap φ.q)) =
          ⟨η / Φ.c (comapAlgebraMap φ.q) ^ m, h1⟩ * ⟨(P.e / Φ.c (comapAlgebraMap φ.q))⁻¹, maxInProof_112.2.2⟩ ^ m := by
        apply Subtype.ext
        change η / P.e ^ m = η / Φ.c (comapAlgebraMap φ.q) ^ m * ((P.e / Φ.c (comapAlgebraMap φ.q))⁻¹) ^ m
        rw [inv_div, div_pow]
        field_simp
      rw [← e2, hsplit, map_mul, map_pow, e1, hinv]
    obtain ⟨hCls_4, -⟩ := hres.2.1 0
    obtain ⟨a, ha, hab⟩ := (P.smooth _ hCls_4).1 (hNS Φ E φ).2
    obtain ⟨χ, hχ⟩ := ((hField Φ.T P.V E).1 φ.t).1 hCls_4
    have addBoundCls : t a ≠ 0 := by
      rw [← ((hχ a).1 (t a)).1 (hres.2.1 a)]
      exact (hχ a).2.2 hab
    have hTsupportEqBallSubsetBall : ∀ x : P.A, ρ (algebraMap P.A P.B x) = algebraMap E φ.C.field (t x) :=
      fun x => RingHom.congr_fun hgen.1 x
    set e : Fin P.n → φ.C.field := fun l => ρ (P.δ (P.u l)) with hedef
    have hsa : algebraMap E φ.C.field (t a) = ∑ l, ρ (P.h a l) * e l := by
      rw [← hTsupportEqBallSubsetBall, P.eq' a ha, map_sum]
      simp only [map_mul, hedef]
    have hsuImpl : ∀ l, ρ (P.u l) = ∑ l', ρ (P.γ l l') * e l' := by
      intro l
      conv_lhs => rw [P.eq l]
      rw [map_sum]
      simp only [map_mul, hedef]
    have hNeInProof : e ≠ 0 := by
      intro h0
      apply addBoundCls
      apply (algebraMap E φ.C.field).injective
      rw [hsa, map_zero]
      simp [h0]
    obtain ⟨l, hOneIdentity_13, hl⟩ := (hM' φ.C.field β e hβ).2 hNeInProof
    refine ⟨cell (l, ⟨a, ha⟩), Finset.mem_image_of_mem _ (Finset.mem_filter.2
      ⟨Finset.mem_univ _, hOneIdentity_13, addBoundCls⟩), ?_, ?_, ?_⟩
    · exact hβ.mono N M' (hbdImpl _ ⟨_, Or.inl (Or.inl ⟨l, rfl⟩), rfl⟩)
    · have key := hl (fun l' => ρ (P.γ l l')) w
        (fun l' => hbdImpl _ ⟨_, Or.inl (Or.inr ⟨(l, l'), rfl⟩), rfl⟩) hValuationIdentity_13
      rw [← hsuImpl, hwe] at key
      convert key using 1
      exact NumberFieldFieldCondition_2.tendstoDistinct _ _ _ _ _ _ hOneIdentity_13 hε hκ
    · have key := hl (fun l' => ρ (P.h a l')) w
        (fun l' => hbdImpl _ ⟨_, Or.inr ⟨a, ha, l', trivial, rfl⟩, rfl⟩) hValuationIdentity_13
      rw [← hsa, hwe] at key
      convert key using 1
      exact NumberFieldFieldCondition_2.tendstoDistinct _ _ _ _ _ _ hOneIdentity_13 hε hκ

end Arithmetic.SmoothCurve.NodalFamilyLemmas

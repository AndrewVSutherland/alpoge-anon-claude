import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace atlasCover

open IsLocalRing Polynomial

lemma valuationIffMaximalIdeal {K : Type} [Field K] {A : LocalSubring K} {V : ValuationSubring K}
    (h : A ≤ V.toLocalSubring) (x : A.toSubring) :
    V.valuation x.1 < 1 ↔ x ∈ maximalIdeal A.toSubring := by
  obtain ⟨hle, hloc⟩ := h
  have e := isUnit_map_iff (Subring.inclusion hle) x
  rw [mem_maximalIdeal, mem_nonunits_iff, ← e]
  have := (V.valuation_lt_one_iff ⟨x.1, hle x.2⟩)
  rw [mem_maximalIdeal, mem_nonunits_iff] at this
  exact this.symm

lemma overLtOne (M : ModelInProof) : ∃ W : ValuationSubring M.K, Over M.O W ∧
    ∀ a ∈ maximalIdeal M.O, W.valuation (algebraMap M.O M.K a) < 1 := by
  have inj : Function.Injective (algebraMap M.O M.K) := by
    rw [IsScalarTower.algebraMap_eq M.O M.F M.K]
    exact (algebraMap M.F M.K).injective.comp (IsFractionRing.injective M.O M.F)
  obtain ⟨W, hW⟩ := (LocalSubring.range (algebraMap M.O M.K)).exists_le_valuationSubring
  refine ⟨W, fun a => hW.1 ⟨a, rfl⟩, fun a ha => ?_⟩
  refine (valuationIffMaximalIdeal hW ⟨algebraMap M.O M.K a, ⟨a, rfl⟩⟩).2 ?_
  rw [mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  apply (mem_maximalIdeal _).1 ha
  obtain ⟨b, hb⟩ := (u⁻¹ : _).1.2
  refine isUnit_iff_exists_inv.2 ⟨b, inj ?_⟩
  have := congrArg Subtype.val u.mul_inv
  rw [hu] at this
  simpa [← hb] using this

lemma isPrimeEqRingHom (M : ModelInProof) (W : ValuationSubring M.K)
    (maximalIdealValuation_2 : ∀ a ∈ maximalIdeal M.O, W.valuation (algebraMap M.O M.K a) < 1)
    (B : Subalgebra M.O M.K) (hBMemW : (B : Set M.K) ⊆ W) (z : B)
    (het : (aeval z : M.O[X] →ₐ[M.O] B).toRingHom.Etale) :
    ∃ P : Ideal B, P.IsPrime ∧
      P.comap (aeval z : M.O[X] →ₐ[M.O] B).toRingHom = RingHom.ker (mapRingHom (residue M.O)) := by
  set φ := (aeval z : M.O[X] →ₐ[M.O] B).toRingHom with hφ
  let _ := φ.toAlgebra
  have : Algebra.Etale M.O[X] B := het
  let ψ : B →+* W := (B.val.toRingHom).codRestrict W.toSubring (fun b => hBMemW b.2)
  let Q : Ideal B := (maximalIdeal W).comap ψ
  have : Q.IsPrime := Ideal.comap_isPrime _ _
  let q : Ideal M.O[X] := Q.under M.O[X]
  have : Q.LiesOver q := ⟨rfl⟩
  let p0 := RingHom.ker (mapRingHom (residue M.O))
  have : p0.IsPrime := RingHom.ker_isPrime _
  have hle : p0 ≤ q := by
    show RingHom.ker (mapRingHom (residue M.O)) ≤ q
    rw [Polynomial.ker_mapRingHom, ker_residue, Ideal.map_le_iff_le_comap]
    intro a ha
    change ψ (φ (C a)) ∈ maximalIdeal W
    rw [ValuationSubring.valuation_lt_one_iff]
    convert maximalIdealValuation_2 a ha using 2
    simp [φ, ψ]
  obtain ⟨P, -, hP, hIsLocalRingEqBy⟩ := Q.exists_ideal_le_liesOver_of_le (p := p0) (q := q) hle
  exact ⟨P, hP, hIsLocalRingEqBy.over.symm⟩

end atlasCover

theorem atlasCover : MatrixFilterConditionCondition_2 := by
  intro _ _ _ M
  obtain ⟨W, hWO, maximalIdealValuation_2⟩ := atlasCover.overLtOne M
  obtain ⟨c, hc, hcWImpl⟩ := M.atlas.cover W hWO
  obtain ⟨-, hz, het⟩ := M.atlas.chartImpl c hc
  obtain ⟨P, hP, hPc⟩ := atlasCover.isPrimeEqRingHom M W maximalIdealValuation_2 c.1 hcWImpl ⟨c.2, hz⟩ het
  let P' : Ideal c.1.toSubring := P
  have : P'.IsPrime := hP
  let A : LocalSubring M.K := LocalSubring.ofPrime c.1.toSubring P'
  obtain ⟨V, hV⟩ := A.exists_le_valuationSubring
  have hbasisInProof : ∀ b ∈ c.1, b ∈ V := fun b hb => hV.1 (LocalSubring.le_ofPrime _ _ hb)
  have key : ∀ b : c.1.toSubring, V.valuation b.1 < 1 ↔ b ∈ P' := by
    intro b
    rw [show b.1 = (algebraMap c.1.toSubring A.toSubring b).1 from rfl,
      atlasCover.valuationIffMaximalIdeal hV,
      IsLocalization.AtPrime.to_map_mem_maximal_iff A.toSubring P' b]
  have hMulIdentity_11 : ∀ a ∈ IsLocalRing.maximalIdeal M.O, V.valuation (algebraMap M.O M.K a) < 1 := by
    intro a ha
    have hC : Polynomial.C a ∈ P.comap
        (Polynomial.aeval (⟨c.2, hz⟩ : c.1) : Polynomial M.O →ₐ[M.O] c.1).toRingHom := by
      rw [hPc, RingHom.mem_ker]
      simpa using ha
    exact (key ⟨algebraMap M.O M.K a, c.1.algebraMap_mem a⟩).2 (by simpa using hC)
  let f : M.O →+* V := (algebraMap M.O M.K).codRestrict V.toSubring
    (fun a => hbasisInProof _ (c.1.algebraMap_mem a))
  have : IsLocalHom f := ⟨fun a ha => by
    by_contra h
    have hvImpl := hMulIdentity_11 a ((IsLocalRing.mem_maximalIdeal _).2 h)
    exact (ne_of_lt hvImpl) ((V.valuation_eq_one_iff (f a)).1 ha)⟩
  let _ : Algebra M.AlgebraicClosureMvPolynomialCarrier (IsLocalRing.ResidueField V) :=
    (IsLocalRing.ResidueField.map f).toAlgebra
  refine ⟨{
    V := V
    L := IsLocalRing.ResidueField V
    ρ := IsLocalRing.residue V
    gEqInl := IsLocalRing.residue_surjective
    base := fun a => hbasisInProof _ (c.1.algebraMap_mem a)
    const := fun a => ?_
    specIdentity := ⟨c, hc, hbasisInProof, ⟨c.2, hbasisInProof _ hz⟩, rfl, ?_⟩ }⟩
  · exact (IsLocalRing.ResidueField.map_residue f a).symm
  · rintro ⟨p, hp0, hp⟩
    obtain ⟨g, rfl⟩ := Polynomial.map_surjective (IsLocalRing.residue M.O)
      IsLocalRing.residue_surjective p
    apply hp0
    set x : V := ⟨c.2, hbasisInProof _ hz⟩
    have h1 : IsLocalRing.residue V (Polynomial.eval₂ f x g) = 0 := by
      rw [Polynomial.hom_eval₂]
      rw [Polynomial.aeval_def, Polynomial.eval₂_map] at hp
      convert hp using 2
      ext a
      exact (IsLocalRing.ResidueField.map_residue f a).symm
    have h2 := (V.valuation_lt_one_iff _).1 ((IsLocalRing.residue_eq_zero_iff _).1 h1)
    let b := Polynomial.aeval (⟨c.2, hz⟩ : c.1) g
    have hb : b.1 = (Polynomial.eval₂ f x g).1 := by
      rw [Polynomial.aeval_subalgebra_coe, Polynomial.aeval_def]
      exact (Polynomial.hom_eval₂ g f V.subtype x).symm
    have h3 : g ∈ P.comap
        (Polynomial.aeval (⟨c.2, hz⟩ : c.1) : Polynomial M.O →ₐ[M.O] c.1).toRingHom :=
      (key b).1 (hb ▸ h2)
    rw [hPc] at h3
    exact h3

end Arithmetic.SmoothCurve

import P.CanonicalClassInequality.NodalReduction.ScaleFrame
import P.CanonicalClassInequality.NodalReduction.UnderRingsCentreRedData

noncomputable section

namespace Arithmetic.Parshin.NodalReduction

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

namespace familyHflat

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

omit [Algebra L Ω] in
theorem gMemMove (k : SchemeBranchSmoothCurveIntegralData) [IrreducibleSubmoduleCondition Ω F] {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S) (j : CommAlgebraMapNeTopData Ω F F)
    {g : F} (hg : j.σ g = g) {β : S.endInProof} (h : g ∈ M.idealMvPowerSeries β) : g ∈ (M.move j).idealMvPowerSeries β := by
  obtain ⟨h1, h2, h3⟩ := h
  have hs : j.σ.symm g = g := by rw [RingEquiv.symm_apply_eq]; exact hg.symm
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hx' : g ∈ (x.injectiveIdentity_2 j).R := (k.aevalEqAlgebraMap.placeCondition_2 Ω F _ g).mpr (h1 (x.injectiveIdentity_2 j) hx)
    change g ∈ x.R.comap j.σ.symm.toRingHom at hx'
    rw [ValuationSubring.mem_comap] at hx'
    refine (k.aevalEqAlgebraMap.placeCondition_2 Ω F x g).mp ?_
    have hs' : j.σ.symm.toRingHom g = g := hs
    rwa [hs'] at hx'
  · show M.v β.1 (j.σ g) ≤ 1
    rw [hg]; exact h2
  · show M.v (S.topInProof β).1 (j.σ g) ≤ 1
    rw [hg]; exact h3

end familyHflat

theorem familyHflat : ArithmeticCondition_15 := by
  intro k mvPolynomialCard redInProof_9 redInProof_11 L Ω F _ _ _ _ _ _ t h X Φ
  obtain ⟨C, -⟩ := k.family L Ω F t h X
  obtain ⟨⟨C', -, -, hfix⟩, -⟩ := mvPolynomialCard L Ω F t h C Φ
  obtain ⟨a, ha0, hflatImpl⟩ := redInProof_11 L Ω F t h X Φ
  obtain ⟨s, hs⟩ := (k.meanInProof h).finite C'.N (fun b => b.1 a = 1) ⟨a, ha0, fun b hb => hb⟩
  have hfm : ∀ b : FieldPointAbsoluteValueStrictData L t, ∃ (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S), IdealMvPolynomialCutMoveData X b.1 M ∧ SignIdentityWittVectorCondition M Φ :=
    fun b => by
      obtain ⟨S, M, h1, h2, -⟩ := redInProof_9 L Ω F t h X b Φ
      exact ⟨S, M, h1, h2⟩
  choose S₀ M₀ hOneBound_23 using hfm
  have hplImpl : ∀ (b : FieldPointAbsoluteValueStrictData L t) (i : (S₀ b).ι), Nonempty (PlaceImpl L ((S₀ b).K i)) := fun b i =>
    @Infinite.nonempty _ (k.aevalEqAlgebraMap.ratFunc_8 L ((S₀ b).K i))
  let R₀ : ∀ b : FieldPointAbsoluteValueStrictData L t, Finset (S₀ b).endInProof := fun b =>
    (S₀ b).rangeBound ∪ Finset.univ.image fun i => (⟨i, (hplImpl b i).some⟩ : (S₀ b).endInProof)
  let Z : Finset (F → L) := s.biUnion fun b => (R₀ b).image fun β u => (M₀ b).ev β u
  have key : ∀ b : FieldPointAbsoluteValueStrictData L t, ∃ (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S), ValuationEtaleCoordinatesSlopePar b.1 M ∧ SignIdentityWittVectorCondition M Φ ∧
      (b.1 a = 1 → Subsingleton S.ι ∧ ∀ i, ContinuousOnPtsCondition b.1 (M.v i) X.x) ∧
      (Subsingleton S.ι ∨ ∃ R : Set S.endInProof, (∀ i, ∃ β ∈ R, β.1 = i) ∧ (∀ β ∈ S.rangeBound, β ∈ R) ∧
        ∀ β ∈ R, ∃ ζ ∈ Z, ∀ u ∈ Φ, M.ev β u = ζ u) := by
    intro b
    by_cases hb : b.1 a = 1
    · obtain ⟨S, M, h1, h2, h3, h4⟩ := hflatImpl b hb
      exact ⟨S, M, h1.pre, h2, fun _ => ⟨h3, fun i => (h4 _).mpr ⟨i, rfl⟩⟩, Or.inl h3⟩
    · obtain ⟨b', hResolveLeft, hValuationIff⟩ := (hs b).resolve_left hb
      obtain ⟨γ, hγ⟩ := (k.meanInProof h).conj C'.N b' b fun x hx => (hValuationIff x hx).symm
      let j : CommAlgebraMapNeTopData Ω F F := ⟨C'.ρ γ, γ.toRingEquiv, fun c => C'.heightConjectureIffRoot γ c⟩
      have hL : ∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c := fun c => by
        have hm : algebraMap L Ω c ∈ C'.N.1 :=
          C'.N.1.algebraMap_mem ⟨algebraMap L Ω c, IntermediateField.algebraMap_mem _ c⟩
        exact γ.commutes ⟨_, hm⟩
      have hpre := k.loc.move L Ω F t h X b' (S₀ b') (M₀ b') (hOneBound_23 b').1.pre F j hL
      have hb1 : b'.1.comap j.τ.toRingHom = b.1 :=
        Valuation.ext fun x => by rw [Valuation.comap_apply]; exact (hγ x).symm
      have hMove : ∀ u ∈ Φ, j.σ u = u := fun u hu => hfix γ u hu
      refine ⟨S₀ b', (M₀ b').move j, hb1 ▸ hpre, fun u hu β => ?_, fun h' => absurd h' hb,
        Or.inr ⟨(R₀ b' : Set (S₀ b').endInProof), fun i => ?_, fun β hβ => ?_, fun β hβ => ?_⟩⟩
      · rcases (hOneBound_23 b').2 u hu β with h1 | h1
        · exact Or.inl (familyHflat.gMemMove k _ j (hMove u hu) h1)
        · exact Or.inr (familyHflat.gMemMove k _ j (by rw [map_inv₀, hMove u hu]) h1)
      · exact ⟨⟨i, (hplImpl b' i).some⟩, Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))), rfl⟩
      · exact Finset.mem_coe.mpr (Finset.mem_union_left _ hβ)
      · refine ⟨fun u => (M₀ b').ev β u, Finset.mem_biUnion.mpr
          ⟨b', hResolveLeft, Finset.mem_image.mpr ⟨β, Finset.mem_coe.mp hβ, rfl⟩⟩, fun u hu => ?_⟩
        show β.2.val ((M₀ b').red β.1 (j.σ u)) = _
        rw [hMove u hu]
        rfl
  choose S M hM using key
  exact ⟨⟨S, M⟩, fun b => (hM b).1, fun b => (hM b).2.1, ⟨a, ha0, fun b hb => (hM b).2.2.1 hb⟩,
    ⟨Z, fun b => (hM b).2.2.2⟩⟩

end Arithmetic.Parshin.NodalReduction

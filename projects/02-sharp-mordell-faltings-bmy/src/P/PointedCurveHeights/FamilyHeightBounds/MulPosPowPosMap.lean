import P.PointedCurveHeights.NodalFamilyLemmas.SmulNeZeroMulZero
import P.PointedCurveHeights.FamilyHeightBounds.Gauge
import P.PointedCurveHeights.FamilyHeightBounds.ArithmeticSmoothCurveCondition

noncomputable section
namespace Arithmetic.SmoothCurve.lamInProof
open NodalFamilyLemmas SmoothCurve.FamilyHeightBounds NumberField Module Height

theorem aevalInProof_2 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (v : AbsoluteValue F ℝ) (m M N : ℕ)
    (τ s : K) (hW : ∀ W : ValuationSubring K, (∀ a, algebraMap F K a ∈ W ↔ v a ≤ 1) →
      ∃ z : K × K, FinrankCondition_10 F τ M z ∧ (N : K) * (s * (z.1 / z.2) ^ m) ∈ W) :
    IsLogarithmic (((N : K) * s) • power F m (KaehlerDifferential.D F K τ)) v := by
  intro W hvImpl
  obtain ⟨⟨u, d⟩, ⟨hD, hd, -⟩, hf⟩ := hW W hvImpl
  simp only at hD hd
  refine ⟨(N : K) * (s * (u / d) ^ m), hf, u, ?_⟩
  by_cases hu : u = 0
  · subst hu
    have h0 : KaehlerDifferential.D F K τ = 0 := by
      rw [map_zero, eq_comm, smul_eq_zero] at hD
      exact hD.resolve_left hd
    rcases m with _ | m
    · simp [h0]
    · simp [h0, ValuationSubringSubfieldDerivation.valueEqZero_275]
  · rw [hD, smul_smul, ValuationSubringSubfieldDerivation.smoothCurveIdentity, smul_smul, mul_assoc (N : K), mul_assoc s,
      ← mul_pow, show u / d * (u⁻¹ * d) = 1 by field_simp, one_pow, mul_one]

theorem finitePlaceEqFinrank_8 {E : Type} [Field E] [NumberField E] (N : ℕ) (hN : 0 < N) (α : FinitePlace E → E)
    (hα : ∀ v, α v ≠ 0) (hfin : (Set.range α).Finite) : {v : FinitePlace E | v ((N : E) * α v) ≠ 1}.Finite ∧
      ∑ᶠ v : FinitePlace E, Real.log (v ((N : E) * α v)) =
        -(finrank ℚ E * Real.log N) + ∑ᶠ v : FinitePlace E, Real.log (v (α v)) := by
  have inlInr : (N : E) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hS : (⋃ a ∈ Set.range α, Function.mulSupport (fun v : FinitePlace E => v a)).Finite :=
    hfin.biUnion fun a ⟨w, hw⟩ => hw ▸ FinitePlace.hasFiniteMulSupport (hα w)
  have hNS : (Function.mulSupport (fun v : FinitePlace E => v (N : E))).Finite :=
    FinitePlace.hasFiniteMulSupport inlInr
  have hsub : ∀ v : FinitePlace E, v (α v) ≠ 1 →
      v ∈ ⋃ a ∈ Set.range α, Function.mulSupport (fun v : FinitePlace E => v a) :=
    fun v hvImpl => Set.mem_biUnion ⟨v, rfl⟩ hvImpl
  constructor
  · refine (hNS.union hS).subset fun v hvImpl => ?_
    by_contra H
    rw [Set.mem_union, not_or] at H
    apply hvImpl
    have h1 : v (N : E) = 1 := by simpa [Function.mem_mulSupport] using H.1
    have h2 : v (α v) = 1 := by
      by_contra H2
      exact H.2 (hsub v H2)
    simp only [map_mul, h1, h2, mul_one]
  · rw [← finitePlaceEqFinrank_2 N hN, ← finsum_add_distrib]
    · congr 1
      ext v
      rw [map_mul, Real.log_mul ((map_ne_zero v).mpr inlInr) ((map_ne_zero v).mpr (hα v))]
    · exact hNS.subset fun v hvImpl h1 => hvImpl (by beta_reduce at h1 ⊢; rw [h1, Real.log_one])
    · exact hS.subset fun v hvImpl => hsub v fun h1 => hvImpl (by beta_reduce; rw [h1, Real.log_one])

theorem mulPosPowPosMap : DualDualConditionExpansionData → ValuationStrictCondition := by
  intro G m k M N hm
  have gauge := G.restrictInProof_21
  refine ⟨(k + 2) * Real.log ((N : ℕ) : ℝ), ?_⟩
  intro E _ _ C x T n n' a b h ha hb hdescInProof_4 hcan
  obtain ⟨τ, l, Y, Z, hτ, hl, hY, hYLeS, hZImpl, hZc, elimSym_2⟩ := hdescInProof_4
  choose y hYEqSingle hyjImpl infinitePlaceInProof_48 using fun v : InfinitePlace E =>
    elimSym_2 (fun N' => {e : E | ‖v.embedding e‖ ≤ ((N' : ℕ) : ℝ)}) ((gauge E).2.1 v.embedding)
  choose y' hMemUnionLeftIdentity_4 finitePlace_26 finitePlace_27 using fun v : FinitePlace E =>
    elimSym_2 (fun N' => {e : E | v (((N' : ℕ) : E) * e) ≤ 1}) ((gauge E).2.2 v)
  have hfin : (Set.range fun v : FinitePlace E => (y' v).2).Finite :=
    (hY.image Prod.snd).subset (Set.range_subset_iff.2 fun v => ⟨y' v, hMemUnionLeftIdentity_4 v, rfl⟩)
  have inlInr : ((N : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.mpr N.pos.ne'
  obtain ⟨f1, f2⟩ := finitePlaceEqFinrank_8 N N.pos (fun v => (y' v).2) (fun v => (hYLeS _ (hMemUnionLeftIdentity_4 v)).2.2) hfin
  have hscImpl := hcan τ (fun v => (y v).1) (fun v => (y v).2) (fun v => algebraMap E _ ((N : ℕ) : E) * (y' v).1)
    (fun v => ((N : ℕ) : E) * (y' v).2) hτ
    (fun v => ⟨hYLeS _ (hYEqSingle v), fun σ hσ => ⟨Z, hZImpl, hZc, fun χ =>
      infinitePlaceInProof_48 v (fun N' => {e | ‖χ.1 e‖ ≤ ((N' : ℕ) : ℝ)}) ((gauge C.field).2.1 χ.1) fun M' e he => by
        have heImpl : ‖v.embedding e‖ ≤ ((M' : ℕ) : ℝ) := he
        show ‖χ.1 (algebraMap E C.field e)‖ ≤ ((M' : ℕ) : ℝ)
        rw [← RingHom.comp_apply, χ.2, ← InfinitePlace.apply, hσ, ← InfinitePlace.norm_embedding_eq]
        exact heImpl⟩⟩)
    (fun v => ⟨algebraMapField G.restrictInProof_5 (hYLeS _ (hMemUnionLeftIdentity_4 v)) inlInr, by
      rw [map_natCast]
      exact aevalInProof_2 v.1 m M N τ (y' v).1 fun W hW => by
        obtain ⟨z, hz, hfz⟩ := finitePlace_27 v (fun M' => {e | ((M' : ℕ) : C.field) * e ∈ W})
          ((gauge C.field).1 W) fun M' e he => by
            have := (hW (((M' : ℕ) : E) * e)).2 he
            show ((M' : ℕ) : C.field) * algebraMap E C.field e ∈ W
            simpa only [map_mul, map_natCast] using this
        exact ⟨z, hZc z hz, hfz⟩⟩) f1
  have hcmp := G.restrictInProof_12 E n n' m k N a b l (fun v => (y v).2) (fun v => (y' v).2) hm N.pos ha hb hl hfin
    (fun v => ⟨(hYLeS _ (hYEqSingle v)).2.2, by
      obtain ⟨j, hj⟩ := hyjImpl v
      exact ⟨j, fun i => by
        obtain ⟨g, hg, e⟩ := hj i
        exact ⟨g, by rw [← InfinitePlace.norm_embedding_eq]; exact hg, e⟩⟩⟩)
    fun v => ⟨(hYLeS _ (hMemUnionLeftIdentity_4 v)).2.2, finitePlace_26 v⟩
  rw [f2] at hscImpl
  have s1 := mul_le_mul_of_nonneg_left hscImpl (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  linarith

end Arithmetic.SmoothCurve.lamInProof

module
public import P.VarietiesOverNumberFields.KaehlerDifferentials.AlgebraicIndependentEqTop
public import P.VarietiesOverNumberFields.KaehlerDifferentials.ExistsHdiffIsClosed

@[expose] public section

noncomputable section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry NumberField Module MvPolynomial Arithmetic.V.EffectiveForm SchemeToBaseSpecToBaseData

private theorem boundedDegree {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : Bounded g P)
    (hg : g ≤ g') : Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem quotOfSize {g g' : ℕ} {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (h : QuotOfSize g w x) (hg : g ≤ g') : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, hNeInProof, hab⟩ := h
  exact ⟨a, b, boundedDegree ha hg, boundedDegree hb hg, hNeInProof, hab⟩

private theorem algOfSize {g g' : ℕ} {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (h : AlgOfSize g w x) (hg : g ≤ g') : AlgOfSize g' w x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, boundedDegree hb hg, hz⟩

private theorem boundedDegreeEqAeval {σ : Type} (P : MvPolynomial σ ℤ) : ∃ g, Bounded g P := by
  refine ⟨P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs, by omega, ?_⟩
  calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs :=
        Nat.le_add_left _ _
    _ ≤ 2 ^ (P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs) := Nat.lt_two_pow_self.le


private theorem exteriorPowerIdentity_8 {K Ω : Type*} [Field K] [AddCommGroup Ω] [Module K Ω]
    {n : ℕ} (v : Fin n → Ω) (hvImpl : Submodule.span K (Set.range v) = ⊤) (ω : ⋀[K]^n Ω) :
    ∃ f : K, ω = f • exteriorPower.ιMulti K n v := by
  have hspanImpl := exteriorPower.ιMulti_family_span_of_span (n := n) K hvImpl
  have hsub : Set.range (exteriorPower.ιMulti_family K n v) ⊆
      {exteriorPower.ιMulti K n v} := by
    rintro x ⟨s, rfl⟩
    rw [Set.mem_singleton_iff, exteriorPower.ιMulti_family]
    congr 1
    have hidImpl := (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono.eq_id
    rw [hidImpl]
    rfl
  have hmem : ω ∈ Submodule.span K {exteriorPower.ιMulti K n v} := by
    have := Submodule.span_mono (R := K) hsub
    rw [hspanImpl, top_le_iff] at this
    rw [this]
    exact Submodule.mem_top
  obtain ⟨f, hf⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨f, hf.symm⟩


theorem hspanInProof : ArithmeticSchemeSettingCondition_7 := by
  intro hdInProof hMulDistinct_2 _ scaleInProof_5 hRP k _ _ V D hD N ω
  obtain ⟨d⟩ := hdInProof k V D hD
  obtain ⟨T, hind, halg, hspanImpl⟩ := algebraicIndependentEqTop hMulDistinct_2 V d.θ d.hIntermediateFieldEqTop_3
  obtain ⟨t, u, hu⟩ := existsHdiffIsClosed scaleInProof_5 hRP V D hD
  choose gb hgb using halg
  choose isUnitDet_2 hgu using fun l => existsQuotOfSize d.hIntermediateFieldEqTop_3 (u l)
  choose f hf using fun i => exteriorPowerIdentity_8 _ hspanImpl (ω i)
  choose subInProof_11 hgf using fun i => existsQuotOfSize d.hIntermediateFieldEqTop_3 (f i)
  choose gp hgp using fun j => boundedDegreeEqAeval (d.g j)
  have sumBound_34 {n : ℕ} (c : Fin n → ℕ) (i : Fin n) : c i ≤ ∑ j, c j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  refine ⟨(2 * V.M + 1) + d.r + N + t + ∑ b, gb b + ∑ l, isUnitDet_2 l + ∑ i, subInProof_11 i + ∑ j, gp j, d, T,
    ⟨⟨?_, hind, fun b => algOfSize (hgb b) ?_, fun j => boundedDegree (hgp j) ?_⟩, ?_,
      ⟨t, ?_, u, fun l => quotOfSize (hgu l) ?_, hu⟩,
      fun i => ⟨f i, quotOfSize (hgf i) ?_, hf i⟩⟩⟩
  · change 2 * V.M + 1 + d.r ≤ _
    omega
  · have := sumBound_34 gb b
    omega
  · have := sumBound_34 gp j
    omega
  · omega
  · omega
  · have := sumBound_34 isUnitDet_2 l
    omega
  · have := sumBound_34 subInProof_11 i
    omega

end Arithmetic.V.SchemeSetting

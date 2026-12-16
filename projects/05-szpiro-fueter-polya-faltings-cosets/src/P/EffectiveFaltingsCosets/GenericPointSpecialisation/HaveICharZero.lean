module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.BindElim
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.FIdentity
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.ExistsIntermediateFieldFinite
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.HaveIIsAlgClosed

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

open CorollariesLogCotangentCondition_3 CorollariesLogCotangentCondition_10 CorollariesLogCotangentCondition_20 CorollariesLogCotangentCondition_14 in
theorem haveICharZero_9 : CorollariesLogCotangentCondition_14 := by
  intro hCK hIT hSI transcendentalZMod _ S K _ _ _ _ P hP S₀ hCardIdentity_4 hdivImpl F hF T A hA hx
  classical
  obtain ⟨o, ξ, h, homogeneousInProof_2, hξ⟩ := id hP
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  have hElimGtIdentity : ∀ (D : Derivation S.E K K) a, S.homogeneousRestrictScalars D P a = S.ω.value a o ξ D := fun D a =>
    S.G.evalIdentity_11 S.homogeneous a (D.restrictScalars S.k) homogeneousInProof_2 h
  obtain ⟨⟨m, e, he⟩, C, hN, hCmax⟩ := hCK S.k S.r S.ι S.ρ S.homogeneous S.ω S.spanning S.closed S.E K o ξ h hξ
  have hN' : ∀ D : Derivation S.E K K, DerivationIntegralIdentityCondition (derivationInProof_13 (E := S.E) S.ω o ξ) D ↔ ∀ f ∈ C, D f = 0 := hN
  have heImpl : ∀ t, (∃ D, DerivationIntegralIdentityCondition (derivationInProof_13 (E := S.E) S.ω o ξ) D ∧ derivationInProof_13 S.ω o ξ D = t) ↔
      t ∈ Submodule.span K (Set.range fun j a => algebraMap S.E K (e j a)) := he
  intro lam hlam D
  have hej : ∀ j, ∑ a, lam a * e j a = 0 := fun j => by
    obtain ⟨D₀, -, hFactorialIdentity⟩ := (heImpl _).2 (Submodule.subset_span ⟨j, rfl⟩)
    exact hlam (e j) ⟨D₀, funext fun a => (hElimGtIdentity D₀ a).trans (congrFun hFactorialIdentity a)⟩
  have hspanImpl : ∀ t ∈ Submodule.span K (Set.range fun j a => algebraMap S.E K (e j a)),
      ∑ a, lam a • t a = 0 := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨j, rfl⟩ := ht
      have h1 := congrArg (algebraMap S.E K) (hej j)
      simpa only [map_sum, map_mul, map_zero, Algebra.smul_def] using h1
    | zero => simp
    | add t t' _ _ ht ht' => simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, ht, ht', add_zero]
    | smul c t _ ht =>
      have h1 : ∑ a, lam a • (c • t) a = c * ∑ a, lam a • t a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
        ring
      rw [h1, ht, mul_zero]
  suffices hst : DerivationIntegralIdentityCondition (derivationInProof_13 (E := S.E) S.ω o ξ) D by
    have h1 := hspanImpl _ ((heImpl _).1 ⟨D, hst, rfl⟩)
    simpa only [derivationEqValue, hElimGtIdentity] using h1
  by_contra hContradiction_7
  have hallImpl : ∃ D' : Derivation S.E C C, D' ≠ 0 := by
    by_contra hallImpl
    push_neg at hallImpl
    refine hContradiction_7 ((hN' D).2 fun f hf => ?_)
    obtain ⟨c, hc⟩ := algebraMapIdentity_19 (C := C)
      (FiniteOfAlgebraicIndependentOreTheory.isAlgebraicInProof_4 (K := C) (x := ⟨f, hf⟩) fun D' => by rw [hallImpl D']; rfl)
    have hfc : f = algebraMap S.E K c := by
      rw [IsScalarTower.algebraMap_apply S.E C K, hc]
      rfl
    rw [hfc, D.map_algebraMap]
  obtain ⟨D', hD'⟩ := hallImpl
  have hmax : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range := by
    intro f hf
    refine ⟨⟨f, hCmax f fun D hD => ?_⟩, rfl⟩
    obtain ⟨v, hvImpl⟩ := FiniteOfAlgebraicIndependentOreTheory.existsHeightOneSpectrumAsIdeal (C := C) D fun c => (hN' D).1 hD _ c.2
    rw [← hvImpl]
    exact hf v
  obtain ⟨valuationIdentity_7, hValuationIdentity_136, hLamLeA⟩ := lamIffSubmodule_3 e
  have hLamEqLtOfLeOfLt : ∀ t : Fin S.ω.g → K, (∀ i, ∑ a, hValuationIdentity_136 i a • t a = 0) →
      ∃ D, DerivationIntegralIdentityCondition (derivationInProof_13 (E := S.E) S.ω o ξ) D ∧ derivationInProof_13 S.ω o ξ D = t :=
    fun t ht => (heImpl t).2 ((hLamLeA K t).1 ht)
  have hLamEqZero : ∀ (v : Derivation C K K) i, ∑ a, hValuationIdentity_136 i a • S.ω.value a o ξ v = 0 := by
    intro v i
    have hNMembership : DerivationIntegralIdentityCondition (derivationInProof_13 (E := S.E) S.ω o ξ) (v.restrictScalars S.E) :=
      (hN' _).2 fun f hf => v.map_algebraMap ⟨f, hf⟩
    exact (hLamLeA K _).2 ((heImpl _).1 ⟨_, hNMembership, rfl⟩) i
  have hSubmoduleEqBy_11 : ∀ t : Fin S.ω.g → S.E, (∀ i, ∑ a, hValuationIdentity_136 i a * t a = 0) → t ∈ Submodule.span S.E (Set.range e) := by
    intro t ht
    have h1 := (hLamLeA S.E t).1 fun i => by simpa [smul_eq_mul] using ht i
    simpa using h1
  have logHeightLeFinrank : ∀ j, ∃ v : Derivation C K K, ∀ a, S.ω.value a o ξ v = algebraMap S.E K (e j a) := by
    intro j
    obtain ⟨D, hD, hDe⟩ := (heImpl _).2 (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨v, hvImpl⟩ := FiniteOfAlgebraicIndependentOreTheory.existsHeightOneSpectrumAsIdeal (C := C) D fun c => (hN' D).1 hD _ c.2
    refine ⟨v, fun a => ?_⟩
    rw [show (⇑v : K → K) = ⇑D from funext hvImpl]
    exact (derivationEqValue S.ω o ξ D a).symm.trans (congrFun hDe a)
  obtain ⟨N, n, o', y, hy, hcov⟩ := hIT S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.spanning S.closed S.E C K o ξ h hξ
    hmax m valuationIdentity_7 e hValuationIdentity_136 hSubmoduleEqBy_11 hLamEqZero logHeightLeFinrank
  obtain ⟨j₀, -⟩ := hcov ⊤ (fun _ => ValuationSubring.mem_top _)
    ⟨o, h.1, by rw [h.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
  set w : Derivation S.E C C → Fin valuationIdentity_7 → C :=
    fun D i => (n j₀ : C)⁻¹ * ∑ a, hValuationIdentity_136 i a • S.ω.value a (o' j₀) (y j₀) D
  have hrel : ∀ (D : Derivation S.E K K) (D' : Derivation S.E C C),
      (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
      ∀ i, algebraMap C K (w D' i) = 1 • ∑ a, hValuationIdentity_136 i a • S.ω.value a o ξ D := by
    intro D D' hD i
    have h1 := (hy j₀).2.2 D D' hD i
    have hn0Impl : (n j₀ : K) ≠ 0 := Nat.cast_ne_zero.2 (hy j₀).1.ne'
    show algebraMap C K ((n j₀ : C)⁻¹ * ∑ a, hValuationIdentity_136 i a • S.ω.value a (o' j₀) (y j₀) D') = _
    rw [map_mul, map_inv₀, map_natCast, h1, one_smul, nsmul_eq_mul, inv_mul_cancel_left₀ hn0Impl]
  have hDerivation_6 : ∀ j (D' : Derivation S.E C C) i,
      ∑ a, hValuationIdentity_136 i a • S.ω.value a (o' j) (y j) D' = n j • w D' i := by
    intro j D' i
    apply (algebraMap C K).injective
    obtain ⟨D, hD⟩ := FiniteOfAlgebraicIndependentOreTheory.algebraMapIdentity_16 (K := K) D'
    rw [(hy j).2.2 D D' hD i, map_nsmul, hrel D D' hD i, one_smul]
  have hY : ∀ s ∈ S₀, ∃ τ : K →ₐ[S.E] K, S.G.map S.homogeneous (τ.restrictScalars S.k) P = P + S.const K s ∧
      ∀ j l, τ (algebraMap C K (y j l)) = algebraMap C K (y j l) := by
    intro s hs
    obtain ⟨τ, hτ⟩ := UltrafilterTendstoTendstoCharZero.GeneratesInProof.homogeneousEqConst S hP
    exact ⟨(τ (.ofAdd ⟨s, hCardIdentity_4 hs⟩) : K →ₐ[S.E] K), hτ _, fun j l =>
      fIdentity_22 S hP hCardIdentity_4 hdivImpl h homogeneousInProof_2 C hN hs _ (hτ _) _ (y j l).2⟩
  obtain ⟨F', hCone_20, hAlgebraMapIdentity_20⟩ :=
    existsIntermediateFieldFinite S homogeneousInProof_2 h.2.1 hξ (fun j l => algebraMap C K (y j l)) hY F hF
  obtain ⟨T₂, hT₂⟩ := hSI S.r N S.ω.Λ S.E K (valuationLtOne_7 ξ fun j l => algebraMap C K (y j l)) fun O hO hint =>
    hcov O hO hint
  obtain ⟨q, hq, hZcLeLog_2⟩ := transcendentalZMod S.k S.r S.ι S.ρ S.homogeneous S.ω S.E C N valuationIdentity_7 n o' (fun i => y i.1 i.2) hValuationIdentity_136 w
    (fun j => ⟨(hy j).1, (hy j).2.1, hDerivation_6 j⟩) ⟨D', hD'⟩
    (fun _ h0 => valueEqZero_231 (w' := w) hN' hLamEqLtOfLeOfLt one_pos hrel S.spanning h hξ h0)
    (fun _ hs => valueEqZero_285 (w' := w) hN' hLamEqLtOfLeOfLt one_pos hrel S.spanning S.closed h hξ hs) F' hCone_20
    (T ∪ T₂)
  have hAevalIdentity_4 : ∀ q₁ : MvPolynomial (Fin N × Fin (S.r + 1)) S.E,
      aeval (valuationLtOne_7 ξ fun j l => algebraMap C K (y j l)) (rename (fun i => (some i.1, i.2)) q₁) =
        algebraMap C K (aeval (fun i => y i.1 i.2) q₁) := by
    intro q₁
    rw [aeval_rename, ← aeval_algebraMap_apply]
    rfl
  obtain ⟨q₀, hq₀, hx₀⟩ := hAlgebraMapIdentity_20 (rename (fun i => (some i.1, i.2)) q) (by
    rw [hAevalIdentity_4]
    exact (map_ne_zero _).2 hq)
  obtain ⟨p, hCoeffMemComap, x, hpx, hxo, hxq⟩ : ∃ p ∈ A, ∃ x, p.SrcCompatAevalIffTgtData x ∧ x o = 1 ∧ eval x q₀ ≠ 0 := by
    by_contra hno
    push_neg at hno
    exact hq₀ (CorollariesLogCotangentCondition_18.aevalEqZero_68 S hA.2 homogeneousInProof_2 h.2.1 q₀ fun p hp x hx hxo => by
      exact hno p hp x hx hxo)
  have hxrel : ∀ q' : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q' = 0 → eval x q' = 0 := fun q' hq' => by
    have h1 := (LogForms.Point.aevalEqZero_5 homogeneousInProof_2 hpx h.2.1 hxo).1 (hA.1 hCoeffMemComap) q' hq'
    exact h1
  obtain ⟨x', hHxrel, hValueIdentity_2, hHfxHspec, hHxrel_2, hToAlgHomIdentity⟩ := hx₀ p x hpx hxo hxrel
    (fun σ hσ => by simpa only [one_smul] using (hx p hCoeffMemComap).1 σ hσ) hxq
  obtain ⟨O, hOT, hnot⟩ := hZcLeLog_2 (fun i => x' (some i.1, i.2)) (fun i => hValueIdentity_2 _ _)
    (fun q₁ hq₁ => by
      have h1 := hHfxHspec (rename (fun i => (some i.1, i.2)) q₁) (by rw [hAevalIdentity_4, hq₁, map_zero])
      rw [aeval_rename] at h1
      exact h1)
    (by
      rw [aeval_rename] at hToAlgHomIdentity
      exact hToAlgHomIdentity)
  have hint : IntegralAtImpl S.ω.Λ O x := (S.isIntegralIffMonic O hpx).1 (by
    simpa only [one_smul] using (hx p hCoeffMemComap).2 O fun t ht => hOT t (Finset.mem_union_left _ ht))
  have hint' : IntegralAtImpl S.ω.Λ O fun l => x' (none, l) := by
    have h1 : (fun l => x' (none, l)) = x := funext hHxrel
    rw [h1]
    exact hint
  obtain ⟨j, hj⟩ := hT₂ x' hHfxHspec hHxrel_2 O (fun t ht => hOT t (Finset.mem_union_right _ ht)) hint'
  exact hnot j hj

end Corollaries.LogCotangent

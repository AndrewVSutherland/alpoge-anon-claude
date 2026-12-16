module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CorollariesLogCotangentCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.MvPolynomial

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace PointGeneratesCondition_2

theorem linearIndependentInProof_5 {K : Type} [Field K] {m g : ℕ} {e : Fin m → Fin g → K}
    {σ : Fin m → Fin g} (h : ∀ s s', e s (σ s') = if s = s' then 1 else 0) : LinearIndependent K e := by
  rw [Fintype.linearIndependent_iff]
  intro c hc s
  have := congrFun hc (σ s)
  simpa [Finset.sum_apply, h] using this

theorem aLeB_18 {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {a b : ℕ} {v : Fin a → V} (hvImpl : LinearIndependent K v) (w : Fin b → V)
    (h : ∀ i, v i ∈ Submodule.span K (Set.range w)) : a ≤ b := by
  classical
  have h1 := linearIndependent_le_span' v hvImpl (Set.range w) (by rintro _ ⟨i, rfl⟩; exact h i)
  rw [Cardinal.mk_fin] at h1
  have h2 := Fintype.card_range_le w
  rw [Fintype.card_fin] at h2
  exact (Nat.cast_le.mp h1).trans h2

theorem trdegLeR {E L M : Type} [Field E] [CharZero E] [Field L] [Field M] [Algebra E L] [Algebra E M]
    [Algebra L M] [IsScalarTower E L M] {n : Type} [Finite n] {ξ : n → L}
    (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) {g r : ℕ} (W : Derivation E L L →ₗ[L] (Fin g → L))
    (hW : Function.Injective W) (w : Fin r → Fin g → M)
    (hw : ∀ D, (fun a => algebraMap L M (W D a)) ∈ Submodule.span M (Set.range w)) :
    Algebra.trdeg E L ≤ r := by
  classical
  obtain ⟨t, y, hy⟩ := FiniteOfAlgebraicIndependentOreTheory.existsIsTranscendenceBasis_2 (C := L) hξ
  obtain ⟨b, -⟩ := FiniteOfAlgebraicIndependentOreTheory.matrixIdentity_42 (K := L) hy
  obtain ⟨m, e, σ, he, hδ, hspImpl⟩ := FiniteOfAlgebraicIndependentOreTheory.coeffConditionMemSubmodule (LinearMap.range W)
  have htm : t ≤ m := by
    refine aLeB_18 (b.linearIndependent.map' W (LinearMap.ker_eq_bot.mpr hW)) e
      fun i => ?_
    show W (b i) ∈ _
    rw [hspImpl _ (LinearMap.mem_range_self W (b i))]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have hMLeR_2 : m ≤ r := by
    refine aLeB_18 (K := M) (v := fun s a => algebraMap L M (e s a))
      (linearIndependentInProof_5 (σ := σ) fun s s' => ?_) w fun s => ?_
    · show algebraMap L M (e s (σ s')) = _
      rw [hδ]
      split_ifs <;> simp
    · obtain ⟨D, hD⟩ := he s
      show (fun a => algebraMap L M (e s a)) ∈ _
      rw [← hD]
      exact hw D
  rw [← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  exact_mod_cast htm.trans hMLeR_2

theorem algebraMapMemSubmodule {E K M : Type} [CommRing E] [Field K] [Field M] [Algebra E K] [Algebra E M]
    (f : K →ₐ[E] M) {g n : ℕ} (u : Fin n → Fin g → K) {v : Fin g → K} (hvImpl : v ∈ Submodule.span K (Set.range u)) :
    (fun a => f (v a)) ∈ Submodule.span M (Set.range fun t a => f (u t a)) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hvImpl
  refine (Submodule.mem_span_range_iff_exists_fun M).2 ⟨fun t => f (c t), ?_⟩
  funext a
  simp [Finset.sum_apply, map_sum, map_mul]

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem valueMemSubmodule (ω : LogForms ρ) {E K M : Type} [Field E] [CharZero E] [Field K] [Field M] [Algebra k E]
    [Algebra k K] [Algebra k M] [Algebra E K] [Algebra E M] [IsScalarTower k E K] [IsScalarTower k E M]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) {n : ℕ} {y : Fin n → K} (hy : IsTranscendenceBasis E y)
    (bas : Fin n → Derivation E K K) (hbas : ∀ i j, bas i (y j) = if i = j then 1 else 0)
    (j : K →ₐ[E] M) (D : Derivation E M M) :
    (fun a => ω.value a o (fun l => j (ξ l)) D) ∈
      Submodule.span M (Set.range fun t a => j (ω.value a o ξ (bas t))) := by
  classical
  let _ : Algebra K M := j.toRingHom.toAlgebra
  have : IsScalarTower E K M := .of_algebraMap_eq fun c => (j.commutes c).symm
  have hexpImpl := CharZeroMvPolynomialCondition.algebraMapIdentity_77 (M := M) hy bas hbas D
  have hsum : (fun a => ω.value a o (fun l => j (ξ l)) D) =
      ∑ t, D (j (y t)) • fun a => algebraMap K M (ω.value a o ξ (bas t)) := by
    funext a
    simp only [LogForms.value, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    have hc : ∀ l, aeval (fun l => j (ξ l)) (ω.c a o l) = algebraMap K M (aeval ξ (ω.c a o l)) :=
      fun l => CharZeroMvPolynomialCondition.aevalIdentity_21 (j.restrictScalars k) ξ _
    have hD : ∀ l, D (j (ξ l)) = ∑ t, D (j (y t)) * algebraMap K M (bas t (ξ l)) := fun l => hexpImpl (ξ l)
    simp only [hc, hD, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hsum]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

theorem specialisesToAlgHom {ω : LogForms ρ} {E K K' : Type} [Field E] [Field K] [Field K'] [Algebra k E] [Algebra k K]
    [Algebra k K'] [Algebra E K] [Algebra E K'] [IsScalarTower k E K'] (G : ω.GroupLaw) (hρ : Homogeneous ρ)
    {P : G.Point K} {p : G.Point E} (h : P.Specialises E p) :
    P.Specialises E (G.map hρ (IsScalarTower.toAlgHom k E K') p) := by
  intro q e hq h0
  have hm := G.pointGtHIdentityGt hρ (IsScalarTower.toAlgHom k E K') (LogForms.Point.repInProof p)
  obtain ⟨u, -, hrep⟩ := hm.existsAlgebraMapRange (LogForms.Point.repInProof (G.map hρ (IsScalarTower.toAlgHom k E K') p))
  rw [hrep, CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 hq]
  have : aeval (fun l => (IsScalarTower.toAlgHom k E K') (p.1.rep l)) q = algebraMap E K' (aeval p.1.rep q) :=
    CharZeroMvPolynomialCondition.aevalIdentity_21 (Algebra.ofId E K') _ q
  rw [this, h q e hq h0, map_zero, mul_zero]

variable (S : UltrafilterTendstoTendstoCharZero) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem homogeneousMemSubmodule {P : S.G.Point K} {δ : S.G.Point L} (halImpl : S.StepSubmoduleSystemCondition P δ) {m p : ℕ}
    {e : Fin m → Fin S.ω.g → S.E} {lam : Fin p → Fin S.ω.g → S.E}
    (hN : ∀ v, (∃ D, S.homogeneousRestrictScalars D P = fun a => algebraMap S.E K (v a)) ↔ v ∈ Submodule.span S.E (Set.range e))
    (hlam : ∀ (M : Type) [Field M] [Algebra S.E M] (v : Fin S.ω.g → M), (∀ i, ∑ a, lam i a • v a = 0) ↔
      v ∈ Submodule.span M (Set.range fun j a => algebraMap S.E M (e j a)))
    {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (j : L →ₐ[S.E] M)
    (D : Derivation S.E M M) :
    S.homogeneousRestrictScalars D (S.G.map S.homogeneous (j.restrictScalars S.k) δ) ∈
      Submodule.span M (Set.range fun s a => algebraMap S.E M (e s a)) := by
  have hδ : ∀ (D' : Derivation S.E L L) i, ∑ a, lam i a • S.homogeneousRestrictScalars D' δ a = 0 := by
    intro D' i
    refine halImpl (lam i) (fun v hvImpl => ?_) D'
    have h1 := (hlam S.E v).2 (by simpa using (hN v).1 hvImpl)
    simpa only [smul_eq_mul] using h1 i
  have hvImpl := (S.derivationIffSubmodule j (fun _ : Unit => δ)
    (fun _ => S.homogeneousRestrictScalars D (S.G.map S.homogeneous (j.restrictScalars S.k) δ))).1 ⟨D, fun _ => rfl⟩
  have hv' := Submodule.mem_map_of_mem (f := (LinearMap.proj () : (Unit → Fin S.ω.g → M) →ₗ[M] _)) hvImpl
  rw [Submodule.map_span] at hv'
  refine Submodule.span_le.2 ?_ hv'
  rintro _ ⟨_, ⟨D', rfl⟩, rfl⟩
  refine (hlam M _).1 fun i => ?_
  have := congrArg j (hδ D' i)
  simpa only [LinearMap.proj_apply, map_sum, map_smul, AlgHom.map_smul_of_tower, map_zero] using this

theorem constSpecialises_2 {P : S.G.Point K} {δ : S.G.Point L} (hgen : S.GeneratesInProof P) (halImpl : S.StepSubmoduleSystemCondition P δ)
    {c c' : S.G.Point S.E} (hc : δ.Specialises S.E c) (hc' : δ.Specialises S.E c') :
    (P - S.const K c).Specialises S.E (P - S.const K c') := by
  classical
  obtain ⟨o, ξ, hξ, hP, hgen'⟩ := hgen
  obtain ⟨m, p, e, lam, -, hN, hlam⟩ := S.lamIffSubmodule P
  obtain ⟨n, y, hy⟩ := FiniteOfAlgebraicIndependentOreTheory.existsIsTranscendenceBasis_2 (C := K) hgen'
  obtain ⟨bas, hbas⟩ := FiniteOfAlgebraicIndependentOreTheory.matrixIdentity_42 (C := K) (K := K) hy
  obtain ⟨M, _, _, _, _, i, j, hi⟩ := CharZeroMvPolynomialCondition.existsInjectiveTensorProduct S.k S.E K L
  have hci : S.ω.AevalCondition o fun l => i (ξ l) :=
    ⟨hξ.1, by simp [hξ.2.1], fun i' =>
      (CharZeroMvPolynomialCondition.aevalIdentity_21 (i.restrictScalars S.k) ξ (S.ρ i')).trans (by rw [hξ.2.2 i', map_zero])⟩
  have hIsIntegralIdentity_3 : ∀ s, (fun a => algebraMap S.E M (e s a)) ∈
      Submodule.span M (Set.range fun t a => i (S.ω.value a o ξ (bas t))) := by
    intro s
    obtain ⟨D, hD⟩ := (hN (e s)).2 (Submodule.subset_span ⟨s, rfl⟩)
    have hvImpl : ∀ a, S.ω.value a o ξ D = algebraMap S.E K (e s a) := fun a =>
      (S.G.evalIdentity_11 S.homogeneous a (D.restrictScalars S.k) hP hξ).symm.trans (congrFun hD a)
    have h3 : (fun a => algebraMap S.E M (e s a)) = fun a => i (S.ω.value a o ξ D) := by
      funext a
      rw [hvImpl a, i.commutes]
    rw [h3]
    simpa only [AlgHom.id_apply] using
      algebraMapMemSubmodule i _ (valueMemSubmodule S.ω o ξ hy (fun t => bas t) hbas (AlgHom.id S.E K) D)
  have logHeightInProof_11 : P.Specialises S.E P := fun _ _ _ h => h
  have S1 := S.G.restrictScalarsSpecialises S.homogeneous i j hi logHeightInProof_11 (specialisesToAlgHom (K' := K) S.G S.homogeneous hc)
  have S2Impl := S.G.restrictScalarsSpecialises S.homogeneous i j hi logHeightInProof_11 (specialisesToAlgHom (K' := K) S.G S.homogeneous hc')
  obtain ⟨b, δ', x, hNatDegreeBound_3, hx, traceInProof_6, hxc, -⟩ := S1.exists_etaleChart S.homogeneous
  have hxtop : IntermediateField.adjoin S.E (Set.range x) = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← hgen']
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨l, rfl⟩
    let F := IntermediateField.adjoin S.E (Set.range x)
    let algebraMapIdentity_13 : Fin (S.r + 1) → F := fun l => ⟨x l, IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩⟩
    let fractionRingSubring : Fin (S.r + 1) → F := fun l => algebraMap S.E F ((-c).1.rep l)
    have hPx : (P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) c).SrcCompatAevalIffTgtData
        fun l => (F.val.restrictScalars S.k) (algebraMapIdentity_13 l) := hx
    have hsy : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (-c)).SrcCompatAevalIffTgtData
        fun l => (F.val.restrictScalars S.k) (fractionRingSubring l) :=
      S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (LogForms.Point.repInProof (-c))
    obtain ⟨z, hz, -⟩ := S.G.subGt_3 (F.val.restrictScalars S.k) Subtype.val_injective
      (F.val.restrictScalars S.k) algebraMapIdentity_13 fractionRingSubring hPx hsy hPx hsy
    rw [map_neg, sub_neg_eq_add, sub_add_cancel] at hz
    obtain ⟨u, -, hFromSpecIdentity_2⟩ := hz.existsAlgebraMapRange hP
    have ho : u * ((z o : F) : K) = 1 := by
      have := congrFun hFromSpecIdentity_2 o
      rw [hξ.2.1] at this
      simpa using this.symm
    have huF : u ∈ F := by
      rw [eq_inv_of_mul_eq_one_left ho]
      exact inv_mem (z o).2
    rw [congrFun hFromSpecIdentity_2 l]
    exact mul_mem huF (z l).2
  have hTrdegEqBy : Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range δ')) ≤ n := by
    let F := IntermediateField.adjoin S.E (Set.range δ')
    let derivationMvPolynomial_13 : Fin (S.r + 1) → F := fun l => ⟨δ' l, IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩⟩
    have hMvPolynomialIdentity_30 : IntermediateField.adjoin S.E (Set.range derivationMvPolynomial_13) = ⊤ := by
      apply IntermediateField.lift_injective
      rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
      rfl
    have hAlgebraMapLeT : S.ω.AevalCondition b derivationMvPolynomial_13 := ⟨traceInProof_6.1, Subtype.ext traceInProof_6.2.1, fun i' => Subtype.val_injective
      ((CharZeroMvPolynomialCondition.aevalIdentity_21 (F.val.restrictScalars S.k) derivationMvPolynomial_13 (S.ρ i')).symm.trans (traceInProof_6.2.2 i'))⟩
    let W := CharZeroMvPolynomialCondition.mvPolynomialInProof_225 (E := S.E) S.ω b derivationMvPolynomial_13
    have hW : Function.Injective W := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro D hD
      rw [LinearMap.mem_ker] at hD
      have hl := S.spanning F b derivationMvPolynomial_13 hAlgebraMapLeT (D.restrictScalars S.k) fun a => congrFun hD a
      rw [Submodule.mem_bot]
      refine Derivation.ext fun f => ?_
      rw [Derivation.zero_apply]
      exact FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 D (S := Set.range derivationMvPolynomial_13)
        (by rintro _ ⟨l, rfl⟩; exact hl l)
        (isAlgebraic_algebraMap (⟨f, hMvPolynomialIdentity_30 ▸ IntermediateField.mem_top⟩ : IntermediateField.adjoin S.E (Set.range derivationMvPolynomial_13)))
    obtain ⟨o', ζ, hXInProof, hζ⟩ := LogForms.Point.existsPointSmul S.homogeneous δ
    have hAevalConditionIdentity_8 : S.ω.AevalCondition o' fun l => j (ζ l) :=
      ⟨hXInProof.1, by simp [hXInProof.2.1], fun i' =>
        (CharZeroMvPolynomialCondition.aevalIdentity_21 (j.restrictScalars S.k) ζ (S.ρ i')).trans (by rw [hXInProof.2.2 i', map_zero])⟩
    have hmemL : ∀ D, (fun a => algebraMap F M (W D a)) ∈
        Submodule.span M (Set.range fun t a => i (S.ω.value a o ξ (bas t))) := by
      intro D
      obtain ⟨D₂, hPowBound_75⟩ := FiniteOfAlgebraicIndependentOreTheory.algebraMapIdentity_16 (C := F) (K := M) D
      have hQ1Impl := S.G.pointGtHIdentityGt S.homogeneous (i.restrictScalars S.k) hP
      have hQ2Impl := S.G.pointGtHIdentityGt S.homogeneous (j.restrictScalars S.k) hζ
      have periodPair : (fun a => algebraMap F M (W D a)) =
          (fun a => S.ω.value a o (fun l => i (ξ l)) D₂) - fun a => S.ω.value a o' (fun l => j (ζ l)) D₂ := by
        funext a
        refine Eq.trans ?_ (S.G.invariant M _ _ _ _ δ' o o' b hQ1Impl hQ2Impl hNatDegreeBound_3 hci hAevalConditionIdentity_8 traceInProof_6 a (D₂.restrictScalars S.k))
        simp only [W, CharZeroMvPolynomialCondition.mvPolynomialInProof_225, LinearMap.coe_mk, AddHom.coe_mk, LogForms.value, map_sum, map_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        · exact (CharZeroMvPolynomialCondition.aevalIdentity_21 (F.val.restrictScalars S.k) derivationMvPolynomial_13 _).symm
        · exact (hPowBound_75 (derivationMvPolynomial_13 l)).symm
      rw [periodPair]
      refine Submodule.sub_mem _ (valueMemSubmodule S.ω o ξ hy (fun t => bas t) hbas i D₂) ?_
      have h1 := homogeneousMemSubmodule S halImpl hN hlam j D₂
      have h2 : S.homogeneousRestrictScalars D₂ (S.G.map S.homogeneous (j.restrictScalars S.k) δ) =
          fun a => S.ω.value a o' (fun l => j (ζ l)) D₂ :=
        funext fun a => S.G.evalIdentity_11 S.homogeneous a _ hQ2Impl hAevalConditionIdentity_8
      rw [h2] at h1
      exact Submodule.span_le.2 (Set.range_subset_iff.2 hIsIntegralIdentity_3) h1
    exact trdegLeR hMvPolynomialIdentity_30 W hW _ hmemL
  have ht : Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range δ')) ≤
      Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range x)) := by
    rw [hxtop, IntermediateField.topEquiv.trdeg_eq, ← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin]
    exact hTrdegEqBy
  exact (S1.specialisesInProof_2 hNatDegreeBound_3 hx traceInProof_6.2.1 hxc.2.1 ht).trans S2Impl

end PointGeneratesCondition_2

theorem hcHomogeneous : PointGeneratesCondition_2 := by
  intro S K _ _ _ _ L _ _ _ _ P δ hgen halImpl c hc c' hc'
  rw [UltrafilterTendstoTendstoCharZero.supportMatrixIff]
  intro p hp
  have h2 := S.G.toAlgHomSpecialises S.homogeneous (PointGeneratesCondition_2.constSpecialises_2 S hgen halImpl hc hc') (-c)
  have h3 := S.G.toAlgHomSpecialises S.homogeneous (show P.Specialises S.E p from hp) (-(c - c'))
  simp only [UltrafilterTendstoTendstoCharZero.const, map_neg, sub_neg_eq_add, sub_add_cancel, S.G.toAlgHomEqT S.homogeneous] at h2 h3
  show P.Specialises S.E (p + (c - c'))
  refine h2.trans ?_
  convert h3 using 2
  rw [map_sub]
  abel_nf

end Corollaries.LogCotangent

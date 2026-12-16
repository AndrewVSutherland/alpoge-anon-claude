module
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.StableGL
@[expose] public section
open Filter
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory
open Finsupp Submodule
section Ring
variable {R : Type} [CommRing R] {g g' : stableGL R} {d : ℕ}
abbrev aevalIdentity_2 (R : Type) [CommRing R] (s : Finset ℕ) : Submodule R (ℕ →₀ R) :=
  supported R R (s : Set ℕ)
theorem aevalIdentityIffValuationBound {s : Finset ℕ} {a : ℕ →₀ R} : a ∈ aevalIdentity_2 R s ↔ a.support ⊆ s :=
  mem_supported R a
theorem singleMemAevalIdentity {s : Finset ℕ} {l : ℕ} (h : l ∈ s) : single l (1 : R) ∈ aevalIdentity_2 R s :=
  single_mem_supported R 1 h
theorem aevalIdentityEqSpan (s : Finset ℕ) : aevalIdentity_2 R s = span R ((fun l => single l (1 : R)) '' s) :=
  supported_eq_span_single R (s : Set ℕ)
theorem aevalIdentityMembership (hg : stableGL.ActsBelow g d) {a : ℕ →₀ R} (ha : a ∈ aevalIdentity_2 R (Finset.range d)) :
    g.1 a ∈ aevalIdentity_2 R (Finset.range d) := by
  rw [aevalIdentityEqSpan] at ha ⊢
  refine span_le.2 ?_ ((map_span g.val.toLinearMap _).le ⟨a, ha, rfl⟩)
  rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
  exact (aevalIdentityEqSpan _).le (aevalIdentityIffValuationBound.2 (hg.2 l (by simpa using hl)))
theorem aIdentity_76 (hg : stableGL.ActsBelow g d) {a : ℕ →₀ R} (ha : a ∈ supported R R {l | ¬l < d}) :
    g.1 a = a := by
  rw [supported_eq_span_single] at ha
  exact LinearMap.eqOn_span' (f := g.val.toLinearMap) (g := LinearMap.id)
    (by rintro _ ⟨l, hl, rfl⟩; exact hg.1 l (not_lt.1 hl)) ha
theorem fEqCoeff (d : ℕ) (a : ℕ →₀ R) :
    ∃ b ∈ aevalIdentity_2 R (Finset.range d), ∃ c ∈ supported R R {l | ¬l < d}, a = b + c :=
  ⟨a.filter (· < d), (mem_supported R _).2 fun l hl => by simp_all, a.filter (fun l => ¬l < d),
    (mem_supported R _).2 fun l hl => by simp_all, (filter_add_filter_not a (· < d)).symm⟩
theorem cEqZero_14 {c : ℕ →₀ R} (h : c ∈ aevalIdentity_2 R (Finset.range d))
    (h' : c ∈ supported R R {l | ¬l < d}) : c = 0 := by
  refine support_eq_empty.1 (Finset.eq_empty_iff_forall_notMem.2 fun l hl => ?_)
  exact (mem_supported R c).1 h' hl (by simpa using (mem_supported R c).1 h hl)
theorem submoduleEqElim (d : ℕ) : stableGL.ActsBelow (1 : stableGL R) d :=
  ⟨fun _ _ => rfl, fun _ hl => support_single_subset.trans (by simpa using hl)⟩
theorem subalgebraInProof_33 (hg : stableGL.ActsBelow g d) {d' : ℕ} (h : d ≤ d') : stableGL.ActsBelow g d' := by
  refine ⟨fun l hl => hg.1 l (h.trans hl), fun l hl => ?_⟩
  by_cases h0 : l < d
  · exact (hg.2 l h0).trans (Finset.range_subset_range.2 h)
  · rw [hg.1 l (not_lt.1 h0)]; exact support_single_subset.trans (by simpa using hl)
theorem subalgebraInProof_30 (hg : stableGL.ActsBelow g d) (hg' : stableGL.ActsBelow g' d) : stableGL.ActsBelow (g * g') d := by
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩ <;> rw [Subgroup.coe_mul, LinearEquiv.mul_apply]
  · rw [hg'.1 l hl, hg.1 l hl]
  · exact aevalIdentityIffValuationBound.1 (aevalIdentityMembership hg (aevalIdentityMembership hg' (singleMemAevalIdentity (Finset.mem_range.2 hl))))
theorem aMemAevalIdentity_2 (hg : stableGL.ActsBelow g d) {a : ℕ →₀ R} (ha : g.1 a ∈ aevalIdentity_2 R (Finset.range d)) :
    a ∈ aevalIdentity_2 R (Finset.range d) := by
  obtain ⟨b, hb, c, hc, rfl⟩ := fEqCoeff d a
  rw [map_add, aIdentity_76 hg hc] at ha
  rwa [cEqZero_14 (by simpa using (aevalIdentity_2 R _).sub_mem ha (aevalIdentityMembership hg hb)) hc, add_zero]
theorem subalgebraInProof_39 (hg : stableGL.ActsBelow g d) : stableGL.ActsBelow g⁻¹ d :=
  ⟨fun l hl => g.val.injective ((g.val.apply_symm_apply _).trans (hg.1 l hl).symm),
    fun l hl => aevalIdentityIffValuationBound.1 (aMemAevalIdentity_2 hg (a := g.val.symm _)
      (by rw [g.val.apply_symm_apply]; exact singleMemAevalIdentity (Finset.mem_range.2 hl)))⟩
theorem aevalIdentityIdentity_31 (hg : stableGL.ActsBelow g d) :
    (aevalIdentity_2 R (Finset.range d)).map g.1.toLinearMap = aevalIdentity_2 R (Finset.range d) :=
  le_antisymm (fun _ ⟨_, ha, h⟩ => h ▸ aevalIdentityMembership hg ha) fun a ha => ⟨g.val.symm a,
    aMemAevalIdentity_2 hg (by rwa [g.val.apply_symm_apply]), g.val.apply_symm_apply a⟩
def linearEquivDilatransvection (ψ : Module.Dual R (ℕ →₀ R)) (w : ℕ →₀ R) (h : IsUnit (1 + ψ w))
    (hψ : ∀ᶠ n in atTop, ψ (single n 1) = 0) : stableGL R :=
  ⟨LinearEquiv.dilatransvection h, hψ.mono fun n hn => by
    rw [LinearEquiv.dilatransvection.apply, hn, zero_smul, add_zero]⟩
theorem addIdentity_81 {ψ : Module.Dual R (ℕ →₀ R)} {w : ℕ →₀ R} (h hψ)
    (x : ℕ →₀ R) :
    (linearEquivDilatransvection ψ w h hψ).1 x = x + ψ x • w := LinearEquiv.dilatransvection.apply
theorem subalgebraInProof_42 {ψ : Module.Dual R (ℕ →₀ R)} {w : ℕ →₀ R} (h hψ)
    (h₁ : ∀ l, d ≤ l → ψ (single l 1) = 0) (h₂ : w ∈ aevalIdentity_2 R (Finset.range d)) :
    stableGL.ActsBelow (linearEquivDilatransvection ψ w h hψ) d := by
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩ <;> rw [addIdentity_81]
  · rw [h₁ l hl, zero_smul, add_zero]
  · exact aevalIdentityIffValuationBound.1 (add_mem (singleMemAevalIdentity (Finset.mem_range.2 hl)) (smul_mem _ _ h₂))
theorem aEqSingle {a : ℕ →₀ R} (ha : a ∈ aevalIdentity_2 R (Finset.range d)) :
    a = ∑ β : Fin d, a β • single (β : ℕ) (1 : R) := by
  rw [Fin.sum_univ_eq_sum_range (fun l => a l • single l (1 : R)) d]
  conv_lhs => rw [← sum_single a]
  rw [sum_of_support_subset a (aevalIdentityIffValuationBound.1 ha) (fun l c => single l c) (by simp)]
  simp
theorem isUnitGtSingle (hg : stableGL.ActsBelow g d) (π : Equiv.Perm (Fin d)) :
    IsUnit (Matrix.of fun α β : Fin d => g.1 (single (π α) 1) β) := by
  let N : Matrix (Fin d) (Fin d) R := .of fun β γ => g⁻¹.val (single (β : ℕ) 1) (π γ)
  refine (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse (B := N) ?_)
  ext α γ
  have key : g⁻¹.val (g.val (single (π α : ℕ) 1)) = single (π α : ℕ) 1 := by
    simp [← LinearEquiv.mul_apply, ← Subgroup.coe_mul]
  rw [aEqSingle ((mem_supported _ _).2 (Finset.coe_subset.2 (hg.2 _ (π α).2))), map_sum] at key
  have key := congrArg (fun x : ℕ →₀ R => x (π γ : ℕ)) key
  simp only [map_smul, finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at key
  simp only [Matrix.mul_apply, N, Matrix.of_apply, key, Matrix.one_apply, single_apply,
    Fin.val_inj, Equiv.apply_eq_iff_eq]
end Ring
section Field
variable {F : Type} [Field F] {d : ℕ}
theorem finrankEqCard (s : Finset ℕ) : Module.finrank F (aevalIdentity_2 F s) = s.card := by
  rw [(supportedEquivFinsupp (M := F) (R := F) (s : Set ℕ)).finrank_eq,
    Module.finrank_finsupp_self]; simp
theorem subalgebraIdentity_18 {b : ℕ → ℕ →₀ F}
    (hb : LinearIndepOn F b (Finset.range d : Set ℕ))
    (hs : span F (b '' (Finset.range d : Set ℕ)) = aevalIdentity_2 F (Finset.range d)) :
    ∃ g : stableGL F, stableGL.ActsBelow g d ∧ ∀ l < d, g.1 (single l 1) = b l := by
  classical
  let w : ℕ → ℕ →₀ F := fun l => if l < d then b l else single l 1
  have hlo : ∀ l ∈ (Finset.range d : Set ℕ), w l = b l := fun l hl => by
    simp [w, by simpa using hl]
  have hhi : ∀ l ∈ {l | ¬l < d}, w l = single l 1 := fun l hl => by simp [w, hl.out]
  have hunImpl : (Finset.range d : Set ℕ) ∪ {l | ¬l < d} = Set.univ := by ext; simp [lt_or_ge]
  have hlowImpl : span F (w '' (Finset.range d)) = aevalIdentity_2 F (Finset.range d) := by
    rw [← hs, Set.image_congr hlo]
  have hAddBound_17 : span F (w '' {l | ¬l < d}) = supported F F {l | ¬l < d} := by
    rw [supported_eq_span_single, Set.image_congr hhi]
  have hli : LinearIndependent F w := by
    rw [← linearIndepOn_univ_iff, ← hunImpl]
    refine (hb.congr fun l hl => (hlo l hl).symm).union (((linearIndependent_single_one
      F ℕ).linearIndepOn _).congr fun l hl => (hhi l hl).symm) ?_
    rw [hlowImpl, hAddBound_17]
    exact disjoint_supported_supported (Set.disjoint_left.2 fun l hl h => h (by simpa using hl))
  have hspImpl : ⊤ ≤ span F (Set.range w) := by
    rw [← supported_univ (M := F) (R := F), ← hunImpl, supported_union, ← aevalIdentity_2, ← hlowImpl, ← hAddBound_17]
    exact sup_le (span_mono (Set.image_subset_range _ _)) (span_mono (Set.image_subset_range _ _))
  let E := Finsupp.basisSingleOne.equiv (Module.Basis.mk hli hspImpl) (Equiv.refl ℕ)
  have hE : ∀ l, E (single l 1) = w l := fun l =>
    (Finsupp.basisSingleOne.equiv_apply l _ _).trans (Module.Basis.mk_apply hli hspImpl l)
  refine ⟨⟨E, eventually_atTop.2 ⟨d, fun n hn => (hE n).trans (hhi n (not_lt.2 hn))⟩⟩,
    ⟨fun l hl => (hE l).trans (hhi l (not_lt.2 hl)), fun l hl => ?_⟩,
    fun l hl => (hE l).trans (hlo l (by simpa using hl))⟩
  change (E _).support ⊆ Finset.range d
  rw [hE, hlo l (by simpa using hl)]
  exact Finset.coe_subset.1 ((mem_supported _ _).1
    (hs ▸ subset_span (Set.mem_image_of_mem b (Finset.mem_range.2 hl))))
open Classical in
private theorem aevalIdentityEqSpan_3 {b : ℕ → ℕ →₀ F} {g : stableGL F}
    (hgb : ∀ l < d, g.1 (single l 1) = b l)
    {t : Set (ℕ →₀ F)} (ht : t ⊆ b '' (Finset.range d : Set ℕ)) :
    (aevalIdentity_2 F ((Finset.range d).filter (fun l => b l ∈ t))).map g.1.toLinearMap = span F t := by
  rw [aevalIdentityEqSpan, map_span, ← Set.image_comp]
  congr 1; ext x; constructor
  · rintro ⟨l, hl, rfl⟩
    rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hl
    simpa [hgb l hl.1] using hl.2
  · intro hx
    obtain ⟨l, hl, rfl⟩ := ht hx
    rw [Finset.mem_coe, Finset.mem_range] at hl
    exact ⟨l, by simp [hl, hx], by simp [hgb l hl]⟩
theorem subalgebraEqAevalIdentity {S S' : Submodule F (ℕ →₀ F)} (h : S ≤ aevalIdentity_2 F (Finset.range d))
    (h' : S' ≤ aevalIdentity_2 F (Finset.range d)) : ∃ (g : stableGL F) (s s' : Finset ℕ), stableGL.ActsBelow g d ∧
      s ⊆ Finset.range d ∧ s' ⊆ Finset.range d ∧ S = (aevalIdentity_2 F s).map g.1.toLinearMap ∧
      S' = (aevalIdentity_2 F s').map g.1.toLinearMap := by
  classical
  obtain ⟨t0, ht0Impl, hIdealEqBot, hLinearIndependentEqEqv⟩ :=
    exists_linearIndependent F ((S ⊓ S' : Submodule F _) : Set (ℕ →₀ F))
  rw [span_eq] at hIdealEqBot
  have hLinearIndependentEqEqv : LinearIndepOn F id t0 := hLinearIndependentEqEqv
  have fIdentity : ∀ U : Submodule F (ℕ →₀ F), S ⊓ S' ≤ U →
      ∃ t, t0 ⊆ t ∧ LinearIndepOn F id t ∧ span F t = U := fun U hU => by
    obtain ⟨t, htU, h0t, hUt, hli⟩ := exists_linearIndepOn_extension hLinearIndependentEqEqv
      fun x hx => hU (ht0Impl hx)
    exact ⟨t, h0t, hli, le_antisymm (span_le.2 htU) (by simpa using hUt)⟩
  obtain ⟨t1, h01Impl, hLinearIndependentEqBy_4, rfl⟩ := fIdentity S inf_le_left
  obtain ⟨t2, hAddSubgroupBound, hLinearIndependentIdentity_2, rfl⟩ := fIdentity S' inf_le_right
  have hLinearIndepOnEqUnion : LinearIndepOn F id (t1 ∪ t2 \ t0) := hLinearIndependentEqBy_4.union (hLinearIndependentIdentity_2.mono Set.sdiff_subset) <|
    disjoint_def.2 fun x hx1 hx2 => by
      have := ((linearIndepOn_union_iff Set.disjoint_sdiff_right).1
        (Set.union_sdiff_cancel hAddSubgroupBound ▸ hLinearIndependentIdentity_2)).2.2
      simp only [Set.image_id] at *
      exact disjoint_def.1 this x (hIdealEqBot ▸ ⟨hx1, span_mono Set.sdiff_subset hx2⟩) hx2
  obtain ⟨w, hwV, huw, hMulEqBy_8, hExistsLinearIndepOnExtensionUnion⟩ := exists_linearIndepOn_extension hLinearIndepOnEqUnion (Set.union_subset
    (fun x hx => h (subset_span hx)) fun x hx => h' (subset_span hx.1))
  have hSpanEqAevalIdentity : span F w = aevalIdentity_2 F (Finset.range d) :=
    le_antisymm (span_le.2 hwV) (by simpa using hMulEqBy_8)
  have : Fintype w := @Fintype.ofFinite _ <| LinearIndependent.finite_of_le_span_finite _
    hExistsLinearIndepOnExtensionUnion.linearIndependent ((fun l => single l 1) '' (Finset.range d : Set ℕ))
    (by rintro _ ⟨x, rfl⟩; rw [← supported_eq_span_single]; exact hwV x.2)
  obtain ⟨b, hb⟩ := (Finset.range d).finite_toSet.exists_bijOn_of_encard_eq (t := w) (by
    rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_eq_coe_toFinset_card,
      ← finrank_span_set_eq_card hExistsLinearIndepOnExtensionUnion, hSpanEqAevalIdentity, finrankEqCard])
  obtain ⟨g, hg, hgb⟩ := subalgebraIdentity_18
    ((linearIndepOn_iff_image hb.injOn).2 (hb.image_eq ▸ hExistsLinearIndepOnExtensionUnion)) (hb.image_eq ▸ hSpanEqAevalIdentity)
  have h2 : t2 ⊆ t1 ∪ t2 \ t0 := fun x hx =>
    (em (x ∈ t0)).elim (.inl ∘ (h01Impl ·)) (.inr ⟨hx, ·⟩)
  exact ⟨g, _, _, hg, Finset.filter_subset _ _, Finset.filter_subset _ _,
    (aevalIdentityEqSpan_3 hgb (hb.image_eq ▸ Set.subset_union_left.trans huw)).symm,
    (aevalIdentityEqSpan_3 hgb (hb.image_eq ▸ h2.trans huw)).symm⟩
end Field
end ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory

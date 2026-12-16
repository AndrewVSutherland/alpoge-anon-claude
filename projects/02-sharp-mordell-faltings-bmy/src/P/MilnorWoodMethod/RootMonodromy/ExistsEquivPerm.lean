import P.MilnorWoodMethod.RootMonodromy.BirationalData

noncomputable section

open Set Filter Topology Polynomial

namespace Arithmetic.MilnorWood.RootMonodromy.ArrowActionIsCoveringMapOnQuotientTheory

attribute [local instance] arrowAction

private lemma injectiveInProof_222 {d : ℕ} {y : Fin d → ℂ}
    (hsep : (∏ i, (X - C (y i))).Separable) : Function.Injective y := by
  have hroots : (∏ i, (X - C (y i))).roots = Finset.univ.val.map y := by
    rw [Finset.prod_eq_multiset_prod,
      show (fun i => X - C (y i)) = (fun a : ℂ => X - C a) ∘ y from rfl, ← Multiset.map_map,
      roots_multiset_prod_X_sub_C]
  have hnd := nodup_roots hsep
  rw [hroots, Fin.univ_val_map, Multiset.coe_nodup] at hnd
  exact List.nodup_ofFn.mp hnd

private lemma cIdentity_12 {d : ℕ} {y z : Fin d → ℂ}
    (hsep : (∏ i, (X - C (y i))).Separable)
    (h : ∏ i, (X - C (y i)) = ∏ i, (X - C (z i))) : ∃ σ : Equiv.Perm (Fin d), z = y ∘ σ := by
  have hy := injectiveInProof_222 hsep
  have hz := injectiveInProof_222 (h ▸ hsep)
  have hmem : ∀ i, ∃ j, y j = z i := by
    intro i
    have h0 : (∏ j, (X - C (z j))).eval (z i) = 0 := by
      rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [← h, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨j, -, hj⟩ := h0
    simp only [eval_sub, eval_X, eval_C] at hj
    exact ⟨j, (sub_eq_zero.mp hj).symm⟩
  choose τ hτ using hmem
  have hτi : Function.Injective τ := fun i i' hii' => hz (by rw [← hτ, ← hτ, hii'])
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτi), ?_⟩
  funext i
  simp [hτ]

private lemma algebraicClosureEqProd {d : ℕ} (commuteInProof_56 : MonicNatDegreeCondition) (b : Fin d → ℂ) :
    ∃ y : Fin d → ℂ, orderEqLeadingCoeff b = ∏ i, (X - C (y i)) := by
  obtain ⟨hmonImpl, hdegImpl, -⟩ := commuteInProof_56 d b
  have splitsMinpoly := (IsAlgClosed.splits (orderEqLeadingCoeff b)).eq_prod_roots_of_monic hmonImpl
  have hcard : Multiset.card (orderEqLeadingCoeff b).roots = d := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hdegImpl]
  obtain ⟨l, hl⟩ := Quot.exists_rep (orderEqLeadingCoeff b).roots
  have hlen : l.length = d := by rw [← hcard, ← hl]; rfl
  subst hlen
  refine ⟨l.get, ?_⟩
  rw [Finset.prod_eq_multiset_prod,
    show (fun i => X - C (l.get i)) = (fun a : ℂ => X - C a) ∘ l.get from rfl, ← Multiset.map_map,
    Fin.univ_val_map, List.ofFn_get, splitsMinpoly]
  congr
  exact hl.symm

private theorem continuousConstSMulEquiv (d : ℕ) :
    ContinuousConstSMul (Equiv.Perm (Fin d)) (Fin d → ℂ) :=
  ⟨fun _ => continuous_pi fun _ => continuous_apply _⟩

private theorem properlyDiscontinuousSMulEquiv (d : ℕ) :
    ProperlyDiscontinuousSMul (Equiv.Perm (Fin d)) (Fin d → ℂ) :=
  ⟨fun _ _ => Set.toFinite _⟩

attribute [local instance] continuousConstSMulEquiv properlyDiscontinuousSMulEquiv

private lemma mulActionEqBot {d : ℕ} {y : Fin d → ℂ} (hy : Function.Injective y) :
    MulAction.stabilizer (Equiv.Perm (Fin d)) y = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun σ hσ => ?_
  rw [MulAction.mem_stabilizer_iff] at hσ
  have hinv : σ⁻¹ = 1 := Equiv.ext fun i => hy (congrFun hσ i)
  exact inv_eq_one.mp hinv

private lemma mulActionMembership {d : ℕ} (y : Fin d → ℂ) (σ : Equiv.Perm (Fin d)) :
    y ∘ σ ∈ MulAction.orbit (Equiv.Perm (Fin d)) y :=
  ⟨σ⁻¹, funext fun i => show y ((σ⁻¹)⁻¹ • i) = y (σ i) by rw [inv_inv]; rfl⟩

theorem continuousOnEqProd (commuteInProof_56 : MonicNatDegreeCondition) {d : ℕ} {Ω : Set ℂ} (mvPowerSeriesPderiv : Convex ℝ Ω)
    (isOpenInProof_37 : IsOpen Ω) {c : ℂ → Fin d → ℂ} (hc : ContinuousOn c Ω)
    (hsep : ∀ w ∈ Ω, (orderEqLeadingCoeff (c w)).Separable) :
    ∃ F : ℂ → Fin d → ℂ, ContinuousOn F Ω ∧ ∀ w ∈ Ω, orderEqLeadingCoeff (c w) = ∏ i, (X - C (F w i)) := by
  classical
  rcases Ω.eq_empty_or_nonempty with rfl | hNeInProof
  · exact ⟨0, continuousOn_empty _, fun _ h => h.elim⟩
  choose r hr using fun w => algebraicClosureEqProd commuteInProof_56 (c w)
  have hSeparableIdentity_3 : ∀ w ∈ Ω, (∏ i, (X - C (r w i))).Separable := fun w hw => hr w ▸ hsep w hw
  let p : (Fin d → ℂ) → Quotient (MulAction.orbitRel (Equiv.Perm (Fin d)) (Fin d → ℂ)) :=
    Quotient.mk _
  have hp : Continuous p := continuous_quotient_mk'
  have evalEqFderiv := isCoveringMapOn_quotientMk_of_properlyDiscontinuousSMul (G := Equiv.Perm (Fin d))
    (E := Fin d → ℂ)
  have : ContractibleSpace Ω := mvPowerSeriesPderiv.contractibleSpace hNeInProof
  have : LocallyPathConnectedSpace Ω := isOpenInProof_37.locallyPathConnectedSpace
  have hγ : Continuous fun w : Ω => p (r w) := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    intro U hU
    rw [Filter.mem_map]
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hp.continuousAt.preimage_mem_nhds hU)
    have valuationAlgebraMap_5 := (commuteInProof_56 d (c w)).2.2.2.2 (r w) (hr w) δ hδ
    have algebraMapInProof_149 : ContinuousAt (fun w' : Ω => c w') w :=
      (hc.continuousAt (isOpenInProof_37.mem_nhds w.2)).comp continuous_subtype_val.continuousAt
    filter_upwards [algebraMapInProof_149.eventually valuationAlgebraMap_5] with w' ⟨y', hy', hdist⟩
    obtain ⟨σ, hσ⟩ := cIdentity_12 (hSeparableIdentity_3 w' w'.2) ((hr w').symm.trans hy')
    have hpy : p (r w') = p y' := by
      rw [hσ]; exact (Quotient.sound (mulActionMembership _ σ)).symm
    rw [Set.mem_preimage, hpy]
    exact hball (by rwa [Metric.mem_ball, dist_eq_norm])
  obtain ⟨w₀, hw₀⟩ := hNeInProof
  obtain ⟨F, ⟨-, hF⟩, -⟩ := evalEqFderiv.existsUnique_continuousMap_lifts ⟨_, hγ⟩ (a₀ := ⟨w₀, hw₀⟩)
    (e₀ := r w₀) rfl fun w =>
      ⟨r w, mulActionEqBot (injectiveInProof_222 (hSeparableIdentity_3 w w.2)), rfl⟩
  refine ⟨fun w => if h : w ∈ Ω then F ⟨w, h⟩ else 0, ?_, fun w hw => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    funext w
    simp [Set.domRestrict]
  · have hContinuousIdentity : p (F ⟨w, hw⟩) = p (r w) := congrFun hF ⟨w, hw⟩
    obtain ⟨σ, hσ⟩ := Quotient.exact hContinuousIdentity
    simp only [hw, ↓reduceDIte, ← hσ]
    rw [hr w]
    exact (Equiv.prod_comp σ⁻¹ fun i => X - C (r w i)).symm

theorem existsEquivPerm_5 {d : ℕ} {Ω : Set ℂ} (mvPowerSeriesPderiv : IsPreconnected Ω)
    {c F G : ℂ → Fin d → ℂ} (hF : ContinuousOn F Ω) (hG : ContinuousOn G Ω)
    (hsep : ∀ w ∈ Ω, (orderEqLeadingCoeff (c w)).Separable)
    (hFc : ∀ w ∈ Ω, orderEqLeadingCoeff (c w) = ∏ i, (X - C (F w i)))
    (hCoeffMemSubring : ∀ w ∈ Ω, orderEqLeadingCoeff (c w) = ∏ i, (X - C (G w i))) :
    ∃ σ : Equiv.Perm (Fin d), ∀ w ∈ Ω, G w = F w ∘ σ := by
  classical
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · exact ⟨1, fun _ h => h.elim⟩
  have hSepIdentity : ∀ w ∈ Ω, (∏ i, (X - C (F w i))).Separable := fun w hw => hFc w hw ▸ hsep w hw
  have permInProof_11 : ∀ w ∈ Ω, ∃ σ : Equiv.Perm (Fin d), G w = F w ∘ σ := fun w hw =>
    cIdentity_12 (hSepIdentity w hw) ((hFc w hw).symm.trans (hCoeffMemSubring w hw))
  let U : Equiv.Perm (Fin d) → Set ℂ := fun τ => {w | ∀ᶠ w' in 𝓝 w, w' ∈ Ω → G w' = F w' ∘ τ}
  have hUo : ∀ τ, IsOpen (U τ) := fun τ => isOpen_setOfPred_eventually_nhds
  have hcover : ∀ w ∈ Ω, ∃ τ, w ∈ U τ := by
    intro w hw
    obtain ⟨τ, hτ⟩ := permInProof_11 w hw
    refine ⟨τ, ?_⟩
    have hinj := injectiveInProof_222 (hSepIdentity w hw)
    have hfarImpl : ∀ τ' : Equiv.Perm (Fin d), τ' ≠ τ → ∀ᶠ w' in 𝓝[Ω] w, G w' ≠ F w' ∘ τ' := by
      intro τ' hNeInProof
      have hlim : Tendsto (fun w' => G w' - F w' ∘ τ') (𝓝[Ω] w) (𝓝 (G w - F w ∘ τ')) :=
        (hG w hw).sub
          (((continuous_pi fun i => continuous_apply (τ' i)).continuousAt).tendsto.comp (hF w hw))
      have hne0 : G w - F w ∘ τ' ≠ 0 := by
        rw [sub_ne_zero, hτ]
        intro heq
        exact hNeInProof (Equiv.ext fun i => hinj (congrFun heq i)).symm
      filter_upwards [hlim.eventually_ne hne0] with w' hw' heq
      exact hw' (by rw [heq, sub_self])
    have hallImpl : ∀ᶠ w' in 𝓝[Ω] w, ∀ τ' : Equiv.Perm (Fin d), τ' ≠ τ → G w' ≠ F w' ∘ τ' :=
      Filter.eventually_all.2 fun τ' => by
        by_cases h : τ' = τ
        · exact Filter.Eventually.of_forall fun _ h' => (h' h).elim
        · filter_upwards [hfarImpl τ' h] with w' hw' _ using hw'
    rw [eventually_nhdsWithin_iff] at hallImpl
    filter_upwards [hallImpl] with w' hw' filterUpwardsHw_2
    obtain ⟨τ', hτ'⟩ := permInProof_11 w' filterUpwardsHw_2
    by_cases h : τ' = τ
    · rw [hτ', h]
    · exact (hw' filterUpwardsHw_2 τ' h hτ').elim
  have huniq : ∀ w ∈ Ω, ∀ τ τ', w ∈ U τ → w ∈ U τ' → τ = τ' := by
    intro w hw τ τ' h h'
    have hinj := injectiveInProof_222 (hSepIdentity w hw)
    exact Equiv.ext fun i => hinj (congrFun ((h.self_of_nhds hw).symm.trans (h'.self_of_nhds hw)) i)
  obtain ⟨τ₀, isSymmInProof_32⟩ := hcover w₀ hw₀
  refine ⟨τ₀, fun w hw => ?_⟩
  have hinImpl : ∀ w ∈ Ω, w ∈ U τ₀ := by
    by_contra hUnivGtGood
    push Not at hUnivGtGood
    obtain ⟨w₁, hw₁, hHcover_2⟩ := hUnivGtGood
    obtain ⟨τ₁, hτ₁⟩ := hcover w₁ hw₁
    have hNeInProof : τ₁ ≠ τ₀ := fun h => hHcover_2 (h ▸ hτ₁)
    have hsub : Ω ⊆ U τ₀ ∪ ⋃ τ ∈ {τ | τ ≠ τ₀}, U τ := by
      intro w hw
      obtain ⟨τ, hτ⟩ := hcover w hw
      by_cases h : τ = τ₀
      · exact Or.inl (h ▸ hτ)
      · exact Or.inr (mem_biUnion h hτ)
    obtain ⟨w, hw, hHcover_6, hwv⟩ := mvPowerSeriesPderiv (U τ₀) (⋃ τ ∈ {τ | τ ≠ τ₀}, U τ) (hUo τ₀)
      (isOpen_biUnion fun τ _ => hUo τ) hsub ⟨w₀, hw₀, isSymmInProof_32⟩ ⟨w₁, hw₁, mem_biUnion hNeInProof hτ₁⟩
    obtain ⟨τ, hτ, hSingleIdentity_8⟩ := mem_iUnion₂.mp hwv
    exact hτ (huniq w hw τ τ₀ hSingleIdentity_8 hHcover_6)
  exact (hinImpl w hw).self_of_nhds hw

end Arithmetic.MilnorWood.RootMonodromy.ArrowActionIsCoveringMapOnQuotientTheory

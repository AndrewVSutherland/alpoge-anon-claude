import P.MixedShimuraVarieties.MixedShimuraData.ToBlocksFromBlocksN

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

section
variable (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame)
include G l
theorem arithmeticActionMembership {γ : submoduleAddSubmonoid (g + r)} (h : baseVarInProof γ) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) : arithmeticActionImpl γ.1 T ∈ detEqUniv g r := by
  rw [(G.f.coeffX (g + r)).1]; exact ((l.extInProof_9 g r T hT).2.2.2 _ ((l.extInProof_10 g r).2.2.1 γ h).1).1
theorem arithmeticActionIdentity {γ δ : submoduleAddSubmonoid (g + r)} (h : baseVarInProof γ) (h' : baseVarInProof δ) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) :
    arithmeticActionImpl (δ * γ).1 T = arithmeticActionImpl δ.1 (arithmeticActionImpl γ.1 T) := by
  simp only [(G.f.coeffX (g + r)).1, mulIdentity_12]
  exact ((l.extInProof_9 g r T hT).2.2.2 _ ((l.extInProof_10 g r).2.2.1 γ h).1).2.2 _ ((l.extInProof_10 g r).2.2.1 δ h').1
omit G in
theorem baseVarInProof_5 {γ δ : submoduleAddSubmonoid (g + r)} (h : baseVarInProof γ) (h' : baseVarInProof δ) : baseVarInProof (γ * δ) :=
  let ⟨P, hP⟩ := (l.extInProof_10 g r).2.1
  (hP _).1 (P.mul_mem ((hP _).2 h) ((hP _).2 h'))
omit G in
theorem baseVarInProof_3 {γ : submoduleAddSubmonoid (g + r)} (h : baseVarInProof γ) : baseVarInProof γ⁻¹ :=
  let ⟨P, hP⟩ := (l.extInProof_10 g r).2.1
  (hP _).1 (P.inv_mem ((hP _).2 h))
omit G in
theorem baseVarInProof_2 {M : ℕ} {γ : submoduleAddSubmonoid (g + r)} (h : γ ∈ subgroupInProof_5 g r M) : baseVarInProof γ :=
  let ⟨P, hP⟩ := (l.extInProof_10 g r).2.1
  (hP _).1 ((Subgroup.closure_le P).2 (fun _ a => (hP _).2 a.1) h)
theorem arithmeticActionIdentity_2 {γ : submoduleAddSubmonoid (g + r)} (h : baseVarInProof γ) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) : arithmeticActionImpl γ⁻¹.1 (arithmeticActionImpl γ.1 T) = T := by
  rw [← arithmeticActionIdentity G l h (baseVarInProof_3 l h) hT, inv_mul_cancel, arithmeticActionEqEval]
omit l in
theorem existsDerivation (γ : submoduleAddSubmonoid (g + r)) (𝔩 : Lie (g + r)) : ∃ lieInProof_138, numberFieldHeight (derivationInProof γ.1) 𝔩 lieInProof_138 :=
  (G.f.coeffX_6 (g + r) _ ((G.f.coeffX (g + r)).2.1 γ).1).1 𝔩
theorem traceDivisibility {γ : submoduleAddSubmonoid (g + r)} (h : baseVarInProof γ) {𝔩 lieInProof_138 : Lie (g + r)} (c : numberFieldHeight (derivationInProof γ.1) 𝔩 lieInProof_138) :
    (∀ N, TotalDegreeCondition 𝔩 N → TotalDegreeCondition lieInProof_138 N) ∧ (∀ 𝔲, detNeAlgebraMap g 𝔲 ≤ 𝔩 → detNeAlgebraMap g 𝔲 ≤ lieInProof_138) ∧ ∀ T ∈ detEqUniv g r, (SubSubmoduleCondition 𝔩 T → SubSubmoduleCondition lieInProof_138 (arithmeticActionImpl γ.1 T)) ∧
      (IntegralIdentityLogCondition 𝔩 T → IntegralIdentityLogCondition lieInProof_138 (arithmeticActionImpl γ.1 T)) ∧ arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 T = submoduleSubmodule lieInProof_138 (arithmeticActionImpl γ.1 T) ∧ minpolyIdentity lieInProof_138 (arithmeticActionImpl γ.1 T) = minpolyIdentity 𝔩 T := by
  obtain ⟨-, a, -, b⟩ := l.extInProof_20 g r _ ((l.extInProof_10 g r).2.2.1 γ h).1
  have e : arithmeticActionImpl γ.1 = castToBlocks (derivationInProof γ.1) := funext ((G.f.coeffX (g + r)).1 γ.1)
  rw [e]
  exact ⟨(b _ _ c).1 γ rfl, fun 𝔲 hu A hA => (derivationInProof_5 γ c A).2 (hu ((derivationInProof_5 γ (a 𝔲) A).1 hA)), (b _ _ c).2.2⟩
theorem derivationLie {γ : submoduleAddSubmonoid (g + r)} (h : baseVarInProof γ) (𝔲 : Sub r) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) :
    numberFieldHeight (derivationInProof γ.1) (lieInProof_2 𝔲 T) (lieInProof_2 𝔲 (arithmeticActionImpl γ.1 T)) := by
  rw [(G.f.coeffX (g + r)).1]; exact (l.extInProof_20 g r _ ((l.extInProof_10 g r).2.2.1 γ h).1).2.2.1 𝔲 T hT
theorem distLeAdd.coeffMembershipIdentity_2 {M : ℕ} {𝔲 : Sub r} (D : distLeAdd g r M 𝔲) {γ : submoduleAddSubmonoid (g + r)} (h : γ ∈ subgroupInProof_5 g r M) {T : Pt (g + r)}
    (hT : T ∈ detEqUniv g r) : IdealIndRenameBindData (D.θ T) (D.θ (arithmeticActionImpl γ.1 T)) :=
  (D.sep T hT _ (arithmeticActionMembership G l (baseVarInProof_2 l h) hT)).2 ⟨γ, h, T, yMemSubmoduleSubmodule _ hT, rfl⟩
omit G in
theorem IntegralIdentityLogCondition.inlEqMvPolynomial {𝔥 : Lie (g + r)} {T : Pt (g + r)} (h : IntegralIdentityLogCondition 𝔥 T) : SubSubmoduleCondition 𝔥 T := (((l.extInProof_3 g r).2.2 T h.1).2.2.1 𝔥 h).1
omit G in
theorem IntegralIdentityLogCondition.minpolyIdentityIdentity {𝔥 : Lie (g + r)} {T T' : Pt (g + r)} (h : IntegralIdentityLogCondition 𝔥 T) (h' : IntegralIdentityLogCondition 𝔥 T') : minpolyIdentity 𝔥 T' = minpolyIdentity 𝔥 T :=
  ((l.extInProof_12 g r 𝔥 T (h.inlEqMvPolynomial l)).2.1 T' (h.submoduleSubmoduleIff.2 h')).2.2
omit G in
theorem IntegralIdentityLogCondition.subDepLeU {𝔥 : Lie (g + r)} {T : Pt (g + r)} (h : IntegralIdentityLogCondition 𝔥 T) : subDep T ≤ 𝔥 := ((l.extInProof_3 g r).2.2 T h.1).2.1 𝔥 h.2.2
omit G in
theorem IntegralIdentityLogCondition.normalizerInProof {𝔮 𝔟 : Lie (g + r)} {T : Pt (g + r)} (h : IntegralIdentityLogCondition 𝔮 T) (hb : SubSubmoduleCondition 𝔟 T) : IntegralIdentityLogCondition (𝔮 ⊓ 𝔟.normalizer) T :=
  ((l.extInProof_3 g r).2.2 T h.1).1.up (le_inf (h.subDepLeU l) ((((l.extInProof_3 g r).2.2 T h.1).2.2.2.1 𝔟 hb.2.1).1 hb))
    fun A a => h.2.1 A a.1
omit G in
theorem minpolyIdentityBound_3 {𝔩 𝔨 : Lie (g + r)} {T : Pt (g + r)} (h : SubSubmoduleCondition 𝔩 T) (h' : SubSubmoduleCondition 𝔨 T) (s : submoduleSubmodule 𝔩 T ⊆ submoduleSubmodule 𝔨 T) :
    minpolyIdentity 𝔩 T ≤ minpolyIdentity (𝔩 ⊓ 𝔨) T := ((l.extInProof_12 g r 𝔩 T h).2.2.2.1 𝔨 h').2.2.2.1.1 s

theorem algebraMapIffIntegralClosure {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))} (hg : ValuationCondition g M c 𝒯) (submoduleInProof_8 : OffMonoBaseVarTData g r M 𝒯)
    {𝔮 : Lie (g + r)} {T₀ : Pt (g + r)} (h₀ : IntegralIdentityLogCondition 𝔮 T₀) (N : ℕ) : ∃ 𝒩 : Set (Lie (g + r)), 𝒩.Finite ∧
    ∀ p ∈ fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔮 T₀), ∀ 𝔫, SubSubmoduleCondition 𝔫 p → TotalDegreeCondition 𝔫 N → ∃ hAckBound_7 ∈ 𝒩, ∃ γ ∈ subgroupInProof_5 g r M, IntegralIdentityLogCondition 𝔮 (arithmeticActionImpl γ.1 p) ∧
      SubSubmoduleCondition hAckBound_7 (arithmeticActionImpl γ.1 p) ∧ submoduleSubmodule hAckBound_7 (arithmeticActionImpl γ.1 p) = arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔫 p ∧ ∀ 𝔲, detNeAlgebraMap g 𝔲 ≤ 𝔫 → detNeAlgebraMap g 𝔲 ≤ hAckBound_7 := by
  classical
  obtain ⟨N₀, hN₀⟩ := (l.conjInProof_2 g r).1 𝔮
  obtain ⟨𝒩, hf, hN⟩ := (l.conjInProof_2 g r).2.1 c (max N N₀) hg.red.1
  obtain ⟨S, hS⟩ := submoduleInProof_8.fin
  choose cjImpl hcj using existsDerivation (g := g) (r := r) G
  let dl : Lie (g + r) × submoduleAddSubmonoid (g + r) → submoduleAddSubmonoid (g + r) := fun x =>
    if h : ∃ δ, baseVarInProof δ ∧ x.2⁻¹ * δ ∈ subgroupInProof_5 g r M ∧ numberFieldHeight (derivationInProof δ.1) 𝔮 x.1 then h.choose else 1
  refine ⟨(fun x : (Lie (g + r) × submoduleAddSubmonoid (g + r)) × Lie (g + r) => cjImpl (dl x.1)⁻¹ x.2) '' ((𝒩 ×ˢ (S : Set _)) ×ˢ 𝒩),
    ((hf.prod S.finite_toSet).prod hf).image _, ?_⟩
  rintro p ⟨γ₁, h₁, T, hT, rfl⟩ 𝔫 hn hz
  have i₁ := baseVarInProof_2 l h₁
  obtain ⟨δ, hδ, hr⟩ := (l.extInProof_8 g r).2.2.2.2.2.2 c hg.red.2 T hT.1
  have hε : baseVarInProof (δ * γ₁⁻¹) := baseVarInProof_5 l hδ (baseVarInProof_3 l i₁)
  have hAevalIdentity_11 : arithmeticActionImpl (δ * γ₁⁻¹).1 (arithmeticActionImpl γ₁.1 T) = arithmeticActionImpl δ.1 T := by
    rw [arithmeticActionIdentity G l (baseVarInProof_3 l i₁) hδ hn.1, arithmeticActionIdentity_2 G l i₁ hT.1]
  have logBound_4 := traceDivisibility G l hδ (hcj δ 𝔮)
  have aMembership := (logBound_4.2.2 T hT.1).2.1 (h₀.submoduleSubmoduleIff.1 hT)
  have mvPolynomialInProof_5 := (hN _ _ hr (prodLeDegree (logBound_4.1 _ hN₀) (le_max_right _ _))).1 aMembership
  have matrixInProof_26 := traceDivisibility G l hε (hcj _ 𝔫)
  obtain ⟨n1, -, n2Impl, -⟩ := matrixInProof_26.2.2 _ hn.1
  rw [hAevalIdentity_11] at n1 n2Impl
  obtain ⟨𝔩, matrixIdentity_5, -, nlImpl, wl, ul⟩ := (hN _ _ hr (prodLeDegree (matrixInProof_26.1 _ hz) (le_max_left _ _))).2 (n1 hn)
  obtain ⟨γ', hγ', -, hc⟩ := (hS δ hδ).2
  have ex : ∃ δ', baseVarInProof δ' ∧ γ'⁻¹ * δ' ∈ subgroupInProof_5 g r M ∧ numberFieldHeight (derivationInProof δ'.1) 𝔮 (cjImpl δ 𝔮) := ⟨δ, hδ, hc, hcj δ 𝔮⟩
  have e0 : dl (cjImpl δ 𝔮, γ') = ex.choose := dif_pos ex
  obtain ⟨d1, d2, d3⟩ := ex.choose_spec
  rw [← e0] at d1 d2 d3
  generalize hδ₀ : dl (cjImpl δ 𝔮, γ') = δ₀ at d1 d2 d3
  have i0 := baseVarInProof_3 l d1
  have e1 : arithmeticActionImpl (δ₀⁻¹ * (δ * γ₁⁻¹)).1 (arithmeticActionImpl γ₁.1 T) = arithmeticActionImpl δ₀⁻¹.1 (arithmeticActionImpl δ.1 T) := by rw [arithmeticActionIdentity G l hε i0 hn.1, hAevalIdentity_11]
  have tendstoGtCoeff := traceDivisibility G l i0 (hcj δ₀⁻¹ 𝔩)
  refine ⟨cjImpl δ₀⁻¹ 𝔩, ⟨((cjImpl δ 𝔮, γ'), 𝔩), ⟨⟨mvPolynomialInProof_5, hγ'⟩, matrixIdentity_5⟩, by simp only [hδ₀]⟩, δ₀⁻¹ * (δ * γ₁⁻¹), ?_, ?_, ?_, ?_, ?_⟩
  · have : δ₀⁻¹ * (δ * γ₁⁻¹) = (γ'⁻¹ * δ₀)⁻¹ * (γ'⁻¹ * δ) * γ₁⁻¹ := by group
    rw [this]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ d2) hc) (Subgroup.inv_mem _ h₁)
  · rw [e1]; exact ((traceDivisibility G l i0 (derivationInProof_5 δ₀ d3)).2.2 _ aMembership.1).2.1 aMembership
  · rw [e1]; exact (tendstoGtCoeff.2.2 _ aMembership.1).1 nlImpl
  · rw [e1, ← (tendstoGtCoeff.2.2 _ aMembership.1).2.2.1, wl, ← n2Impl, Set.image_image]
    exact Set.image_congr fun x hx => (arithmeticActionIdentity G l hε i0 hx.1).symm
  · exact fun 𝔲 hu => tendstoGtCoeff.2.1 𝔲 (ul 𝔲 (matrixInProof_26.2.1 𝔲 hu))
end

namespace distLeAdd
variable {M : ℕ} {𝔲 : Sub r} (D : distLeAdd g r M 𝔲) {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {p a : ℕ → Pt (g + r)} {q q' : Pt (g + r)}
theorem evalIffFilter {T : Pt (g + r)} (h : T ∈ detEqUniv g r) : D.θ T ≠ 0 := D.model.ne T h
variable {D}
theorem subfieldInProof_3.congr (h : D.subfieldInProof_3 K 𝒰 p q) (e : ∀ᶠ m in (𝒰 : Filter ℕ), a m ∈ D.detLog K (p m) ∧ p m ∈ D.detLog K (a m)) :
    D.subfieldInProof_3 K 𝒰 a q := ⟨h.1, fun f hf => (h.2 f hf).trans
  ⟨fun x => (x.and e).mono fun _ y => y.2.1.2 f hf y.1, fun x => (x.and e).mono fun _ y => y.2.2.2 f hf y.1⟩⟩
theorem subfieldInProof_3.up (h : D.subfieldInProof_3 K 𝒰 p q) (e : ∀ᶠ m in (𝒰 : Filter ℕ), a m ∈ D.detLog K q ∧ p m ∈ D.detLog K (a m)) :
    D.subfieldInProof_3 K 𝒰 a q := ⟨h.1, fun f hf => ⟨fun x => e.mono fun _ y => y.1.2 f hf x,
  fun x => (h.2 f hf).2 ((x.and e).mono fun _ y => y.2.2.2 f hf y.1)⟩⟩
theorem subfieldInProof_3.evalIffAeval (h : D.subfieldInProof_3 K 𝒰 p q) (hq : q' ∈ detEqUniv g r) (e : IdealIndRenameBindData (D.θ q) (D.θ q')) : D.subfieldInProof_3 K 𝒰 p q' :=
  ⟨hq, fun f hf => (evalIff_2 hf e).trans (h.2 f hf)⟩
theorem subfieldInProof_3.detLogEqUniv (h : D.subfieldInProof_3 K 𝒰 p q) (h' : D.subfieldInProof_3 K 𝒰 p q') : D.detLog K q' = D.detLog K q := by
  ext t
  exact and_congr_right fun _ => forall₂_congr fun f hf => by rw [h.2 f hf, h'.2 f hf]
theorem subfieldInProof_3.zModIff (h : D.subfieldInProof_3 K 𝒰 p q) {V : Set (Pt (g + r))} (hV : F.ClosedImpl (detEqUniv g r) (F.mvPolynomialIsHomogeneous_3 D.θ K) V)
    (e : ∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ V) : q ∈ V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact ⟨h.1, fun f hf => (h.2 f (hT hf)).2 (e.mono fun _ y => y.2 f hf)⟩
theorem subfieldInProof_3.transitionMapImpl (h : D.subfieldInProof_3 K 𝒰 p q) {E : Subfield ℂ} (hE : E ≤ K) : D.subfieldInProof_3 E 𝒰 p q :=
  ⟨h.1, fun f hf => h.2 f (closedClosedSubset _ hE hf)⟩
abbrev Spec (D : distLeAdd g r M 𝔲) : Prop := F.Spec (detEqUniv g r) D.θ D.subMembershipSubalgebra D.aevalIdentity_2 D.EncArrTopEncData (ex (1 / (2 * M ^ 2)))
abbrev zilberPinkConjectureEqToL (D : distLeAdd g r M 𝔲) (W : Set (Pt (g + r))) : ℕ := F.dim (detEqUniv g r) D.isHomogeneousIdentity W
def AlgImpl (D : distLeAdd g r M 𝔲) : Prop := D.Spec ∧ ∀ 𝔥 T, IntegralIdentityLogCondition 𝔥 T → detNeAlgebraMap g 𝔲 ≤ 𝔥 →
  F.dim (detEqUniv g r) D.isHomogeneousIdentity (fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔥 T)) + Module.finrank ℚ 𝔲 = minpolyIdentity 𝔥 T
theorem dimIdentity_4 (G : DomIntegralIdentityFinFaceData) (hs : D.Spec) (K : Subfield ℂ) [hK : IsAlgClosed K] {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) :
    D.aevalIdentitySubfield (D.detLog K T) = D.zilberPinkConjectureEqToL (D.aevalIdentity_2 T) - D.zilberPinkConjectureEqToL (D.detLog K T) :=
  ((G.f.subIff_5 _ _ _ D.θ D.𝒯 _ _ _ _ D.model hs).2.1 K hK T hT).2 _ (aMemDetLog _ _ hT) subset_rfl
theorem aevalIdentityEqMinpolyIdentity (l : submoduleFrame) (ha : D.AlgImpl) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) :
    D.zilberPinkConjectureEqToL (D.aevalIdentity_2 T) + Module.finrank ℚ 𝔲 = minpolyIdentity (lieInProof_2 𝔲 T) T :=
  ha.2 _ T (((l.extInProof_3 g r).2.2 T hT).2.2.2.2.2 𝔲 D.symm).1 le_sup_right
theorem noeth (G : DomIntegralIdentityFinFaceData) (D : distLeAdd g r M 𝔲) : F.EmptyClosedUnionDimData (detEqUniv g r) D.isHomogeneousIdentity := (G.f.coeffX_2 _ _ _ D.θ D.𝒯 D.model).1
theorem submoduleMatrixNoethLe (G : DomIntegralIdentityFinFaceData) (D : distLeAdd g r M 𝔲) {W W' : Set (Pt (g + r))} (h : W ⊆ W') : D.zilberPinkConjectureEqToL W ≤ D.zilberPinkConjectureEqToL W' :=
  (G.f.submoduleMatrix_13 _ _ _ (D.noeth G)).2.2.2.1 W W' h
theorem closedAlgebraicNumbers (G : DomIntegralIdentityFinFaceData) (hs : D.Spec) {S : Set (Pt (g + r))} (h : D.subMembershipSubalgebra S) :
    F.ClosedImpl (detEqUniv g r) (F.mvPolynomialIsHomogeneous_3 D.θ F.AlgebraicNumbersImpl) S :=
  ((G.f.subgroupInProof_21 _ _ (detEqUniv g r) D.θ).1 S (hs.sub S h).1.1).2.1 _ (hs.sub S h).2
end distLeAdd

theorem closedInclusion {A κ : Type} {X : Set A} {θ : A → κ → ℂ} (hN : F.EmptyClosedUnionDimData X (F.isHomogeneousIdentity θ)) {K : Set ℂ} {V : Set A}
    (hV : F.ClosedImpl X (F.mvPolynomialIsHomogeneous_3 θ K) V) (h0 : (0 : ℂ) ∈ K) :
    ∃ t : Set ℂ, t.Finite ∧ t ⊆ K ∧ F.ClosedImpl X (F.mvPolynomialIsHomogeneous_3 θ t) V := by
  obtain ⟨T, hT, rfl⟩ := hV
  obtain ⟨Y, ⟨s, hs, hf, rfl⟩, hm⟩ := hN.wf {Y | ∃ s ⊆ T, s.Finite ∧ Y = {τ ∈ X | ∀ f ∈ s, f τ = 0}}
    ⟨_, ∅, Set.empty_subset _, Set.finite_empty, rfl⟩
    (by rintro _ ⟨s, hs, -, rfl⟩; exact ⟨s, (hs.trans hT).trans (closedClosedSubset θ (Set.subset_univ _)), rfl⟩)
  have hc : ∀ f : s, ∃ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧
      f.1 = fun τ => eval (θ τ) P := fun f => hT (hs f.2)
  choose k P h1 h2 h3 using hc
  have := hf.to_subtype
  refine ⟨insert 0 (⋃ f, (fun m => (P f).coeff m) '' ((P f).support : Set _)),
    (Set.finite_iUnion fun f => (Finset.finite_toSet _).image _).insert 0, ?_, s, fun f hf' => ?_, ?_⟩
  · rintro _ (rfl | h)
    · exact h0
    · obtain ⟨f, m, -, rfl⟩ := Set.mem_iUnion.1 h
      exact h2 f m
  · refine ⟨_, P ⟨f, hf'⟩, h1 _, fun m => ?_, h3 ⟨f, hf'⟩⟩
    by_cases h : (P ⟨f, hf'⟩).coeff m = 0
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion.2 ⟨_, m, mem_support_iff.2 h, rfl⟩)
  · refine Set.Subset.antisymm (fun τ h => ⟨h.1, fun f hf' => h.2 f (hs hf')⟩) fun τ h => ⟨h.1, fun f hf' => ?_⟩
    have := hm (y := {τ ∈ X | ∀ f' ∈ insert f s, f' τ = 0}) ⟨_, Set.insert_subset hf' hs, hf.insert f, rfl⟩
      fun τ h => ⟨h.1, fun f' h' => h.2 f' (Or.inr h')⟩
    exact (this h).2 f (Or.inl rfl)

theorem algebraicNumbersMembership_3 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {σ : ℂ ≃+* ℂ} {p p' : A} (h : F.ClosedConditionDimCondition_2 X θ σ p p')
    (hp : ∀ c₀ i, θ p i / θ p c₀ ∈ F.AlgebraicNumbersImpl) (c₀ i : κ) : θ p' i / θ p' c₀ ∈ F.AlgebraicNumbersImpl := by
  obtain ⟨s, hs, e⟩ := h.2.2
  have : θ p' i / θ p' c₀ = σ (θ p i / θ p c₀) := by
    simp only [e, Pi.smul_apply, smul_eq_mul, map_div₀, mul_div_mul_left _ _ hs]
  rw [this]; exact algebraicNumbersMembership_4 σ (hp c₀ i)

theorem mulGt_49 {κ κ' : Type} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {x : ℕ → κ → ℂ} {y : ℕ → κ' → ℂ} {ξ : κ → ℂ}
    {υ : κ' → ℂ} (h : OverEvalCondition K 𝒰 (fun m => Sum.elim (x m) (y m)) (Sum.elim ξ υ)) :
    OverEvalCondition K 𝒰 (fun m (k : κ × κ') => x m k.1 * y m k.2) fun k => ξ k.1 * υ k.2 := by
  simpa using h.accCard (fun k : κ × κ' => X (.inl k.1) * X (.inr k.2)) fun k => (overMvPolynomial K _).mul (overMvPolynomial K _)
theorem evalIdentity_150 {κ : Type} {P : MvPolynomial (κ × κ) ℂ} {k : ℕ} (h : P.IsHomogeneous k) (x y : κ → ℂ) (s t : ℂ) :
    eval (fun e => x e.1 / s * (y e.2 / t)) P = (s * t)⁻¹ ^ k * eval (fun e => x e.1 * y e.2) P := by
  rw [← mvPolynomialIdentity_2 h]; congr 2; ext e; simp only [Pi.smul_apply, smul_eq_mul]; ring
end OptimalSubvarieties

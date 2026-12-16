import P.MilnorWoodMethod.TowerVolumeBounds.OrderOneCentersIsolated

noncomputable section

open MeasureTheory Set Filter Topology

namespace Arithmetic.MilnorWood.Core
open Hyperbolic (Space)

private theorem spaceIdentity {Δ : MvPolynomial (Fin 1) ℂ} (hΔ : Δ ≠ 0) :
    {s : Space 1 | MvPolynomial.eval s Δ = 0}.Finite := by
  have key : ∀ (Q : MvPolynomial (Fin 1) ℂ) (s : Space 1),
      MvPolynomial.eval s Q = (MvPolynomial.aeval (fun _ => Polynomial.X) Q).eval (s 0) := by
    intro Q s
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, Fin.fin_one_eq_zero i]
  set P : Polynomial ℂ := MvPolynomial.aeval (fun _ => Polynomial.X) Δ
  have hP : P ≠ 0 := by
    intro h0
    apply hΔ
    apply MvPolynomial.funext
    intro s
    simp [key, P, h0]
  refine ((P.roots.toFinset.finite_toSet).image fun t : ℂ => fun _ : Fin 1 => t).subset ?_
  intro s hs
  refine ⟨s 0, ?_, ?_⟩
  · rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot, ← key]
    exact hs
  · funext i
    rw [Fin.fin_one_eq_zero i]

private theorem mvPolynomialDistinct_13 {Δ : MvPolynomial (Fin 1) ℂ} (hΔ : Δ ≠ 0) :
    IsConnected {s : Space 1 | MvPolynomial.eval s Δ ≠ 0} := by
  have hrank : 1 < Module.rank ℝ (Space 1) := by
    rw [← Module.finrank_eq_rank]
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  exact (spaceIdentity hΔ).countable.isConnected_compl_of_one_lt_rank hrank

private theorem spaceNeInfinite {Δ : MvPolynomial (Fin 1) ℂ} (hΔ : Δ ≠ 0) :
    {s : Space 1 | MvPolynomial.eval s Δ ≠ 0}.Infinite := by
  have : Infinite (Space 1) :=
    Infinite.of_injective (fun t : ℂ => fun _ : Fin 1 => t) fun a b h => congrFun h 0
  exact (spaceIdentity hΔ).infinite_compl

private theorem oInclusion_2 {T B : Type} [TopologicalSpace T] [TopologicalSpace B] {Ω : Set T}
    {p : T → B} {O : Set B} (hc : IsCoveringMapOn (Ω.domRestrict p) O) (hmaps : ∀ x ∈ Ω, p x ∈ O)
    (hO : IsPreconnected O) (hNeInProof : Ω.Nonempty) : O ⊆ p '' Ω := by
  set f := Ω.domRestrict p
  have hrange : range f = p '' Ω := by
    ext y
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨e.1, e.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hcover : ∀ x ∈ O, x ∈ interior (range f) ∨ x ∈ interior (range f)ᶜ := by
    intro x hx
    obtain ⟨-, W, hxW, hW, -, H, hH⟩ := hc x hx
    by_cases hx' : x ∈ range f
    · obtain ⟨e₀, he₀⟩ := hx'
      refine Or.inl (mem_interior.2 ⟨W, fun y hy => ?_, hW, hxW⟩)
      refine ⟨(H.symm (⟨y, hy⟩, ⟨e₀, he₀⟩)).1, ?_⟩
      rw [← hH, H.apply_symm_apply]
    · refine Or.inr (mem_interior.2 ⟨W, ?_, hW, hxW⟩)
      rintro y hy ⟨e, rfl⟩
      exact hx' ⟨(H ⟨e, hy⟩).2.1, (H ⟨e, hy⟩).2.2⟩
  rw [← hrange]
  by_contra hsub
  obtain ⟨x₁, hCoprod_2, hx₁⟩ := not_subset.1 hsub
  obtain ⟨ω, hω⟩ := hNeInProof
  have hScIdentity_4 : p ω ∈ range f := ⟨⟨ω, hω⟩, rfl⟩
  have hu : (O ∩ interior (range f)).Nonempty := by
    refine ⟨p ω, hmaps ω hω, ?_⟩
    rcases hcover (p ω) (hmaps ω hω) with h | h
    · exact h
    · exact absurd hScIdentity_4 (interior_subset h)
  have hvImpl : (O ∩ interior (range f)ᶜ).Nonempty := by
    refine ⟨x₁, hCoprod_2, ?_⟩
    rcases hcover x₁ hCoprod_2 with h | h
    · exact absurd (interior_subset h) hx₁
    · exact h
  obtain ⟨y, -, hyuImpl, hyv⟩ := hO _ _ isOpen_interior isOpen_interior (fun x hx => hcover x hx) hu hvImpl
  exact interior_subset hyv (interior_subset hyuImpl)

private theorem connectedComponentInIdentity_4 (hS : FderivMvPolynomialCondition) {T : Type} [TopologicalSpace T] {n : ℕ}
    (V : SpaceMvPolynomialIsCoveringMapOnData T n) (hV : V.MvPolynomialEvalCondition) (hO : IsPreconnected {ξ | MvPolynomial.eval ξ V.Δ ≠ 0}) {s₀ : Space n}
    (hs₀ : MvPolynomial.eval s₀ V.Δ ≠ 0) {z : T} (hz : z ∈ V.Ω) :
    ∃ w ∈ V.detLogIff s₀, connectedComponentIn V.Ω z = connectedComponentIn V.Ω w := by
  obtain ⟨-, -, -, -, -, -, -, hcomp⟩ := hS n T V hV
  have hK := hcomp z hz
  obtain ⟨w, hw, hAevalEqPow⟩ :=
    oInclusion_2 hK.1.2.2.1 hK.1.2.1 hO hK.2.nonempty (show s₀ ∈ _ from hs₀)
  exact ⟨w, ⟨connectedComponentIn_subset _ _ hw, hAevalEqPow⟩, connectedComponentIn_eq hw⟩

private theorem domRestrictIdentity (hS : FderivMvPolynomialCondition) {T : Type} [TopologicalSpace T] {n : ℕ}
    (V : SpaceMvPolynomialIsCoveringMapOnData T n) (hV : V.MvPolynomialEvalCondition) {t : Space n} (ht : MvPolynomial.eval t V.Δ ≠ 0) :
    (V.Ω.domRestrict V.p ⁻¹' {t}).encard = V.asIdealEqP := by
  obtain ⟨-, hdegImpl, -⟩ := hS n T V hV
  have himage : Subtype.val '' (V.Ω.domRestrict V.p ⁻¹' {t}) = V.detLogIff t := by
    ext x
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨e.2, he⟩
    · rintro ⟨hx, hpx⟩
      exact ⟨⟨x, hx⟩, hpx, rfl⟩
  rw [← Subtype.val_injective.encard_image, himage, ← (hV.2.2.2 t).cast_ncard_eq, hdegImpl t ht]

private theorem ncardBound_13 (hS : FderivMvPolynomialCondition) {T : Type} [TopologicalSpace T] {n : ℕ} (V : SpaceMvPolynomialIsCoveringMapOnData T n)
    (hV : V.MvPolynomialEvalCondition) (ξ : Space n) : (V.detLogIff ξ).ncard ≤ V.asIdealEqP := by
  by_cases hξ : MvPolynomial.eval ξ V.Δ = 0
  · have hempty : V.detLogIff ξ = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => hV.2.1 x hx.1 ?_
      rw [show V.p x = ξ from hx.2]
      exact hξ
    rw [hempty, ncard_empty]
    exact Nat.zero_le _
  · exact ((hS n T V hV).2.1 ξ hξ).le

private theorem arithmeticCore_4 {T : Type} [TopologicalSpace T] {n : ℕ} {V : SpaceMvPolynomialIsCoveringMapOnData T n} {Ω' : Set T}
    (isSymmInProof_34 : Ω' ⊆ V.Ω) {f : T → ℂ} (hf : V.OpensDifferentiableAtToMulData f) : (⟨Ω', V.p, V.Δ⟩ : SpaceMvPolynomialIsCoveringMapOnData T n).OpensDifferentiableAtToMulData f :=
  fun O σ h => hf O σ ⟨h.1, h.2.1, fun ξ hξ => ⟨isSymmInProof_34 (h.2.2 ξ hξ).1, (h.2.2 ξ hξ).2⟩⟩

private theorem arithmeticCore_2 {T : Type} [TopologicalSpace T] {n : ℕ} {V : SpaceMvPolynomialIsCoveringMapOnData T n} {Ω' : Set T}
    (isSymmInProof_34 : Ω' ⊆ V.Ω) {f : T → ℂ} (hf : V.MvPolynomialEvalCondition_3 f) : (⟨Ω', V.p, V.Δ⟩ : SpaceMvPolynomialIsCoveringMapOnData T n).MvPolynomialEvalCondition_3 f := by
  obtain ⟨t2SpaceInProof_4, a, C, hC⟩ := hf
  exact ⟨arithmeticCore_4 isSymmInProof_34 t2SpaceInProof_4, a, C, fun x hx => hC x (isSymmInProof_34 hx)⟩

private theorem mulBoundInProof_287 {Y X L : Type} {n N r : ℕ} (C : SpaceMvPolynomialIsCoveringMapOnData Y 1) (U : SpaceMvPolynomialIsCoveringMapOnData X n) (pj : L → X)
    (γ : Y → Space n) (g : Fin r → L → ℂ) (connectedComponentInInProof_3 : ∀ ξ, (C.detLogIff ξ).Finite) (connectedComponentInInProof_2 : ∀ ξ, (C.detLogIff ξ).ncard ≤ C.asIdealEqP)
    (pullInProof_23 : ∀ ξ, ((U.pull pj).detLogIff ξ).Finite)
    (hN : ∀ ξ, {z ∈ (U.pull pj).detLogIff ξ | ∀ i, g i z = 0}.ncard ≤ N)
    (K : SpaceMvPolynomialIsCoveringMapOnData {w : {z : Y × U.Ω // γ z.1 = U.Ω.domRestrict U.p z.2} × L // w.1.1.2.1 = pj w.2} 1)
    (hKpImpl : ∀ w, K.p w = C.p w.1.1.1.1) (hKInclusion_2 : ∀ w ∈ K.Ω, w.1.1.1.1 ∈ C.Ω ∧ ∀ i, g i w.1.2 = 0) :
    K.asIdealEqP ≤ N * C.asIdealEqP := by
  classical
  show ⨆ ξ, (K.detLogIff ξ).ncard ≤ N * C.asIdealEqP
  refine ciSup_le' fun ξ => ?_
  have hPullIdentity_4 : ∀ η, {z ∈ (U.pull pj).detLogIff η | ∀ i, g i z = 0}.Finite := fun η =>
    (pullInProof_23 η).subset fun z hz => hz.1
  let S : Finset (Y × L) := (connectedComponentInInProof_3 ξ).toFinset.biUnion fun y => ({y} : Finset Y) ×ˢ (hPullIdentity_4 (γ y)).toFinset
  have hS : S.card ≤ N * C.asIdealEqP := by
    calc S.card ≤ ∑ y ∈ (connectedComponentInInProof_3 ξ).toFinset, (({y} : Finset Y) ×ˢ (hPullIdentity_4 (γ y)).toFinset).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ (connectedComponentInInProof_3 ξ).toFinset, N := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [Finset.card_product, Finset.card_singleton, one_mul, ← Set.ncard_eq_toFinset_card _ (hPullIdentity_4 (γ y))]
          exact hN (γ y)
      _ = (connectedComponentInInProof_3 ξ).toFinset.card * N := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ N * C.asIdealEqP := by
          rw [mul_comm]
          refine Nat.mul_le_mul_left N ?_
          rw [← Set.ncard_eq_toFinset_card _ (connectedComponentInInProof_3 ξ)]
          exact connectedComponentInInProof_2 ξ
  refine le_trans ?_ hS
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun w => (w.1.1.1.1, w.1.2)) ?_ ?_ (Finset.finite_toSet S)
  · intro w hw
    obtain ⟨hConnectedComponentIn_6, hwp⟩ := hw
    obtain ⟨hy, hg⟩ := hKInclusion_2 w hConnectedComponentIn_6
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨w.1.1.1.1, (Set.Finite.mem_toFinset _).2 ⟨hy, ?_⟩, ?_⟩
    · show C.p w.1.1.1.1 ∈ ({ξ} : Set (Space 1))
      rw [← hKpImpl]
      exact hwp
    · rw [Finset.mem_product, Finset.mem_singleton, Set.Finite.mem_toFinset]
      refine ⟨rfl, ⟨?_, ?_⟩, hg⟩
      · show pj w.1.2 ∈ U.Ω
        rw [← w.2]
        exact w.1.1.1.2.2
      · show U.p (pj w.1.2) ∈ ({γ w.1.1.1.1} : Set (Space n))
        rw [← w.2, Set.mem_singleton_iff]
        exact w.1.1.2.symm
  · rintro ⟨⟨⟨⟨y, x⟩, hx⟩, l⟩, hw⟩ - ⟨⟨⟨⟨y', x'⟩, hx'⟩, l'⟩, hw'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hxx : x = x' := Subtype.ext (hw.trans hw'.symm)
    subst hxx
    rfl

private theorem volumeEqZero_9 (hS : FderivMvPolynomialCondition) {T : Type} [TopologicalSpace T] {n r : ℕ}
    (V : SpaceMvPolynomialIsCoveringMapOnData T n) (hV : V.MvPolynomialEvalCondition) (hO : IsPreconnected {ξ | MvPolynomial.eval ξ V.Δ ≠ 0})
    (hs : ∃ s₀, MvPolynomial.eval s₀ V.Δ ≠ 0) (G : Fin r → T → ℂ) (hG : ∀ i, V.OpensDifferentiableAtToMulData (G i))
    (hNeInProof : ∀ w ∈ V.Ω, ∃ i, ∃ x ∈ connectedComponentIn V.Ω w, G i x ≠ 0) :
    volume (V.p '' {x ∈ V.Ω | ∀ i, G i x = 0}) = 0 := by
  obtain ⟨s₀, hs₀⟩ := hs
  choose i y hy polynomialEval_19 using hNeInProof
  have : Countable (V.detLogIff s₀) := (hV.2.2.2 s₀).countable.to_subtype
  have mvPolynomialInProof_1019 : ∀ w : V.detLogIff s₀,
      volume (V.p '' {x ∈ connectedComponentIn V.Ω w | G (i w w.2.1) x = 0}) = 0 := by
    rintro ⟨w, hw⟩
    have hvar : SpaceMvPolynomialIsCoveringMapOnData.IsConnectedCondition (⟨connectedComponentIn V.Ω w, V.p, V.Δ⟩ : SpaceMvPolynomialIsCoveringMapOnData T n) :=
      (hS n T V hV).2.2.2.2.2.2.2 w hw.1
    exact ((hS n T _ hvar.1).2.2.2.2.2.2.1 isPreconnected_connectedComponentIn (G (i w hw.1))
      (arithmeticCore_4 (connectedComponentIn_subset _ _) (hG _)) ⟨y w hw.1, hy w hw.1, polynomialEval_19 w hw.1⟩).2
  have hsub : V.p '' {x ∈ V.Ω | ∀ i, G i x = 0} ⊆
      ⋃ w : V.detLogIff s₀, V.p '' {x ∈ connectedComponentIn V.Ω w | G (i w w.2.1) x = 0} := by
    rintro _ ⟨x, ⟨hx, hEvalNeZero⟩, rfl⟩
    obtain ⟨w, hw, hxw⟩ := connectedComponentInIdentity_4 hS V hV hO hs₀ hx
    refine mem_iUnion.2 ⟨⟨w, hw⟩, x, ⟨?_, hEvalNeZero _⟩, rfl⟩
    rw [← hxw]
    exact mem_connectedComponentIn hx
  exact measure_mono_null hsub (measure_iUnion_null mvPolynomialInProof_1019)

theorem hcoverAdmHbase : ModelConditionCondition_49 := by
  intro hL primeCharP subgroupSubgroupEquiv_5 argumentInProof_14 hCompInProof_9 connectedComponentInInProof_4 n N X _ A U I hU hNS haveILimUnder
  obtain ⟨Y, _, C, γ, i₀, hcoverAdm, naturalInProof_45, measurableInProof_42, hγ⟩ := argumentInProof_14 n I U.Δ haveILimUnder
  have hC : C.MvPolynomialEvalCondition := hcoverAdm.1
  have hbase : IsConnected {s : Space 1 | MvPolynomial.eval s C.Δ ≠ 0} := mvPolynomialDistinct_13 hC.1
  obtain ⟨s₀, hs₀⟩ := hbase.nonempty
  have hπ₁ : C.ChartMvPolynomialChartAtSourceData (coreInProof_63 γ (U.Ω.domRestrict U.p)) U.asIdealEqP :=
    (hCompInProof_9 1 U.asIdealEqP Y U.Ω (Space n) C γ (U.Ω.domRestrict U.p) {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} naturalInProof_45
      (fun y _ => (hγ y).2.1) hU.2.2.1).2 fun t ht => domRestrictIdentity hL.fderivIdentity_2 U hU ht
  have hCoverIdentity_4 := hL.cover 1 Y _ C _ _ hC hπ₁
  set C₁ := C.pull (coreInProof_63 γ (U.Ω.domRestrict U.p)) with hLogHeight_18
  have hC₁ : C₁.MvPolynomialEvalCondition := hCoverIdentity_4.1
  let ι₁ : {z : Y × U.Ω // γ z.1 = U.Ω.domRestrict U.p z.2} → X := fun z => z.1.2.1
  have hι₁ : Continuous ι₁ := continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have hConnectedComponentIn_4 : ∀ z, U.p (ι₁ z) = γ z.1.1 := fun z => z.2.symm
  have hIdealEqBy_5 : ∀ l, C₁.MvPolynomialEvalCondition_3 fun z => U.p (ι₁ z) l := fun l => by
    have := hCoverIdentity_4.2.2.2.1 _ (measurableInProof_42 l)
    convert this using 2 with z
    exact congrFun (hConnectedComponentIn_4 z) l
  have logHeightLeFinrank : ∀ᶠ j in atTop, ∀ w₁ ∈ C₁.detLogIff s₀,
      ∀ z ∈ ((C₁.comp w₁).pull (coreInProof_63 ι₁ (A.proj j))).Ω,
        N * C.asIdealEqP < (((C₁.comp w₁).pull (coreInProof_63 ι₁ (A.proj j))).comp z).asIdealEqP := by
    refine (Filter.eventually_all_finite (hC₁.2.2.2 s₀)).2 fun w₁ hw₁ => ?_
    have hK : (C₁.comp w₁).IsConnectedCondition := (hL.fderivIdentity_2 1 _ C₁ hC₁).2.2.2.2.2.2.2 w₁ hw₁.1
    refine connectedComponentInInProof_4 n (N * C.asIdealEqP) X _ A U (C₁.comp w₁) ι₁ hNS hK hι₁ (fun z _ => z.1.2.2)
      (fun l => arithmeticCore_2 (connectedComponentIn_subset _ _) (hIdealEqBy_5 l)) ?_
    rintro ⟨ξ, hξ⟩
    have hsurj := oInclusion_2 hK.1.2.2.1 hK.1.2.1 hbase.isPreconnected hK.2.nonempty
    obtain ⟨a, ha, b, hb, hab⟩ := (spaceNeInfinite hC.1).nontrivial
    obtain ⟨matrixInProof_62, hza, rfl⟩ := hsurj ha
    obtain ⟨subringInProof_19, hzb, rfl⟩ := hsurj hb
    apply hab
    funext k
    fin_cases k
    have e₁ := (hγ matrixInProof_62.1.1).1
    have e₂ := (hγ subringInProof_19.1.1).1
    rw [← hConnectedComponentIn_4, hξ matrixInProof_62 hza] at e₁
    rw [← hConnectedComponentIn_4, hξ subringInProof_19 hzb] at e₂
    exact e₁.symm.trans e₂
  filter_upwards [logHeightLeFinrank] with j hj
  intro r g hg hN
  by_contra hcon
  push Not at hcon
  have hConnectedComponentIn_2 := (primeCharP X A j).2.1 n U
  have hπ₂ : C₁.ChartMvPolynomialChartAtSourceData (coreInProof_63 ι₁ (A.proj j)) (A.N j).index :=
    (hCompInProof_9 1 _ _ (A.GenElimCondition j) X C₁ ι₁ (A.proj j) U.Ω hι₁ (fun z _ => z.1.2.2) hConnectedComponentIn_2.1).2 hConnectedComponentIn_2.2
  have hCoverIdentity_3 := hL.cover 1 _ _ C₁ _ _ hC₁ hπ₂
  set C₂ := C₁.pull (coreInProof_63 ι₁ (A.proj j)) with hLogHeight_19
  have hC₂ : C₂.MvPolynomialEvalCondition := hCoverIdentity_3.1
  have hPullEqCover : (U.pull (A.proj j)).MvPolynomialEvalCondition := (hL.cover n X _ U _ _ hU hConnectedComponentIn_2).1
  let G : Fin r → {w : {z : Y × U.Ω // γ z.1 = U.Ω.domRestrict U.p z.2} × A.GenElimCondition j // ι₁ w.1 = A.proj j w.2} → ℂ :=
    fun i w => g i w.1.2
  have monicInProof_33 : ∀ i, C₂.MvPolynomialEvalCondition_3 (G i) := by
    intro i
    have lmulCharpoly_4 := (subgroupSubgroupEquiv_5 n (A.GenElimCondition j) (U.pull (A.proj j)) hPullEqCover).2 1 _ C₂ (fun w => w.1.2) hC₂
      (continuous_snd.comp continuous_subtype_val).continuousOn
      (fun w _ => by
        show A.proj j w.1.2 ∈ U.Ω
        rw [← w.2]
        exact w.1.1.1.2.2)
      (fun l => by
        have := hCoverIdentity_3.2.2.2.1 _ (hIdealEqBy_5 l)
        convert this using 2 with w
        show U.p (A.proj j w.1.2) l = U.p (ι₁ w.1.1) l
        rw [w.2])
    exact lmulCharpoly_4.2.1 (g i) (hg i)
  by_cases hallImpl : ∃ w ∈ C₂.Ω, ∀ i, ∀ x ∈ connectedComponentIn C₂.Ω w, G i x = 0
  · obtain ⟨w, hw, hw0⟩ := hallImpl
    obtain ⟨w₁, hw₁, hcomp⟩ :=
      connectedComponentInIdentity_4 hL.fderivIdentity_2 C₁ hC₁ hbase.isPreconnected hs₀ hw
    have hwK : w ∈ ((C₁.comp w₁).pull (coreInProof_63 ι₁ (A.proj j))).Ω := by
      show coreInProof_63 ι₁ (A.proj j) w ∈ connectedComponentIn C₁.Ω w₁
      rw [← hcomp]
      exact mem_connectedComponentIn hw
    have hlt := hj w₁ hw₁ w hwK
    refine absurd (mulBoundInProof_287 C U (A.proj j) γ g hC.2.2.2 (ncardBound_13 hL.fderivIdentity_2 C hC)
      hPullEqCover.2.2.2 hN _ (fun _ => rfl) fun x hx => ?_) (not_le.2 hlt)
    have hx' : x ∈ connectedComponentIn C₂.Ω w :=
      connectedComponentIn_mono _ (preimage_mono (connectedComponentIn_subset _ _)) hx
    exact ⟨connectedComponentIn_subset C₂.Ω w hx', fun i => hw0 i x hx'⟩
  · push Not at hallImpl
    have mvPolynomialInProof_1019 := volumeEqZero_9 hL.fderivIdentity_2 C₂ hC₂ hbase.isPreconnected ⟨s₀, hs₀⟩ G
      (fun i => (monicInProof_33 i).1) hallImpl
    have hsub : {s : Space 1 | MvPolynomial.eval s C.Δ ≠ 0} ⊆ C₂.p '' {x ∈ C₂.Ω | ∀ i, G i x = 0} := by
      intro s hs
      obtain ⟨y, hy, rfl⟩ :=
        oInclusion_2 hC.2.2.1 hC.2.1 hbase.isPreconnected hcoverAdm.2.nonempty hs
      obtain ⟨z, hz, hz0Impl⟩ := hcon (γ y) (hγ y).2.1 (hγ y).2.2
      have hzUImpl : A.proj j z ∈ U.Ω := hz.1
      have hPowEqPolynomial_2 : γ y = U.Ω.domRestrict U.p ⟨A.proj j z, hzUImpl⟩ := (hz.2 : U.p (A.proj j z) = γ y).symm
      exact ⟨⟨(⟨(y, ⟨A.proj j z, hzUImpl⟩), hPowEqPolynomial_2⟩, z), rfl⟩, ⟨hy, hz0Impl⟩, rfl⟩
    have hpos : 0 < volume {s : Space 1 | MvPolynomial.eval s C.Δ ≠ 0} :=
      (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const).measure_pos volume hbase.nonempty
    exact absurd (measure_mono_null hsub mvPolynomialInProof_1019) hpos.ne'

end Arithmetic.MilnorWood.Core

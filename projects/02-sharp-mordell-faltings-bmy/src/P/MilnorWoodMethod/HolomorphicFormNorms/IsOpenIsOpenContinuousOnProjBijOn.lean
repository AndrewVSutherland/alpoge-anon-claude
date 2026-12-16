import P.MilnorWoodMethod.HolomorphicFormNorms.MapMulAlgEquivEq
import P.MilnorWoodMethod.HolomorphicFormNorms.Forms

noncomputable section

namespace Arithmetic.MilnorWood.FormsL2Norm

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space detIdentity)
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space detIdentity)

namespace bijOnInProof_5

open Arithmetic.MilnorWood

section Splitting
variable {E B ι : Type*} [TopologicalSpace E] [TopologicalSpace B] {q : E → B} {O : Set B}
  {σ : ι → B → E}

structure IsOpenIsOpenContinuousOnProjBijOn (q : E → B) (O : Set B) (σ : ι → B → E) : Prop where
  isOpen : IsOpen O
  continuousOn_proj : ContinuousOn q (q ⁻¹' O)
  continuousOn : ∀ i, ContinuousOn (σ i) O
  isOpen_image : ∀ i, IsOpen (σ i '' O)
  bijOn : ∀ b ∈ O, BijOn (fun i => σ i b) univ (q ⁻¹' {b})

theorem IsOpenIsOpenContinuousOnProjBijOn.bIdentity_4 (h : IsOpenIsOpenContinuousOnProjBijOn q O σ) (i : ι) {b : B} (hb : b ∈ O) :
    q (σ i b) = b :=
  (h.bijOn b hb).mapsTo (mem_univ i)

theorem IsOpenIsOpenContinuousOnProjBijOn.memPreimageMemIUnionEq (h : IsOpenIsOpenContinuousOnProjBijOn q O σ) : q ⁻¹' O = ⋃ i, σ i '' O := by
  ext x
  simp only [mem_preimage, mem_iUnion, mem_image]
  constructor
  · intro hx
    obtain ⟨i, -, hi⟩ := (h.bijOn _ hx).surjOn (show x ∈ q ⁻¹' {q x} from rfl)
    exact ⟨i, q x, hx, hi⟩
  · rintro ⟨i, b, hb, rfl⟩
    rwa [h.bIdentity_4 i hb]

theorem IsOpenIsOpenContinuousOnProjBijOn.isOpenInProof_12 (h : IsOpenIsOpenContinuousOnProjBijOn q O σ) (i : ι) {O' : Set B}
    (hO' : IsOpen O') (hs : O' ⊆ O) : IsOpen (σ i '' O') := by
  have e : σ i '' O' = σ i '' O ∩ q ⁻¹' O' := by
    ext x
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨b, hs hb, rfl⟩, by rwa [mem_preimage, h.bIdentity_4 i (hs hb)]⟩
    · rintro ⟨⟨b, hb, rfl⟩, hx⟩
      exact ⟨b, by rwa [mem_preimage, h.bIdentity_4 i hb] at hx, rfl⟩
  rw [e]
  refine (h.continuousOn_proj.mono ?_).isOpen_inter_preimage (h.isOpen_image i) hO'
  rw [h.memPreimageMemIUnionEq]
  exact subset_iUnion (fun i => σ i '' O) i

theorem IsOpenIsOpenContinuousOnProjBijOn.isEvenlyCovered (h : IsOpenIsOpenContinuousOnProjBijOn q O σ) {b : B} (hb : b ∈ O) :
    IsEvenlyCovered q b (q ⁻¹' {b}) := by
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have hmem (z : O × ι) : σ z.2 z.1 ∈ q ⁻¹' O := by
    rw [mem_preimage, h.bIdentity_4 z.2 z.1.2]
    exact z.1.2
  let G : O × ι → q ⁻¹' O := fun z => ⟨σ z.2 z.1, hmem z⟩
  have hbij : Function.Bijective G := by
    constructor
    · rintro ⟨⟨c, hc⟩, i⟩ ⟨⟨c', hc'⟩, j⟩ e
      have e' : σ i c = σ j c' := congrArg Subtype.val e
      obtain rfl : c = c' := by rw [← h.bIdentity_4 i hc, e', h.bIdentity_4 j hc']
      rw [(h.bijOn c hc).injOn (mem_univ i) (mem_univ j) e']
    · rintro ⟨x, hx⟩
      obtain ⟨i, -, hi⟩ := (h.bijOn _ hx).surjOn (show x ∈ q ⁻¹' {q x} from rfl)
      exact ⟨(⟨q x, hx⟩, i), Subtype.ext hi⟩
  have hcont : Continuous G := by
    refine Continuous.subtype_mk (continuous_prod_of_discrete_right.mpr fun i => ?_) _
    exact continuousOn_iff_continuous_domRestrict.mp (h.continuousOn i)
  have hopen : IsOpenMap G := by
    refine isOpenMap_prod_of_discrete_right.mpr fun i V hV => ?_
    have e : (fun c : O => G (c, i)) '' V = Subtype.val ⁻¹' (σ i '' (Subtype.val '' V)) := by
      ext x
      simp only [mem_image, mem_preimage, exists_exists_and_eq_and, G, Subtype.ext_iff]
    rw [e]
    exact (h.isOpenInProof_12 i (h.isOpen.isOpenMap_subtype_val V hV)
      (Subtype.coe_image_subset O V)).preimage continuous_subtype_val
  let H : O × ι ≃ₜ q ⁻¹' O := (Equiv.ofBijective G hbij).toHomeomorphOfContinuousOpen hcont hopen
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := ι)
    ⟨inferInstance, O, hb, h.isOpen, ?_, H.symm, fun x => ?_⟩
  · rw [h.memPreimageMemIUnionEq]
    exact isOpen_iUnion h.isOpen_image
  · obtain ⟨z, rfl⟩ := H.surjective x
    rw [H.symm_apply_apply]
    exact (h.bIdentity_4 z.2 z.1.2).symm

end Splitting


theorem continuousDomRestrict {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hΔ : U.Δ ≠ 0)
    (mvPowerSeriesPderiv : ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0) (hp : ContinuousOn U.p U.Ω)
    (h : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → ∃ (ι : Type) (_ : Finite ι) (O : Set (Space n))
      (σ : ι → Space n → X), IsOpen O ∧ ξ ∈ O ∧ (∀ i, U.IsOpenDifferentiableOnCondition O (σ i)) ∧
        (∀ i, ∀ ζ ∈ O, ∀ᶠ x in 𝓝[U.Ω] (σ i ζ), σ i (U.p x) = x) ∧
        ∀ ζ ∈ O, BijOn (fun i => σ i ζ) univ (U.detLogIff ζ)) : U.MvPolynomialEvalCondition := by
  classical
  have hc : Continuous (U.Ω.domRestrict U.p) := continuousOn_iff_continuous_domRestrict.mp hp
  refine ⟨hΔ, mvPowerSeriesPderiv, fun ξ hξ => ?_, fun ξ => ?_⟩
  · obtain ⟨ι, -, O, σ, hO, hValuationIdentity_10, hs, hinv, hb⟩ := h ξ hξ
    let τ : ι → Space n → U.Ω := fun i ζ =>
      if hζ : ζ ∈ O then ⟨σ i ζ, ((hs i).2.2 ζ hζ).1⟩ else ⟨σ i ξ, ((hs i).2.2 ξ hValuationIdentity_10).1⟩
    have hτ (i : ι) {ζ : Space n} (hζ : ζ ∈ O) : (τ i ζ : X) = σ i ζ :=
      congrArg Subtype.val (dite_eq_left hζ)
    refine IsOpenIsOpenContinuousOnProjBijOn.isEvenlyCovered (σ := τ) ⟨hO, hc.continuousOn, fun i => ?_, fun i => ?_,
      fun ζ hζ => ⟨fun i _ => ?_, fun i _ k _ e => ?_, fun x hx => ?_⟩⟩ hValuationIdentity_10
    · exact IsInducing.subtypeVal.continuousOn_iff.mpr ((hs i).2.1.congr fun ζ hζ => hτ i hζ)
    · rw [isOpen_iff_mem_nhds]
      rintro _ ⟨ζ, hζ, rfl⟩
      have h₁ := hinv i ζ hζ
      rw [← hτ i hζ, nhdsWithin_eq_map_subtype_coe (τ i ζ).2, eventually_map] at h₁
      have h₂ : U.Ω.domRestrict U.p (τ i ζ) ∈ O := by
        change U.p (τ i ζ) ∈ O
        rwa [hτ i hζ, ((hs i).2.2 ζ hζ).2]
      filter_upwards [h₁, hc.continuousAt.preimage_mem_nhds (hO.mem_nhds h₂)] with x e hx
      exact ⟨U.p x, hx, Subtype.ext ((hτ i hx).trans e)⟩
    · change U.p (τ i ζ) = ζ
      rw [hτ i hζ, ((hs i).2.2 ζ hζ).2]
    · exact (hb ζ hζ).injOn (mem_univ i) (mem_univ k)
        ((hτ i hζ).symm.trans ((congrArg Subtype.val e).trans (hτ k hζ)))
    · obtain ⟨i, -, hi⟩ := (hb ζ hζ).surjOn (show x.1 ∈ U.detLogIff ζ from ⟨x.2, hx⟩)
      exact ⟨i, mem_univ i, Subtype.ext ((hτ i hζ).trans hi)⟩
  · by_cases hξ : MvPolynomial.eval ξ U.Δ = 0
    · refine (finite_empty).subset fun x hx => mvPowerSeriesPderiv x hx.1 ?_
      rwa [(hx.2 : U.p x = ξ)]
    · obtain ⟨ι, _, O, σ, -, hValuationIdentity_10, -, -, hb⟩ := h ξ hξ
      rw [← (hb ξ hValuationIdentity_10).image_eq]
      exact finite_univ.image _

theorem mvPolynomialIdentity_23 {σ τ : Type} (v : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval v (MvPolynomial.aeval f P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval v (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]

theorem ballSubsetMvPolynomial {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (v : Space n)
    (hvImpl : MvPolynomial.eval v P ≠ 0) : ∃ r > 0, ball v r ⊆ {w | MvPolynomial.eval w P ≠ 0} :=
  Metric.isOpen_iff.mp (isOpen_ne_fun (MvPolynomial.continuous_eval P) continuous_const) v hvImpl

theorem subsingletonElimGt_4 {X : Type} (f : X → Space 1) (x : X) : f x = fun _ => f x 0 := by
  funext i
  rw [Subsingleton.elim i 0]

variable {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y] {C : SpaceMvPolynomialIsCoveringMapOnData B 1} {T : SpaceMvPolynomialIsCoveringMapOnData Y 2}
  {q : Y → B}

theorem finCasesEq_6 (hS : ContinuousOnCondition C T q) {y : Y} (hy : y ∈ T.Ω) : T.p y = ![C.p (q y) 0, T.p y 1] := by
  funext i
  fin_cases i
  · exact (hS.2.2.2.1 y hy).2
  · rfl

theorem mvPolynomialIdentity_360 (x : B) (ζ : Space 1) :
    MvPolynomial.eval ζ (mvPolynomialAeval_12 C T q x).Δ = MvPolynomial.eval ![C.p x 0, ζ 0] T.Δ := by
  simp only [mvPolynomialAeval_12]
  rw [mvPolynomialIdentity_23]
  refine congrArg (fun w => MvPolynomial.eval w _) (funext fun i => ?_)
  fin_cases i <;> simp

theorem mvPolynomialIdentity_426 (F : SpaceMvPolynomialIsCoveringMapOnData Y 1) (N : ℕ) (ζ : Space N) :
    MvPolynomial.eval ζ (existsSubalgebraAlgebraicIndependent F N).Δ = ∏ j, MvPolynomial.eval (fun _ => ζ j) F.Δ := by
  simp only [existsSubalgebraAlgebraicIndependent, MvPolynomial.eval_prod, MvPolynomial.eval_rename]
  rfl

theorem mvPolynomialIdentity_482 (N : ℕ) (ξ : Space (N + 1)) :
    MvPolynomial.eval ξ (consMvPolynomial_2 C T q N).Δ = MvPolynomial.eval (fun _ => ξ 0) C.Δ *
      ∏ j : Fin N, MvPolynomial.eval ![ξ 0, ξ j.succ] T.Δ := by
  simp only [consMvPolynomial_2, map_mul, MvPolynomial.eval_prod, MvPolynomial.eval_rename]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  refine congrArg (fun w => MvPolynomial.eval w _) (funext fun i => ?_)
  fin_cases i <;> rfl

theorem mvPolynomialIdentity_41 {X : Type} {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (c : ℂ) (v : Space n) :
    MvPolynomial.eval v (U.slice (Pi.single 0 c)).Δ = MvPolynomial.eval (Fin.cons c v) U.Δ := by
  simp only [SpaceMvPolynomialIsCoveringMapOnData.slice]
  rw [mvPolynomialIdentity_23]
  refine congrArg (fun w => MvPolynomial.eval w _) (funext fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp [Fin.succ_ne_zero]


theorem topBoxCondition (l : ModelCondition) (hS : ContinuousOnCondition C T q) {SubgroupConditionCondition : Set (Space 1)}
    {addMonoidEndInProof_11 : Fin C.asIdealEqP → Space 1 → B} (bijOnInProof_6 : ∀ a, C.IsOpenDifferentiableOnCondition SubgroupConditionCondition (addMonoidEndInProof_11 a))
    (hBijOnGt : ∀ η ∈ SubgroupConditionCondition, BijOn (fun a => addMonoidEndInProof_11 a η) univ (C.detLogIff η)) {submoduleDep_5 : Set (Space 2)}
    {τ : Space 2 → Y} (hτ : T.IsOpenDifferentiableOnCondition submoduleDep_5 τ) {w : Space 2} (hw : w ∈ submoduleDep_5)
    (hw0 : (fun _ => w 0) ∈ SubgroupConditionCondition) : ∃ a, ∀ᶠ v in 𝓝 w, q (τ v) = addMonoidEndInProof_11 a (fun _ => v 0) := by
  obtain ⟨-, -, -, indepInProof_40, -⟩ := l.fderivIdentity_2 1 B C hS.1
  have hy := hτ.2.2 w hw
  have hqyImpl : q (τ w) ∈ C.detLogIff (fun _ => w 0) := by
    refine ⟨(hS.2.2.2.1 _ hy.1).1, ?_⟩
    rw [mem_preimage, mem_singleton_iff, subsingletonElimGt_4 C.p (q (τ w)), ← (hS.2.2.2.1 _ hy.1).2, hy.2]
  obtain ⟨a, -, ha⟩ := (hBijOnGt _ hw0).surjOn hqyImpl
  refine ⟨a, ?_⟩
  have h1 := indepInProof_40 SubgroupConditionCondition (addMonoidEndInProof_11 a) (bijOnInProof_6 a) _ hw0
  have ha' : addMonoidEndInProof_11 a (fun _ => w 0) = q (τ w) := ha
  rw [ha'] at h1
  have hOT : submoduleDep_5 ∈ 𝓝 w := hτ.1.mem_nhds hw
  have hCardLeG : Tendsto τ (𝓝 w) (𝓝[T.Ω] (τ w)) :=
    tendsto_nhdsWithin_iff.2 ⟨hτ.2.1.continuousAt hOT, Filter.mem_of_superset hOT
      fun v hvImpl => (hτ.2.2 v hvImpl).1⟩
  have hqc : Tendsto (fun v => q (τ v)) (𝓝 w) (𝓝[C.Ω] (q (τ w))) :=
    tendsto_nhdsWithin_iff.2 ⟨((hS.2.2.1 _ hy.1).tendsto).comp hCardLeG, Filter.mem_of_superset hOT
      fun v hvImpl => (hS.2.2.2.1 _ (hτ.2.2 v hvImpl).1).1⟩
  filter_upwards [hqc.eventually h1, hOT] with v hvImpl elimInrSubfield
  rw [subsingletonElimGt_4 C.p (q (τ v)), ← (hS.2.2.2.1 _ (hτ.2.2 v elimInrSubfield).1).2, (hτ.2.2 v elimInrSubfield).2] at hvImpl
  exact hvImpl.symm

theorem continuousGt_30 (N : ℕ) : Continuous fun ζ : Space (N + 1) => (fun _ : Fin 1 => ζ 0) :=
  continuous_pi fun _ => continuous_apply 0

theorem continuousGtSucc {N : ℕ} (j : Fin N) : Continuous fun ζ : Space (N + 1) => ![ζ 0, ζ j.succ] := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_apply j.succ

theorem injectiveSucc {N : ℕ} (j : Fin N) : Function.Injective ![(0 : Fin (N + 1)), j.succ] := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all
  exact absurd h.symm (Fin.succ_ne_zero j)


theorem fderivIdentityMulNeZero (l : ModelCondition) (hS : ContinuousOnCondition C T q) (N : ℕ) :
    (consMvPolynomial_2 C T q N).MvPolynomialEvalCondition := by
  classical
  obtain ⟨hAddIdentity_11, -, hCs, indepInProof_40, -⟩ := l.fderivIdentity_2 1 B C hS.1
  obtain ⟨hPowEqPolynomial, -, hTs, hTi, -⟩ := l.fderivIdentity_2 2 Y T hS.2.1
  refine continuousDomRestrict ?_ (fun z hz => ?_) ?_ (fun ξ hξ => ?_)
  · simp only [consMvPolynomial_2]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    · exact fun h => hS.1.1 (MvPolynomial.rename_injective _
        (Function.injective_of_subsingleton _) (by rw [h, map_zero]))
    · exact fun h => hS.2.1.1 (MvPolynomial.rename_injective _ (injectiveSucc j)
        (by rw [h, map_zero]))
  · rw [mvPolynomialIdentity_482]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    · have h := hS.1.2.1 _ hz.1
      rwa [subsingletonElimGt_4 C.p z.1] at h
    · have h := hS.2.1.2.1 _ (hz.2 j).1
      rw [finCasesEq_6 hS (hz.2 j).1, (hz.2 j).2] at h
      exact h
  · refine continuousOn_pi.2 fun i => ?_
    induction i using Fin.cases with
    | zero =>
      show ContinuousOn (fun z : B × (Fin N → Y) => C.p z.1 0) (consMvPolynomial_2 C T q N).Ω
      exact (continuous_apply 0).comp_continuousOn
        (hAddIdentity_11.comp continuous_fst.continuousOn fun z hz => hz.1)
    | succ j =>
      show ContinuousOn (fun z : B × (Fin N → Y) => T.p (z.2 j) 1) (consMvPolynomial_2 C T q N).Ω
      exact (continuous_apply 1).comp_continuousOn
        (hPowEqPolynomial.comp ((continuous_apply j).comp continuous_snd).continuousOn fun z hz => (hz.2 j).1)
  rw [mvPolynomialIdentity_482] at hξ
  have hClosureEqBy_2 : MvPolynomial.eval (fun _ => ξ 0) C.Δ ≠ 0 := left_ne_zero_of_mul hξ
  have hMvPolynomialDistinct_4 (j : Fin N) : MvPolynomial.eval ![ξ 0, ξ j.succ] T.Δ ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hξ) j (Finset.mem_univ j)
  obtain ⟨matrixZModIdentity, hFinrankEqIsIntegralClosure, hToNatEqCastNatCast⟩ := ballSubsetMvPolynomial C.Δ _ hClosureEqBy_2
  obtain ⟨addMonoidEndInProof_11, bijOnInProof_6, hBijOnGt⟩ := hCs _ isOpen_ball (convex_ball _ _) hToNatEqCastNatCast
  choose hAdjoinEqTop_2 realInProof_70 bijOnInProof_8 using fun j => ballSubsetMvPolynomial T.Δ _ (hMvPolynomialDistinct_4 j)
  choose isOpenBallConvexBall cardInProof_130 hbT using fun j => hTs _ isOpen_ball (convex_ball _ _) (bijOnInProof_8 j)
  choose A hA using fun j k => topBoxCondition l hS bijOnInProof_6 hBijOnGt (cardInProof_130 j k) (mem_ball_self (realInProof_70 j))
    (by simp only [Matrix.cons_val_zero]; exact mem_ball_self hFinrankEqIsIntegralClosure)
  have logHeightLeFinrank : ∀ᶠ ζ in 𝓝 ξ, (fun _ : Fin 1 => ζ 0) ∈ ball (fun _ : Fin 1 => ξ 0) matrixZModIdentity ∧
      ∀ j, ![ζ 0, ζ j.succ] ∈ ball ![ξ 0, ξ j.succ] (hAdjoinEqTop_2 j) ∧
        ∀ k, q (isOpenBallConvexBall j k ![ζ 0, ζ j.succ]) = addMonoidEndInProof_11 (A j k) (fun _ => ζ 0) := by
    have h0 : ∀ᶠ ζ in 𝓝 ξ, (fun _ : Fin 1 => ζ 0) ∈ ball (fun _ : Fin 1 => ξ 0) matrixZModIdentity :=
      (continuousGt_30 N).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hFinrankEqIsIntegralClosure))
    have hj : ∀ j, ∀ᶠ ζ in 𝓝 ξ, ![ζ 0, ζ j.succ] ∈ ball ![ξ 0, ξ j.succ] (hAdjoinEqTop_2 j) := fun j =>
      (continuousGtSucc j).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (realInProof_70 j)))
    have hk : ∀ j k, ∀ᶠ ζ in 𝓝 ξ, q (isOpenBallConvexBall j k ![ζ 0, ζ j.succ]) = addMonoidEndInProof_11 (A j k) (fun _ => ζ 0) :=
      fun j k => by
        have h := ((continuousGtSucc j).tendsto ξ).eventually (hA j k)
        simp only [Matrix.cons_val_zero] at h
        exact h
    exact h0.and (eventually_all.2 fun j => (hj j).and (eventually_all.2 (hk j)))
  obtain ⟨O, hOsub, hO, hValuationIdentity_10⟩ := _root_.mem_nhds_iff.mp logHeightLeFinrank
  let σ : {x : Fin C.asIdealEqP × (Fin N → Fin T.asIdealEqP) // ∀ j, A j (x.2 j) = x.1} →
      Space (N + 1) → B × (Fin N → Y) := fun i ζ =>
    (addMonoidEndInProof_11 i.1.1 (fun _ => ζ 0), fun j => isOpenBallConvexBall j (i.1.2 j) ![ζ 0, ζ j.succ])
  have circleMapInProof_4 : ∀ i, (consMvPolynomial_2 C T q N).IsOpenDifferentiableOnCondition O (σ i) := by
    intro i
    refine ⟨hO, ?_, fun ζ hζ => ?_⟩
    · exact ((bijOnInProof_6 i.1.1).2.1.comp (continuousGt_30 N).continuousOn fun ζ hζ => (hOsub hζ).1).prodMk
        (continuousOn_pi.2 fun j => (cardInProof_130 j (i.1.2 j)).2.1.comp (continuousGtSucc j).continuousOn
          fun ζ hζ => ((hOsub hζ).2 j).1)
    · obtain ⟨h0, hj⟩ := hOsub hζ
      refine ⟨⟨((bijOnInProof_6 _).2.2 _ h0).1, fun j => ⟨((cardInProof_130 j _).2.2 _ (hj j).1).1, ?_⟩⟩, ?_⟩
      · change q (isOpenBallConvexBall j (i.1.2 j) ![ζ 0, ζ j.succ]) = addMonoidEndInProof_11 i.1.1 (fun _ => ζ 0)
        rw [(hj j).2 (i.1.2 j), i.2 j]
      · have hC0Impl : C.p (addMonoidEndInProof_11 i.1.1 (fun _ => ζ 0)) = fun _ => ζ 0 := ((bijOnInProof_6 _).2.2 _ h0).2
        have hTj : ∀ j, T.p (isOpenBallConvexBall j (i.1.2 j) ![ζ 0, ζ j.succ]) = ![ζ 0, ζ j.succ] :=
          fun j => ((cardInProof_130 j _).2.2 _ (hj j).1).2
        change Fin.cons (C.p (addMonoidEndInProof_11 i.1.1 (fun _ => ζ 0)) 0)
          (fun j => T.p (isOpenBallConvexBall j (i.1.2 j) ![ζ 0, ζ j.succ]) 1) = ζ
        simp only [hC0Impl, hTj]
        exact Fin.cons_self_tail ζ
  refine ⟨_, inferInstance, O, σ, hO, hValuationIdentity_10, circleMapInProof_4, fun i ζ hζ => ?_, fun ζ hζ => ?_⟩
  · obtain ⟨h0, hj⟩ := hOsub hζ
    have e1 := indepInProof_40 _ _ (bijOnInProof_6 i.1.1) _ h0
    have e2 := fun j => hTi _ _ (cardInProof_130 j (i.1.2 j)) _ (hj j).1
    have t1 : Tendsto Prod.fst (𝓝[(consMvPolynomial_2 C T q N).Ω] (σ i ζ)) (𝓝[C.Ω] (σ i ζ).1) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun z hz => hz.1⟩
    have t2 (j : Fin N) : Tendsto (fun z : B × (Fin N → Y) => z.2 j)
        (𝓝[(consMvPolynomial_2 C T q N).Ω] (σ i ζ)) (𝓝[T.Ω] ((σ i ζ).2 j)) :=
      tendsto_nhdsWithin_iff.2 ⟨(((continuous_apply j).comp continuous_snd).tendsto _).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun z hz => (hz.2 j).1⟩
    filter_upwards [t1.eventually e1, eventually_all.2 fun j => (t2 j).eventually (e2 j),
      eventually_mem_nhdsWithin] with z h1 h2 hz
    have hz0Impl : (fun _ : Fin 1 => (consMvPolynomial_2 C T q N).p z 0) = C.p z.1 := (subsingletonElimGt_4 C.p z.1).symm
    have hzjImpl (j : Fin N) : ![(consMvPolynomial_2 C T q N).p z 0, (consMvPolynomial_2 C T q N).p z j.succ] =
        T.p (z.2 j) := by
      rw [finCasesEq_6 hS (hz.2 j).1, (hz.2 j).2]
      rfl
    refine Prod.ext ?_ (funext fun j => ?_)
    · change addMonoidEndInProof_11 i.1.1 (fun _ => (consMvPolynomial_2 C T q N).p z 0) = z.1
      rw [hz0Impl]
      exact h1
    · change isOpenBallConvexBall j (i.1.2 j) ![(consMvPolynomial_2 C T q N).p z 0, (consMvPolynomial_2 C T q N).p z j.succ] = z.2 j
      rw [hzjImpl j]
      exact h2 j
  · obtain ⟨h0, hj⟩ := hOsub hζ
    refine ⟨fun i _ => ((circleMapInProof_4 i).2.2 ζ hζ), fun i _ i' _ e => ?_, fun z hz => ?_⟩
    · have singleIdentity : i.1.1 = i'.1.1 :=
        (hBijOnGt _ h0).injOn (mem_univ _) (mem_univ _) (congrArg Prod.fst e)
      have algebraMapIdentity_6 : ∀ j, i.1.2 j = i'.1.2 j := fun j =>
        (hbT j _ (hj j).1).injOn (mem_univ _) (mem_univ _) (congrFun (congrArg Prod.snd e) j)
      exact Subtype.ext (Prod.ext singleIdentity (funext algebraMapIdentity_6))
    · have hPowEqPolynomial_2 : (consMvPolynomial_2 C T q N).p z = ζ := hz.2
      have hp0 : C.p z.1 = fun _ => ζ 0 := by
        rw [subsingletonElimGt_4 C.p z.1, ← hPowEqPolynomial_2]
        rfl
      have hpj : ∀ j, T.p (z.2 j) = ![ζ 0, ζ j.succ] := fun j => by
        rw [finCasesEq_6 hS (hz.1.2 j).1, (hz.1.2 j).2, ← hPowEqPolynomial_2]
        rfl
      obtain ⟨a, -, ha⟩ := (hBijOnGt _ h0).surjOn ⟨hz.1.1, hp0⟩
      choose k _ hk using fun j => (hbT j _ (hj j).1).surjOn ⟨(hz.1.2 j).1, hpj j⟩
      have hcomp : ∀ j, A j (k j) = a := fun j => (hBijOnGt _ h0).injOn (mem_univ _) (mem_univ _)
        (((hj j).2 (k j)).symm.trans ((congrArg q (hk j)).trans ((hz.1.2 j).2.trans ha.symm)))
      exact ⟨⟨(a, k), hcomp⟩, mem_univ _, Prod.ext ha (funext hk)⟩


theorem fderivIdentity_65 (l : ModelCondition) (hS : ContinuousOnCondition C T q) {x : B} (hx : x ∈ C.Ω) :
    (mvPolynomialAeval_12 C T q x).MvPolynomialEvalCondition := by
  classical
  obtain ⟨-, -, hCs, -, -⟩ := l.fderivIdentity_2 1 B C hS.1
  obtain ⟨hPowEqPolynomial, -, hTs, hTi, -⟩ := l.fderivIdentity_2 2 Y T hS.2.1
  have hcx : C.p x = fun _ => C.p x 0 := subsingletonElimGt_4 C.p x
  refine continuousDomRestrict (hS.2.2.2.2 x hx) (fun y hy => ?_) ?_ (fun η hη => ?_)
  · rw [mvPolynomialIdentity_360]
    have h := hS.2.1.2.1 y hy.1
    rw [finCasesEq_6 hS hy.1, hy.2] at h
    exact h
  · exact continuousOn_pi.2 fun _ =>
      (continuous_apply 1).comp_continuousOn (hPowEqPolynomial.mono fun y hy => hy.1)
  · rw [mvPolynomialIdentity_360] at hη
    obtain ⟨matrixZModIdentity, hFinrankEqIsIntegralClosure, hToNatEqCastNatCast⟩ := ballSubsetMvPolynomial C.Δ (fun _ => C.p x 0)
      (by rw [← hcx]; exact hS.1.2.1 x hx)
    obtain ⟨addMonoidEndInProof_11, bijOnInProof_6, hBijOnGt⟩ := hCs _ isOpen_ball (convex_ball _ _) hToNatEqCastNatCast
    obtain ⟨hAdjoinEqTop_2, realInProof_70, bijOnInProof_8⟩ := ballSubsetMvPolynomial T.Δ ![C.p x 0, η 0] hη
    obtain ⟨isOpenBallConvexBall, cardInProof_130, hbT⟩ := hTs _ isOpen_ball (convex_ball _ _) bijOnInProof_8
    have hc0 : (fun _ : Fin 1 => C.p x 0) ∈ ball (fun _ : Fin 1 => C.p x 0) matrixZModIdentity := mem_ball_self hFinrankEqIsIntegralClosure
    obtain ⟨a0, -, ha0⟩ := (hBijOnGt _ hc0).surjOn (show x ∈ C.detLogIff (fun _ => C.p x 0) from ⟨hx, hcx⟩)
    choose A hA using fun k =>
      topBoxCondition l hS bijOnInProof_6 hBijOnGt (cardInProof_130 k) (mem_ball_self realInProof_70) (by simpa using hc0)
    have hρ : Continuous fun ζ : Space 1 => ![C.p x 0, ζ 0] := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · exact continuous_apply 0
    have logHeightLeFinrank : ∀ᶠ ζ in 𝓝 η, ![C.p x 0, ζ 0] ∈ ball ![C.p x 0, η 0] hAdjoinEqTop_2 ∧
        ∀ k, q (isOpenBallConvexBall k ![C.p x 0, ζ 0]) = addMonoidEndInProof_11 (A k) (fun _ => C.p x 0) := by
      have h1 : ∀ᶠ ζ in 𝓝 η, ![C.p x 0, ζ 0] ∈ ball ![C.p x 0, η 0] hAdjoinEqTop_2 :=
        hρ.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self realInProof_70))
      refine h1.and (eventually_all.2 fun k => ?_)
      simpa using (hρ.tendsto η).eventually (hA k)
    obtain ⟨O, hOsub, hO, valuationSubringAlgebraicClosure⟩ := _root_.mem_nhds_iff.mp logHeightLeFinrank
    have circleMapInProof_4 : ∀ k : {k : Fin T.asIdealEqP // A k = a0},
        (mvPolynomialAeval_12 C T q x).IsOpenDifferentiableOnCondition O (fun ζ => isOpenBallConvexBall k.1 ![C.p x 0, ζ 0]) := by
      intro k
      refine ⟨hO, (cardInProof_130 k.1).2.1.comp hρ.continuousOn fun ζ hζ => (hOsub hζ).1, fun ζ hζ => ?_⟩
      have hm := (cardInProof_130 k.1).2.2 _ (hOsub hζ).1
      refine ⟨⟨hm.1, ?_⟩, ?_⟩
      · rw [(hOsub hζ).2 k.1, k.2]
        exact ha0
      · funext i
        rw [Subsingleton.elim i 0]
        show T.p (isOpenBallConvexBall k.1 ![C.p x 0, ζ 0]) 1 = ζ 0
        rw [hm.2]
        rfl
    refine ⟨{k : Fin T.asIdealEqP // A k = a0}, inferInstance, O, fun k ζ => isOpenBallConvexBall k.1 ![C.p x 0, ζ 0], hO,
      valuationSubringAlgebraicClosure, circleMapInProof_4, fun k ζ hζ => ?_, fun ζ hζ => ?_⟩
    · have e := hTi _ _ (cardInProof_130 k.1) _ (hOsub hζ).1
      filter_upwards [nhdsWithin_mono _ (fun y hy => hy.1) e, eventually_mem_nhdsWithin]
        with y h1 hy
      have hpy : T.p y = ![C.p x 0, T.p y 1] := by
        have h := finCasesEq_6 hS hy.1
        rwa [hy.2] at h
      show isOpenBallConvexBall k.1 ![C.p x 0, T.p y 1] = y
      rw [← hpy]
      exact h1
    · refine ⟨fun k _ => ⟨((circleMapInProof_4 k).2.2 ζ hζ).1, ((circleMapInProof_4 k).2.2 ζ hζ).2⟩,
        fun k _ k' _ e => Subtype.ext ((hbT _ (hOsub hζ).1).injOn (mem_univ _) (mem_univ _) e),
        fun y hy => ?_⟩
      have hp : (mvPolynomialAeval_12 C T q x).p y = ζ := hy.2
      have hyp : T.p y = ![C.p x 0, ζ 0] := by
        rw [finCasesEq_6 hS hy.1.1, hy.1.2, ← hp]
        rfl
      obtain ⟨k, -, hk⟩ := (hbT _ (hOsub hζ).1).surjOn ⟨hy.1.1, hyp⟩
      have hkA : A k = a0 := (hBijOnGt _ hc0).injOn (mem_univ _) (mem_univ _)
        (((hOsub hζ).2 k).symm.trans ((congrArg q hk).trans (hy.1.2.trans ha0.symm)))
      exact ⟨⟨k, hkA⟩, mem_univ _, hk⟩

theorem fderivIdentityProdNeZeroIff (l : ModelCondition) {F : SpaceMvPolynomialIsCoveringMapOnData Y 1} (hF : F.MvPolynomialEvalCondition) (N : ℕ) :
    (existsSubalgebraAlgebraicIndependent F N).MvPolynomialEvalCondition := by
  classical
  obtain ⟨hFNotMemP, -, hFs, hFi, -⟩ := l.fderivIdentity_2 1 Y F hF
  refine continuousDomRestrict ?_ (fun y hy => ?_) ?_ (fun ζ hζ => ?_)
  · simp only [existsSubalgebraAlgebraicIndependent]
    exact Finset.prod_ne_zero_iff.mpr fun j _ h => hF.1 (MvPolynomial.rename_injective _
      (Function.injective_of_subsingleton _) (by rw [h, map_zero]))
  · rw [mvPolynomialIdentity_426]
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    have h := hF.2.1 _ (hy j)
    rw [subsingletonElimGt_4 F.p (y j)] at h
    exact h
  · exact continuousOn_pi.2 fun j => (continuous_apply 0).comp_continuousOn
      (hFNotMemP.comp (continuous_apply j).continuousOn fun y hy => hy j)
  · rw [mvPolynomialIdentity_426] at hζ
    have hValuationIdentity_63 : ∀ j, MvPolynomial.eval (fun _ => ζ j) F.Δ ≠ 0 := fun j =>
      Finset.prod_ne_zero_iff.mp hζ j (Finset.mem_univ j)
    choose r hr hr' using fun j => ballSubsetMvPolynomial F.Δ _ (hValuationIdentity_63 j)
    choose hAlgebraicEquiv hIntermediateFieldIdentity_2 hbF using fun j => hFs _ isOpen_ball (convex_ball _ _) (hr' j)
    have hcj : ∀ j : Fin N, Continuous fun ζ' : Space N => (fun _ : Fin 1 => ζ' j) := fun j =>
      continuous_pi fun _ => continuous_apply j
    have logHeightLeFinrank : ∀ᶠ ζ' in 𝓝 ζ, ∀ j, (fun _ : Fin 1 => ζ' j) ∈ ball (fun _ : Fin 1 => ζ j) (r j) :=
      eventually_all.2 fun j =>
        (hcj j).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (hr j)))
    obtain ⟨O, hOsub, hO, hPointwiseSubmoduleEqHmaps⟩ := _root_.mem_nhds_iff.mp logHeightLeFinrank
    have circleMapInProof_4 : ∀ k : Fin N → Fin F.asIdealEqP,
        (existsSubalgebraAlgebraicIndependent F N).IsOpenDifferentiableOnCondition O (fun ζ' j => hAlgebraicEquiv j (k j) (fun _ => ζ' j)) := by
      intro k
      refine ⟨hO, continuousOn_pi.2 fun j => (hIntermediateFieldIdentity_2 j (k j)).2.1.comp (hcj j).continuousOn
        fun ζ' h => hOsub h j, fun ζ' h => ⟨fun j => ((hIntermediateFieldIdentity_2 j (k j)).2.2 _ (hOsub h j)).1,
        funext fun j => ?_⟩⟩
      show F.p (hAlgebraicEquiv j (k j) (fun _ => ζ' j)) 0 = ζ' j
      rw [((hIntermediateFieldIdentity_2 j (k j)).2.2 _ (hOsub h j)).2]
    refine ⟨Fin N → Fin F.asIdealEqP, inferInstance, O, fun k ζ' j => hAlgebraicEquiv j (k j) (fun _ => ζ' j), hO,
      hPointwiseSubmoduleEqHmaps, circleMapInProof_4, fun k ζ' h => ?_, fun ζ' h => ?_⟩
    · have e : ∀ j, ∀ᶠ y in 𝓝[(existsSubalgebraAlgebraicIndependent F N).Ω] (fun j => hAlgebraicEquiv j (k j) (fun _ => ζ' j)),
          hAlgebraicEquiv j (k j) (F.p (y j)) = y j := by
        intro j
        have t : Tendsto (fun y : Fin N → Y => y j)
            (𝓝[(existsSubalgebraAlgebraicIndependent F N).Ω] (fun j => hAlgebraicEquiv j (k j) (fun _ => ζ' j)))
            (𝓝[F.Ω] (hAlgebraicEquiv j (k j) (fun _ => ζ' j))) :=
          tendsto_nhdsWithin_iff.2 ⟨((continuous_apply j).tendsto _).mono_left nhdsWithin_le_nhds,
            eventually_mem_nhdsWithin.mono fun y hy => hy j⟩
        exact t.eventually (hFi _ _ (hIntermediateFieldIdentity_2 j (k j)) _ (hOsub h j))
      filter_upwards [eventually_all.2 e] with y hy
      funext j
      show hAlgebraicEquiv j (k j) (fun _ => F.p (y j) 0) = y j
      rw [← subsingletonElimGt_4 F.p (y j)]
      exact hy j
    · refine ⟨fun k _ => (circleMapInProof_4 k).2.2 ζ' h, fun k _ k' _ e => funext fun j =>
        (hbF j _ (hOsub h j)).injOn (mem_univ _) (mem_univ _) (congrFun e j), fun y hy => ?_⟩
      have hp : (existsSubalgebraAlgebraicIndependent F N).p y = ζ' := hy.2
      have hyjImpl : ∀ j, y j ∈ F.detLogIff (fun _ => ζ' j) := fun j => by
        refine ⟨hy.1 j, ?_⟩
        show F.p (y j) = fun _ => ζ' j
        rw [subsingletonElimGt_4 F.p (y j), ← hp]
        rfl
      choose k _ hk using fun j => (hbF j _ (hOsub h j)).surjOn (hyjImpl j)
      exact ⟨k, mem_univ _, funext hk⟩


theorem measurableGtSum_3 (l : ModelCondition) {n : ℕ} {X : Type} [TopologicalSpace X] {U : SpaceMvPolynomialIsCoveringMapOnData X n}
    (hU : U.MvPolynomialEvalCondition) {G : X → ℝ≥0∞} (hG : ContinuousOn G U.Ω) :
    Measurable fun ξ => ∑' x : U.detLogIff ξ, G x := by
  let : MeasurableSpace U.Ω := borel U.Ω
  have : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, h⟩ := (l.mass n X U hU).1.2.2.2
  exact (h G (continuousOn_iff_continuous_domRestrict.mp hG).measurable).1

theorem consIff {N : ℕ} (t : ℂ) (ζ : Space N) (z : B × (Fin N → Y)) :
    z ∈ (consMvPolynomial_2 C T q N).detLogIff (Fin.cons t ζ) ↔
      z.1 ∈ C.detLogIff (fun _ => t) ∧ z.2 ∈ (existsSubalgebraAlgebraicIndependent (mvPolynomialAeval_12 C T q z.1) N).detLogIff ζ := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h3Impl : Fin.cons (C.p z.1 0) (fun j => T.p (z.2 j) 1) = (Fin.cons t ζ : Space (N + 1)) := h3
    rw [Fin.cons_inj] at h3Impl
    exact ⟨⟨h1, show C.p z.1 = fun _ => t by rw [subsingletonElimGt_4 C.p z.1, h3Impl.1]⟩, fun j => h2 j, h3Impl.2⟩
  · rintro ⟨⟨h1, h3⟩, h2, h4⟩
    refine ⟨⟨h1, fun j => h2 j⟩, ?_⟩
    show Fin.cons (C.p z.1 0) (fun j => T.p (z.2 j) 1) = (Fin.cons t ζ : Space (N + 1))
    rw [Fin.cons_inj]
    exact ⟨congrFun h3 0, h4⟩

theorem consEqSum {N : ℕ} (t : ℂ) (ζ : Space N) (G : B × (Fin N → Y) → ℝ≥0∞) :
    ∑' z : (consMvPolynomial_2 C T q N).detLogIff (Fin.cons t ζ), G z =
      ∑' x : C.detLogIff (fun _ => t), ∑' y : (existsSubalgebraAlgebraicIndependent (mvPolynomialAeval_12 C T q x) N).detLogIff ζ, G (x, y) := by
  let e : (consMvPolynomial_2 C T q N).detLogIff (Fin.cons t ζ) ≃
      Σ x : C.detLogIff (fun _ => t), (existsSubalgebraAlgebraicIndependent (mvPolynomialAeval_12 C T q x) N).detLogIff ζ :=
    { toFun := fun z => ⟨⟨z.1.1, ((consIff t ζ z.1).1 z.2).1⟩,
        ⟨z.1.2, ((consIff t ζ z.1).1 z.2).2⟩⟩
      invFun := fun w => ⟨(w.1.1, w.2.1), (consIff t ζ _).2 ⟨w.1.2, w.2.2⟩⟩
      left_inv := fun z => rfl
      right_inv := fun w => rfl }
  exact (e.symm.tsum_eq (fun z => G z)).symm.trans (ENNReal.tsum_sigma'
    (fun w : Σ x : C.detLogIff (fun _ => t), (existsSubalgebraAlgebraicIndependent (mvPolynomialAeval_12 C T q x) N).detLogIff ζ => G (w.1.1, w.2.1)))

theorem consEqSum_2 (l : ModelCondition) (hS : ContinuousOnCondition C T q) {N : ℕ}
    {G : B × (Fin N → Y) → ℝ≥0∞} (hG : ContinuousOn G (consMvPolynomial_2 C T q N).Ω) (t : ℂ) :
    ∫⁻ ζ, ∑' z : (consMvPolynomial_2 C T q N).detLogIff (Fin.cons t ζ), G z =
      ∑' x : C.detLogIff (fun _ => t), (existsSubalgebraAlgebraicIndependent (mvPolynomialAeval_12 C T q x) N).eNNRealLeMetric fun y => G (x, y) := by
  have : Countable (C.detLogIff fun _ => t) := (hS.1.2.2.2 _).countable.to_subtype
  have hm : ∀ x : C.detLogIff (fun _ => t),
      AEMeasurable (fun ζ => ∑' y : (existsSubalgebraAlgebraicIndependent (mvPolynomialAeval_12 C T q x) N).detLogIff ζ, G (x, y)) := fun x =>
    (measurableGtSum_3 l (fderivIdentityProdNeZeroIff l (fderivIdentity_65 l hS x.2.1) N)
      (hG.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy => ⟨x.2.1, fun j => hy j⟩)).aemeasurable
  calc ∫⁻ ζ, ∑' z : (consMvPolynomial_2 C T q N).detLogIff (Fin.cons t ζ), G z
      = ∫⁻ ζ, ∑' x : C.detLogIff (fun _ => t),
          ∑' y : (existsSubalgebraAlgebraicIndependent (mvPolynomialAeval_12 C T q x) N).detLogIff ζ, G (x, y) :=
        lintegral_congr fun ζ => consEqSum t ζ G
    _ = _ := lintegral_tsum hm


theorem spaceHSdefGt (l : ModelCondition) (hS : ContinuousOnCondition C T q) (N : ℕ) {G : B × (Fin N → Y) → ℝ≥0∞}
    (hG : ContinuousOn G (consMvPolynomial_2 C T q N).Ω) :
    (consMvPolynomial_2 C T q N).eNNRealLeMetric G =
      C.eNNRealLeMetric fun x => (existsSubalgebraAlgebraicIndependent (mvPolynomialAeval_12 C T q x) N).eNNRealLeMetric fun y => G (x, y) := by
  set S : Space (N + 1) → ℝ≥0∞ := fun ξ => ∑' z : (consMvPolynomial_2 C T q N).detLogIff ξ, G z with hSdef
  have hmeas : Measurable S := measurableGtSum_3 l (fderivIdentityMulNeZero l hS N) hG
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℂ) 0
  have he : MeasurePreserving e (volume : Measure (Space (N + 1)))
      (volume : Measure (ℂ × Space N)) := volume_preserving_piFinSuccAbove (fun _ => ℂ) 0
  have hsymm : ∀ w : ℂ × Space N, e.symm w = Fin.cons w.1 w.2 := fun w => by
    simp [e, MeasurableEquiv.piFinSuccAbove]
    rfl
  let e1 := MeasurableEquiv.funUnique (Fin 1) ℂ
  have he1 : MeasurePreserving e1 (volume : Measure (Space 1)) (volume : Measure ℂ) :=
    volume_preserving_funUnique (Fin 1) ℂ
  have h1 : (consMvPolynomial_2 C T q N).eNNRealLeMetric G = ∫⁻ w : ℂ × Space N, S (e.symm w) :=
    (he.symm.lintegral_comp_emb e.symm.measurableEmbedding S).symm
  rw [h1, Measure.volume_eq_prod, lintegral_prod (fun w : ℂ × Space N => S (e.symm w))
    (hmeas.comp e.symm.measurable).aemeasurable]
  rw [SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric, ← he1.symm.lintegral_comp_emb e1.symm.measurableEmbedding]
  refine lintegral_congr fun t => ?_
  simp only [hsymm, hSdef]
  exact consEqSum_2 l hS hG t

theorem sliceEqCons_3 {N : ℕ} (c : ℂ) (ζ : Space N) :
    ((consMvPolynomial_2 C T q N).slice (Pi.single 0 c)).detLogIff ζ =
      (consMvPolynomial_2 C T q N).detLogIff (Fin.cons c ζ) := by
  have key : ∀ v : Space (N + 1), v = Fin.cons c ζ ↔ v 0 = c ∧ Fin.tail v = ζ := fun v => by
    constructor
    · rintro rfl
      simp
    · rintro ⟨h0, ht⟩
      rw [← Fin.cons_self_tail v, h0, ht]
  ext z
  simp only [SpaceMvPolynomialIsCoveringMapOnData.detLogIff, SpaceMvPolynomialIsCoveringMapOnData.slice, mem_inter_iff, mem_preimage, mem_singleton_iff,
    mem_ofPred_eq, key]
  simp [Fin.succ_ne_zero, and_assoc]

theorem sliceEqSum (l : ModelCondition) (hS : ContinuousOnCondition C T q) {N : ℕ} {G : B × (Fin N → Y) → ℝ≥0∞}
    (hG : ContinuousOn G (consMvPolynomial_2 C T q N).Ω) (x : B) :
    ((consMvPolynomial_2 C T q N).slice (Pi.single 0 (C.p x 0))).eNNRealLeMetric G =
      ∑' x' : C.detLogIff (C.p x), (existsSubalgebraAlgebraicIndependent (mvPolynomialAeval_12 C T q x') N).eNNRealLeMetric fun y => G (x', y) := by
  have hf : C.detLogIff (C.p x) = C.detLogIff (fun _ => C.p x 0) := congrArg C.detLogIff (subsingletonElimGt_4 C.p x)
  rw [hf]
  calc ((consMvPolynomial_2 C T q N).slice (Pi.single 0 (C.p x 0))).eNNRealLeMetric G
      = ∫⁻ ζ, ∑' z : (consMvPolynomial_2 C T q N).detLogIff (Fin.cons (C.p x 0) ζ), G z :=
        lintegral_congr fun ζ => by rw [sliceEqCons_3]
    _ = _ := consEqSum_2 l hS hG (C.p x 0)

theorem sliceNeZero_3 (hS : ContinuousOnCondition C T q) {N : ℕ} {x : B} (hx : x ∈ C.Ω) :
    ((consMvPolynomial_2 C T q N).slice (Pi.single 0 (C.p x 0))).Δ ≠ 0 := by
  obtain ⟨v, hvImpl⟩ : ∃ v : Space 1, MvPolynomial.eval v (mvPolynomialAeval_12 C T q x).Δ ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hS.2.2.2.2 x hx (MvPolynomial.funext fun v => by rw [h v, map_zero])
  intro h0
  have h1 := congrArg (MvPolynomial.eval (fun _ : Fin N => v 0)) h0
  rw [mvPolynomialIdentity_41, map_zero, mvPolynomialIdentity_482] at h1
  rw [mvPolynomialIdentity_360] at hvImpl
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => ?_) h1
  · simp only [Fin.cons_zero]
    rw [← subsingletonElimGt_4 C.p x]
    exact hS.1.2.1 x hx
  · simpa using hvImpl

theorem sliceContinuousOnConstGt (l : ModelCondition) (hS : ContinuousOnCondition C T q) {N : ℕ} {x : B} (hx : x ∈ C.Ω)
    {F : B × (Fin N → Y) → ℂ} (hF : (consMvPolynomial_2 C T q N).OpensDifferentiableAtToMulData F) :
    (existsSubalgebraAlgebraicIndependent (mvPolynomialAeval_12 C T q x) N).OpensDifferentiableAtToMulData fun y => F (x, y) := by
  have hslImpl := ((l.slice N _ (consMvPolynomial_2 C T q N) (fderivIdentityMulNeZero l hS N)).2 _
    (sliceNeZero_3 hS hx)).2.2.1 F hF
  intro O σ hσ
  refine hslImpl O (fun ζ => (x, σ ζ)) ⟨hσ.1, continuousOn_const.prodMk hσ.2.1, fun ζ hζ => ?_⟩
  refine ⟨⟨⟨hx, fun j => (hσ.2.2 ζ hζ).1 j⟩, ?_⟩, (hσ.2.2 ζ hζ).2⟩
  simp [consMvPolynomial_2, Fin.succ_ne_zero]

theorem rangeEqIdeal : ModelConditionCondition_25 := by
  intro l N B Y _ _ C T q hS
  exact ⟨fderivIdentityMulNeZero l hS N, fun G hG => spaceHSdefGt l hS N hG, fun x hx =>
    ⟨fderivIdentity_65 l hS hx, fderivIdentityProdNeZeroIff l (fderivIdentity_65 l hS hx) N, sliceNeZero_3 hS hx,
      fun F hF => sliceContinuousOnConstGt l hS hx hF, fun G hG => sliceEqSum l hS hG x⟩⟩

end bijOnInProof_5

theorem bijOnInProof_5 : ModelConditionCondition_25 := by
  exact bijOnInProof_5.rangeEqIdeal

end Arithmetic.MilnorWood.FormsL2Norm

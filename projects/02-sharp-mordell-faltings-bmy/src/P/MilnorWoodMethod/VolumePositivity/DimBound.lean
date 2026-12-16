import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Arithmetic.MilnorWood.VolumePositivity.FinsumMemEqZeroOfForallEqZeroImageTheory
open Hyperbolic (Space detIdentity)

variable {X X' : Type} {n : ℕ}

section OpensDifferentiableAtToMulData
variable [TopologicalSpace X] (W : SpaceMvPolynomialIsCoveringMapOnData X n)

private lemma cGt_3 (a : ℂ) : W.OpensDifferentiableAtToMulData fun _ => a := fun _ _ _ => differentiableOn_const a

private lemma addGt_15 {f g : X → ℂ} (hf : W.OpensDifferentiableAtToMulData f) (hg : W.OpensDifferentiableAtToMulData g) : W.OpensDifferentiableAtToMulData fun x => f x + g x :=
  fun O σ hσ => (hf O σ hσ).add (hg O σ hσ)

private lemma hfMulApply {f g : X → ℂ} (hf : W.OpensDifferentiableAtToMulData f) (hg : W.OpensDifferentiableAtToMulData g) : W.OpensDifferentiableAtToMulData fun x => f x * g x :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private lemma elimGt_7 {ι : Type} (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i ∈ s, W.OpensDifferentiableAtToMulData (f i)) :
    W.OpensDifferentiableAtToMulData fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cGt_3 W 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact addGt_15 W (hf i (Finset.mem_insert_self _ _)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma prodGt_24 {ι : Type} (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i ∈ s, W.OpensDifferentiableAtToMulData (f i)) :
    W.OpensDifferentiableAtToMulData fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cGt_3 W 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact hfMulApply W (hf i (Finset.mem_insert_self _ _)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma detGt_8 {e : ℕ} {M : X → Matrix (Fin e) (Fin e) ℂ} (hM : ∀ a b, W.OpensDifferentiableAtToMulData fun x => M x a b) :
    W.OpensDifferentiableAtToMulData fun x => (M x).det := by
  simp only [Matrix.det_apply']
  exact elimGt_7 W _ fun σ _ => hfMulApply W (cGt_3 W _) (prodGt_24 W _ fun i _ => hM _ _)

private lemma valueEqZero_818 {A : Set (X → ℂ)} (hA : ∀ f ∈ A, W.OpensDifferentiableAtToMulData f ∧ ∀ x ∉ W.Ω, f x = 0)
    {f : X → ℂ} (hf : f ∈ Submodule.span ℂ A) : W.OpensDifferentiableAtToMulData f ∧ ∀ x ∉ W.Ω, f x = 0 := by
  induction hf using Submodule.span_induction with
  | mem g hg => exact hA g hg
  | zero => exact ⟨fun O σ _ => differentiableOn_const (0 : ℂ), fun _ _ => rfl⟩
  | add g g' _ _ hg hg' =>
    refine ⟨fun O σ hσ => ?_, fun x hx => by simp [hg.2 x hx, hg'.2 x hx]⟩
    exact (hg.1 O σ hσ).add (hg'.1 O σ hσ)
  | smul c g _ hg =>
    refine ⟨fun O σ hσ => ?_, fun x hx => by simp [hg.2 x hx]⟩
    exact (hg.1 O σ hσ).const_smul c

end OpensDifferentiableAtToMulData

private lemma finiteOfEncardEqCoeToSubtypeEquiv {π : X' → X} {s : Set X} {e : ℕ} (h : ∀ x ∈ s, (π ⁻¹' {x}).encard = e)
    {x : X} (hx : x ∈ s) : Nonempty (Fin e ≃ π ⁻¹' {x}) := by
  have hfin : (π ⁻¹' {x}).Finite := Set.finite_of_encard_eq_coe (h x hx)
  have : Finite (π ⁻¹' {x}) := hfin.to_subtype
  have hcard : Nat.card (π ⁻¹' {x}) = e := by
    rw [Nat.card_coe_set_eq, Set.ncard_def, h x hx]
    rfl
  exact ⟨(Finite.equivFinOfCardEq hcard).symm⟩

private lemma sumIdentity_588 {π : X' → X} {x : X} {e : ℕ} (Z : Fin e ≃ π ⁻¹' {x}) (F : X' → ℂ) :
    ∑ᶠ z ∈ π ⁻¹' {x}, F z = ∑ b, F (Z b) := by
  set t : Finset X' := Finset.univ.map ⟨fun b => (Z b : X'), Subtype.val_injective.comp Z.injective⟩ with htdef
  have ht : (t : Set X') = π ⁻¹' {x} := by
    ext z
    simp only [htdef, Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨b, rfl⟩
      exact (Z b).2
    · intro hz
      exact ⟨Z.symm ⟨z, hz⟩, by simp⟩
  have h := finsum_mem_coe_finset F t
  rw [ht] at h
  rw [h, htdef, Finset.sum_map]
  rfl

private lemma sumIdentity_792 {π : X' → X} {x : X} {e : ℕ} (Z : Fin e ≃ π ⁻¹' {x}) (F : X' → ℝ≥0∞) :
    ∑' z : π ⁻¹' {x}, F z = ∑ b, F (Z b) :=
  (Z.tsum_eq (fun z : π ⁻¹' {x} => F z)).symm.trans (tsum_fintype _)

variable [TopologicalSpace X]

private lemma closureInclusion_8 [TopologicalSpace X'] {π : X' → X} {s D : Set X}
    (hπ : IsCoveringMapOn π s) (hD : s ⊆ closure D) : π ⁻¹' s ⊆ closure (π ⁻¹' D) := by
  intro z hz
  obtain ⟨e, hSubringMemDep, rfl⟩ := hπ.isLocalHomeomorphOn z hz
  rw [mem_closure_iff_nhds]
  intro t ht
  obtain ⟨_, ⟨z', hMemClosureIffNhdsImageMemNhds_2, rfl⟩, hMemClosureIffNhdsImageMemNhds⟩ := mem_closure_iff_nhds.mp (hD hz) _ (e.image_mem_nhds hSubringMemDep ht)
  exact ⟨z', hMemClosureIffNhdsImageMemNhds_2, hMemClosureIffNhdsImageMemNhds⟩

variable [TopologicalSpace X']

theorem dimBound_16 (l : ModelCondition) (sep : TopologicalSpaceCondition_2) (U : SpaceMvPolynomialIsCoveringMapOnData X n) (π : X' → X) (e : ℕ)
    (hU : U.IsConnectedCondition) (hπ : U.ChartMvPolynomialChartAtSourceData π e) :
    ∃ c : ℕ, ∀ ψ, U.ContinuousOnClosedBallCondition ψ → dim ((U.pull π).countableLeIntermediateField (ψ ∘ π)) ≤ e * dim (U.countableLeIntermediateField (ψ + (c : ℝ) • U.α)) := by
  classical
  have hspImpl : U.MvPolynomialEvalCondition := hU.1
  have cover := l.cover n X X' U π e hspImpl hπ
  set P := U.pull π with hP
  have hFderivIdentityIdentity_3 := l.fderivIdentity_2 n X' P cover.1
  have hFderivIdentityIdentity_4 := l.fderivIdentity_2 n X U hspImpl
  obtain ⟨c, hc⟩ := sep n X' P cover.1
  choose! E hE using hc
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  obtain ⟨Z₀⟩ := finiteOfEncardEqCoeToSubtypeEquiv hπ.2 hx₀
  have dependsOnInProof_13 : ∀ a, π (Z₀ a) = x₀ := fun a => (Z₀ a).2
  have hCover_5 : ∀ a, (Z₀ a : X') ∈ P.Ω := fun a => show π (Z₀ a) ∈ U.Ω by rw [dependsOnInProof_13 a]; exact hx₀
  set ε : Fin e → X' → ℂ := fun a => E (Z₀ a) with univErase_21
  have hCover_2 : ∀ a, ε a ∈ P.isBoundedAtImInftyGtModularForm ((c : ℝ) • P.α) := fun a => (hE _ (hCover_5 a)).1
  have hCover_3 : ∀ a, ∀ z ∉ P.Ω, ε a z = 0 := fun a => (hCover_2 a).2.1
  have hSumIdentity_72 : ∀ x ∉ U.Ω, ∀ (F : X' → ℂ) a, ∑ᶠ z ∈ π ⁻¹' {x}, F z * ε a z = 0 := by
    intro x hx F a
    refine finsum_mem_eq_zero_of_forall_eq_zero fun z hz => ?_
    have hz' : z ∉ P.Ω := fun h => hx (by rw [← show π z = x from hz]; exact h)
    rw [hCover_3 a z hz', mul_zero]
  let T : (X' → ℂ) →ₗ[ℂ] (Fin e → X → ℂ) :=
    { toFun := fun f a x => ∑ᶠ z ∈ π ⁻¹' {x}, f z * ε a z
      map_add' := fun f g => by
        funext a x
        by_cases hx : x ∈ U.Ω
        · obtain ⟨Z⟩ := finiteOfEncardEqCoeToSubtypeEquiv hπ.2 hx
          simp only [Pi.add_apply, sumIdentity_588 Z, add_mul, Finset.sum_add_distrib]
        · simp only [Pi.add_apply, hSumIdentity_72 x hx, add_zero]
      map_smul' := fun r f => by
        funext a x
        by_cases hx : x ∈ U.Ω
        · obtain ⟨Z⟩ := finiteOfEncardEqCoeToSubtypeEquiv hπ.2 hx
          simp only [Pi.smul_apply, smul_eq_mul, sumIdentity_588 Z, RingHom.id_apply, Finset.mul_sum, mul_assoc]
        · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hSumIdentity_72 x hx, mul_zero] }
  have hT : ∀ f a x, T f a x = ∑ᶠ z ∈ π ⁻¹' {x}, f z * ε a z := fun _ _ _ => rfl
  set D : X → ℂ := fun x => (Matrix.of fun a b => ∑ᶠ z ∈ π ⁻¹' {x}, ε a z * ε b z).det with denInProof_12
  have hDetGtIdentity : U.OpensDifferentiableAtToMulData D := detGt_8 U fun a b =>
    cover.2.2.2.2.2.2.1 (fun z => ε a z * ε b z) (hfMulApply P (hCover_2 a).1 (hCover_2 b).1)
  have hMatrixIdentity_48 : ∀ x ∈ U.Ω, ∀ Z : Fin e ≃ π ⁻¹' {x}, D x = (Matrix.of fun a b => ε a (Z b)).det ^ 2 := by
    intro x _ Z
    have hM : (Matrix.of fun a b => ∑ᶠ z ∈ π ⁻¹' {x}, ε a z * ε b z) =
        (Matrix.of fun a b => ε a (Z b)) * (Matrix.of fun a b => ε a (Z b)).transpose := by
      ext a b
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, sumIdentity_588 Z]
    show (Matrix.of fun a b => ∑ᶠ z ∈ π ⁻¹' {x}, ε a z * ε b z).det = _
    rw [hM, Matrix.det_mul, Matrix.det_transpose, pow_two]
  have hFactorialIdentity : D x₀ ≠ 0 := by
    rw [hMatrixIdentity_48 x₀ hx₀ Z₀]
    have h1 : (Matrix.of fun a b => ε a (Z₀ b)) = 1 := by
      ext a b
      simp only [Matrix.of_apply, Matrix.one_apply]
      split_ifs with hab
      · subst hab
        exact (hE _ (hCover_5 a)).2.1
      · refine (hE _ (hCover_5 a)).2.2 _ ⟨hCover_5 b, ?_⟩ fun h => hab (Z₀.injective (Subtype.val_injective h)).symm
        show U.p (π (Z₀ b)) = U.p (π (Z₀ a))
        rw [dependsOnInProof_13, dependsOnInProof_13]
    rw [h1, Matrix.det_one]
    norm_num
  have hkerImpl : ∀ f, T f = 0 → ∀ z ∈ P.Ω, D (π z) * f z = 0 := by
    intro f hf z hz
    obtain ⟨Z⟩ := finiteOfEncardEqCoeToSubtypeEquiv (x := π z) hπ.2 hz
    set M := Matrix.of fun a b => ε a (Z b) with hMdefImpl
    set v : Fin e → ℂ := fun b => f (Z b) with hvdef
    have hZInProof : Matrix.mulVec M v = 0 := by
      funext a
      have h : ∑ b, f (Z b) * ε a (Z b) = 0 := by
        have h0 := congrFun (congrFun hf a) (π z)
        rw [hT, sumIdentity_588 Z] at h0
        simpa using h0
      simp only [Matrix.mulVec, dotProduct, hMdefImpl, hvdef, Matrix.of_apply, Pi.zero_apply]
      rw [← h]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have hdetImpl : ∀ b, M.det * v b = 0 := by
      have h1 : Matrix.mulVec (M.adjugate * M) v = M.det • v := by
        rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [← Matrix.mulVec_mulVec, hZInProof, Matrix.mulVec_zero] at h1
      intro b
      simpa using (congrFun h1 b).symm
    have hzb := hdetImpl (Z.symm ⟨z, rfl⟩)
    simp only [hvdef, Equiv.apply_symm_apply] at hzb
    rw [hMatrixIdentity_48 (π z) hz Z, pow_two, mul_assoc, hzb, mul_zero]
  have hdenseImpl : P.Ω ⊆ closure (π ⁻¹' {x ∈ U.Ω | D x ≠ 0}) :=
    closureInclusion_8 hπ.1 (hFderivIdentityIdentity_4.2.2.2.2.2.2.1 hU.2.isPreconnected D hDetGtIdentity ⟨x₀, hx₀, hFactorialIdentity⟩).1
  have hENNRealGt : ∀ ψ, ∀ f ∈ P.countableLeIntermediateField (ψ ∘ π), ∀ a, T f a ∈ U.countableLeIntermediateField (ψ + (c : ℝ) • U.α) := by
    intro ψ f hf a
    obtain ⟨hCover_7, -, hOfMap⟩ := hf
    obtain ⟨hCover_17, -, C, hC⟩ := hCover_2 a
    refine ⟨cover.2.2.2.2.2.2.1 (fun z => f z * ε a z) (hfMulApply P hCover_7 hCover_17), fun x hx => hSumIdentity_72 x hx f a, ?_⟩
    set C₀ := max C 0
    have hC₀ : 0 ≤ C₀ := le_max_right _ _
    have key : ∀ x ∈ U.Ω, ‖T f a x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ + (c : ℝ) • U.α) x)) ≤
        ENNReal.ofReal (e * C₀) * ∑' z : π ⁻¹' {x}, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ ∘ π) z)) := by
      intro x hx
      obtain ⟨Z⟩ := finiteOfEncardEqCoeToSubtypeEquiv hπ.2 hx
      have hTensorProductEqAlgebraMap : ∀ b, π (Z b) = x := fun b => (Z b).2
      have hZP : ∀ b, (Z b : X') ∈ P.Ω := fun b => show π (Z b) ∈ U.Ω by rw [hTensorProductEqAlgebraMap b]; exact hx
      have hExpEqBy_3 : ∀ b, ‖ε a (Z b)‖ ^ 2 ≤ C₀ * Real.exp (c * U.α x) := by
        intro b
        have h : ‖ε a (Z b)‖ ^ 2 ≤ C * Real.exp (c * U.α (π (Z b))) := hC _ (hZP b)
        rw [hTensorProductEqAlgebraMap b] at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      rw [hT, sumIdentity_588 Z, sumIdentity_792 Z (fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ ∘ π) z)))]
      simp only [Function.comp_apply, hTensorProductEqAlgebraMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h1 : ‖∑ b, f (Z b) * ε a (Z b)‖ ^ 2 ≤ e * ∑ b, ‖f (Z b)‖ ^ 2 * (C₀ * Real.exp (c * U.α x)) := by
        calc ‖∑ b, f (Z b) * ε a (Z b)‖ ^ 2 ≤ (∑ b, ‖f (Z b)‖ * ‖ε a (Z b)‖) ^ 2 := by
              gcongr
              exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => norm_mul _ _))
          _ ≤ e * ∑ b, (‖f (Z b)‖ * ‖ε a (Z b)‖) ^ 2 := by
              have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun b => ‖f (Z b)‖ * ‖ε a (Z b)‖)
              simpa using this
          _ ≤ e * ∑ b, ‖f (Z b)‖ ^ 2 * (C₀ * Real.exp (c * U.α x)) := by
              gcongr with b
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_left (hExpEqBy_3 b) (sq_nonneg _)
      have hexpImpl : Real.exp (c * U.α x) * Real.exp (-(ψ x + c * U.α x)) = Real.exp (-ψ x) := by
        rw [← Real.exp_add]
        ring_nf
      calc ‖∑ b, f (Z b) * ε a (Z b)‖ ^ 2 * Real.exp (-(ψ x + c * U.α x))
          ≤ (e * ∑ b, ‖f (Z b)‖ ^ 2 * (C₀ * Real.exp (c * U.α x))) * Real.exp (-(ψ x + c * U.α x)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = e * C₀ * ∑ b, ‖f (Z b)‖ ^ 2 * Real.exp (-ψ x) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← hexpImpl]
            ring
    calc U.eNNRealLeMetric (fun x => ‖T f a x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ + (c : ℝ) • U.α) x)))
        ≤ U.eNNRealLeMetric (fun x => ENNReal.ofReal (e * C₀) *
            ∑' z : π ⁻¹' {x}, ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ ∘ π) z))) :=
          lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => key x x.2.1
      _ = ENNReal.ofReal (e * C₀) * P.eNNRealLeMetric (fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(ψ ∘ π) z))) := by
          rw [cover.2.2.2.2.2.2.2.1]
          simp only [SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric, ENNReal.tsum_mul_left]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hOfMap
  refine ⟨c, fun ψ hψ => ?_⟩
  have primeFactorsInProof_6 : U.ContinuousOnClosedBallCondition (ψ + (c : ℝ) • U.α) :=
    Submodule.add_mem _ hψ (Submodule.smul_mem _ _ (Submodule.subset_span (l.detIdentityZeroLeOne n X U hspImpl).2.2.2.2.2.2.1))
  set A := U.countableLeIntermediateField (ψ + (c : ℝ) • U.α)
  have : Module.Finite ℂ (Submodule.span ℂ A) := ((l.sliceInProof n X U hspImpl).2 _ primeFactorsInProof_6).1
  have hle : Submodule.span ℂ (P.countableLeIntermediateField (ψ ∘ π)) ≤
      (Submodule.pi Set.univ fun _ : Fin e => Submodule.span ℂ A).comap T :=
    Submodule.span_le.mpr fun f hf => by
      simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_pi]
      exact fun a _ => Submodule.subset_span (hENNRealGt ψ f hf a)
  let Φ : Submodule.span ℂ (P.countableLeIntermediateField (ψ ∘ π)) →ₗ[ℂ] (Fin e → Submodule.span ℂ A) :=
    { toFun := fun g a => ⟨T g a, Submodule.mem_pi.mp (hle g.2) a (Set.mem_univ a)⟩
      map_add' := fun g h => by
        funext a
        ext1
        simp [map_add]
      map_smul' := fun r g => by
        funext a
        ext1
        simp [map_smul] }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨g, hg⟩ hΦ
    have hExpIdentity_3 : T g = 0 := by
      funext a x
      exact congrArg (fun w : Fin e → Submodule.span ℂ A => ((w a : Submodule.span ℂ A) : X → ℂ) x) hΦ
    obtain ⟨hCover_25, hCover_20⟩ := valueEqZero_818 P (fun f hf => ⟨hf.1, hf.2.1⟩) hg
    have hcont := hFderivIdentityIdentity_3.2.2.2.2.2.1 g hCover_25
    have heq : EqOn g 0 P.Ω := by
      refine EqOn.of_subset_closure (s := π ⁻¹' {x ∈ U.Ω | D x ≠ 0}) ?_ hcont continuousOn_const
        (fun z hz => hz.1) hdenseImpl
      intro z hz
      have := hkerImpl g hExpIdentity_3 z hz.1
      exact (mul_eq_zero.mp this).resolve_left hz.2
    ext1
    funext z
    by_cases hz : z ∈ P.Ω
    · exact heq hz
    · exact hCover_20 z hz
  calc dim (P.countableLeIntermediateField (ψ ∘ π)) ≤ Module.finrank ℂ (Fin e → Submodule.span ℂ A) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = e * dim A := by
        rw [Module.finrank_pi_fintype]
        simp [dim]

end Arithmetic.MilnorWood.VolumePositivity.FinsumMemEqZeroOfForallEqZeroImageTheory

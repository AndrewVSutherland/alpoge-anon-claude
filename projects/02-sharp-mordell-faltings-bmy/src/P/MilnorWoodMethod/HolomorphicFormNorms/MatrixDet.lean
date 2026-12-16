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

namespace hbasisFderivIdentity

theorem ordIdentity {X : Type} {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n) {g g' : X → ℝ≥0∞}
    (hg : ∀ x ∈ U.Ω, g x = g' x) : U.eNNRealLeMetric g = U.eNNRealLeMetric g' := by
  unfold SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric
  congr 1
  funext ξ
  exact tsum_congr fun x => hg x.1 x.2.1

theorem sumLeSumOfSubsetOfNonnegLogNonnegLe {X : Type} {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n) {g g' : X → ℝ≥0∞}
    (hg : ∀ x ∈ U.Ω, g x ≤ g' x) : U.eNNRealLeMetric g ≤ U.eNNRealLeMetric g' := by
  unfold SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric
  exact lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => hg x.1 x.2.1

theorem mulIdentity_92 {X : Type} {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (g : X → ℝ≥0∞) : U.eNNRealLeMetric (fun x => c * g x) = c * U.eNNRealLeMetric g := by
  unfold SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric
  simp_rw [ENNReal.tsum_mul_left]
  exact lintegral_const_mul' c _ hc

theorem mulIdentity_1347 {X : Type} {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (g : X → ℝ≥0∞) : U.eNNRealLeMetric (fun x => g x * c) = U.eNNRealLeMetric g * c := by
  rw [mul_comm, ← mulIdentity_92 U c hc]
  congr 1
  funext x
  exact mul_comm _ _

theorem differentiableAtGtProd {m : ℕ} {ι : Type} (s : Finset ι) {f : ι → Space m → ℂ} {w₀ : Space m}
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) w₀) :
    DifferentiableAt ℂ (fun w => ∏ i ∈ s, f i w) w₀ := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a s ha ih hf
    simp only [Finset.prod_insert ha]
    exact (hf a (by simp)).mul (ih fun i hi => hf i (by simp [hi]))

theorem differentiableAtGtSum {m : ℕ} {ι : Type} (s : Finset ι) {f : ι → Space m → ℂ} {w₀ : Space m}
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) w₀) :
    DifferentiableAt ℂ (fun w => ∑ i ∈ s, f i w) w₀ :=
  DifferentiableAt.fun_sum hf

theorem differentiableAtGtSpace_2 {m : ℕ} (a b : Fin m) (w₀ : Space m) :
    DifferentiableAt ℂ (fun w : Space m => (![w a, w b] : Space 2)) w₀ := by
  refine differentiableAt_pi.2 fun i => ?_
  fin_cases i
  · exact differentiableAt_apply (𝕜 := ℂ) a w₀
  · exact differentiableAt_apply (𝕜 := ℂ) b w₀

theorem differentiableAtGtSpace (c : ℂ) (w₀ : Space 1) :
    DifferentiableAt ℂ (fun w : Space 1 => (![w 0, c] : Space 2)) w₀ := by
  refine differentiableAt_pi.2 fun i => ?_
  fin_cases i
  · exact differentiableAt_apply (𝕜 := ℂ) (0 : Fin 1) w₀
  · exact differentiableAt_const c

theorem differentiableAtGtDet {g : ℕ} {M : Space 1 → Matrix (Fin g) (Fin g) ℂ} {w₀ : Space 1}
    (hM : ∀ i j, DifferentiableAt ℂ (fun w => M w i j) w₀) :
    DifferentiableAt ℂ (fun w => (M w).det) w₀ := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact differentiableAtGtSum _ fun s _ =>
    (differentiableAt_const _).mul (differentiableAtGtProd _ fun i _ => hM _ _)

def matrixDet_35 {Y : Type} {g : ℕ} (h : Fin g → Y → ℂ) (y : Fin g → Y) : ℂ :=
  (Matrix.of fun i j => h i (y j)).det

theorem continuousOnGtENNReal {X : Type} [TopologicalSpace X] {s : Set X} {F : X → ℂ} {r : X → ℝ}
    (hF : ContinuousOn F s) (hr : ContinuousOn r s) :
    ContinuousOn (fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal (r z)) s := by
  have he : (fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal (r z)) =
      fun z => ((‖F z‖₊ ^ 2 * (r z).toNNReal : NNReal) : ℝ≥0∞) := by
    funext z
    simp [ENNReal.ofReal, enorm_eq_nnnorm]
  rw [he]
  exact ENNReal.continuous_coe.comp_continuousOn
    (((continuous_nnnorm.comp_continuousOn hF).pow 2).mul
      (continuous_real_toNNReal.comp_continuousOn hr))

theorem xIdentity_214 (hsh : FderivMvPolynomialCondition) {X : Type} [TopologicalSpace X] {n : ℕ}
    {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) {x : X} (hx : x ∈ U.Ω) :
    ∃ O σ, U.IsOpenDifferentiableOnCondition O σ ∧ U.p x ∈ O ∧ σ (U.p x) = x := by
  obtain ⟨-, -, -, -, h5, -, -, -⟩ := hsh n X U hU
  have h0 : U.OpensDifferentiableAtToMulData fun _ => 0 := fun O σ _ => differentiableOn_const (0 : ℂ)
  obtain ⟨O, σ, h1, h2, h3, -⟩ := (h5 _).1 h0 x hx
  exact ⟨O, σ, h1, h2, h3⟩

theorem differentiableAtGt_12 (hsh : FderivMvPolynomialCondition) {X : Type} [TopologicalSpace X] {n m : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n}
    (hU : U.MvPolynomialEvalCondition) {f : X → ℂ} (hf : U.OpensDifferentiableAtToMulData f) {ρ : Space m → X} {A : Space m → Space n}
    {w₀ : Space m} (hρ : ContinuousAt ρ w₀) (hA : DifferentiableAt ℂ A w₀)
    (logHeightLeFinrank : ∀ᶠ w in 𝓝 w₀, ρ w ∈ U.Ω ∧ U.p (ρ w) = A w) :
    DifferentiableAt ℂ (fun w => f (ρ w)) w₀ := by
  obtain ⟨-, -, -, h4, h5, -, -, -⟩ := hsh n X U hU
  have hx : ρ w₀ ∈ U.Ω := logHeightLeFinrank.self_of_nhds.1
  obtain ⟨O, σ, hσ, valuationInProof_92, hOneLeAlgebraMap, hd⟩ := (h5 f).1 hf (ρ w₀) hx
  have hA0Impl : A w₀ = U.p (ρ w₀) := logHeightLeFinrank.self_of_nhds.2.symm
  have ht : Tendsto ρ (𝓝 w₀) (𝓝[U.Ω] (ρ w₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨hρ, logHeightLeFinrank.mono fun w hw => hw.1⟩
  have h4Impl : ∀ᶠ x in 𝓝[U.Ω] (ρ w₀), σ (U.p x) = x := by
    have := h4 O σ hσ _ valuationInProof_92
    rwa [hOneLeAlgebraMap] at this
  have placeCondition_9 : DifferentiableAt ℂ (f ∘ σ) (A w₀) := by
    rw [hA0Impl]
    exact hd.differentiableAt (hσ.1.mem_nhds valuationInProof_92)
  refine (placeCondition_9.comp w₀ hA).congr_of_eventuallyEq ?_
  filter_upwards [ht.eventually h4Impl, logHeightLeFinrank] with w h1 h2
  simp only [Function.comp_apply]
  rw [← h2.2, h1]

theorem pIdentity_23 (hsh : FderivMvPolynomialCondition) {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    {C : SpaceMvPolynomialIsCoveringMapOnData B 1} {T : SpaceMvPolynomialIsCoveringMapOnData Y 2} {q : Y → B} (hS : ContinuousOnCondition C T q)
    {O : Set (Space 1)} {σ : Space 1 → B} (hσ : C.IsOpenDifferentiableOnCondition O σ) {w₀ : Space 1} (hw₀ : w₀ ∈ O)
    {y₁ : Y} (hy₁ : y₁ ∈ T.Ω) (hq : q y₁ = σ w₀) :
    ∃ τ : Space 1 → Y, τ w₀ = y₁ ∧ ContinuousAt τ w₀ ∧
      ∀ᶠ w in 𝓝 w₀, τ w ∈ T.Ω ∧ q (τ w) = σ w ∧ T.p (τ w) = ![w 0, T.p y₁ 1] := by
  obtain ⟨hC, hT, hqc, hTsubC, -⟩ := hS
  obtain ⟨O', τ', hτ', hZMod_25, hYIdentity_3⟩ := xIdentity_214 hsh hT hy₁
  obtain ⟨-, -, -, h4, -, -, -, -⟩ := hsh 1 B C hC
  have hFinProdFinEquiv_3 : C.p (σ w₀) = w₀ := (hσ.2.2 w₀ hw₀).2
  let L : Space 1 → Space 2 := fun w => ![w 0, T.p y₁ 1]
  have hLc : Continuous L := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_const
  have hL0Impl : L w₀ = T.p y₁ := by
    funext i
    fin_cases i
    · show w₀ 0 = T.p y₁ 0
      rw [(hTsubC y₁ hy₁).2, hq, hFinProdFinEquiv_3]
    · rfl
  have hO' : O' ∈ 𝓝 (L w₀) := hτ'.1.mem_nhds (hL0Impl ▸ hZMod_25)
  have logHeightLeFinrank : ∀ᶠ w in 𝓝 w₀, L w ∈ O' := hLc.continuousAt.preimage_mem_nhds hO'
  have hCardLeG : ContinuousAt (fun w => τ' (L w)) w₀ :=
    (hτ'.2.1.continuousAt hO').comp hLc.continuousAt
  have inlInProof_57 : τ' (L w₀) = y₁ := by rw [hL0Impl, hYIdentity_3]
  have hFinProdFinEquiv_5 : ∀ᶠ w in 𝓝 w₀, τ' (L w) ∈ T.Ω ∧ T.p (τ' (L w)) = L w :=
    logHeightLeFinrank.mono fun w hw => hτ'.2.2 _ hw
  have h1Impl : Tendsto (fun w => τ' (L w)) (𝓝 w₀) (𝓝 y₁) := by
    rw [← inlInProof_57]
    exact hCardLeG
  have h1 : Tendsto (fun w => τ' (L w)) (𝓝 w₀) (𝓝[T.Ω] y₁) :=
    tendsto_nhdsWithin_iff.2 ⟨h1Impl, hFinProdFinEquiv_5.mono fun w hw => hw.1⟩
  have ht : Tendsto (fun w => q (τ' (L w))) (𝓝 w₀) (𝓝[C.Ω] (σ w₀)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hFinProdFinEquiv_5.mono fun w hw => (hTsubC _ hw.1).1⟩
    rw [← hq]
    exact (hqc y₁ hy₁).tendsto.comp h1
  refine ⟨fun w => τ' (L w), inlInProof_57, hCardLeG, ?_⟩
  filter_upwards [hFinProdFinEquiv_5, ht.eventually (h4 O σ hσ w₀ hw₀)] with w hw hw'
  refine ⟨hw.1, ?_, hw.2⟩
  have hp : C.p (q (τ' (L w))) = w := by
    funext i
    rw [Fin.fin_one_eq_zero i, ← (hTsubC _ hw.1).2, hw.2]
    rfl
  rw [← hw', hp]

theorem matrixEqContinuousAt (hsh : FderivMvPolynomialCondition) {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    {C : SpaceMvPolynomialIsCoveringMapOnData B 1} {T : SpaceMvPolynomialIsCoveringMapOnData Y 2} {q : Y → B} (hS : ContinuousOnCondition C T q)
    {O : Set (Space 1)} {σ : Space 1 → B} (hσ : C.IsOpenDifferentiableOnCondition O σ) {w₀ : Space 1} (hw₀ : w₀ ∈ O)
    {ι : Type} [Finite ι] {y : ι → Y} (hy : ∀ j, y j ∈ T.Ω ∧ q (y j) = σ w₀) :
    ∃ matrixInProof_43 : Space 1 → ι → Y, matrixInProof_43 w₀ = y ∧ ContinuousAt matrixInProof_43 w₀ ∧ ∀ᶠ w in 𝓝 w₀, ∀ j,
      matrixInProof_43 w j ∈ T.Ω ∧ q (matrixInProof_43 w j) = σ w ∧ T.p (matrixInProof_43 w j) = ![w 0, T.p (y j) 1] := by
  choose τ h1 h2 h3 using fun j => pIdentity_23 hsh hS hσ hw₀ (hy j).1 (hy j).2
  exact ⟨fun w j => τ j w, funext h1, continuousAt_pi.2 h2, eventually_all.2 h3⟩

theorem differentiableAtGtMatrix (hsh : FderivMvPolynomialCondition) {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    {C : SpaceMvPolynomialIsCoveringMapOnData B 1} {T : SpaceMvPolynomialIsCoveringMapOnData Y 2} {q : Y → B} {N : ℕ}
    (hP : (consMvPolynomial_2 C T q N).MvPolynomialEvalCondition) {F : B × (Fin N → Y) → ℂ}
    (hF : (consMvPolynomial_2 C T q N).OpensDifferentiableAtToMulData F) {O : Set (Space 1)} {σ : Space 1 → B}
    (hσ : C.IsOpenDifferentiableOnCondition O σ) {w₀ : Space 1} (hw₀ : w₀ ∈ O) {matrixInProof_43 : Space 1 → Fin N → Y}
    {c : Fin N → ℂ} (hc : ContinuousAt matrixInProof_43 w₀)
    (logHeightLeFinrank : ∀ᶠ w in 𝓝 w₀, ∀ j, matrixInProof_43 w j ∈ T.Ω ∧ q (matrixInProof_43 w j) = σ w ∧ T.p (matrixInProof_43 w j) 1 = c j) :
    DifferentiableAt ℂ (fun w => F (σ w, matrixInProof_43 w)) w₀ := by
  have hO : O ∈ 𝓝 w₀ := hσ.1.mem_nhds hw₀
  refine differentiableAtGt_12 hsh hP hF (ρ := fun w => (σ w, matrixInProof_43 w))
    (A := fun w => (Fin.cons (w 0) c : Space (N + 1)))
    ((hσ.2.1.continuousAt hO).prodMk hc) ?_ ?_
  · refine differentiableAt_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using differentiableAt_apply (𝕜 := ℂ) (0 : Fin 1) w₀
    · simpa using differentiableAt_const (c j)
  · filter_upwards [logHeightLeFinrank, hO] with w h1 h2
    obtain ⟨h3, h4⟩ := hσ.2.2 w h2
    refine ⟨⟨h3, fun j => ⟨(h1 j).1, (h1 j).2.1⟩⟩, ?_⟩
    show (Fin.cons (C.p (σ w) 0) fun j => T.p (matrixInProof_43 w j) 1 : Space (N + 1)) = Fin.cons (w 0) c
    rw [h4]
    congr 1
    funext j
    exact (h1 j).2.2

theorem differentiableAtGt_19 (hsh : FderivMvPolynomialCondition) {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    {C : SpaceMvPolynomialIsCoveringMapOnData B 1} {T : SpaceMvPolynomialIsCoveringMapOnData Y 2} {q : Y → B} {g l : ℕ}
    (hP : (consMvPolynomial_2 C T q (l * g)).MvPolynomialEvalCondition) {F : B × (Fin (l * g) → Y) → ℂ}
    (hF : (consMvPolynomial_2 C T q (l * g)).OpensDifferentiableAtToMulData F) {O : Set (Space 1)} {σ : Space 1 → B}
    (hσ : C.IsOpenDifferentiableOnCondition O σ) {w₀ : Space 1} (hw₀ : w₀ ∈ O) {matrixInProof_43 : Space 1 → Fin g → Y}
    {c : Fin g → ℂ} (hc : ContinuousAt matrixInProof_43 w₀)
    (logHeightLeFinrank : ∀ᶠ w in 𝓝 w₀, ∀ j, matrixInProof_43 w j ∈ T.Ω ∧ q (matrixInProof_43 w j) = σ w ∧ T.p (matrixInProof_43 w j) 1 = c j) :
    DifferentiableAt ℂ (fun w => evalEqCoeff_2 (l := l) (fun z => F (σ w, z)) (matrixInProof_43 w)) w₀ := by
  unfold evalEqCoeff_2
  refine differentiableAtGtSum _ fun s _ => DifferentiableAt.const_mul ?_ _
  exact differentiableAtGtMatrix hsh hP hF hσ hw₀
    (matrixInProof_43 := fun w j => matrixInProof_43 w (s (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))
    (c := fun j => c (s (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))
    (continuousAt_pi.2 fun j => continuousAt_pi.1 hc _) (logHeightLeFinrank.mono fun w hw j => hw _)

theorem differentiableAtGtMatrixDet (hsh : FderivMvPolynomialCondition) {Y : Type} [TopologicalSpace Y] {T : SpaceMvPolynomialIsCoveringMapOnData Y 2}
    (hT : T.MvPolynomialEvalCondition) {g : ℕ} {h : Fin g → Y → ℂ} (hh : ∀ i, T.OpensDifferentiableAtToMulData (h i))
    {matrixInProof_43 : Space 1 → Fin g → Y} {c : Fin g → ℂ} {w₀ : Space 1} (hc : ContinuousAt matrixInProof_43 w₀)
    (logHeightLeFinrank : ∀ᶠ w in 𝓝 w₀, ∀ j, matrixInProof_43 w j ∈ T.Ω ∧ T.p (matrixInProof_43 w j) = ![w 0, c j]) :
    DifferentiableAt ℂ (fun w => matrixDet_35 h (matrixInProof_43 w)) w₀ :=
  differentiableAtGtDet (M := fun w => Matrix.of fun i j => h i (matrixInProof_43 w j)) fun i j =>
    differentiableAtGt_12 hsh hT (hh i) (continuousAt_pi.1 hc j) (differentiableAtGtSpace (c j) w₀)
      (logHeightLeFinrank.mono fun w hw => hw j)

theorem finProdFinEquivMatrixDet {Y : Type} {g l : ℕ} (h : Fin g → Y → ℂ) (y : Fin g → Y) :
    evalEqCoeff_2 (l := l) (fun z : Fin (l * g) → Y => ∏ j, h (finProdFinEquiv.symm j).2 (z j)) y =
      matrixDet_35 h y ^ l := by
  unfold evalEqCoeff_2 matrixDet_35
  have key : ∀ s : Fin l → Equiv.Perm (Fin g),
      (∏ j : Fin (l * g), h (finProdFinEquiv.symm j).2
        (y (s (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))) =
        ∏ m, ∏ i, h i (y (s m i)) := by
    intro s
    rw [Equiv.prod_comp finProdFinEquiv.symm (fun p => h p.2 (y (s p.1 p.2))),
      Fintype.prod_prod_type]
  simp_rw [key, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (m : Fin l) (τ : Equiv.Perm (Fin g)) =>
    (Equiv.Perm.sign τ : ℂ) * ∏ i, h i (y (τ i)))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Matrix.det_transpose,
    Matrix.det_apply]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

end hbasisFderivIdentity

theorem hbasisFderivIdentity : ModelConditionCondition_82 := by
  intro hL hBEImpl hPL hAB g l B Y _ _ C T q h H hS hh hbasis t
  classical
  have hsh := hL.fderivIdentity_2
  have hslImpl := hL.slice
  have hC := hS.1
  have hT := hS.2.1
  have hTsubC := hS.2.2.2.1
  obtain ⟨hP, hFinProdFinEquiv_10, hPx⟩ := hPL (l * g) B Y C T q hS
  by_cases hNeInProof : (C.detLogIff t).Nonempty
  swap
  · refine ⟨fun _ => 0, fun O σ _ => differentiableOn_const (0 : ℂ),
      fun x hx => absurd ⟨x, hx⟩ hNeInProof, ?_⟩
    simp [SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric]
  obtain ⟨x₀, hByIdentity_22, hByIdentity_271⟩ := hNeInProof
  obtain ⟨-, -, logCurveArea, -, hLogIdentity_191⟩ := hPx x₀ hByIdentity_22
  set P := consMvPolynomial_2 C T q (l * g) with hPdef
  set S := P.slice (Pi.single 0 (C.p x₀ 0)) with hSdef
  let pairIdentity : B × (Fin (l * g) → Y) → ℂ := fun z => ∏ j, h (finProdFinEquiv.symm j).2 (z.2 j)
  let f : B × (Fin (l * g) → Y) → ℂ := fun z => if z ∈ S.Ω then pairIdentity z else 0
  have rEqZero : P.OpensDifferentiableAtToMulData pairIdentity := by
    intro O σ hσ w hw
    have hO : O ∈ 𝓝 w := hσ.1.mem_nhds hw
    refine DifferentiableAt.differentiableWithinAt ?_
    show DifferentiableAt ℂ (fun w => ∏ j, h (finProdFinEquiv.symm j).2 ((σ w).2 j)) w
    refine hbasisFderivIdentity.differentiableAtGtProd _ fun j _ => ?_
    refine hbasisFderivIdentity.differentiableAtGt_12 hsh hT (hh _) (ρ := fun w => (σ w).2 j)
      (A := fun w => ![w 0, w j.succ])
      ((continuous_apply j).continuousAt.comp
        (continuous_snd.continuousAt.comp (hσ.2.1.continuousAt hO)))
      (hbasisFderivIdentity.differentiableAtGtSpace_2 0 j.succ w) ?_
    filter_upwards [hO] with v hvImpl
    obtain ⟨⟨-, h2⟩, h3⟩ := hσ.2.2 v hvImpl
    have hPowBound_74 : C.p (σ v).1 0 = v 0 := by simpa [hPdef, consMvPolynomial_2] using congrFun h3 0
    have h3s : T.p ((σ v).2 j) 1 = v j.succ := by
      simpa [hPdef, consMvPolynomial_2] using congrFun h3 j.succ
    refine ⟨(h2 j).1, ?_⟩
    funext i
    fin_cases i
    · show T.p ((σ v).2 j) 0 = v 0
      rw [(hTsubC _ (h2 j).1).2, (h2 j).2, hPowBound_74]
    · exact h3s
  have hcont0 : ContinuousOn pairIdentity P.Ω := (hsh _ _ P hP).2.2.2.2.2.1 pairIdentity rEqZero
  have hfSImpl : S.OpensDifferentiableAtToMulData f := by
    intro O σ hσ
    refine (((hslImpl _ _ P hP).2 _ logCurveArea).2.2.1 pairIdentity rEqZero O σ hσ).congr fun w hw => ?_
    have hm : σ w ∈ S.Ω := (hσ.2.2 w hw).1
    simp only [Function.comp_apply, f, if_pos hm]
  have hfm : S.eNNRealLeMetric (fun z => ‖f z‖ₑ ^ 2) < ⊤ := by
    rw [hbasisFderivIdentity.ordIdentity S (g' := fun z => ‖pairIdentity z‖ₑ ^ 2)
      fun z hz => by simp only [f, if_pos hz]]
    rw [hLogIdentity_191 (fun z => ‖pairIdentity z‖ₑ ^ 2) ((ENNReal.continuous_pow 2).comp_continuousOn
      (continuous_enorm.comp_continuousOn hcont0))]
    have hfin : (C.detLogIff (C.p x₀)).Finite := hC.2.2.2 _
    have := hfin.to_subtype
    have := Fintype.ofFinite (C.detLogIff (C.p x₀))
    rw [tsum_fintype]
    refine ENNReal.sum_lt_top.2 fun x' _ => ?_
    exact (hAB g l Y (mvPolynomialAeval_12 C T q x'.1) h (H x'.1) (hPx x'.1 x'.2.1).1
      (hbasis x'.1 x'.2.1)).2.1
  have hByIdentity_761 : f ∈ S.countableLeIntermediateField 0 := by
    refine ⟨hfSImpl, fun z hz => by simp only [f, if_neg hz], ?_⟩
    simpa using hfm
  obtain ⟨F, hPullIdentity_5, hFf⟩ := hBEImpl (l * g) _ P (C.p x₀ 0) hP logCurveArea f hByIdentity_761
  obtain ⟨hOfReal_4, -, hAddLeNNReal⟩ := hPullIdentity_5
  have hFc : ContinuousOn F P.Ω := (hsh _ _ P hP).2.2.2.2.2.1 F hOfReal_4
  let wt : B → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (Real.exp (-(2 * Real.log (1 + ‖C.p x 0‖ ^ 2))))
  let m : B → ℝ≥0∞ := fun x =>
    (existsSubalgebraAlgebraicIndependent (mvPolynomialAeval_12 C T q x) (l * g)).eNNRealLeMetric fun y => ‖F (x, y)‖ₑ ^ 2
  have hValueNonneg_64 : ∀ x, wt x ≠ 0 := fun x => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hENNRealDistinct_3 : ∀ x, wt x ≠ ⊤ := fun x => ENNReal.ofReal_ne_top
  have hk : C.eNNRealLeMetric (fun x => m x * wt x) < ⊤ := by
    have hG : ContinuousOn (fun z => ‖F z‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-(2 * Real.log (1 + ‖P.p z 0‖ ^ 2))))) P.Ω := by
      refine hbasisFderivIdentity.continuousOnGtENNReal hFc ?_
      have hp : ContinuousOn (fun z => P.p z 0) P.Ω :=
        (continuous_apply 0).comp_continuousOn (hsh _ _ P hP).1
      refine Real.continuous_exp.comp_continuousOn (ContinuousOn.neg (continuousOn_const.mul ?_))
      refine ContinuousOn.log
        (continuousOn_const.add ((continuous_norm.comp_continuousOn hp).pow 2)) ?_
      intro z _
      positivity
    have h1 := hFinProdFinEquiv_10 _ hG
    calc C.eNNRealLeMetric (fun x => m x * wt x) = P.eNNRealLeMetric (fun z => ‖F z‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-(2 * Real.log (1 + ‖P.p z 0‖ ^ 2))))) := by
          rw [h1]
          congr 1
          funext x
          rw [← hbasisFderivIdentity.mulIdentity_1347 _ _ (hENNRealDistinct_3 x)]
          congr 1
      _ < ⊤ := hAddLeNNReal
  have K1 : ∀ x ∈ C.Ω, m x < ⊤ → ∃ finiteIndexInProof : ℂ, (∀ y : Fin g → Y,
      (∀ j, y j ∈ (mvPolynomialAeval_12 C T q x).Ω) →
        evalEqCoeff_2 (l := l) (fun z => F (x, z)) y = finiteIndexInProof * hbasisFderivIdentity.matrixDet_35 h y ^ l) ∧
      ENNReal.ofReal (‖finiteIndexInProof‖ ^ 2 * (H x).det.re ^ l) ≤ g.factorial ^ l * m x := by
    intro x hx hm
    obtain ⟨hFs, -, -, reflInProof_11, -⟩ := hPx x hx
    obtain ⟨-, -, h3⟩ := hAB g l Y (mvPolynomialAeval_12 C T q x) h (H x) hFs (hbasis x hx)
    obtain ⟨finiteIndexInProof, h4, h5⟩ := h3 (fun z => F (x, z)) (reflInProof_11 F hOfReal_4) hm
    exact ⟨finiteIndexInProof, h4, h5⟩
  have SubmoduleCardCondition_3 : ∀ x ∈ C.Ω, ∀ y y' : Fin g → Y, (∀ j, y j ∈ (mvPolynomialAeval_12 C T q x).Ω) →
      (∀ j, y' j ∈ (mvPolynomialAeval_12 C T q x).Ω) →
      evalEqCoeff_2 (l := l) (fun z => F (x, z)) y * hbasisFderivIdentity.matrixDet_35 h y' ^ l =
        evalEqCoeff_2 (l := l) (fun z => F (x, z)) y' * hbasisFderivIdentity.matrixDet_35 h y ^ l := by
    intro x hx y y' hy hy'
    obtain ⟨O, σ, hσ, hxO, hOneLeAlgebraMap⟩ := hbasisFderivIdentity.xIdentity_214 hsh hC hx
    obtain ⟨matrixInProof_43, hMatrix_46, hMatrix_44, hMatrix_42⟩ := hbasisFderivIdentity.matrixEqContinuousAt hsh hS hσ hxO (y := y)
      fun j => ⟨(hy j).1, (hy j).2.trans hOneLeAlgebraMap.symm⟩
    obtain ⟨hFinProdFinEquiv_9, hFinProdFinEquiv_13, hFinProdFinEquiv_12, hFinProdFinEquiv_11⟩ := hbasisFderivIdentity.matrixEqContinuousAt hsh hS hσ hxO (y := y')
      fun j => ⟨(hy' j).1, (hy' j).2.trans hOneLeAlgebraMap.symm⟩
    have e1 : ∀ᶠ w in 𝓝 (C.p x), ∀ j, matrixInProof_43 w j ∈ T.Ω ∧ q (matrixInProof_43 w j) = σ w ∧
        T.p (matrixInProof_43 w j) 1 = T.p (y j) 1 :=
      hMatrix_42.mono fun w hw j => ⟨(hw j).1, (hw j).2.1, by simp [(hw j).2.2]⟩
    have e1' : ∀ᶠ w in 𝓝 (C.p x), ∀ j, hFinProdFinEquiv_9 w j ∈ T.Ω ∧ q (hFinProdFinEquiv_9 w j) = σ w ∧
        T.p (hFinProdFinEquiv_9 w j) 1 = T.p (y' j) 1 :=
      hFinProdFinEquiv_11.mono fun w hw j => ⟨(hw j).1, (hw j).2.1, by simp [(hw j).2.2]⟩
    have d1 := hbasisFderivIdentity.differentiableAtGt_19 hsh hP hOfReal_4 hσ hxO hMatrix_44 e1
    have hAlgebraMapEqHd := hbasisFderivIdentity.differentiableAtGt_19 hsh hP hOfReal_4 hσ hxO hFinProdFinEquiv_12 e1'
    have d2 := hbasisFderivIdentity.differentiableAtGtMatrixDet hsh hT hh hMatrix_44
      (hMatrix_42.mono fun w hw j => ⟨(hw j).1, (hw j).2.2⟩)
    have hDistGtInl := hbasisFderivIdentity.differentiableAtGtMatrixDet hsh hT hh hFinProdFinEquiv_12
      (hFinProdFinEquiv_11.mono fun w hw j => ⟨(hw j).1, (hw j).2.2⟩)
    have hΦ := (d1.mul (hDistGtInl.pow l)).sub (hAlgebraMapEqHd.mul (d2.pow l))
    by_contra hNeInProof
    have h0 : evalEqCoeff_2 (l := l) (fun z => F (σ (C.p x), z)) (matrixInProof_43 (C.p x)) *
        hbasisFderivIdentity.matrixDet_35 h (hFinProdFinEquiv_9 (C.p x)) ^ l -
        evalEqCoeff_2 (l := l) (fun z => F (σ (C.p x), z)) (hFinProdFinEquiv_9 (C.p x)) *
        hbasisFderivIdentity.matrixDet_35 h (matrixInProof_43 (C.p x)) ^ l ≠ 0 := by
      rw [hOneLeAlgebraMap, hMatrix_46, hFinProdFinEquiv_13]
      exact sub_ne_zero.2 hNeInProof
    have logHeightLeFinrank := hΦ.continuousAt.eventually_ne h0
    have hbig : ∀ᶠ w in 𝓝 (C.p x), ∑' x' : C.detLogIff w, m x' * wt x' = ⊤ := by
      filter_upwards [logHeightLeFinrank, hMatrix_42, hFinProdFinEquiv_11, hσ.1.mem_nhds hxO] with w hw h1 h2 h3
      obtain ⟨h4, h5⟩ := hσ.2.2 w h3
      have hmem : σ w ∈ C.detLogIff w := ⟨h4, h5⟩
      refine eq_top_iff.2 (le_trans ?_ (ENNReal.le_tsum (⟨σ w, hmem⟩ : C.detLogIff w)))
      show ⊤ ≤ m (σ w) * wt (σ w)
      by_cases hm : m (σ w) = ⊤
      · rw [hm, ENNReal.top_mul (hValueNonneg_64 _)]
      · exfalso
        obtain ⟨finiteIndexInProof, hAevalIffEval, -⟩ := K1 (σ w) h4 (lt_top_iff_ne_top.2 hm)
        apply hw
        simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
        rw [hAevalIffEval _ fun j => ⟨(h1 j).1, (h1 j).2.1⟩, hAevalIffEval _ fun j => ⟨(h2 j).1, (h2 j).2.1⟩]
        ring
    obtain ⟨V, hVsub, hVo, hxV⟩ := _root_.mem_nhds_iff.1 hbig
    have hpos : 0 < volume V := hVo.measure_pos volume ⟨_, hxV⟩
    have htop : C.eNNRealLeMetric (fun x => m x * wt x) = ⊤ := by
      refine eq_top_iff.2 ?_
      calc (⊤ : ℝ≥0∞) = ∫⁻ w, V.indicator (fun _ => ⊤) w := by
            rw [lintegral_indicator_const hVo.measurableSet, ENNReal.top_mul hpos.ne']
        _ ≤ C.eNNRealLeMetric (fun x => m x * wt x) := by
            unfold SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric
            refine lintegral_mono fun w => ?_
            by_cases hw : w ∈ V
            · rw [Set.indicator_of_mem hw]
              exact (hVsub hw).ge
            · rw [Set.indicator_of_notMem hw]
              exact bot_le
    exact hk.ne htop
  have hgood : ∀ x ∈ C.Ω, ∃ y : Fin g → Y, (∀ j, y j ∈ (mvPolynomialAeval_12 C T q x).Ω) ∧
      hbasisFderivIdentity.matrixDet_35 h y ≠ 0 := fun x hx =>
    (hAB g l Y (mvPolynomialAeval_12 C T q x) h (H x) (hPx x hx).1 (hbasis x hx)).1
  have hFinProdFinEquiv_2 : ∃ ξ : B → ℂ, ∀ x ∈ C.Ω, ∀ y : Fin g → Y, (∀ j, y j ∈ (mvPolynomialAeval_12 C T q x).Ω) →
      hbasisFderivIdentity.matrixDet_35 h y ≠ 0 →
        ξ x = evalEqCoeff_2 (l := l) (fun z => F (x, z)) y / hbasisFderivIdentity.matrixDet_35 h y ^ l := by
    refine ⟨fun x => if hx : ∃ y : Fin g → Y, (∀ j, y j ∈ (mvPolynomialAeval_12 C T q x).Ω) ∧
      hbasisFderivIdentity.matrixDet_35 h y ≠ 0 then evalEqCoeff_2 (l := l) (fun z => F (x, z)) hx.choose /
        hbasisFderivIdentity.matrixDet_35 h hx.choose ^ l else 0, fun x hx y hy hd => ?_⟩
    have he : ∃ y : Fin g → Y, (∀ j, y j ∈ (mvPolynomialAeval_12 C T q x).Ω) ∧
        hbasisFderivIdentity.matrixDet_35 h y ≠ 0 := ⟨y, hy, hd⟩
    simp only [dif_pos he]
    obtain ⟨h1, h2⟩ := he.choose_spec
    rw [div_eq_div_iff (pow_ne_zero _ h2) (pow_ne_zero _ hd)]
    exact SubmoduleCardCondition_3 x hx _ _ h1 hy
  obtain ⟨ξ, hξ⟩ := hFinProdFinEquiv_2
  refine ⟨ξ, ?_, ?_, ?_⟩
  ·
    intro O σ hσ w₀ hw₀
    have hO : O ∈ 𝓝 w₀ := hσ.1.mem_nhds hw₀
    obtain ⟨hx, -⟩ := hσ.2.2 w₀ hw₀
    obtain ⟨y, hy, hd⟩ := hgood _ hx
    obtain ⟨matrixInProof_43, hMatrix_46, hMatrix_44, hMatrix_42⟩ := hbasisFderivIdentity.matrixEqContinuousAt hsh hS hσ hw₀ (y := y)
      fun j => ⟨(hy j).1, (hy j).2⟩
    have e1 : ∀ᶠ w in 𝓝 w₀, ∀ j, matrixInProof_43 w j ∈ T.Ω ∧ q (matrixInProof_43 w j) = σ w ∧
        T.p (matrixInProof_43 w j) 1 = T.p (y j) 1 :=
      hMatrix_42.mono fun w hw j => ⟨(hw j).1, (hw j).2.1, by simp [(hw j).2.2]⟩
    have hA := hbasisFderivIdentity.differentiableAtGt_19 hsh hP hOfReal_4 hσ hw₀ hMatrix_44 e1
    have hD := hbasisFderivIdentity.differentiableAtGtMatrixDet hsh hT hh hMatrix_44
      (hMatrix_42.mono fun w hw j => ⟨(hw j).1, (hw j).2.2⟩)
    have hd0Impl : hbasisFderivIdentity.matrixDet_35 h (matrixInProof_43 w₀) ≠ 0 := by rw [hMatrix_46]; exact hd
    have hDl : DifferentiableAt ℂ (fun w => hbasisFderivIdentity.matrixDet_35 h (matrixInProof_43 w) ^ l) w₀ :=
      hD.pow l
    have hx0 : hbasisFderivIdentity.matrixDet_35 h (matrixInProof_43 w₀) ^ l ≠ 0 := pow_ne_zero _ hd0Impl
    have hR : DifferentiableAt ℂ (fun w => evalEqCoeff_2 (l := l) (fun z => F (σ w, z)) (matrixInProof_43 w) /
        hbasisFderivIdentity.matrixDet_35 h (matrixInProof_43 w) ^ l) w₀ := by
      simp only [div_eq_mul_inv]
      exact hA.mul (hDl.fun_inv hx0)
    refine (hR.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hO, hMatrix_42, hD.continuousAt.eventually_ne hd0Impl] with w hw h1 h2
    exact hξ _ (hσ.2.2 w hw).1 _ (fun j => ⟨(h1 j).1, (h1 j).2.1⟩) h2
  ·
    intro x hxt
    obtain ⟨hx, hxp⟩ := hxt
    obtain ⟨y, hy, hd⟩ := hgood x hx
    rw [hξ x hx y hy hd]
    have hpx : C.p x = C.p x₀ := hxp.trans hByIdentity_271.symm
    have halt : evalEqCoeff_2 (l := l) (fun z => F (x, z)) y = hbasisFderivIdentity.matrixDet_35 h y ^ l := by
      rw [← hbasisFderivIdentity.finProdFinEquivMatrixDet h y]
      unfold evalEqCoeff_2
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      have hmem : (x, fun j => y (s (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))
          ∈ S.Ω := by
        refine ⟨⟨hx, fun j => ⟨(hy _).1, (hy _).2⟩⟩, ?_⟩
        simp [hPdef, consMvPolynomial_2, hpx]
      beta_reduce
      rw [hFf hmem]
      simp only [f, pairIdentity, if_pos hmem]
    rw [halt, div_self (pow_ne_zero _ hd)]
  ·
    refine lt_of_le_of_lt (hbasisFderivIdentity.sumLeSumOfSubsetOfNonnegLogNonnegLe C
      (g' := fun x => (g.factorial ^ l : ℝ≥0∞) * (m x * wt x)) ?_) ?_
    · intro x hx
      by_cases hm : m x = ⊤
      · rw [hm, ENNReal.top_mul (hValueNonneg_64 x), ENNReal.mul_top (pow_ne_zero _ (by
          exact_mod_cast (Nat.factorial_pos g).ne'))]
        exact le_top
      · obtain ⟨finiteIndexInProof, hAevalIffEval, hb⟩ := K1 x hx (lt_top_iff_ne_top.2 hm)
        obtain ⟨y, hy, hd⟩ := hgood x hx
        have he : ξ x = finiteIndexInProof := by
          rw [hξ x hx y hy hd, hAevalIffEval y hy, mul_div_assoc, div_self (pow_ne_zero _ hd), mul_one]
        rw [he, div_eq_mul_inv, ENNReal.ofReal_mul' (by positivity), ← mul_assoc]
        refine mul_le_mul' hb (le_of_eq ?_)
        have hb1 : 0 < 1 + ‖C.p x 0‖ ^ 2 := by positivity
        show ENNReal.ofReal ((1 + detIdentity (C.p x)) ^ 2)⁻¹ =
          ENNReal.ofReal (Real.exp (-(2 * Real.log (1 + ‖C.p x 0‖ ^ 2))))
        congr 1
        have hn : detIdentity (C.p x) = ‖C.p x 0‖ ^ 2 := by simp [detIdentity]
        rw [hn, Real.exp_neg, show 2 * Real.log (1 + ‖C.p x 0‖ ^ 2) =
          Real.log ((1 + ‖C.p x 0‖ ^ 2) ^ 2) by rw [Real.log_pow]; norm_num,
          Real.exp_log (by positivity)]
    · rw [hbasisFderivIdentity.mulIdentity_92 C _ (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))]
      exact ENNReal.mul_lt_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)).lt_top hk

end Arithmetic.MilnorWood.FormsL2Norm

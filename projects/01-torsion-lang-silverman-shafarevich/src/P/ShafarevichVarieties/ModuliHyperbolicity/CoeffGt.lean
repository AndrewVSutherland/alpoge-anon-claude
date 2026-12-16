import P.ShafarevichVarieties.ModuliHyperbolicity.Frames

noncomputable section
open MvPolynomial Matrix
open scoped InnerProductSpace
namespace SmoothHypersurfaces.Hodge

theorem SpanBoundArithmeticActionCondition.starIdentity {R V W : Type} [Ring R] [Algebra ℂ R] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (a y : V →ₗ[ℂ] R) (φ : R →ₗ[ℂ] W) (K : R) :
    ∃ (B₁ : V →ₗ[ℂ] V →ₗ[ℂ] W) (B₂ : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] W), ∀ ζ ξ, φ (y ξ - (y ξ * K * a ζ + a ζ * K * y ξ) +
      (y ξ * K * a ζ * K * a ζ + a ζ * K * y ξ * K * a ζ + a ζ * K * a ζ * K * y ξ)) = φ (y ξ) + B₁ ζ ξ + B₂ ζ ζ ξ := by
  refine ⟨LinearMap.mk₂ ℂ (fun ζ ξ => -φ (y ξ * K * a ζ + a ζ * K * y ξ)) ?_ ?_ ?_ ?_, LinearMap.mk₂ ℂ (fun ζ η => φ ∘ₗ (LinearMap.mulRight ℂ (K * a ζ * K * a η) +
    LinearMap.mulLeft ℂ (a ζ * K) ∘ₗ LinearMap.mulRight ℂ (K * a η) + LinearMap.mulLeft ℂ (a ζ * K * a η * K)) ∘ₗ y) ?_ ?_ ?_ ?_, fun ζ ξ => ?_⟩
  · intros
    simp only [map_add, mul_add, add_mul]
    abel
  · intros
    simp only [map_add, map_smul, mul_smul_comm, smul_mul_assoc, smul_add, smul_neg]
  · intros
    simp only [map_add, mul_add, add_mul]
    abel
  · intros
    simp only [map_add, map_smul, mul_smul_comm, smul_mul_assoc, smul_add, smul_neg]
  · intros
    ext
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, map_add, mul_add, add_mul]
    abel
  · intros
    ext
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, map_add, map_smul, mul_smul_comm, smul_mul_assoc, smul_add]
  · intros
    ext
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, map_add, mul_add, add_mul]
    abel
  · intros
    ext
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, map_add, map_smul, mul_smul_comm, smul_mul_assoc, smul_add]
  · simp only [LinearMap.mk₂_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, map_add, map_neg, sub_eq_add_neg, mul_assoc]

theorem SpanBoundArithmeticActionCondition.ackBound {K C s t : ℝ} (k : 0 ≤ K) (c : 0 ≤ C) (a : 0 ≤ s) (b : 0 ≤ t) :
    20 * (K * s) ^ 3 * t ≤ 20 * K ^ 3 * (1 + C) * s ^ 3 * t ∧ 20 * (C * t) * (K * s) ^ 3 ≤ 20 * K ^ 3 * (1 + C) * s ^ 3 * t := by
  have p : 0 ≤ 20 * K ^ 3 * s ^ 3 * t := by positivity
  constructor <;> nlinarith [mul_nonneg p c]

variable {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
def SpanBoundArithmeticActionCondition.matrixIdentity_5 {r : ℕ} (b : Fin r → S) : Module.End ℂ S →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ where
  toFun := algebraMapLeMul b
  map_add' _ _ := Matrix.ext fun _ _ => inner_add_right _ _ _
  map_smul' _ _ := Matrix.ext fun _ _ => inner_smul_right _ _ _
def SpanBoundArithmeticActionCondition.coeffGt (M : ModelInProof n S) : addSubmonoidInProof n →ₗ[ℂ] Module.End ℂ S where
  toFun := M.A
  map_add' _ _ := by simp only [ModelInProof.A, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [ModelInProof.A, Derivation.map_smul, _root_.map_smul, mul_smul_comm, Finset.smul_sum, RingHom.id_apply]

theorem uniformFrames : NormedAddCommGroupInnerProduct_3 → AddSubmonoidCondition → AddSubmonoidPderivCondition → AddSubmonoidIsFormCondition_4 → UniformImpl → AddSubmonoidIsHomogeneousCondition_5 → AddSubmonoidIsFormCondition → FramesImpl → AddSubmonoidCoeffCondition →
    AddSubmonoidIsFormCondition_3 → AddSubmonoidIsFormCondition_5 → AddSubmonoidMatrixCondition_3 := by
  intro toSubmoduleInProof_2 isNonarchimedeanFactorial sh mvPolynomialSubring un he polynomialMvPolynomial fr _ arrGt traceEqZero n d d2
  have d1 : 1 ≤ d := one_le_two.trans d2
  obtain ⟨S, _, _, ⟨M⟩⟩ := toSubmoduleInProof_2 n
  by_cases ex : ∃ F : addSubmonoidInProof n, IsFormImpl d F
  swap
  · exact ⟨0, 0, fun F _ _ f => (ex ⟨F, f⟩).elim, fun F _ f => (ex ⟨F, f⟩).elim, fun F _ f => (ex ⟨F, f⟩).elim, fun F f => (ex ⟨F, f⟩).elim⟩
  obtain ⟨F₀, f₀⟩ := ex
  have hh : ∀ F, IsFormImpl d F → ∃ h : ConeFintypeDecEqLabelData S, h.D = M.D F ∧ h.D' = M.D' F := fun F f => he n S M d F d2 f.1 (mvPolynomialSubring n S M d F d2 f)
  have : Nonempty (ConeFintypeDecEqLabelData S) := (hh F₀ f₀).nonempty
  choose! h h1 h2 using hh
  have s0 : ∀ ζ : addSubmonoidInProof n, 0 ≤ size ζ := fun ζ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have isOpenMemTarget : ∀ F, IsFormImpl d F → ∃ K C δ : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ 0 < δ ∧ ∀ ζ : addSubmonoidInProof n, ζ.IsHomogeneous d →
      (∀ u v, ‖⟪v, M.m ζ u⟫_ℂ‖ ≤ C * size ζ * valuationLeOne (h F).D (h F).D' v * valuationLeOne (h F).D (h F).D' u) ∧ (size ζ < δ → IsFormImpl d (F + ζ) ∧
        EndKahlerShiftKahlerData (h F) (h (F + ζ)) (M.P F) (M.P' F) (M.m ζ) (M.m' ζ) (M.A ζ) (M.A' ζ) (K * size ζ)) := fun F f => by
    obtain ⟨C, c, u⟩ := un n S M d F d2 (mvPolynomialSubring n S M d F d2 f)
    obtain ⟨δ, δ0, ε, -, o⟩ := arrGt n d F d1 f
    have g : 0 < (h F).γ + 1 := add_pos_of_nonneg_of_pos (h F).hValueNonneg_12 one_pos
    have k := mul_pos g c
    have a := isNonarchimedeanFactorial n S M F
    have b := sh n S M F
    simp only [← h1 F f, ← h2 F f] at u a b
    refine ⟨_, C, min δ (1 / 4 / (((h F).γ + 1) * C)), k.le, c.le, lt_min δ0 (by positivity), fun ζ z => ⟨fun x y => (u ζ z x y).2.2, fun l => ?_⟩⟩
    have f' := (o ζ z (l.trans_le (min_le_left _ _))).1
    refine ⟨f', a, (b ζ).1, (h1 _ f').trans (b ζ).2.1, (h2 _ f').trans (b ζ).2.2.1, mul_nonneg k.le (s0 ζ), ((lt_div_iff₀' k).1 (l.trans_le (min_le_right _ _))).le,
      fun x => (mul_le_mul_of_nonneg_left (u ζ z x x).1 g.le).trans_eq (by ring), fun x => (mul_le_mul_of_nonneg_left (u ζ z x x).2.1 g.le).trans_eq (by ring)⟩
  choose! b hb using fun F (f : IsFormImpl d F) => (fr S).1 (h F) _ (traceEqZero n d (fun F => Module.finrank ℂ (LinearMap.range (h F).H)) d1 (fun F f => by
    obtain ⟨K, C, δ, -, -, δ0, q⟩ := isOpenMemTarget F f
    exact ⟨δ, δ0, fun ζ z l => ((fr S).2 _ _ _ _ _ _ _ _ _ ((q ζ z).2 l).2).1⟩) F F₀ f f₀)
  have t := fun F f => polynomialMvPolynomial n S M d _ F (h F) (b F) d1 f (h1 F f) (hb F f)
  refine ⟨_, fun F => SpanBoundArithmeticActionCondition.matrixIdentity_5 (b F) ∘ₗ M.m.toLinearMap, fun F ξ η f => (t F f).1 ξ η, fun F ξ f z => ((t F f).2 ξ z).1, fun F ξ f z => ((t F f).2 ξ z).2, fun F f => ?_⟩
  obtain ⟨K, C, δ, k, c, δ0, q⟩ := isOpenMemTarget F f
  obtain ⟨B₁, B₂, e⟩ := SpanBoundArithmeticActionCondition.starIdentity (SpanBoundArithmeticActionCondition.coeffGt M) M.m.toLinearMap (SpanBoundArithmeticActionCondition.matrixIdentity_5 (b F)) ((h F).D' * (h F).G)
  refine ⟨B₁, B₂, 20 * K ^ 3 * (1 + C), δ, by positivity, δ0, fun ζ z l => ?_⟩
  obtain ⟨f', N⟩ := (q ζ z).2 l
  obtain ⟨U, V, ⟨u, v, w⟩, x⟩ := ((fr S).2 _ _ _ _ _ _ _ _ _ N).2 _ _ _ (hb F f) (hb _ f')
  have p := fun β : Fin (Module.finrank ℂ (LinearMap.range (h F₀).H)) → ℂ => (SpanBoundArithmeticActionCondition.ackBound k c (s0 ζ) (t := detIdentity β) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).1
  refine ⟨U, V, ⟨u, fun β => (v β).trans (add_le_add le_rfl (p β)), fun β => (w β).trans (add_le_add le_rfl (p β))⟩, fun ξ y i j => ?_⟩
  refine le_trans ?_ ((x (M.m ξ) _ (h1 _ f' ▸ (sh n S M (F + ζ) ξ).1.rangeNatDegree_2.symm) (q ξ y).1 i j).trans (SpanBoundArithmeticActionCondition.ackBound k c (s0 ζ) (s0 ξ)).2)
  exact (congrArg (fun Y => ‖(Vᴴ * algebraMapLeMul (b (F + ζ)) (M.m ξ) * U - Y) i j‖) (e ζ ξ)).ge

end SmoothHypersurfaces.Hodge

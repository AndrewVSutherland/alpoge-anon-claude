import P.PureShimuraBounds.ZariskiClosureBounds.ExplicitInequalities
import P.PureShimuraBounds.ZariskiClosureBounds.PriorityExample
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight
import P.PureShimuraVarieties.ShimuraDatumOperations.ResidualByPow
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.EqFalseIffHqTheory
open PureShimura PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.ShimuraDatumOperations Matrix
open PureShimuraBounds (submoduleInProof_31 ContainsSpecialLinearImpl submoduleCompletion ElimCardValuationSubringCondition)
variable {D D' E E' : Dt} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem addIdentity_917 (h : SubgroupZModCondition_2 e) (x y : MatrixMvPolynomialCondition D.n ℚ) (x' y' : MatrixMvPolynomialCondition D'.n ℚ) :
    degreeOfEqMinpoly e x x' ⬝ᵥ isKillingDistinct E.L ℚ *ᵥ degreeOfEqMinpoly e y y' = x ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ y + x' ⬝ᵥ isKillingDistinct D'.L ℚ *ᵥ y' := by
  rw [L.traceIdentity, L.traceIdentity, L.traceIdentity, h.1, h.1, eIdentity_5, trace, ← e.sum_comp, Fintype.sum_sum_type]
  simp only [diag_apply, fromBlocksIdentity_6, fromBlocks_apply₁₁, fromBlocks_apply₂₂, trace]
theorem wittVector_3 {e' : Fin D.n ⊕ Fin E.n ≃ Fin E'.n} (h : SubgroupZModCondition_2 e) (h' : SubgroupZModCondition_2 e') :
    ∃ U : CoeffConstantZeroCondition E'.n, E'.Sub U ∧ E'.MatrixSubmoduleCondition U 2 ∧ ∀ a b c, degreeOfEqMinpoly e' a (degreeOfEqMinpoly e b c) ∈ submoduleInProof_2 U ↔ a = b := by
  obtain ⟨U, m⟩ : ∃ U : CoeffConstantZeroCondition E'.n, ∀ a b c, degreeOfEqMinpoly e' a (degreeOfEqMinpoly e b c) ∈ U ↔ a = b :=
    ⟨LinearMap.eqLocus (LinearMap.funLeft ℚ ℚ fun i => e' (.inl i)) (LinearMap.funLeft ℚ ℚ fun i => e' (.inr (e (.inl i)))), fun a b c => by
      simp only [LinearMap.mem_eqLocus, funext_iff, LinearMap.funLeft_apply, ShimuraDatumOperations.inlIdentity_8, ShimuraDatumOperations.inrIdentity_3]⟩
  have o : ∀ {α : Type} (z : MatrixMvPolynomialCondition E'.n α), ∃ a b c, z = degreeOfEqMinpoly e' a (degreeOfEqMinpoly e b c) := fun z => by
    obtain ⟨a, y, rfl⟩ := uIdentity_2 (e := e') z
    obtain ⟨b, c, rfl⟩ := uIdentity_2 (e := e) y
    exact ⟨a, b, c, rfl⟩
  refine ⟨U, fun x p x' p' => ?_, ⟨two_pos, fun z => ?_⟩, fun a b c => ?_⟩
  · obtain ⟨a, b, c, rfl⟩ := o x
    obtain ⟨a', b', c', rfl⟩ := o x'
    rw [h'.1, surjectiveMulVecEq, h.1, surjectiveMulVecEq, m, (m _ _ _).1 p, (m _ _ _).1 p']
  · obtain ⟨a, b, c, rfl⟩ := o z
    have k : ∀ a b c, zeroLocusGt (degreeOfEqMinpoly e' a (degreeOfEqMinpoly e b c)) = degreeOfEqMinpoly e' (zeroLocusGt a) (degreeOfEqMinpoly e (zeroLocusGt b) (zeroLocusGt c)) := fun a b c =>
      (letIToAlgebraGt Int.cast).trans (congrArg _ (letIToAlgebraGt Int.cast))
    refine ⟨degreeOfEqMinpoly e' (a + b) (degreeOfEqMinpoly e (a + b) (c + c)), by rw [k, m], fun x p => ?_⟩
    obtain ⟨a', b', c', rfl⟩ := o x
    rw [show _ - _ = degreeOfEqMinpoly e' (zeroLocusGt a - zeroLocusGt b) (degreeOfEqMinpoly e (zeroLocusGt b - zeroLocusGt a) 0) from funext fun i => by
      obtain ⟨j | j, rfl⟩ := e'.surjective i
      · simp [zeroLocusGt, ShimuraDatumOperations.inlIdentity_8]; ring
      · obtain ⟨j | j, rfl⟩ := e.surjective j <;> simp [zeroLocusGt, ShimuraDatumOperations.inlIdentity_8, ShimuraDatumOperations.inrIdentity_3] <;> ring, addIdentity_917 h', addIdentity_917 h, (m _ _ _).1 p]
    simp only [sub_dotProduct, zero_dotProduct]
    ring
  · simp only [L.toRMemSubmodule, letIToAlgebraGt, m]
    exact ⟨fun k => funext fun i => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
      rw [map_sub]; exact sub_eq_zero.2 (congrFun (k φ) i)), fun k φ => by rw [k]⟩
theorem algebraicIndependentIff_2 {α : Matrix (Fin D'.n) (Fin D.n) ℚ} (h : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) (k : ∀ y ∈ D.X, matrixInProof_4 α *ᵥ y + 0 ∈ D'.X) :
    submoduleInProof_31 D D' α 0 := by
  refine ⟨h, ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩, k⟩
  have b : D'.Sub ⊥ := fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨b, zero_mem _⟩ : D'.subDep 0 ≤ ⊥) u), mulVec_zero]
theorem leTransExacts {R : ℕ} (b : ContainsSpecialLinearImpl R) (p : Prop) [Decidable p] : PureShimuraBounds.IsAlgebraicSubringCondition R (if p then 1 else 0 : ℚ) := by
  have : 1 ≤ R := le_trans (by decide) b
  split_ifs
  exacts [by simpa using PureShimuraBounds.AckLeAckLtAckRightTheory.subringInProof_14 (K := ℚ) (c := 1) (by simpa using this) this, PureShimuraBounds.AckLeAckLtAckRightTheory.subringCard this]
theorem normLeDeriv (y : MatrixMvPolynomialCondition D.n ℝ) : matrixInProof_4 (1 : FlipCondition D.n ℚ) *ᵥ y + 0 = y := by simp [matrixInProof_4]
theorem subalgebraIdentity_16 (h : SubgroupZModCondition_2 e) : ∃ α : Matrix (Fin D'.n) (Fin E.n) ℚ, submoduleInProof_31 E D' α 0 ∧ (∀ R, ContainsSpecialLinearImpl R → PureShimuraBounds.subalgebraInProof_3 R α) ∧
    ∀ x x', matrixInProof_4 α *ᵥ degreeOfEqMinpoly e x x' + 0 = x' := by
  obtain ⟨α, a⟩ : ∃ α : Matrix (Fin D'.n) (Fin E.n) ℚ, ∀ i j, α i j = if e (.inr i) = j then 1 else 0 := ⟨of _, fun _ _ => rfl⟩
  have k : ∀ x x', α *ᵥ degreeOfEqMinpoly e x x' = x' := fun x x' => funext fun i => by simp [a, mulVec, dotProduct, ShimuraDatumOperations.inrIdentity_3]
  have k' : ∀ x x', matrixInProof_4 α *ᵥ degreeOfEqMinpoly e x x' + 0 = x' := fun x x' => funext fun i => by
    simp [a, matrixInProof_4, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ), ShimuraDatumOperations.inrIdentity_3]
  refine ⟨α, algebraicIndependentIff_2 (fun x => ext_iff_mulVec.2 fun z => ?_) fun y u => ?_, fun R b i j => a i j ▸ leTransExacts b _, k'⟩
  · obtain ⟨x, x', rfl⟩ := uIdentity_2 (e := e) x
    obtain ⟨z, z', rfl⟩ := uIdentity_2 (e := e) z
    rw [← mulVec_mulVec, ← mulVec_mulVec, h.1, surjectiveMulVecEq, k, k, k]
  · obtain ⟨x, x', rfl⟩ := uIdentity_2 (e := e) y
    rw [k']
    exact ((h.2.1 _ _).1 u).2
open PureShimuraBounds.K
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
variable {F : ℕ → ℕ} (g : submoduleCompletion F) {R : ℕ} (b : ContainsSpecialLinearImpl R) {κ ι a c d : Type} [Fintype κ] [Fintype ι] [Fintype a] [Fintype c] [Fintype d]
include g b
theorem mulEqSupport_4 (n1 : Fintype.card κ ≤ R) (n2Impl : Fintype.card ι ≤ R) (toNNRealSubmodule : Fintype.card a ≤ R) (powBoundInProof_3 : Fintype.card c ≤ R) (addLePow : Fintype.card d ≤ R)
    (α : ι → κ →₀ ℕ) (n : ∀ i k, α i k ≤ R) {H : (κ × d → ℂ) → Prop} {G : (d → ℂ) × (a → ℂ) → Prop} {G' : (d → ℂ) × (c → ℂ) → Prop}
    (h : ElimCardValuationSubringCondition R H) (k : ElimCardValuationSubringCondition R G) (k' : ElimCardValuationSubringCondition R G') : ElimCardValuationSubringCondition (F^[40] R) fun z : (ι × a → ℂ) × (c → ℂ) => ∃ (u : κ → ℂ) (v : d → ℂ) (w : a → ℂ),
      H (fun i => u i.1 * v i.2) ∧ G (v, w) ∧ G' (v, z.2) ∧ ∀ i, z.1 i = (∏ k ∈ (α i.1).support, u k ^ α i.1 k) * w i.2 := by
  have := SubringEqvCondition.monoMvPolynomial ForAllDataInProof.intermediateFieldInProof_11 g b
  have : mulIdentity (monoMvPolynomial g b) (Fintype.card κ) 0 := ⟨n1⟩
  have : mulIdentity (monoMvPolynomial g b) (Fintype.card ι) 0 := ⟨n2Impl⟩
  have : mulIdentity (monoMvPolynomial g b) (Fintype.card a) 0 := ⟨toNNRealSubmodule⟩
  have : mulIdentity (monoMvPolynomial g b) (Fintype.card c) 0 := ⟨powBoundInProof_3⟩
  have : mulIdentity (monoMvPolynomial g b) (Fintype.card d) 0 := ⟨addLePow⟩
  have : ∀ i k, mulIdentity (monoMvPolynomial g b) (α i k) 0 := fun i k => ⟨n i k⟩
  have := (logDet.subringLinearMap (s := monoMvPolynomial g b) h).comp
  have := (logDet.subringLinearMap (s := monoMvPolynomial g b) k).comp
  have := (logDet.subringLinearMap (s := monoMvPolynomial g b) k').comp
  exact aMembership_2 (monoMvPolynomial g b) 40
theorem powGt_54 (n1 : Fintype.card κ ≤ R) (powBoundInProof_3 : Fintype.card c ≤ R) {G : (κ → ℂ) × (c → ℂ) → Prop} (k : ElimCardValuationSubringCondition R G) :
    ElimCardValuationSubringCondition (F^[9] R) fun x => ∃ y, G (x, y) := by
  have := SubringEqvCondition.monoMvPolynomial ForAllDataInProof.intermediateFieldInProof_11 g b
  have : mulIdentity (monoMvPolynomial g b) (Fintype.card κ) 0 := ⟨n1⟩
  have : mulIdentity (monoMvPolynomial g b) (Fintype.card c) 0 := ⟨powBoundInProof_3⟩
  have := (logDet.subringLinearMap (s := monoMvPolynomial g b) k).comp
  exact aMembership_2 (monoMvPolynomial g b) 9
end MixedShimuraBounds.EqFalseIffHqTheory

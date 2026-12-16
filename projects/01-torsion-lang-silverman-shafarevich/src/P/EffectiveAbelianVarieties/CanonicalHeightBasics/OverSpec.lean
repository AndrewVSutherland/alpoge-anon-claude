import P.EffectiveAbelianVarieties.InterpolationDeterminants.AckAddSubgroup
set_option autoImplicit false

namespace CanonicalHeights.P.DualCondition
open Matrix
variable {ι κ : Type} (δ : Q →+* Q) {x x' y y' z : ι → Q}
theorem subIsSymm (h : IdealIndRenameBindData x y) : IdealIndRenameBindData y x := by
  obtain ⟨c, a, e⟩ := h
  exact ⟨c⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem algebraicIndependentEqZero (h : IdealIndRenameBindData x y) (h' : IdealIndRenameBindData y z) : IdealIndRenameBindData x z := by
  obtain ⟨c, a, e⟩ := h
  obtain ⟨c', a', e'⟩ := h'
  exact ⟨c * c', mul_ne_zero a a', by rw [e, e', smul_smul]⟩
theorem aevalEquivEqMinpoly (h : IdealIndRenameBindData x y) : IdealIndRenameBindData (δ ∘ x) (δ ∘ y) := by
  obtain ⟨c, a, rfl⟩ := h
  exact ⟨δ c, (_root_.map_ne_zero δ).2 a, funext fun i => δ.map_mul c (y i)⟩
theorem valuationStrictBound [Fintype κ] (M : Matrix ι κ Q) (h : ∀ i j, δ (M i j) = M i j) (v : κ → Q) : M *ᵥ (δ ∘ v) = δ ∘ (M *ᵥ v) := funext fun i => by
  show ∑ j, M i j * δ (v j) = δ (∑ j, M i j * v j)
  rw [_root_.map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [δ.map_mul, h]
theorem finsuppAntidiagIffDegree (e : ℕ) (x : ι → Q) : optionEquivLeftEqZero e (δ ∘ x) = δ ∘ optionEquivLeftEqZero e x := funext fun w => (_root_.map_prod δ (fun s => x (w s)) Finset.univ).symm
theorem mapMulMulNeZeroEq (x : ι → Q) (y : κ → Q) : evalEqSum (δ ∘ x) (δ ∘ y) = δ ∘ evalEqSum x y := funext fun p => (δ.map_mul (x p.1) (y p.2)).symm
theorem prodIdentity_5 [Fintype ι] (L : matrixInProof_18 ι) (h : IdealIndRenameBindData x x') (h' : IdealIndRenameBindData y y') : IdealIndRenameBindData (castGtNeSec L x y) (castGtNeSec L x' y') := by
  obtain ⟨c, a, rfl⟩ := h
  obtain ⟨c', a', rfl⟩ := h'
  refine ⟨c * c * (c' * c'), mul_ne_zero (mul_ne_zero a a) (mul_ne_zero a' a'), Eq.trans (congrArg (L *ᵥ ·) (funext fun p => ?_)) (mulVec_smul L _ _)⟩
  simp only [evalEqSum, optionEquivLeftEqZero, Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul]
  ring
theorem matrixInProof_26 (h : IdealIndRenameBindData (evalEqSum x y) (evalEqSum x' y')) (x0 : x ≠ 0) (y0Impl : y ≠ 0) : IdealIndRenameBindData x x' := by
  obtain ⟨c, -, e⟩ := h
  obtain ⟨j, hj⟩ := Function.ne_iff.1 y0Impl
  have q : x = (c * y' j / y j) • x' := funext fun i => by
    have w : x i * y j = c * (x' i * y' j) := congrFun e (i, j)
    show x i = c * y' j / y j * x' i
    rw [div_mul_eq_mul_div, eq_div_iff hj, w]
    ring
  exact ⟨_, fun a => x0 (by rw [q, a, zero_smul]), q⟩
end CanonicalHeights.P.DualCondition

open CanonicalHeights.P.DualCondition in
theorem CanonicalHeights.P.overSpec (minpolyIdentity : CanonicalHeights.CharZeroCardCondition) : CanonicalHeights.FiniteDimensionalFinrankCondition := by
  intro ι T D _ _ _ k R β x ξ τ m γ hγ
  obtain ⟨L₀, G, q, -⟩ := minpolyIdentity ι T D k R β x ξ τ m
  obtain ⟨L, hL, isUnitComap⟩ : ∃ L : CanonicalHeights.matrixInProof_18 ι, (∀ i j, L i j ∈ k) ∧ CanonicalHeights.MatrixAckData x L := by
    obtain ⟨c, matrixInProof_23, hx⟩ := q.exact
    exact ⟨c • L₀, fun i j => k.mul_mem matrixInProof_23 (q.subalgebraInProof_26 i j), m.ext _ hx⟩
  have nz : ∀ (δ : Q →+* Q) a, δ ∘ x a ≠ 0 := fun δ a z => isUnitComap.ne a (funext fun i => (_root_.map_eq_zero δ).1 (congrFun z i))
  have ex : ∀ δ : Q →+* Q, (∀ z ∈ k, δ z = z) → ∀ a, ∃ b, IdealIndRenameBindData (δ ∘ x a) (x b) := fun δ h a => (q.cut _ (nz δ a)).1 (by
    rw [finsuppAntidiagIffDegree, valuationStrictBound δ G fun i j => h _ (q.subalgebraInProof_106 i j), (q.cut _ (isUnitComap.ne a)).2 ⟨a, 1, one_ne_zero, (one_smul _ _).symm⟩]
    exact funext fun _ => δ.map_zero)
  choose ρ hρ using ex γ.toRingHom hγ
  choose σ hσ using ex γ.symm.toRingHom fun z a => γ.injective ((γ.apply_symm_apply z).trans (hγ z a).symm)
  have l : ∀ a, σ (ρ a) = a := fun a => m.inj _ _ (CanonicalHeights.P.DualCondition.algebraicIndependentEqZero (subIsSymm (hσ _)) (by
    have := aevalEquivEqMinpoly γ.symm.toRingHom (subIsSymm (hρ a))
    rwa [show γ.symm.toRingHom ∘ γ.toRingHom ∘ x a = x a from funext fun i => γ.symm_apply_apply _] at this))
  have r : ∀ a, ρ (σ a) = a := fun a => m.inj _ _ (CanonicalHeights.P.DualCondition.algebraicIndependentEqZero (subIsSymm (hρ _)) (by
    have := aevalEquivEqMinpoly γ.toRingHom (subIsSymm (hσ a))
    rwa [show γ.toRingHom ∘ γ.symm.toRingHom ∘ x a = x a from funext fun i => γ.apply_symm_apply _] at this))
  have ad : ∀ a b, ρ (a + b) = ρ a + ρ b := fun a b => m.inj _ _ (CanonicalHeights.P.DualCondition.algebraicIndependentEqZero (subIsSymm (hρ _)) (matrixInProof_26 (y' := x (ρ a - ρ b)) (by
    have := prodIdentity_5 L (hρ a) (hρ b)
    rw [castGtNeSec, finsuppAntidiagIffDegree, finsuppAntidiagIffDegree, mapMulMulNeZeroEq, valuationStrictBound γ.toRingHom L fun i j => hγ _ (hL i j)] at this
    rw [mapMulMulNeZeroEq]
    exact CanonicalHeights.P.DualCondition.algebraicIndependentEqZero (subIsSymm (aevalEquivEqMinpoly _ (isUnitComap.add a b))) (CanonicalHeights.P.DualCondition.algebraicIndependentEqZero this (isUnitComap.add _ _))) (nz γ.toRingHom (a + b)) (nz γ.toRingHom (a - b))))
  exact ⟨⟨⟨ρ, σ, l, r⟩, ad⟩, fun a => subIsSymm (hρ a)⟩

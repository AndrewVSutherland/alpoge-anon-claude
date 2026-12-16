module
public import P.ThetaNullHeights.PDerivationLifts.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight
open PDerivationLifts Matrix

variable {k : Type} [Field k] {𝒮 : UltrafilterTendstoTendstoCharZero k} {T : Type} [CommRing T] [Algebra k T] (M : ModelInProof 𝒮 T)

theorem updateColIdentity (l : RankFuncCarrier 𝒮) (ω : M.subgroupGtArithmeticAction.formsImpl) :
    evalEqUniv M l ω = (updateCol (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
      M.funcDualNumber.form (l.2 i) (j.elim 0 fun b => M.subgroupGtArithmeticAction.formsInProof (M.funcDualNumber.func (l.1 b)))) none
      fun i => M.funcDualNumber.form (l.2 i) ω).det := by
  unfold evalEqUniv
  congr 1
  ext i j
  cases j <;> simp [updateCol_apply]

theorem addIdentity_333 (l : RankFuncCarrier 𝒮) (ω ω' : M.subgroupGtArithmeticAction.formsImpl) : evalEqUniv M l (ω + ω') = evalEqUniv M l ω + evalEqUniv M l ω' := by
  have h : (fun i => M.funcDualNumber.form (l.2 i) (ω + ω')) =
      (fun i => M.funcDualNumber.form (l.2 i) ω) + fun i => M.funcDualNumber.form (l.2 i) ω' :=
    funext fun i => map_add _ _ _
  rw [updateColIdentity, updateColIdentity, updateColIdentity M l ω', h, det_updateCol_add]

theorem mulIdentity_722 (l : RankFuncCarrier 𝒮) (t : T) (ω : M.subgroupGtArithmeticAction.formsImpl) : evalEqUniv M l (t • ω) = t * evalEqUniv M l ω := by
  have h : (fun i => M.funcDualNumber.form (l.2 i) (t • ω)) = t • fun i => M.funcDualNumber.form (l.2 i) ω :=
    funext fun i => map_smul _ _ _
  rw [updateColIdentity, updateColIdentity, h, det_updateCol_smul]

def formsInProof_6 (l : RankFuncCarrier 𝒮) : M.subgroupGtArithmeticAction.formsImpl →ₗ[T] T where
  toFun := evalEqUniv M l
  map_add' := addIdentity_333 M l
  map_smul' := mulIdentity_722 M l

@[simp] theorem formsIdentity_5 (l : RankFuncCarrier 𝒮) (ω : M.subgroupGtArithmeticAction.formsImpl) : formsInProof_6 M l ω = evalEqUniv M l ω := rfl

theorem valueEqZero_316 (l : RankFuncCarrier 𝒮) (z : M.subgroupGtArithmeticAction.specialisesLeLogHeight 𝒮.order) :
    evalEqUniv M l (M.subgroupGtArithmeticAction.formsInProof z) = 0 := by
  have h := M.formForms (fun j => Option.elim (finSuccEquiv 𝒮.rank j) z fun b => M.funcDualNumber.func (l.1 b))
    fun i => l.2 (finSuccEquiv 𝒮.rank i)
  rw [evalEqUniv, ← det_submatrix_equiv_self (finSuccEquiv 𝒮.rank)]
  convert h using 2
  ext i j
  simp only [submatrix_apply, of_apply]
  cases finSuccEquiv 𝒮.rank j <;> rfl

theorem rankIdentity_5 {T' : Type} [CommRing T'] [Algebra k T'] {M' : ModelInProof 𝒮 T'}
    {φ : M.subgroupGtArithmeticAction.OnFunMatrixMatrixOnFunData M'.subgroupGtArithmeticAction} {u v : T'} (hc : M.funcDualNumber.OnFunFuncCondition M'.funcDualNumber φ u v) (l : RankFuncCarrier 𝒮)
    (ω : M.subgroupGtArithmeticAction.formsImpl) : φ.mvPolynomialInProof_36 (evalEqUniv M l ω) = u ^ 𝒮.rank * v ^ (𝒮.rank + 1) * evalEqUniv M' l (φ.push ω) := by
  have hdiff : ∀ γ j, φ.mvPolynomialInProof_36 (M.funcDualNumber.form γ (M.subgroupGtArithmeticAction.formsInProof (M.funcDualNumber.func j))) =
      v * u * M'.funcDualNumber.form γ (M'.subgroupGtArithmeticAction.formsInProof (M'.funcDualNumber.func j)) := by
    intro γ j
    have hz : (⟨φ.onFun (M.funcDualNumber.func j), φ.onFunMembership (M.funcDualNumber.func j).2⟩ :
        M'.subgroupGtArithmeticAction.specialisesLeLogHeight 𝒮.order) = u • M'.funcDualNumber.func j := Subtype.ext (hc.1 j)
    rw [hc.2, φ.pushEqForms, hz, map_smul, map_smul, smul_eq_mul, mul_assoc]
  have hM : φ.mvPolynomialInProof_36.mapMatrix (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
      M.funcDualNumber.form (l.2 i) (j.elim ω fun b => M.subgroupGtArithmeticAction.formsInProof (M.funcDualNumber.func (l.1 b)))) =
      Matrix.of fun i j => (Option.elim j v fun _ => v * u) *
        (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
          M'.funcDualNumber.form (l.2 i) (j.elim (φ.push ω) fun b => M'.subgroupGtArithmeticAction.formsInProof (M'.funcDualNumber.func (l.1 b)))) i j := by
    ext i (_ | b)
    · simp [hc.2]
    · simp [hdiff]
  rw [evalEqUniv, RingHom.map_det, hM, det_mul_row, Fintype.prod_option]
  simp only [Option.elim, Finset.prod_const, Finset.card_univ, Fintype.card_fin, evalEqUniv]
  ring

end Arithmetic.AbelianHeights.ThetaNullHeight

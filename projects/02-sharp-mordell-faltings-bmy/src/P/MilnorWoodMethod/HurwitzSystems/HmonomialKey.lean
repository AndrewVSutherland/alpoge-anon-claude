import P.MilnorWoodMethod.HurwitzSystems.OrderAndNormalFormInputs

namespace Arithmetic.MilnorWood.MarkedCurves.TranspositionSystemsProof
open _root_.Arithmetic.MilnorWood.Order _root_.Arithmetic.MilnorWood.TranspositionSystems Equiv

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma orderDualNumberEq (hW : ForAllDataGenCondition) {ε ε' : Fin (d + 2) → Sym2 V}
    (φ : MulAut (Order.DualNumberInProof (d + 2)))
    (h : ∀ v i, subalgebraMatrixInl ε v (φ (gen i)) = subalgebraMatrixInl ε' v (φ (gen i))) (v : V) (g : Order.DualNumberInProof (d + 2)) :
    subalgebraMatrixInl ε v g = subalgebraMatrixInl ε' v g := by
  have hmul : ∀ (η : Fin (d + 2) → Sym2 V) w (x y : Order.DualNumberInProof (d + 2)),
      subalgebraMatrixInl η w (x * y) = subalgebraMatrixInl η (subalgebraMatrixInl η w x) y := fun η w x y => (((hW d V η w).2.2.2.2 x).1 y).1
  have honeImpl : ∀ (η : Fin (d + 2) → Sym2 V) w, subalgebraMatrixInl η w 1 = w := fun η w => (hW d V η w).2.1
  have hx : φ.symm g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := _))) := by
    rw [PresentedGroup.closure_range_of]; trivial
  rw [← φ.apply_symm_apply g]
  generalize φ.symm g = x at hx ⊢
  revert v
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact fun v => h v i
  | one => intro v; rw [map_one, honeImpl, honeImpl]
  | mul x y _ _ hx hy => intro v; rw [map_mul, hmul, hmul, hx v, hy]
  | inv x _ hx =>
    intro v
    rw [map_inv]
    calc subalgebraMatrixInl ε v (φ x)⁻¹ = subalgebraMatrixInl ε' (subalgebraMatrixInl ε' (subalgebraMatrixInl ε v (φ x)⁻¹) (φ x)) (φ x)⁻¹ := by
          rw [← hmul, mul_inv_cancel, honeImpl]
      _ = subalgebraMatrixInl ε' v (φ x)⁻¹ := by rw [← hx, ← hmul, inv_mul_cancel, honeImpl]

omit [Fintype V] in
private lemma vIdentity_17 {e : Sym2 V} {x : V} (hx : x ∉ e) : matrixGeneralLinearGroup e x = x := by
  induction e using Sym2.ind with
  | _ p q =>
    simp only [Sym2.mem_iff, not_or] at hx
    change swap p q x = x
    exact swap_apply_of_ne_of_ne hx.1 hx.2

omit [Fintype V] in
private lemma oneIdentity_221 {e : Sym2 V} (h : e.IsDiag) : matrixGeneralLinearGroup e = 1 := by
  induction e using Sym2.ind with
  | _ p q =>
    rw [Sym2.mk_isDiag_iff] at h
    subst h
    change swap p p = 1
    rw [swap_self]
    rfl

omit [Fintype V] in
private lemma isDiag_2 {e : Sym2 V} (h : matrixGeneralLinearGroup e = 1) : e.IsDiag := by
  induction e using Sym2.ind with
  | _ p q =>
    rw [Sym2.mk_isDiag_iff]
    have hp : swap p q p = p := by
      have := congrArg (fun σ : Perm V => σ p) h
      exact this
    rw [swap_apply_left] at hp
    exact hp.symm

omit [DecidableEq V] [Fintype V] in
private lemma eIdentity_30 {e : Sym2 V} {x : V} (h : e.IsDiag) (hx : x ∈ e) : e = s(x, x) := by
  induction e using Sym2.ind with
  | _ p q =>
    rw [Sym2.mk_isDiag_iff] at h
    subst h
    rw [Sym2.mem_iff, or_self] at hx
    rw [hx]

private lemma eIdentity_20 (hC : PrimeDepCondition_2) {e e' : Sym2 V} (he : ¬e.IsDiag)
    (h : matrixGeneralLinearGroup e' = matrixGeneralLinearGroup e) : e' = e :=
  congrFun ((hC 0 V fun _ => e).2.2 (fun _ => e') (fun _ => he) fun _ => h) 0

private lemma genEqV (hW : ForAllDataGenCondition) (η : Fin (d + 2) → Sym2 V) (v : V)
    (c : Order.DualNumberInProof (d + 2)) (k : Fin (d + 2)) (hx : matrixGeneralLinearGroup (η k) (subalgebraMatrixInl η v c⁻¹) = subalgebraMatrixInl η v c⁻¹) :
    subalgebraMatrixInl η v (c⁻¹ * gen k * c) = v := by
  have hmul : ∀ w (x y : Order.DualNumberInProof (d + 2)), subalgebraMatrixInl η w (x * y) = subalgebraMatrixInl η (subalgebraMatrixInl η w x) y :=
    fun w x y => (((hW d V η w).2.2.2.2 x).1 y).1
  rw [mul_assoc, hmul v c⁻¹, hmul _ (gen k) c, ((hW d V η _).2.2.2.1 k).1, hx, ← hmul,
    inv_mul_cancel, (hW d V η v).2.1]

private lemma genEqOne_3 (hW : ForAllDataGenCondition) (η : Fin (d + 2) → Sym2 V) (v : V)
    (c : Order.DualNumberInProof (d + 2)) (k : Fin (d + 2)) (hx : subalgebraMatrixInl η v c⁻¹ ∉ η k) :
    endInProof_2 η v (c⁻¹ * gen k * c) = 1 := by
  have hmul : ∀ w (x y : Order.DualNumberInProof (d + 2)),
      endInProof_2 η w (x * y) = endInProof_2 η w x * endInProof_2 η (subalgebraMatrixInl η w x) y :=
    fun w x y => (((hW d V η w).2.2.2.2 x).1 y).2
  have hVIdentity : ∀ w (x y : Order.DualNumberInProof (d + 2)), subalgebraMatrixInl η w (x * y) = subalgebraMatrixInl η (subalgebraMatrixInl η w x) y :=
    fun w x y => (((hW d V η w).2.2.2.2 x).1 y).1
  have hk := (hW d V η (subalgebraMatrixInl η v c⁻¹)).2.2.2.1 k
  have h1 : endInProof_2 η (subalgebraMatrixInl η v c⁻¹) (gen k) = 1 := by simp [hk.2, hx]
  rw [mul_assoc, hmul v c⁻¹, hmul _ (gen k) c, h1, one_mul, hk.1,
    vIdentity_17 hx, ← hmul, inv_mul_cancel, (hW d V η v).2.2.1]

theorem hmonomialKey : CMFieldPropertiesCondition := by
  intro uniformMordellCountSharpEqRoot d V _ _ ε π φ ε' hφ hVIdentity hmonomial
  have hW := uniformMordellCountSharpEqRoot.arithmeticCondition_4
  have hC := uniformMordellCountSharpEqRoot.arithmeticCondition_13
  have hTopInProof_2 := uniformMordellCountSharpEqRoot.normalFormInProof
  have hSC := uniformMordellCountSharpEqRoot.arithmeticCondition_26
  have key : ∀ π : Perm (Fin (d + 2)), ∃ ψ ε'', RedAlgebraMapMapAlgebraMapOnFunData π ψ ∧ NullCondition ψ ε ε'' := by
    refine uniformMordellCountSharpEqRoot.normalFormInProof_2 (d + 2) _ ⟨1, ε, ?_, (hC d V ε).1⟩ ?_
    · intro p
      have : ({q | (1 : Perm (Fin (d + 2))) p < q ∧ (1 : Perm (Fin (d + 2)))⁻¹ q < p} :
          Finset (Fin (d + 2))) = ∅ := by
        ext q; simp only [Perm.coe_one, id_eq, inv_one, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.notMem_empty, iff_false, not_and, not_lt]
        exact fun h => h.le
      rw [this]
      simp [cardLeAdd, matrixNeNatAbs]
    · rintro π a b hab hlt ⟨ψ, ε'', hψ, hcar⟩
      obtain ⟨σ, hσ⟩ := (hTopInProof_2 (d + 2) a b).1 hab
      have hNeInProof : a ≠ b := by intro h; rw [h] at hab; omega
      refine ⟨σ * ψ, Function.update (Function.update ε'' b (ε'' a)) a ((ε'' b).map (matrixGeneralLinearGroup (ε'' a))),
        ((hTopInProof_2 (d + 2) a b).2 σ hσ).2 π ψ hlt hψ, ?_⟩
      refine ((hC d V ε).2.1 ψ ε'' hcar).2.1 σ _ (hSC d V ε'' a b σ _ hσ ?_ ?_ ?_)
      · rw [Function.update_of_ne hNeInProof.symm, Function.update_self]
      · rw [Function.update_self]
      · intro i hia hib
        rw [Function.update_of_ne hia, Function.update_of_ne hib]
  obtain ⟨ψ, ε'', hψ, hcar⟩ := key π
  have hφψ : φ = ψ := by
    apply MulEquiv.toMonoidHom_injective
    apply PresentedGroup.ext
    intro p
    change φ (gen p) = ψ (gen p)
    rw [hφ p, hψ p]
  subst hφψ
  have shrinkInProof : ∀ v g, subalgebraMatrixInl ε' v g = subalgebraMatrixInl ε'' v g := by
    refine orderDualNumberEq hW φ fun v i => ?_
    rw [hVIdentity v i, (hcar.2 v (gen i)).1, ((hW d V ε v).2.2.2.1 i).1]
  have hLeast : ∀ i, matrixGeneralLinearGroup (ε' i) = matrixGeneralLinearGroup (ε'' i) := by
    intro i; ext v
    rw [← ((hW d V ε' v).2.2.2.1 i).1, ← ((hW d V ε'' v).2.2.2.1 i).1, shrinkInProof]
  suffices edgeInProof_7 : ∀ i, ε' (π i) = ε'' (π i) by
    have : ε' = ε'' := funext fun k => by simpa using edgeInProof_7 (π⁻¹ k)
    rw [this]
    exact hcar
  intro i
  by_cases hnd : (ε'' (π i)).IsDiag
  swap
  · exact eIdentity_20 hC hnd (hLeast _)
  have hToListEqSublist : (ε' (π i)).IsDiag := by
    by_contra h
    rw [eIdentity_20 hC h (hLeast _).symm] at hnd
    exact h hnd
  obtain ⟨c, hInjectiveEqMvPolynomial⟩ : ∃ c, φ (gen i) = c⁻¹ * gen (π i) * c := ⟨_, hφ i⟩
  have hdi : (ε i).IsDiag := by
    apply isDiag_2
    ext v
    rw [Perm.coe_one, id_eq, ← ((hW d V ε v).2.2.2.1 i).1, ← (hcar.2 v (gen i)).1, hInjectiveEqMvPolynomial]
    refine genEqV hW ε'' v c (π i) ?_
    rw [oneIdentity_221 hnd, Perm.coe_one, id_eq]
  obtain ⟨w, hwi⟩ : ∃ w, w ∈ ε i := by
    induction h : ε i using Sym2.ind with
    | _ p q => exact ⟨p, Sym2.mem_mk_left p q⟩
  have h' := hmonomial i hdi w hwi
  have hgen : gen i ≠ (1 : Order.DualNumberInProof (d + 2)) := by
    intro h
    rw [h, map_one, (hW d V ε' w).2.2.1] at h'
    exact h' rfl
  have h'' : endInProof_2 ε'' w (φ (gen i)) ≠ 1 := by
    intro h
    have := ((hcar.2 w (gen i)).2.1).1 h
    simp only [((hW d V ε w).2.2.2.1 i).2, hwi, ↓reduceIte] at this
    exact hgen this
  have hx'' : subalgebraMatrixInl ε'' w c⁻¹ ∈ ε'' (π i) := by
    by_contra hx
    exact h'' (hInjectiveEqMvPolynomial ▸ genEqOne_3 hW ε'' w c (π i) hx)
  have hx' : subalgebraMatrixInl ε'' w c⁻¹ ∈ ε' (π i) := by
    rw [← shrinkInProof]
    by_contra hx
    exact h' (hInjectiveEqMvPolynomial ▸ genEqOne_3 hW ε' w c (π i) hx)
  rw [eIdentity_30 hnd hx'', eIdentity_30 hToListEqSublist hx']

end Arithmetic.MilnorWood.MarkedCurves.TranspositionSystemsProof

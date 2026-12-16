import P.ShafarevichVarieties.ModuliHyperbolicity.Frames
set_option autoImplicit false

open MvPolynomial
open scoped InnerProductSpace
namespace SmoothHypersurfaces.Hodge
theorem elimSubmoduleAevalIffMap : CommuteMvPolynomialCondition → NormedAddCommGroupInnerProduct_21 → NormedAddCommGroupInnerProduct_25 → NormedAddCommGroupInnerProduct_16 → NormedAddCommGroupInnerProduct_23 → NormedAddCommGroupInnerProduct_19 → NormedAddCommGroupInnerProduct → NormedAddCommGroupInnerProduct_22 → NormedAddCommGroupInnerProduct_3 := by
  intro cm sq hSubringIdentity_2 elimSubmodule addBoundMinpolyIdentity om dg cr n
  obtain ⟨V, _, _, _, ε, ε', v, aevalIff_3, v1, hvImpl⟩ := cr n
  obtain ⟨S, _, _, co, s⟩ := sq (Fin n ⊕ Fin n) V
  obtain ⟨inj, ⟨c, c', π, o⟩, natDegreeEqQ⟩ := hSubringIdentity_2 _ V S co s
  choose L hL using natDegreeEqQ
  have al := elimSubmodule _ V S co c c' π s o
  obtain ⟨l, l1, l2Impl⟩ := dg _ V S co c c' π v s o
  have ext : ∀ X Y : Module.End ℂ S, (∀ u α, co (X u) α = co (Y u) α) → X = Y := fun X Y h => LinearMap.ext fun u => inj (funext (h u))
  have L2 : ∀ A B, L A * L B + L B * L A = L (A * B + B * A) := fun A B => ext _ _ fun u α => by simp [hL]
  have hLNonneg : L 0 = 0 := ext _ _ fun u α => by simp [hL]
  have L1 : L 1 = 1 := ext _ _ fun u α => by simp [hL]
  have IsOpenIsConnectedCondition : ∀ A j, Commute (L A) (c j) ∧ Commute (L A) (c' j) := fun A j => ⟨ext _ _ fun u α => by simp [hL, o.down], ext _ _ fun u α => by simp [hL, o.up]⟩
  have cc : ∀ i j, i ≠ j → Commute (c i) (c' j) := fun i j h => sub_eq_zero.1 ((al.hMulIdentity_5 i j).trans (if_neg h))
  obtain ⟨m, hm⟩ := cm _ _ (fun i => c' (.inl i) + c (.inr i)) fun i j =>
    ((al.comm' _ _).add_right (cc _ _ Sum.inr_ne_inl).symm).add_left ((cc _ _ Sum.inr_ne_inl).add_right (al.comm _ _))
  obtain ⟨m', hm'⟩ := cm _ _ (fun i => c (.inl i) + c' (.inr i)) fun i j =>
    ((al.comm _ _).add_right (cc _ _ Sum.inl_ne_inr)).add_left ((cc _ _ Sum.inl_ne_inr).symm.add_right (al.comm' _ _))
  obtain ⟨w, hw⟩ := (s.range (Pi.single 0 v)).2 fun j => (hasSum_single 0 fun α h => by simp [h]).summable
  have ad : ∀ g u u', ⟪m g u, u'⟫_ℂ = ⟪u, m' (map (starRingEnd ℂ) g) u'⟫_ℂ := fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => exact fun u u' => by rw [map_C, algHom_C, algHom_C, Module.algebraMap_end_apply, Module.algebraMap_end_apply, inner_smul_left, inner_smul_right]
    | add g h a b => exact fun u u' => by simp only [map_add, LinearMap.add_apply, inner_add_left, inner_add_right, a, b]
    | mul_X g i a =>
      intro u u'
      rw [map_mul, map_mul, map_X, mul_comm _ (X i), map_mul, hm, hm', Module.End.mul_apply, Module.End.mul_apply, a, LinearMap.add_apply, LinearMap.add_apply,
        inner_add_left, inner_add_right, al.adj _ u, (al.adj _).symm u]
  refine ⟨S, inferInstance, inferInstance, ⟨c, c', fun i => L (ε i), fun i => L (ε' i), π, m, fun g => m' (map (starRingEnd ℂ) g), w, l, al, addBoundMinpolyIdentity _ V S co c c' π s o,
    om _ V S co c c' π s o, ⟨fun i u u' => (s.inner _ _).unique ?_, fun i j => by rw [L2, aevalIff_3.anti, hLNonneg], fun i j => by rw [L2, aevalIff_3.hAddEqZero, hLNonneg], fun i j => ?_⟩,
    fun i j => ⟨(IsOpenIsConnectedCondition _ j).1, (IsOpenIsConnectedCondition _ j).2, IsOpenIsConnectedCondition _ j⟩, hm, ad, fun i => inj (funext fun α => ?_), fun i => inj (funext fun α => ?_), (l1 w).unique ?_,
    fun i u => (l1 _).unique ?_, l2Impl⟩⟩
  · simpa only [hL, aevalIff_3.adj i _ _] using s.inner u (L (ε' i) u')
  · rw [L2, aevalIff_3.aevalIff_3]
    split_ifs
    exacts [L1, hLNonneg]
  · rw [o.down, hw, Pi.single_eq_of_ne fun h => by simpa using congrFun h i]
    simp
  · by_cases h : α = 0 <;> simp [hL, hw, h, (hvImpl i).2]
  · have := hasSum_single (f := fun α : Fin n → ℕ => ⟪v, co w (Sum.elim α α)⟫_ℂ) 0 fun α h => by
      rw [hw, Pi.single_eq_of_ne fun e => h (funext fun i => congrFun e (.inl i)), inner_zero_right]
    simpa [hw, v1] using this
  · simp only [hL, ← (aevalIff_3.adj _).symm v, (hvImpl i).1, inner_zero_left]
    exact hasSum_zero
end SmoothHypersurfaces.Hodge

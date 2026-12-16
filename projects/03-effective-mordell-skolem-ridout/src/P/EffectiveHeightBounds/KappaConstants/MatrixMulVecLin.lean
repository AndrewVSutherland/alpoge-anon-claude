module
public import P.EffectiveHeightBounds.KappaConstants.Kappa33

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open Matrix Module

theorem succAboveIdentity {m : ℕ} (j : Fin (m + 1)) (i : Fin m) :
    inrCarrier (N := m + 1) j i = j.succAbove i := by
  ext
  simp only [inrCarrier, Fin.succAbove, Fin.lt_def, Fin.coe_castSucc]
  split_ifs <;> simp_all

theorem subgroupInProof_78 {R : Type} [CommRing R] {m : ℕ} (y : Fin m → Fin (m + 1) → R)
    (v : Fin (m + 1) → R) :
    ∑ j, subgroupInProof_22 (N := m + 1) y j * v j =
      (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → R)).det := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → R)).submatrix Fin.succ j.succAbove
      = Matrix.of fun b i => y b (inrCarrier (N := m + 1) j i) := by
    ext b i
    simp [succAboveIdentity]
  rw [h]
  simp only [subgroupInProof_22, Matrix.of_apply, Fin.cons_zero]
  exact mul_right_comm _ _ _

theorem subgroupInProof_71 {R : Type} [CommRing R] {m : ℕ} (y : Fin m → Fin (m + 1) → R)
    (b : Fin m) : subgroupInProof_22 (N := m + 1) y ⬝ᵥ y b = 0 := by
  rw [dotProduct, subgroupInProof_78]
  refine Matrix.det_zero_of_row_eq (Fin.succ_ne_zero b).symm ?_
  funext k
  simp

theorem subgroupInProof_81 {F : Type} [Field F] {m : ℕ} (y : Fin m → Fin (m + 1) → F)
    (hy : LinearIndependent F y) : subgroupInProof_22 (N := m + 1) y ≠ 0 := by
  have hlt : finrank F (Submodule.span F (Set.range y)) < finrank F (Fin (m + 1) → F) := by
    rw [finrank_span_eq_card hy, Module.finrank_fin_fun]
    simp
  obtain ⟨v, hvImpl⟩ : ∃ v, v ∉ Submodule.span F (Set.range y) := by
    by_contra h
    push_neg at h
    have htop : Submodule.span F (Set.range y) = ⊤ := eq_top_iff.2 fun v _ => h v
    rw [htop, finrank_top] at hlt
    exact lt_irrefl _ hlt
  have hli : LinearIndependent F (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → F) :=
    linearIndependent_finCons.2 ⟨hy, hvImpl⟩
  have hunit : IsUnit (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → F)) :=
    Matrix.linearIndependent_rows_iff_isUnit.1 hli
  have hdetImpl : (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → F)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero
  intro h0
  apply hdetImpl
  rw [← subgroupInProof_78, h0]
  simp

theorem matrixMulVecLin : LinearIndependentSubgroupCondition := by
  intro N F _ hN y hy ξ hξ hGt_13
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let L := (Matrix.of y : Matrix (Fin m) (Fin (m + 1)) F).mulVecLin
  have hrank : finrank F (LinearMap.range L) = m := by
    have h := Matrix.rank_eq_finrank_span_row (Matrix.of y : Matrix (Fin m) (Fin (m + 1)) F)
    unfold Matrix.rank at h
    rw [h]
    exact (finrank_span_eq_card hy).trans (Fintype.card_fin m)
  have hkerImpl : finrank F (LinearMap.ker L) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    rw [hrank, Module.finrank_fin_fun] at h
    omega
  have hmem : ∀ v : Fin (m + 1) → F, (∀ b, v ⬝ᵥ y b = 0) → v ∈ LinearMap.ker L := by
    intro v hvImpl
    rw [LinearMap.mem_ker]
    funext b
    change y b ⬝ᵥ v = 0
    rw [dotProduct_comm]
    exact hvImpl b
  have hPowEqDivPow := hmem ξ hGt_13
  have hxk := hmem (subgroupInProof_22 (N := m + 1) y) (subgroupInProof_71 y)
  have hNeInProof : (⟨ξ, hPowEqDivPow⟩ : LinearMap.ker L) ≠ 0 := fun h => hξ (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hNeInProof).1 hkerImpl ⟨_, hxk⟩
  have hc' : c • ξ = subgroupInProof_22 (N := m + 1) y := congrArg Subtype.val hc
  refine ⟨c, ?_, fun j => ?_⟩
  · rintro rfl
    apply subgroupInProof_81 y hy
    rw [← hc', zero_smul]
  · rw [← hc']
    simp

end Arithmetic.Roth.Subspace

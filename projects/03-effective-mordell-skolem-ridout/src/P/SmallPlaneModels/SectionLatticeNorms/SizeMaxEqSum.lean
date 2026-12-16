module
public import P.SmallPlaneModels.SectionLatticeNorms.AppendEquivFunUnique
public import P.SmallPlaneModels.SectionLatticeNorms.SizeMaxEqV
public import P.SmallPlaneModels.SectionLatticeNorms.SubmoduleInfinitePlaceLamNormLeData

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction
open Arithmetic.V.EffectiveForm NumberField AbcStatement

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {α : Type} [Fintype α]
  {e : α → K} {m : ℕ} {G : ℕ → ℕ} {i b : ℕ}

private theorem yEqZ_2 {L V : Type} [Field L] [AddCommGroup V] [Module L V] {M : ℕ} {β : Fin M → V}
    (hβ : LinearIndependent L β) {y z : Fin M → L}
    (h : ∑ j, y j • β j = ∑ j, z j • β j) : y = z := by
  have := Fintype.linearIndependent_iff.mp hβ (y - z) (by simp [sub_smul, Finset.sum_sub_distrib, h])
  exact funext fun j => sub_eq_zero.mp (this j)

private theorem sizeMaxEqSum_2 (hG : ValuationCondition G) (hα : Nat.card α ≤ G^[i] b) (hm : m ≤ G^[i] b) {M : ℕ}
    {β : Fin M → K} {T : (Fin m → α) → Fin M → F} (hT : ∀ τ j, ht (T τ j) ≤ J)
    (hTe : ∀ τ, ∏ l, e (τ l) = ∑ j, T τ j • β j) {w : K} (hw : SizeCondition_2 F J e m (G^[i] b) w) :
    ∃ y : Fin M → F, (∀ j, (sizeMax F J).size (y j) ≤ G^[i + 3] b) ∧ w = ∑ j, y j • β j := by
  obtain ⟨c, hc, rfl⟩ := hw
  refine ⟨fun j => ∑ τ, c τ * T τ j, fun j => ?_, ?_⟩
  · have hcard : (Finset.univ : Finset (Fin m → α)).card ≤ G^[i + 2] b :=
      hG.up (hG.univLePow (hG.powBoundInProof_262 (hG.cardLePow_4 hm) hα)) (by omega)
    refine (sizeMax F J).infinitePlaceLeLogHeight hG hcard fun τ _ => (sizeMax F J).mulLeMax hG (hG.up (hc τ) (by omega)) ?_
    have coefficientNormInProof : (sizeMax F J).size (T τ j) ≤ 1 :=
      sizeMaxIffMax.mpr (by rw [Nat.cast_one, one_mul]; exact (hT τ j).trans (le_max_right 1 J))
    exact coefficientNormInProof.trans hG.logBound_2
  · simp only [hTe, Finset.smul_sum, Finset.sum_smul, smul_smul]
    exact Finset.sum_comm

theorem AbelianVarietyCondition.sizeMaxEqSum (hG : ValuationCondition G) (he : AbelianVarietyCondition F m e J) (hα : Nat.card α ≤ G^[i] b)
    (hm : m ≤ G^[i] b) {ι : Type*} [Fintype ι] (hι : Nat.card ι ≤ G^[i] b) {u : ι → K} {w : K}
    (hu : ∀ a, SizeCondition_2 F J e m (G^[i] b) (u a)) (hw : SizeCondition_2 F J e m (G^[i] b) w)
    (h : w ∈ Submodule.span F (Set.range u)) :
    ∃ c : ι → F, (∀ a, (sizeMax F J).size (c a) ≤ G^[i + 10] b) ∧ w = ∑ a, c a • u a := by
  classical
  obtain ⟨M, β, hβ, hT⟩ := he
  choose T hTleImpl hTe using hT
  choose y hy hyeq using fun a => sizeMaxEqSum_2 hG hα hm hTleImpl hTe (hu a)
  obtain ⟨z, hz, hzeq⟩ := sizeMaxEqSum_2 hG hα hm hTleImpl hTe hw
  set A : Matrix (Fin M) ι F := Matrix.of fun j a => y a j
  have hYMembership : ∀ d : ι → F, ∑ a, d a • u a = ∑ j, (A.mulVec d) j • β j := by
    intro d
    simp only [hyeq, Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul, A, Matrix.of_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by rw [mul_comm]
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp h
  have hMulVecIdentity_3 : ∃ c, A.mulVec c = z := ⟨d, yEqZ_2 hβ (by rw [← hYMembership d, hd, hzeq])⟩
  obtain ⟨c, hc, hCNotMemAdjoin⟩ := sizeMaxEqV hG (i := i + 3) (A := A)
    (hG.up hι (by omega)) (fun k l => hy l k) hz hMulVecIdentity_3
  refine ⟨c, fun a => hG.up (hc a) (by omega), ?_⟩
  rw [hYMembership, hCNotMemAdjoin, ← hzeq]

end Arithmetic.CurveReduction

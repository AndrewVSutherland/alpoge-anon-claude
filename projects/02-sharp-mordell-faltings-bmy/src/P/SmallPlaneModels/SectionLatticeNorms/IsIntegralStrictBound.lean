module
public import P.SmallPlaneModels.SectionLatticeNorms.CHC
public import P.SmallPlaneModels.AdmissibleFamilies.ComputableArithmetic

@[expose] public section

noncomputable section

open NumberField Module
open Arithmetic.V.EffectiveForm

namespace Arithmetic.CurveReduction.MatrixPosDefCondition_2

private theorem discrNatAbs_5 {d c : ℕ} (hc : 1 ≤ c) : NumberFieldFinrankCondition_281 0 d c := by
  intro K _ _ _ E _ _ _ _ _ hE N M _ _
  have hD := discrBound_3 K
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hp : (1 : ℝ) ≤ ((discr K).natAbs : ℝ) ^ c := one_le_pow₀ hD
  have h1 : (1 : ℝ) ≤ c * ((discr K).natAbs : ℝ) ^ c := by nlinarith
  refine ⟨Fin 0, inferInstance, Module.finBasisOfFinrankEq K E hE, fun _ => 1, 1, 1,
    ⟨fun a => a.elim0, fun a => a.elim0, le_rfl, fun _ _ a => a.elim0, fun a => a.elim0,
      fun a => a.elim0⟩, le_rfl, ?_, h1⟩
  simpa using h1

private theorem logBoundSuccLe {G : ℕ → ℕ} (hG : ValuationCondition G) {b d : ℕ} (hd : d ≤ b) :
    ∀ m, m ≤ b → NumberFieldFinrankCondition_281 m d (G^[18 * m + 1] b) := by
  intro m
  induction m with
  | zero => intro _; exact discrNatAbs_5 (hG.logBound_2 (i := 0))
  | succ m ih =>
    intro hm
    have h := ih (by omega)
    have h' := h.succImpl hG (hG.lamInProof_2 _ (by omega)) (hG.lamInProof_2 _ hd)
    have he : 18 * (m + 1) + 1 = 18 + (18 * m + 1) := by ring
    rwa [he, Function.iterate_add_apply]

private theorem powBoundInProof_439 {D : ℝ} (hD : 1 ≤ D) {a c : ℕ} (h : a ≤ c) :
    (a : ℝ) * D ^ a ≤ (c : ℝ) * D ^ c :=
  mul_le_mul (by exact_mod_cast h) (pow_le_pow_right₀ hD h) (by positivity) (by positivity)

private theorem powLeJump_8 {G : ℕ → ℕ} (hG : ValuationCondition G) {b m : ℕ} (hm : m ≤ b) :
    (G^[18 * m + 1] b) ^ 2 + 2 * G^[18 * m + 1] b ≤ jump G b := by
  set c₀ := G^[18 * m + 1] b
  have h1 : (c₀ + 1) ^ 2 ≤ G^[0 + 1] c₀ :=
    hG.powBoundInProof_33 (by simp) (by simp)
  have h2 : (c₀ + 1) ^ 2 ≤ G^[18 * m + 2] b := by
    have := hG.xLePow_29 (j := 1) (i := 18 * m + 1) (b := b) h1
    rwa [show 1 + (18 * m + 1) = 18 * m + 2 by ring] at this
  have memComplSingletonIff_4 : 18 ≤ G^[2] b := hG.subalgebraBound (i := 0) (by norm_num)
  have hm2Impl : m ≤ G^[2] b := hG.lamInProof_2 2 hm
  have h3 : 18 * m ≤ G^[3] b := hG.mulLeMax memComplSingletonIff_4 hm2Impl
  have h4 : 18 * m + 2 ≤ G^[4] b := hG.add_memInProof (hG.up h3 (by omega)) (hG.subalgebraBound (i := 1) (by norm_num))
  have h5 : G^[18 * m + 2] b ≤ jump G b := hG.powLeJump_2 (hG.up h4 (by omega))
  nlinarith
theorem isIntegralStrictBound {G : ℕ → ℕ} (hG : ValuationCondition G) {b : ℕ} {K : Type} [Field K] [NumberField K] {E : Type}
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E]
    (hd : finrank ℚ K ≤ b) (hm : finrank K E ≤ b) (N : NumberFieldToFunInfinitePlaceData K E) {M : Submodule (𝓞 K) E} (hM : M.FG)
    (hspanImpl : Submodule.span K (M : Set E) = ⊤) :
    ∃ (u : Basis (Fin (finrank K E)) K E) (lam : Fin (finrank K E) → ℝ) (N₀ : ℕ) (C : ℝ),
      (∀ a, u a ∈ M) ∧ 0 < N₀ ∧ (∀ s ∈ M, ∀ a, IsIntegral ℤ ((N₀ : K) * u.repr s a)) ∧
      (∀ a w, N.toFun w (u a) ≤ lam a) ∧ (∀ a w s, w (u.repr s a) * lam a ≤ C * N.toFun w s) ∧
      (N₀ : ℝ) ≤ (jump G b : ℕ) * ((discr K).natAbs : ℝ) ^ jump G b ∧
      C ≤ (jump G b : ℕ) * ((discr K).natAbs : ℝ) ^ jump G b := by
  have hD := discrBound_3 K
  obtain ⟨ι, hι, v, lam, N₀, C, hred, hcomapImpl, hN₀, hC⟩ :=
    logBoundSuccLe hG hd (finrank K E) hm K rfl E rfl N M hM hspanImpl
  obtain ⟨hExpIdentity_5, hlam, hOneLeRpowIdentity, hint, hbdImpl, hSpanGtWithLp⟩ := hred
  have hcard : Fintype.card ι = finrank K E := (Module.finrank_eq_card_basis v).symm
  let e : ι ≃ Fin (finrank K E) := Fintype.equivFinOfCardEq hcard
  set c₀ := G^[18 * finrank K E + 1] b
  set D : ℝ := ((discr K).natAbs : ℝ)
  have hJImpl := powLeJump_8 hG hm
  have hbig : ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) * D ^ (c₀ ^ 2 + 2 * c₀) ≤ (jump G b : ℕ) * D ^ jump G b :=
    powBoundInProof_439 hD hJImpl
  have finsuppSingle_53 : (c₀ : ℝ) * D ^ c₀ ≤ ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) * D ^ (c₀ ^ 2 + 2 * c₀) :=
    powBoundInProof_439 hD (by nlinarith)
  have hC0Impl : (0 : ℝ) ≤ C := by linarith
  refine ⟨v.reindex e, fun a => C * lam (e.symm a), N₀, C ^ 2, fun a => ?_, by omega, fun s hs a => ?_,
    fun a w => ?_, fun a w s => ?_, le_trans hN₀ (finsuppSingle_53.trans hbig), ?_⟩
  · rw [Basis.reindex_apply]; exact hExpIdentity_5 _
  · rw [Basis.repr_reindex_apply]; exact hint s hs _
  · rw [Basis.reindex_apply]; exact (hbdImpl _ w).2
  · rw [Basis.repr_reindex_apply]
    have h := hSpanGtWithLp (e.symm a) w s
    rw [le_div_iff₀ (hlam (e.symm a))] at h
    calc w (v.repr s (e.symm a)) * (C * lam (e.symm a))
        = C * (w (v.repr s (e.symm a)) * lam (e.symm a)) := by ring
      _ ≤ C * (C * N.toFun w s) := mul_le_mul_of_nonneg_left h hC0Impl
      _ = C ^ 2 * N.toFun w s := by ring
  · have h1 : C ^ 2 ≤ ((c₀ : ℝ) * D ^ c₀) ^ 2 := pow_le_pow_left₀ hC0Impl hC 2
    have h2 : ((c₀ : ℝ) * D ^ c₀) ^ 2 ≤ ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) * D ^ (c₀ ^ 2 + 2 * c₀) := by
      rw [mul_pow, ← pow_mul]
      have h3 : (c₀ : ℝ) ^ 2 ≤ ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) := by push_cast; nlinarith
      have h4 : D ^ (c₀ * 2) ≤ D ^ (c₀ ^ 2 + 2 * c₀) := pow_le_pow_right₀ hD (by nlinarith)
      exact mul_le_mul h3 h4 (by positivity) (by positivity)
    exact h1.trans (h2.trans hbig)

end Arithmetic.CurveReduction.MatrixPosDefCondition_2

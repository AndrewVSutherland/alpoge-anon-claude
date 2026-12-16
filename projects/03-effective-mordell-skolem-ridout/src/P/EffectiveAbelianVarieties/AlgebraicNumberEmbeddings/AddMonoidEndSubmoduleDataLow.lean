import P.EffectiveAbelianVarieties.AnalyticCones.LinearMapBilinForm
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AddMonoidEnd

open Module Matrix ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3
open AlgebraicNumberSetting hiding AlgebraicNumbers
open WithZeroAlgebraicClosureTheory (AlgebraicNumbers)
open scoped InnerProductSpace
noncomputable section
namespace ThetaConstants

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : snocLast} [NumberField M] {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers}

theorem AddMonoidEndSubmoduleData.low {Φ : DualCondition M →* AddMonoid.End (ZmultiplesCarrier n ⧸ submoduleInProof_19 n)} {l : ℕ} {L : AddSubgroup (ZmultiplesCarrier n)}
    (h : AddMonoidEndSubmoduleData Φ l L) {a : ZmultiplesCarrier n} (ha : a ∈ submoduleInProof_19 n) : l • a ∈ L := (h.dual _).2 fun b hb => by
  obtain ⟨z, hz⟩ := zIdentity_12 ha (h.le b hb)
  refine ⟨z, hz ▸ ?_⟩
  change linearMapBilinForm_3 n _ _ = linearMapBilinForm_3 n _ _
  rw [map_nsmul, map_nsmul, LinearMap.smul_apply]

theorem AddMonoidEndSubmoduleData.valuationEqOne_4 {Φ : DualCondition M →* AddMonoid.End (ZmultiplesCarrier n ⧸ submoduleInProof_19 n)} {l : ℕ} {L : AddSubgroup (ZmultiplesCarrier n)}
    (h : AddMonoidEndSubmoduleData Φ l L) : ∃ T : ZmultiplesCarrier n ≃ₗ[ℚ] ZmultiplesCarrier n,
      (∀ a b, subIsSymm (T a) (T b) = subIsSymm a b) ∧ ∀ a, T a ∈ L ↔ a ∈ submoduleInProof_19 n := by
  have hl := h.ne
  have analyticAtInProof : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hl
  have m : ∀ a ∈ submoduleInProof_19 n, l • a ∈ L := fun _ => h.low
  obtain ⟨κ, _, _, u, v, G, hG⟩ := valueEqZero_477 (β := linearMapBilinForm_3 n) (Λ := L) dotProductCommEq_6 (fun x hx =>
    aEqZero_25 (basisInProof_5 n) fun i => by
      have := hx _ (m _ (matrixMembership_24 i))
      rw [map_nsmul, dotProductCommEq_6] at this
      exact neg_eq_zero.1 ((nsmul_eq_zero_iff.1 this).resolve_right hl)) h.dual
  have sp : ⊤ ≤ Submodule.span ℚ (Set.range (Sum.elim u v)) := by
    rw [← (basisInProof_5 n).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ analyticAtInProof, Nat.cast_smul_eq_nsmul,
      sub_eq_zero.1 (hG _ (m _ (matrixMembership_24 i)))]
    exact sub_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩))
      (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr i, rfl⟩))
  let B := Module.Basis.mk (G.adjoinEqTop dotProductCommEq_6) sp
  have c := Fintype.card_congr ((basisInProof_5 n).indexEquiv B)
  simp only [Fintype.card_sum] at c
  let σ : n ≃ κ := Fintype.equivOfCardEq (by omega)
  let T := (basisInProof_5 n).equiv B (σ.sumCongr σ)
  have t1 : ∀ i, T (basisInProof_5 n (.inl i)) = u (σ i) := fun i => by simp [T, B]
  have t2 : ∀ i, T (basisInProof_5 n (.inr i)) = v (σ i) := fun i => by simp [T, B]
  have k : (linearMapBilinForm_3 n).comp T T = linearMapBilinForm_3 n := LinearMap.BilinForm.ext_basis (basisInProof_5 n) (by
    rintro (i | i) (j | j) <;> rw [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe]
    · rw [t1, t1, G.mvPolynomialEqDet]
      simp [linearMapBilinForm_3, basisInProof_5, subIsSymm]
    · rw [t1, t2, G.matrixInProof_113]
      simp [linearMapBilinForm_3, basisInProof_5, subIsSymm, Pi.single_apply, eq_comm]
    · rw [t2, t1, dotProductCommEq_6, G.matrixInProof_113]
      simp [linearMapBilinForm_3, basisInProof_5, subIsSymm, Pi.single_apply, eq_comm]
    · rw [t2, t2, G.morGt]
      simp [linearMapBilinForm_3, basisInProof_5, subIsSymm])
  replace k : ∀ a b, subIsSymm (T a) (T b) = subIsSymm a b := fun a b => LinearMap.congr_fun₂ k a b
  refine ⟨T, k, fun a => ⟨fun ha => submoduleIffBasis.2 ?_, fun ha => ?_⟩⟩
  · rintro (i | i)
    · rw [basisEqElim, Sum.elim_inl, ← (basisIdentity a i).1, ← k, t2]
      exact (h.dual _).1 ha _ (G.mem _).2
    · obtain ⟨z, hz⟩ := (h.dual _).1 ha _ (G.mem (σ i)).1
      rw [← t1, k, (basisIdentity a i).2] at hz
      exact ⟨-z, by rw [basisEqElim, Sum.elim_inr, Int.cast_neg, ← hz, neg_neg]⟩
  · rw [← (basisInProof_5 n).sum_repr a, map_sum]
    refine sum_mem fun i _ => ?_
    obtain ⟨z, hz⟩ := submoduleIffBasis.1 ha i
    rw [hz, map_smul, Int.cast_smul_eq_zsmul]
    refine zsmul_mem ?_ z
    rcases i with i | i
    exacts [t1 i ▸ (G.mem _).1, t2 i ▸ (G.mem _).2]

end ThetaConstants

end

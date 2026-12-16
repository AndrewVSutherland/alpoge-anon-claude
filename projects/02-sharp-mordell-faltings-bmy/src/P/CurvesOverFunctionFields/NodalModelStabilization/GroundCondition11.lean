import P.CurvesOverFunctionFields.NodalModelStabilization.CenterInvariant
import P.CurvesOverFunctionFields.LocalNodalReduction.RedHa

noncomputable section

namespace Arithmetic.FunctionFieldCurves.SkelParTheory

open Module
open scoped NNReal Classical

theorem addLeMatrix (hK : GenusRangeBoundCondition_2) {L : Type} [Field L] {S : FintFieldAlgRedData L} {β : S.endInProof} (hβ : β ∈ S.rangeBound)
    (h : S.val (S.topInProof β).1 ≤ 2) {γ : S.endInProof} (hγ : γ ∈ S.rangeBound) (e : γ.1 = (S.topInProof β).1) :
    γ = S.topInProof β ∨ γ = S.topInProof (S.signIdentity β) := by
  rcases h.eq_or_lt with h | h
  · exact (((hK L S).2.2.2.1 β hβ h).2.2.2 γ hγ).mp e
  · exact .inl (Finset.card_le_one.mp (Nat.le_of_lt_succ h) _ (Finset.mem_filter.mpr ⟨hγ, e⟩) _
      (Finset.mem_filter.mpr ⟨S.topMemRangeBound.mpr hβ, rfl⟩))

theorem groundCondition_11 : GroundCondition_22 := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ h2
  have hC := G.aevalEqAlgebraMap
  have hV := hM.toValuationAlgebraMapInjRedData
  have hM' := K.fill L Ω F t hB X b S M hM
  have A : ∀ a, (∀ x, M.DualNumberInProof (S.topInProof β).1 x → x.oneLeFinrank 0 a) → M.v β.1 a ≤ 1 → M.v (S.signIdentity β).1 a ≤ 1 →
      M.v (S.topInProof β).1 a ≤ 1 → ∀ γ : S.endInProof, γ.1 = (S.topInProof β).1 → a ∈ M.idealMvPowerSeries γ := by
    intro a h1 h3 h4 h5 γ e
    refine ⟨fun x hx => h1 x ⟨γ, e, hx⟩, e ▸ h5, ?_⟩
    by_cases hγ : γ ∈ S.rangeBound
    · rcases addLeMatrix K.skel hβ h2 hγ e with rfl | rfl <;> rwa [S.hTopIdentity]
    · rwa [S.rangeBoundIffTop.mp hγ, e]
  intro a h1 h3 h4
  refine A a h1 h3 h4 (not_lt.mp fun h => ?_)
  obtain ⟨c, -, hc⟩ := hM'.cDistinct_4 (S.topInProof β).1 (a := a) fun e => by simp [e] at h
  have c1 : b.1 c < 1 := not_le.mp fun h' => (one_lt_mul_of_le_of_lt h' h).ne' (hV.mulIdentity_27 _ c a ▸ hc)
  have lt : ∀ i, M.v i a ≤ 1 → M.v i (c • a) < 1 := fun i h => hV.mulIdentity_27 i c a ▸ mul_lt_one_of_lt_of_le c1 h
  have B := A (c • a) (fun x hx => Algebra.smul_def c a ▸ x.algebraMapInProof_3 hC.unfoldVAdd (x.algebraMapInProof_4 hC.ratFunc c) (h1 x hx))
    (lt _ h3).le (lt _ h4).le hc.le
  obtain ⟨l, hl⟩ := hC.ratFunc_15 L _ (M.red (S.topInProof β).1 (c • a)) fun P => (hM'.value ⟨_, P⟩ _ (B _ rfl)).1
  have v := hM'.redEqTop_3 b.2.1 (M.topIdentity_4 β ▸ B _ rfl)
  rw [(hV.polynomialIdentityEqZero _ _ (lt _ h3).le).mpr (lt _ h3), (β.2.iffAlgebraMap hC (.inl rfl)).mpr (.inl rfl), hl,
    PlaceImpl.algebraMapEqC _ hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2] at v
  exact (hV.redIff hc.le).mp hc (by rw [hl, ← v, map_zero])

end Arithmetic.FunctionFieldCurves.SkelParTheory

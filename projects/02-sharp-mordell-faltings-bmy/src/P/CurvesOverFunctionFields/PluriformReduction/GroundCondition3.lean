import P.CurvesOverFunctionFields.PluriformReduction.SpaceContinuousOnCondition
import P.CurvesOverFunctionFields.PluriformReduction.OneSigmaMkInjective

namespace Arithmetic.FunctionFieldCurves.VertexZpowNeZeroTheory

open Module
open scoped Classical NNReal

theorem groundCondition_21 : GroundCondition_15 := by
  intro cl sk ev L _ S ε E γ T hε hγ hT h1 h2
  obtain ⟨t, ht, ho, hp, hc⟩ := cardIdentity_7 S.topInProof S.rangeBound (fun β h => S.topMemRangeBound.2 h) (fun β _ => S.hTopIdentity β)
    (fun β h => S.rangeBoundIffOnePoint.1 h) (fun β => β.1 ∉ T) fun β h => (em (β.1 ∈ T)).symm.imp_right (hT β h)
  have reg : ∀ β ∈ S.rangeBound, ∀ q : pImpl L (E β.1), β.2.oneLeFinrank 0 (q.1 * γ β) := fun β h q => by
    simpa using β.2.algebraMapInProof_3 cl.unfoldVAdd ((cl.placeCondition _ _ _ _).1 q.2 β.2) (Or.inr (hγ β h).2.ge)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (∀ i, pImpl L (E i)) →ₗ[L] t → L, ∀ q β,
      Φ q β = β.1.2.val (q β.1.1 * γ β) - ε * (S.topInProof β).2.val (q (S.topInProof β).1 * γ (S.topInProof β)) := ⟨
    { toFun := fun q β => β.1.2.val (q β.1.1 * γ β) - ε * (S.topInProof β).2.val (q (S.topInProof β).1 * γ (S.topInProof β))
      map_add' := fun q q' => funext fun β => by
        have a := fun δ h => PlaceImpl.addNePadicValRat _ cl.unfoldVAdd cl.addValuationWithTop cl.ratFunc cl.ratFunc_2 (reg δ h (q _)) (reg δ h (q' _))
        simp only [Pi.add_apply, Submodule.coe_add, add_mul, a _ (ht β.2), a _ (S.topMemRangeBound.2 (ht β.2))]
        ring
      map_smul' := fun c q => funext fun β => by
        have a := fun δ h => PlaceImpl.algebraMapIdentity_12 _ cl c (reg δ h (q _))
        simp only [Pi.smul_apply, Submodule.coe_smul, smul_mul_assoc, a _ (ht β.2), a _ (S.topMemRangeBound.2 (ht β.2)),
          RingHom.id_apply, smul_eq_mul]
        ring }, fun _ _ => rfl⟩
  let ι : (∀ i, pImpl L (E i)) →ₗ[L] ∀ i, S.K i := .pi fun i => (pImpl L (E i)).subtype ∘ₗ .proj i
  have inj : Function.Injective ι := fun q q' h => funext fun i => Subtype.ext (congrFun h i)
  have ker : S.ArithmeticOrderCarrier ε E γ = (LinearMap.ker Φ).map ι := by
    ext q
    refine ⟨fun h => ⟨fun i => ⟨q i, h.1 i⟩, funext fun β => (hΦ _ _).trans (sub_eq_zero.2 (h.2 β (ht β.2))), rfl⟩,
      ?_⟩
    rintro ⟨q, hq, rfl⟩
    have h0 : ∀ β ∈ t, β.2.val (q β.1 * γ β) = ε * (S.topInProof β).2.val (q (S.topInProof β).1 * γ (S.topInProof β)) := fun β c =>
      sub_eq_zero.1 ((hΦ q ⟨β, c⟩).symm.trans (congrFun (LinearMap.mem_ker.1 hq) _))
    refine ⟨fun i => (q i).2, fun β hβ => ?_⟩
    change β.2.val (q β.1 * γ β) = ε * (S.topInProof β).2.val (q (S.topInProof β).1 * γ (S.topInProof β))
    by_cases c : β ∈ t
    · exact h0 β c
    · rw [h0 (S.topInProof β) (by simpa [c] using ho β hβ), S.hTopIdentity, ← mul_assoc, hε, one_mul]
  have on : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.2 fun c => by
    have : ∀ i, ∃ q ∈ pImpl L (E i), ∀ P, ⟨i, P⟩ ∈ S.rangeBound →
        P.val (q * γ ⟨i, P⟩) = if h : (⟨i, P⟩ : S.endInProof) ∈ t then c ⟨_, h⟩ else 0 := fun i => by
      by_cases hi : i ∈ T
      · refine ⟨0, zero_mem _, fun P _ => ?_⟩
        rw [dif_neg fun h => hp _ h hi, zero_mul, P.iffAlgebraMap cl (P.inlInProof_5 0)]
        exact P.inlInProof_5 1
      · obtain ⟨Z, hZImpl, cd⟩ : ∃ Z : Finset (PlaceImpl L (S.K i)), (∀ P, P ∈ Z ↔ ⟨i, P⟩ ∈ S.rangeBound) ∧ Z.card = S.val i := by
          refine ⟨S.rangeBound.preimage (@Sigma.mk _ (fun i => PlaceImpl L (S.K i)) i) sigma_mk_injective.injOn,
            fun P => Finset.mem_preimage, ?_⟩
          rw [Finset.card_preimage, FintFieldAlgRedData.val]
          exact congrArg Finset.card (Finset.ext fun β => by simp [Set.range_sigmaMk])
        have e3Impl := (sk L S).1 i
        have e4 := h2 i hi
        obtain ⟨q, hq, h⟩ := ev L _ (E i) Z (fun P => γ ⟨i, P⟩)
          (fun P => if h : (⟨i, P⟩ : S.endInProof) ∈ t then c ⟨_, h⟩ else 0) (fun P h => hγ ⟨i, P⟩ ((hZImpl P).1 h)) (by omega)
        exact ⟨q, hq, fun P hP => h P ((hZImpl P).2 hP)⟩
    choose q hq h using this
    refine ⟨fun i => ⟨q i, hq i⟩, funext fun β => ?_⟩
    rw [hΦ, h _ _ (ht β.2), h _ _ (S.topMemRangeBound.2 (ht β.2)), dif_pos β.2, dif_neg ((ho _ (ht β.2)).1 β.2), mul_zero,
      sub_zero]
  have := fun i => cl.ratFunc_5 L _ (E i)
  have e1 := Φ.finrank_range_add_finrank_ker
  rw [on, finrank_top, finrank_pi, Fintype.card_coe, finrank_pi_fintype] at e1
  rw [ker, Submodule.span_eq, ← (Submodule.equivMapOfInjective ι inj _).finrank_eq]
  have e2 : ∀ i, 2 * (E i).asIdealEqP - S.d i = 2 * finrank L (pImpl L (E i)) - S.val i := fun i => by
    have e3Impl := (sk L S).1 i
    rw [cl.ratFunc_10 L _ (E i) ((em (i ∈ T)).elim (h1 i) fun h => by have := h2 i h; omega)]
    omega
  rw [Finset.sum_congr rfl fun i _ => e2 i, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum,
    S.sumEqSup]
  omega

end Arithmetic.FunctionFieldCurves.VertexZpowNeZeroTheory

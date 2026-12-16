import P.DiophantineApplications.DirectionalValuations.DirRatFunc

noncomputable section

namespace Arithmetic.LevelSeven

open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical

namespace castOfNatSmall

theorem aEqB_16 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : logLeNatAbs a = logLeNatAbs b) (h2 : primrecSucc a = primrecSucc b) :
    a = b := by
  simp only [logLeNatAbs, primrecSucc, ha, hb, ↓reduceDIte, neg_inj] at h1 h2
  rw [← WithZero.coe_unzero ha, ← WithZero.coe_unzero hb]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h1 h2

theorem univIdentity_66 {α β : Type*} [Fintype α] [SemilatticeSup β] [OrderBot β] (e : α ≃ α)
    (f : α → β) : Finset.univ.sup (f ∘ e) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := f ∘ e) (Finset.mem_univ (e.symm i))
    simpa using this

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem maxIdentityEq (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  exact univIdentity_66 σ (fun i => w (u i))

theorem unfoldProdCongrEq (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := by
  unfold maxWronskianRatio
  have h : ∀ c : Fin 4 × Fin 4, pp D w (u ∘ σ) c.1 c.2 =
      ((fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) ∘ (σ.prodCongr σ)) c := by
    intro c
    simp only [pp, maxIdentityEq]
    rfl
  rw [show (fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2) =
    ((fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) ∘ (σ.prodCongr σ)) from funext h]
  exact univIdentity_66 _ _

theorem arithmeticLevelSeven {D : Derivation K F F} {u : Fin 4 → F} (h : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (σ : Perm (Fin 4)) : Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans h.eq
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, hij⟩ := h.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem oneStrictBound_13 [CharZero K] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) :
    S.w d 2 < 1 := by
  have hNeInProof : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (_root_.map_ne_zero _).2 two_ne_zero
  have hc := S.const d 2
  rw [map_ofNat] at hc
  have e : S.w d 2 = S.finsuppStrictBound 2 := by
    refine aEqB_16 ((Valuation.ne_zero_iff _).2 hNeInProof) ((Valuation.ne_zero_iff _).2 hNeInProof)
      (S.size d 2) ?_
    rw [hc, S.hPrimrecSuccEqZero]
  rw [e]
  simpa only [Nat.cast_ofNat] using S.small

end castOfNatSmall

theorem castOfNatSmall : PlaceMaxPadicAlgClCondition := by
  intro liftCondition_216 hNu artinLSeries_19 hO hArithmeticIdentity_10 K F _ _ _ _ _ D u aevalElim_16 S q0 q hb rEqZero hf
  have h0 : S.finsuppStrictBound 2 < 1 := by simpa only [Nat.cast_ofNat] using S.small
  by_cases hlowImpl : SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u
  · by_cases hz : NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u
    · obtain ⟨i, hi⟩ := hz
      set σ : Perm (Fin 4) := swap 1 i.succ with hσ
      have killingFormEqZero_2 := (liftCondition_216 K F D u aevalElim_16 S.finsuppStrictBound S.δ0 q0 h0 S.subgroupEquivIdentity rEqZero).2.1
      have hExtendDet := castOfNatSmall.arithmeticLevelSeven aevalElim_16 σ
      have hLowIdentity_3 : SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) := by
        intro τ E hE
        rw [killingFormEqZero_2 σ]
        exact hlowImpl (σ * τ) E hE
      have hnn : pairedWronskianRatio D S.finsuppStrictBound (u ∘ σ) < maxWronskianRatio D S.finsuppStrictBound (u ∘ σ) := by
        rw [castOfNatSmall.unfoldProdCongrEq]
        exact hi
      obtain ⟨f, hf1, hf2, hf3Impl⟩ := (hArithmeticIdentity_10 K F D (u ∘ σ) hExtendDet S q0 q hb rEqZero hf hLowIdentity_3 hnn).1
      refine ⟨f, hf1, fun d => ?_, hf3Impl⟩
      have e := (liftCondition_216 K F D u aevalElim_16 (S.w d) (S.δ d) (q d) (castOfNatSmall.oneStrictBound_13 S d) (S.ap d)
        (hf d)).2.1 σ
      have h := hf2 d
      unfold valuationIdentity_5 at h ⊢
      rwa [e] at h
    · by_cases ho : ArithmeticLevelSevenCondition S.finsuppStrictBound u
      · exact (hO K F D u aevalElim_16 S q0 q hb rEqZero hf hlowImpl hz ho).1
      · exact (artinLSeries_19 K F D u aevalElim_16 S q0 q hb rEqZero hf hlowImpl hz ho).1
  · exact hNu K F D u aevalElim_16 S q0 q hb rEqZero hf hlowImpl

end Arithmetic.LevelSeven

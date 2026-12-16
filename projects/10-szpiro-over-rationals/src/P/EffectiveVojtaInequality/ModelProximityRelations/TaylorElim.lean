module
public import P.EffectiveVojtaInequality.WittTaylorExpansion.LiftCondition
public import P.EffectiveVojtaInequality.WittTaylorExpansion.TaylorElim

@[expose] public section

namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V.FinitePlaceCoreTheory Arithmetic.V.WittTaylorExpansion

variable {G : ℕ → ℕ}

private theorem yBound_2 (hG : ValuationCondition G) {x b : ℕ} (h : x ≤ (b + 2) ^ 2) : x ≤ G b :=
  h.trans <| (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem powBoundInProof_6 (hG : ValuationCondition G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le
    (fun x => show x ≤ G x from yBound_2 hG (by nlinarith)) hij b

theorem taylorElim : LiftPrimeCondition_4 := by
  intro G G' hL taylor elim γ Φ B _ _ _ s 𝓜 I g hM hC hB n hn
  have hs : s ≤ g := by have := hB.1; omega
  obtain ⟨D', hStalkIdealBound, hD'⟩ := taylor γ Φ B s 𝓜 I g hM hC hB n (2 * (s + 1) * n) hn
  have hPowIdentity_583 : D' ≤ G^[2] (g + n) :=
    hStalkIdealBound.trans (hL.1.1 (yBound_2 hL.1 (by nlinarith)))
  refine ⟨D', hPowIdentity_583.trans ((powBoundInProof_6 hL.1 (by norm_num) _).trans (hL.2 _)), fun k a => ?_⟩
  obtain ⟨e₀, hElim_5, he₀⟩ := elim s n (a * k) hn
  have hPowIdentity_551 : e₀ ≤ G^[2] (g + n + k + a) :=
    hElim_5.trans (hL.1.1 (yBound_2 hL.1 (by nlinarith)))
  have hsum : a * k + D' ≤ G^[3] (g + n + k + a) := by
    have hak : a * k ≤ G (g + n + k + a) := yBound_2 hL.1 (by nlinarith)
    replace hak : a * k ≤ G^[2] (g + n + k + a) :=
      hak.trans (hL.1.1 (yBound_2 hL.1 (by nlinarith)))
    have hMonoIdentity_24 : D' ≤ G^[2] (g + n + k + a) := hPowIdentity_583.trans ((hL.1.1.iterate 2) (by omega))
    rw [Function.iterate_succ_apply']
    exact yBound_2 hL.1 (by nlinarith)
  refine ⟨max e₀ (a * k + D'), ?_, fun p _ hp c hc Q₀ inrInProof_38 hk => ?_⟩
  · exact (max_le (hPowIdentity_551.trans (powBoundInProof_6 hL.1 (by norm_num) _)) hsum).trans
      ((powBoundInProof_6 hL.1 (by norm_num) _).trans (hL.2 _))
  obtain ⟨m, J, A, h, hh, hdegImpl, hEqInProof_34, hJA⟩ := he₀ p (lt_of_le_of_lt (le_max_left _ _) hp)
    (ResidueGeometry.PrimeFieldClosure p) (Q₀ ^ a) (pow_ne_zero a inrInProof_38) (powMemDep_4 hk a)
  refine ⟨m, fun i => D p _ (J i) (Q₀ ^ a), A, h, hh, hdegImpl.trans (le_max_left _ _), hEqInProof_34, fun i =>
    ⟨qMemDep (hJA i).2 (by exact_mod_cast le_max_left _ _), ?_⟩⟩
  intro κ l E R₀ hR₀ hF
  obtain ⟨R', hR', hF'⟩ := hD' p c hc { κ with N := a * κ.N } (a * l) (a * E) (a * k) (Q₀ ^ a)
    (R₀ ^ a) (powMemDep_4 hR₀ a) (keyMvPolynomial_2 𝓜 κ hF a) (J i) (hJA i).1
  exact ⟨R', qMemDep hR' (by exact_mod_cast le_max_right _ _), hF'⟩

end Arithmetic.V.EffectiveForm.ModelProximityRelations

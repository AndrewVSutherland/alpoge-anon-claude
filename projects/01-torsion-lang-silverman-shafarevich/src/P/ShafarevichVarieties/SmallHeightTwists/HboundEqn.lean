import P.ShafarevichVarieties.SmallHeightTwists.Szpiro
import P.ShafarevichVarieties.SmallHeightTwists.SmulMulSmulCommInvVal
set_option autoImplicit false

namespace SmoothHypersurfaces
open NumberField Module SmoothHypersurfaces.ValInvImpTheory

theorem hboundEqn : CharZeroValuationSubringCondition → NumberFieldDimCondition → NumberFieldIsIntegralCondition → NumberFieldTraceCondition → PrimeCharPCondition := by
  intro ilImpl dbImpl aevalLeMul ta n r
  obtain ⟨c, hc⟩ := dbImpl n r
  refine ⟨2 * c * r * r, fun K L _ _ _ _ _ overSpec g b N B hr b0Impl inlInr_2 co hO => ?_⟩
  have := Module.Finite.of_restrictScalars_finite ℚ K L
  have := IsGalois.tower_top_of_isGalois ℚ K L
  obtain ⟨γ, hγ⟩ := hc K L g hr
  have k := fun z i j => hγ (fun l => Algebra.trace K L (z * (g⁻¹).val i l)) j
  simp only [trdegEqAdd, trdegEqM, Algebra.trace_trace] at k
  have derivationRatFunc_2 : ∀ O : ValuationSubring L, O.valuation (N : L) = 1 → ∀ l j, (discr K : L) * algebraMap K L (γ.val l j) ∈ O := fun O o l j => by
    obtain ⟨e, he⟩ := valuationIdentity_2 fun m => (ilImpl.1 L N (g.val l m) inlInr_2).1 fun O o => (hO O o l m).1
    have a := isIntegralInProof_44 (algebraMap K L) (aevalLeMul K ((N : K) ^ e * γ.val l j) fun w hw => by
      have q := (hγ (Pi.single l (w * (N : K) ^ e)) j).1 fun m => by
        rw [singleIdentity_6 (algebraMap K L) l _ fun l => g.val l m, map_mul, map_pow, map_natCast, mul_assoc]
        exact (isIntegralInProof_44 _ hw).mul (he m)
      exact q.imp fun t u => (congrArg _ ((mul_assoc _ _ _).symm.trans (singleIdentity_6 (RingHom.id K) l _ fun l => γ.val l j).symm)).trans u).1
    rw [map_mul, map_mul, map_pow, map_natCast, map_intCast, mul_left_comm] at a
    exact (ilImpl.1 L N _ inlInr_2).2 ⟨e, a⟩ O o
  obtain ⟨γ', h'⟩ := submoduleMemSubring (L := L) γ (s := ((finrank ℚ L * N : ℕ) : K) * ((discr K : K) * b)) (mul_ne_zero (Nat.cast_ne_zero.2 (mul_pos finrank_pos inlInr_2).ne')
    (mul_ne_zero (Int.cast_ne_zero.2 (discr_ne_zero K)) (Nat.cast_ne_zero.2 b0Impl.ne')))
  refine ⟨γ', fun i j => ?_⟩
  rw [h', map_mul, map_mul, map_natCast, map_natCast, map_intCast, mul_assoc ((finrank ℚ L * N : ℕ) : L), mul_assoc (discr K : L)]
  refine ⟨(aevalLeMul L _ fun z hz => ?_).2 N overSpec fun O o => ?_, fun e => size e _ hr (ta L _ _ (fun z A hz => ?_) e)⟩
  · rw [← mul_assoc, ← mul_assoc]
    refine (k _ i j).1 fun m => IsIntegral.sum _ fun σ _ => isIntegralInProof_44 (σ : L →+* L) ?_
    rw [mul_assoc]
    exact (hz.mul (isIntegralInProof_49 _)).mul (co σ.symm i m).1
  · rw [mul_left_comm, Matrix.mul_apply, Finset.mul_sum]
    refine mul_mem (natCast_mem O b) (sum_mem fun l _ => ?_)
    rw [mul_left_comm]
    exact mul_mem (hO O o i l).2 (derivationRatFunc_2 O o l j)
  · exact ((k z i j).2 _ fun e m => valuationBound_14 hr hz (fun σ => (co σ.symm i m).2) e).trans_eq (by ring)
end SmoothHypersurfaces

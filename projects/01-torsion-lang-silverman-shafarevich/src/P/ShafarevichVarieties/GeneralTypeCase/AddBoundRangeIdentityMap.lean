import P.ShafarevichVarieties.ReductionOfIdeals.ComponentsSummandData
import P.ShafarevichVarieties.RegularPluriforms.IsHomogeneousOneFac
import P.ShafarevichVarieties.GeneralTypeCase.AlgebraicIndependentIdentity

set_option autoImplicit false
namespace ProjectiveVarieties.D
open MvPolynomial
theorem addBoundRangeIdentityMap_2 : IdealIdentitySummandData → IsPrimeIsHomogeneousCondition → BirationalCaseIsFunctionField := by
  intro o addBound_2 N n d a b K _ _ O I m smImpl R _ _ x rangeIdentity_3
  obtain ⟨-, p0, toExtInProof, e, cn⟩ := addBound_2 N n d a b K O I m smImpl
  obtain ⟨ev, logHeightLeFinrank⟩ : ∃ ev : AddSubmonoidSubmoduleCarrier N O →+* R, ∀ f, aeval x (map O.subtype f) = ev f :=
    ⟨(aeval x : AddSubmonoidSubmoduleCarrier N K →ₐ[K] R).toRingHom.comp (map O.subtype), fun _ => rfl⟩
  have eXImpl : ∀ i, ev (X i) = x i := fun i => by rw [← logHeightLeFinrank, map_X, aeval_X]
  have eCImpl : ∀ c : O, ev (C c) = algebraMap K R c := fun c => by
    rw [← logHeightLeFinrank, map_C, aeval_C]
    rfl
  have h0 : ∀ (f : AddSubmonoidSubmoduleCarrier N O) k, f.IsHomogeneous k → ev f = 0 → f ∈ formallySmoothIsLocalRing (I.comap (map O.subtype)) := fun f k h z =>
    (o.sat N _ _).1 (Ideal.mem_map_of_mem _ (Ideal.mem_comap.2 ((rangeIdentity_3.1 _ k (h.map _)).2 ((logHeightLeFinrank f).trans z))))
  have l : Fin N := ⟨0, lt_of_lt_of_le n.succ_pos (((o.bGt N n O _).2 smImpl).2.2 inferInstance)⟩
  have x0 : ev (X l) ^ e ≠ 0 := pow_ne_zero e (mt (h0 _ 1 (isHomogeneous_X _ l)) (toExtInProof l))
  obtain ⟨V, v1, v2, v3⟩ := LieCastCondition.algebraicIndependentIdentity ev eCImpl p0 h0 (fun c h => Ideal.mem_comap.2 (by
      rw [map_C, (IsLocalRing.residue_eq_zero_iff c).2 h, C_0]
      exact zero_mem _)) (B.T2Impl.mvPolynomialIff_4 ev p0 h0) x0 (e := e) (fun f k h z => by
      have q := ((isHomogeneous_X_pow l e).mul h).map O.subtype
      obtain ⟨c, f₀, b1Impl, b2Impl, b3Impl⟩ := cn _ _ (Nat.le_add_right e k) q fun t => mul_ne_zero x0 z (by
        rw [← map_pow, ← map_mul, ← logHeightLeFinrank]
        exact (rangeIdentity_3.1 _ _ q).1 t)
      have := (rangeIdentity_3.1 _ _ (q.sub ((b1Impl.map _).C_mul c))).1 b3Impl
      rw [map_sub, logHeightLeFinrank, map_mul ev, map_pow, map_mul, aeval_C, logHeightLeFinrank, sub_eq_zero] at this
      exact ⟨c, f₀, b1Impl, b2Impl, this⟩) (B.T2Impl.all ev (K := K) (fun c => by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective O c
      exact ⟨a, b, by rw [eCImpl, eCImpl]; exact map_div₀ _ _ _⟩) (by simp only [eXImpl]; exact rangeIdentity_3.2))
  refine ⟨V, v1, fun f k i h => ?_, by simp only [logHeightLeFinrank]; exact v3⟩
  rw [logHeightLeFinrank, ← eXImpl, ← map_pow]
  exact v2 f _ k h (isHomogeneous_X_pow i k) fun c => toExtInProof i (p0.mem_of_pow_mem k c)
end ProjectiveVarieties.D

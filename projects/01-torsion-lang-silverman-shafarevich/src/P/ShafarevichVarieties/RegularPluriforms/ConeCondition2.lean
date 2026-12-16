import P.ShafarevichVarieties.RegularPluriforms.TangentTangentSmoothHypersurfaces
import P.ShafarevichVarieties.RegularPluriforms.IsHomogeneousOneFac

set_option autoImplicit false
namespace ProjectiveVarieties.B
open MvPolynomial
theorem coneCondition_5 : RingsProductRootAdaptData → ConeCondition_2 := by
  intro o N n d K R _ _ _ _ O π I x natDegreeBound ir m smImpl rangeIdentity_3
  obtain ⟨-, -, p0, ord⟩ := o.order N n d 0 0 K O I natDegreeBound m smImpl π ir
  obtain ⟨ev, logHeightLeFinrank⟩ : ∃ ev : AddSubmonoidSubmoduleCarrier N O →+* R, ∀ f, aeval x (map O.subtype f) = ev f := ⟨(aeval x : AddSubmonoidSubmoduleCarrier N K →ₐ[K] R).toRingHom.comp (map O.subtype), fun _ => rfl⟩
  have eXImpl : ∀ i, ev (X i) = x i := fun i => by rw [← logHeightLeFinrank, map_X, aeval_X]
  have eCImpl : ∀ c : O, ev (C c) = algebraMap K R c := fun c => by
    rw [← logHeightLeFinrank, map_C, aeval_C]
    rfl
  have hJImpl : ∀ f k, f.IsHomogeneous k → (f ∈ I.comap (map O.subtype) ↔ ev f = 0) := fun f k h => logHeightLeFinrank f ▸ rangeIdentity_3.1 _ k (h.map _)
  have l : Fin N := ⟨0, lt_of_lt_of_le n.succ_pos (((o.bGt N n O _).2 smImpl).2.2 inferInstance)⟩
  obtain ⟨V, v1, v2, v3, gLePow⟩ := T2Impl.algebraicIndependentIdentity ev p0 (fun f k h z => (o.sat N O _).1 (Ideal.mem_sup_left ((hJImpl f k h).2 z))) (eCImpl π)
    ((map_ne_zero _).2 fun z => ir.ne_zero (Subtype.ext z)) ((o.sat N O _).1 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))) (ord l).1 (fun f k h z => by
      obtain ⟨a, e, f₀, b, c, q⟩ := (ord l).2 f k (mt (hJImpl f k h).1 z) h
      have := (hJImpl _ (e + k) (((isHomogeneous_X_pow l e).mul h).sub (map_pow (C : O →+* AddSubmonoidSubmoduleCarrier N O) π a ▸ b.C_mul _))).1 q
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, eCImpl, sub_eq_zero] at this
      exact ⟨a, e, f₀, b, c, this⟩) (T2Impl.all ev (K := K) (fun c => by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective O c
      exact ⟨a, b, by rw [eCImpl, eCImpl]; exact map_div₀ _ _ _⟩) (by simp only [eXImpl]; exact rangeIdentity_3.2))
  refine ⟨V, v1, v2, fun f k i h => ?_, by simp only [logHeightLeFinrank]; exact gLePow⟩
  rw [logHeightLeFinrank, ← eXImpl, ← map_pow]
  exact v3 f _ k h (isHomogeneous_X_pow i k) fun c => (ord i).1 (p0.mem_of_pow_mem k c)
end ProjectiveVarieties.B

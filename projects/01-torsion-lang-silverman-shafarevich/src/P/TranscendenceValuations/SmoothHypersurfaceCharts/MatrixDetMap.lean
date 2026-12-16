import P.TranscendenceValuations.SmoothHypersurfaceCharts.LocLocalTensorTensorData
import P.TranscendenceValuations.SmoothHypersurfaceCharts.Clear
set_option autoImplicit false

namespace ProjectiveVarieties.K
open Matrix

theorem T2Impl.fromBlocksIdentity_2 {R ι Λ : Type} [CommRing R] [Fintype ι] {κ : ι → Λ} {g h : Matrix ι ι R} (hg : FamElimInrDepNilData κ g) (hh : FamElimInrDepNilData κ h) :
    FamElimInrDepNilData κ (g * h) := fun i j hij => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases h1 : κ i = κ l
  · rw [hh l j (h1 ▸ hij), mul_zero]
  · rw [hg i l h1, zero_mul]

theorem matrixDetMap : MatrixArithmeticActionCondition → ProjectiveVarietiesCondition_28 → IsAlgClosedMatrixCondition_3 := by
  intro al finrankEqProd Ω ι Λ _ _ _ _ m κ x hx
  have hw : ∀ (I : Fin m → ι) (n : ι → ℕ), ∑ i, wt I i * n i = ∑ s, n (I s) := fun I n => (T2Impl.ringHomBound I n).symm
  have hNeInProof : ∀ h : Matrix ι ι Ω, h.det ≠ 0 → {I | arithmeticActionImpl h x I ≠ 0}.Nonempty := by
    intro h hh
    by_contra h0
    have h1 : ∀ I, arithmeticActionImpl h x I = 0 := fun I => by_contra fun hI => h0 ⟨I, hI⟩
    obtain ⟨h2, h3, -⟩ := al Ω ι m 0 (fun _ => 0) h⁻¹ h x
    rw [Matrix.nonsing_inv_mul h (isUnit_iff_ne_zero.2 hh), h3] at h2
    apply hx
    rw [h2]
    funext I
    exact Finset.sum_eq_zero fun J _ => by rw [h1, mul_zero]
  obtain ⟨S, ⟨h, hb, hd, rfl⟩, d, n, d0, c1, c2⟩ := T2Impl.sMemEval (J := Fin m → ι) (ι := ι) wt
    {S | ∃ h : Matrix ι ι Ω, FamElimInrDepNilData κ h ∧ h.det ≠ 0 ∧ S = {I | arithmeticActionImpl h x I ≠ 0}}
    ⟨_, 1, fun i j hij => Matrix.one_apply_ne fun e => hij (by rw [e]), by simp, rfl⟩ (by
      rintro S ⟨h, -, hd, rfl⟩ _
      have := (hNeInProof h hd).to_subtype
      exact finrankEqProd ι _ fun s i => (wt (s : {I | arithmeticActionImpl h x I ≠ 0}).1 i : ℚ))
  simp only [hw] at c1 c2
  refine ⟨h, d, n, hb, hd, d0, c1, fun k _ φ l lb ln ld => ?_⟩
  obtain ⟨R, _, a, j, ψ, l', hj, ja, hMap_302, rfl, finsuppSingle_18⟩ := T2Impl.spec φ l ld
  have z : ∀ i i', (l'.map j) i i' = 0 → (l'.map ψ) i i' = 0 := fun i i' h0 => by
    have h1 : l' i i' = 0 := hj (by rw [map_zero]; exact h0)
    rw [Matrix.map_apply, h1, map_zero]
  have lb' : FamElimInrDepNilData κ (l'.map ψ) := fun i i' hh => z i i' (lb i i' hh)
  have hLbInProof : FamElimInrDepNilData n (l'.map ψ) := fun i i' hh => z i i' (ln i i' hh)
  obtain ⟨-, -, -, -, -, ackBound_3⟩ := al Ω ι m d n (l'.map ψ) (l'.map ψ) (arithmeticActionImpl h x)
  obtain ⟨a7, ackBound_5⟩ := (ackBound_3 (fun i i' hh => hLbInProof i i' hh.ne) (fun i i' => by
    by_cases hh : n i = n i'
    · rw [if_pos hh]
    · rw [if_neg hh]; exact hLbInProof i i' hh)).2 c1 d0
  have a1 := (al Ω ι m d n (l'.map ψ) h x).1
  obtain ⟨c, c0, zeroLocusGt, cs⟩ := c2 _ ⟨l'.map ψ * h, T2Impl.fromBlocksIdentity_2 lb' hb, by rw [Matrix.det_mul]; exact mul_ne_zero finsuppSingle_18 hd, rfl⟩
    (fun I hI => ackBound_5 I (by rw [← a1]; exact hI))
  refine ⟨c, c0, fun I hI => zeroLocusGt I ?_, cs⟩
  rintro ⟨h1, h2⟩
  obtain ⟨-, -, -, -, ackBound_2, -⟩ := al R ι m d n l' l' (a ∘ lead d n (arithmeticActionImpl h x))
  have b1Impl := congrFun (ackBound_2 k j).1 I
  have b2Impl := congrFun (ackBound_2 Ω ψ).1 I
  have e1 : j ∘ a ∘ lead d n (arithmeticActionImpl h x) = φ ∘ lead d n (arithmeticActionImpl h x) := funext fun J => ja _
  have e2 : ψ ∘ a ∘ lead d n (arithmeticActionImpl h x) = lead d n (arithmeticActionImpl h x) := funext fun J => hMap_302 _
  rw [e1, hI] at b1Impl
  have b3Impl : arithmeticActionImpl l' (a ∘ lead d n (arithmeticActionImpl h x)) I = 0 := hj (by rw [map_zero]; exact b1Impl)
  rw [e2, ← a7, ← a1, Function.comp_apply, b3Impl, map_zero] at b2Impl
  apply h1
  have b4Impl : lead d n (arithmeticActionImpl (l'.map ψ * h) x) I = arithmeticActionImpl (l'.map ψ * h) x I := if_pos h2
  rw [← b4Impl]; exact b2Impl.symm

end ProjectiveVarieties.K

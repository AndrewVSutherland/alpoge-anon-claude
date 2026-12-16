module
public import P.ThetaNullHeights.PDerivationLifts.MatrixConditionCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

variable {p g n n' : ℕ} {ι B S R K : Type} [CommRing B] [CommRing S] [CommRing R] [CommRing K]
  [Algebra B S] [Algebra R K]

private theorem overlapMembership (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) {e : K} {η : S → K}
    (hη : MapAddDepMapMulLeftEqAddData p 𝒟.red e η) {c c' : ι} (hreg : ∀ w ∈ 𝒟.liftedAlgebraHsurj c', η w ∈ 𝒟.chartImpl c')
    {v : S} (hvImpl : v ∈ 𝒟.liftedAlgebraHsurj c) : η v ∈ 𝒟.overlap c c' := by
  obtain ⟨τ, hτ, hMulIdentity_12, θ, hθ, hAlgebraMapIdentity_114⟩ := 𝒟.hMulMembership c c' v hvImpl
  have key : η v = θ ^ p * (η (τ * v) - 𝒟.red v ^ p * η τ) := by
    rw [hη.map_mul, add_sub_cancel_right, ← mul_assoc, ← mul_pow, hAlgebraMapIdentity_114, one_pow, one_mul]
  rw [key]
  exact mul_mem (pow_mem hθ p) (sub_mem (𝒟.hChartLeOverlap_2 c c' (hreg _ hMulIdentity_12))
    (mul_mem (pow_mem (𝒟.hChartLeOverlap c c' (𝒟.hRedMemGrade c v hvImpl)) p)
      (𝒟.hChartLeOverlap_2 c c' (hreg τ hτ))))

theorem originRed : ArithmeticAbelianHeightsCondition_255 := by
  intro hloc hexpImpl p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ε δ hδ
  choose hAlgebraMapIdentity_37 traceInProof_6 using hloc p g n n' ι B S R K 𝒟 ε δ hδ
  set o := 𝒟.origin
  have matrixInProof_954 : ∀ c, MapAddDepMapMulLeftEqAddData p 𝒟.red 0 fun v => hAlgebraMapIdentity_37 c v - hAlgebraMapIdentity_37 o v := fun c => by
    have := (traceInProof_6 c).1.intermediateFieldGt (traceInProof_6 o).1
    rwa [sub_self] at this
  choose k hk hSpanGtWithLp using fun c => hexpImpl p g n n' ι B S R K K 𝒟 𝒟.red _ (matrixInProof_954 c) fun b => by
    rw [(traceInProof_6 c).2.1, (traceInProof_6 o).2.1, sub_self]
  have hRedIdentity_4 : ∀ a c c', k c a - k c' a ∈ 𝒟.overlap c c' := fun a c c' => by
    obtain ⟨m, u, v, huv, hu⟩ := 𝒟.dual c a
    rw [hSpanGtWithLp c a m u v hu, hSpanGtWithLp c' a m u v hu, ← Finset.sum_sub_distrib]
    refine sum_mem fun i _ => ?_
    rw [← mul_sub, sub_sub_sub_cancel_right]
    exact mul_mem (pow_mem (𝒟.hChartLeOverlap c c' (𝒟.hRedMemGrade c _ (huv i).1)) p)
      (sub_mem (𝒟.hChartLeOverlap c c' ((traceInProof_6 c).2.2 _ (huv i).2))
        (overlapMembership 𝒟 (traceInProof_6 c').1 (traceInProof_6 c').2.2 (huv i).2))
  choose z hz using fun a => 𝒟.cech (fun c => k c a) fun c c' => hRedIdentity_4 a c c'
  refine ⟨fun v => hAlgebraMapIdentity_37 o v + ∑ a, z a * 𝒟.red (𝒟.derivationInProof_7 a v) ^ p, ⟨?_, fun b => ?_, ?_⟩⟩
  · have := (traceInProof_6 o).1.add (MapAddDepMapMulLeftEqAddData.mprInProof Finset.univ z (fun _ => 0) _ fun a _ =>
      powGt_13 𝒟.red (𝒟.derivationInProof_7 a))
    simpa only [mul_zero, Finset.sum_const_zero, add_zero] using this
  · simp [(traceInProof_6 o).2.1, (Fact.out : p.Prime).ne_zero]
  · intro c v hvImpl
    have e : 𝒟.pole c ^ n * (hAlgebraMapIdentity_37 o v + ∑ a, z a * 𝒟.red (𝒟.derivationInProof_7 a v) ^ p) =
        𝒟.pole c ^ n * hAlgebraMapIdentity_37 c v -
          ∑ a, 𝒟.red (𝒟.derivationInProof_7 a v) ^ p * (𝒟.pole c ^ n * (k c a - z a)) := by
      have hsum : ∑ a, 𝒟.red (𝒟.derivationInProof_7 a v) ^ p * (𝒟.pole c ^ n * (k c a - z a)) =
          𝒟.pole c ^ n * (∑ a, 𝒟.red (𝒟.derivationInProof_7 a v) ^ p * k c a -
            ∑ a, z a * 𝒟.red (𝒟.derivationInProof_7 a v) ^ p) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [hsum, ← hk c v]
      ring
    rw [e]
    refine sub_mem (mul_mem (pow_mem (𝒟.oMembership_2 c) n) ((traceInProof_6 c).2.2 v hvImpl)) (sum_mem fun a _ => ?_)
    refine mul_mem (pow_mem ?_ p) (hz a c)
    rw [← 𝒟.hFieldEqRed]
    exact 𝒟.hChartMembership_2 a c _ (𝒟.hRedMemGrade c v hvImpl)

end Arithmetic.AbelianHeights.PDerivationLifts

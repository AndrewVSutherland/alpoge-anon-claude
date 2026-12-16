module
public import P.ThetaNullHeights.PDerivationLifts.MatrixConditionCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

variable {p g n n' : ℕ} {ι B S R K : Type} [CommRing B] [CommRing S] [CommRing R] [CommRing K]
  [Algebra B S] [Algebra R K]

private def aevalIdentityCof (p : ℕ) (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) (ε : R) (δ' : S → K)
    (b : Fin g) (v : S) : K :=
  algebraMap R K ε * 𝒟.red v ^ (p - 1) * 𝒟.field b (𝒟.red v) + 𝒟.field b (δ' v)

private theorem redInProof_14 [hp : Fact p.Prime] [CharP K p] (redInProof_15 : PrimeDerivationCondition)
    (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) {ε : R} {δ' : S → K}
    (hLe_2 : MapAddDepMapMulLeftEqAddData p 𝒟.red (algebraMap R K ε) δ') (b : Fin g) :
    MapAddDepMapMulLeftEqAddData p 𝒟.red 0 (aevalIdentityCof p 𝒟 ε δ' b) := by
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
  refine ⟨fun v w => ?_, fun v w => ?_⟩
  · have hc := redInProof_15 p hp.out R K (𝒟.field b) (𝒟.red v) (𝒟.red w)
    simp only [aevalIdentityCof, map_add, hLe_2.map_add, map_sub, Derivation.leibniz,
      Derivation.map_algebraMap, smul_eq_mul, hc]
    ring
  · have hpowImpl : ∀ z : K, 𝒟.field b (z ^ p) = 0 := fun z => by
      rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    simp only [aevalIdentityCof, map_mul, hLe_2.map_mul, map_add, Derivation.leibniz, hpowImpl,
      smul_eq_mul]
    rw [hq, Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring

private theorem algebraMapEqZero_32 (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) {ε : R} {δ : B → R}
    {δ' : S → K} (hLe_2 : ∀ b, δ' (algebraMap B S b) = algebraMap R K (δ b)) (b : Fin g)
    (x : B) : aevalIdentityCof p 𝒟 ε δ' b (algebraMap B S x) = 0 := by
  simp [aevalIdentityCof, 𝒟.polynomialIdentityEqAlgebraMap_2, hLe_2]

private theorem poleMemChart_2 (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) {ε : R} {δ : B → R}
    {δ' : S → K} (hLe_2 : 𝒟.RedAlgebraMapMapAlgebraMapOnFunData p ε δ δ') (b : Fin g) (c : ι) {v : S}
    (hvImpl : v ∈ 𝒟.liftedAlgebraHsurj c) : 𝒟.pole c ^ n' * aevalIdentityCof p 𝒟 ε δ' b v ∈ 𝒟.chartImpl c := by
  have hx := 𝒟.hRedMemGrade c v hvImpl
  rw [aevalIdentityCof, mul_add]
  exact add_mem (mul_mem (pow_mem (𝒟.oMembership_2 c) _) (mul_mem (mul_mem
    (Subalgebra.algebraMap_mem _ ε) (pow_mem hx _)) (𝒟.hChartMembership_2 b c _ hx)))
    (𝒟.poleMemChart b c (hLe_2.hPoleMembership c v hvImpl))

theorem redMapAlgebraMap : ArithmeticAbelianHeightsCondition_261 := by
  intro redInProof_15 hexpImpl p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ε δ δ' hLe_2
  choose γ hγ hSpanGtWithLp using fun b => hexpImpl p g n n' ι B S R K K 𝒟 𝒟.red
    (aevalIdentityCof p 𝒟 ε δ' b) (redInProof_14 redInProof_15 𝒟 hLe_2.redAlgebraMap b)
    (algebraMapEqZero_32 𝒟 hLe_2.map_algebraMap b)
  have hmem : ∀ a b, γ b a ∈ 𝒟.specialisesLeLogHeight n' := fun a b c => by
    obtain ⟨m, u, v, huv, hsum⟩ := 𝒟.dual c a
    rw [hSpanGtWithLp b a m u v hsum, Finset.mul_sum]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [mul_left_comm]
    exact mul_mem (pow_mem (𝒟.hRedMemGrade c _ (huv i).1) p)
      (poleMemChart_2 𝒟 hLe_2 b c (huv i).2)
  refine ⟨fun a => ⟨fun b => γ b a, fun b _ => hmem a b⟩, δ', hLe_2, fun v b => ?_⟩
  refine (hγ b v).trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [𝒟.hFieldEqRed]

end Arithmetic.AbelianHeights.PDerivationLifts

module
public import P.ThetaNullHeights.PDerivationLifts.MatrixConditionCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

open BaseRedAlgebraMapOnFunData

variable {p g n n' : ℕ} {ι B S R K B' S' R' K' : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S'] [CommRing R']
  [CommRing K'] [Algebra B' S'] [Algebra R' K']

private theorem powIdentity_1122 [Fact p.Prime] [CharP K' p] (D : Derivation R' K' K')
    (x y : K') : D (x ^ p * y) = x ^ p * D y := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K',
    CharP.cast_eq_zero, zero_smul, smul_zero, add_zero, smul_eq_mul]

private theorem algebraMapIdentity_435 (D : Derivation R' K' K') (r : R') (x : K') :
    D (algebraMap R' K' r * x) = algebraMap R' K' r * D x := by
  rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def]

private theorem sumIdentity_375 {α β T : Type} [CommRing T] [Fintype α] [Fintype β]
    (f : α → T) (x : β → T) (q : α → β → T) :
    ∑ i, f i * ∑ a, x a * q i a = ∑ a, x a * ∑ i, f i * q i a := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K} {onBaseInProof : BaseRedAlgebraMapOnFunData g n n' ι B' S' R' K'}

private theorem fieldEqAlgebraMap [Fact p.Prime] [CharP K' p] (φ : 𝒟.OnFunMatrixMatrixOnFunData onBaseInProof) (c : Fin g)
    (z : K) : onBaseInProof.field c (φ.onFun z) ^ p =
      ∑ a, algebraMap R' K' (φ.matrix c a) ^ p * φ.onFun (𝒟.field a z) ^ p := by
  rw [φ.hFieldEqMatrix, sum_pow_char]
  simp [Algebra.smul_def, mul_pow]

private theorem valueEqZero_188 [Fact p.Prime] [CharP K' p] (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K)
    (ρ : S →+* K') (X : Fin g → K') (hX : ∀ v, ∑ a, ρ (𝒟.derivationInProof_7 a v) ^ p * X a = 0)
    (a : Fin g) : X a = 0 := by
  obtain ⟨m, u, v, -, hd⟩ := 𝒟.dual 𝒟.origin a
  have key : X a = ∑ i, ρ (u i) ^ p * ∑ b, ρ (𝒟.derivationInProof_7 b (v i)) ^ p * X b := by
    simp_rw [Finset.mul_sum, ← mul_assoc, ← mul_pow, ← map_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← sum_pow_char, ← map_sum, hd]
    simp [apply_ite ρ, ite_pow, (Fact.out : p.Prime).ne_zero]
  rw [key]
  simp [hX]

theorem hliftHform : LamCondition_3 := by
  intro zeroRe p _ g n n' ι B S R K B' S' R' K' I _ _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒟 onBaseInProof φ ε δ ϖ ε' δ'
    formsInProof_11 t w hϖ hφ hε hδ a
  choose hValuationIdentity_39 hlift hform using hϖ
  obtain ⟨η, hη, hasDerivAtInProof_18, hOnFun, hOnFun_2⟩ := hφ
  let h : S → K' := fun v =>
    algebraMap R' K' w * η v - ∑ i, algebraMap R' K' (t i) * φ.onFun (hValuationIdentity_39 i v)
  have matrixInProof_954 : MapAddDepMapMulLeftEqAddData p (φ.onFun.comp 𝒟.red) 0 h := by
    have := (hη.algebraMapInProof_6 (algebraMap R' K' w)).intermediateFieldGt (MapAddDepMapMulLeftEqAddData.mprInProof Finset.univ
      (fun i => algebraMap R' K' (t i)) _ _ fun i _ => (hlift i).redAlgebraMap.map φ.onFun)
    convert this using 1
    simp only [φ.hOnFunEqAlgebraMap, ← map_mul, ← map_sum, hε, sub_self]
  have hB : ∀ b, h (algebraMap B S b) = 0 := fun b => by
    simp only [h, hasDerivAtInProof_18, (hlift _).map_algebraMap, φ.hOnFunEqAlgebraMap, ← map_mul, ← map_sum,
      hδ, sub_self]
  obtain ⟨γ, hexpImpl, hcoefImpl⟩ := zeroRe p g n n' ι B S R K K' 𝒟 (φ.onFun.comp 𝒟.red) h matrixInProof_954 hB
  have hγ : γ a ∈ onBaseInProof.specialisesLeLogHeight n := fun c => by
    obtain ⟨m, u, v, huv, hd⟩ := 𝒟.dual c a
    rw [hcoefImpl a m u v hd, Finset.mul_sum]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [mul_left_comm]
    refine mul_mem (pow_mem (φ.hChartMembership_3 c _ (𝒟.hRedMemGrade c _ (huv i).1)) p) ?_
    simp only [h, mul_sub, Finset.mul_sum, mul_left_comm (onBaseInProof.pole c ^ n)]
    refine sub_mem (mul_mem (algebraMap_mem _ _) (hOnFun c _ (huv i).2))
      (Subalgebra.sum_mem _ fun j _ => mul_mem (algebraMap_mem _ _) ?_)
    rw [← φ.hOnFunEqPole, ← map_pow, ← map_mul]
    exact φ.hChartMembership_3 c _ ((hlift j).hPoleMembership c _ (huv i).2)
  have hx : ∀ v a', φ.onFun.comp 𝒟.red (𝒟.derivationInProof_7 a' v) = φ.onFun (𝒟.field a' (𝒟.red v)) :=
    fun v a' => by rw [RingHom.comp_apply, 𝒟.hFieldEqRed]
  have hε' : ∑ i, algebraMap R' K' (t i) * algebraMap R' K' (φ.mvPolynomialInProof_36 (ε i)) =
      algebraMap R' K' w * algebraMap R' K' ε' := by
    simp only [← map_mul, ← map_sum, hε]
  have key : ∀ v b, ∑ a', φ.onFun.comp 𝒟.red (𝒟.derivationInProof_7 a' v) ^ p *
      (algebraMap R' K' w * ∑ c, algebraMap R' K' (φ.matrix c a') ^ p * (formsInProof_11 c : Fin g → K') b -
        ∑ i, algebraMap R' K' (t i) *
          ∑ d, algebraMap R' K' (φ.matrix b d) * φ.onFun ((ϖ i a' : Fin g → K) d) -
        onBaseInProof.field b (γ a')) = 0 := by
    intro v b
    simp only [hx]
    have e1 : onBaseInProof.field b (h v) = algebraMap R' K' w * onBaseInProof.field b (η v) -
        ∑ i, algebraMap R' K' (t i) * onBaseInProof.field b (φ.onFun (hValuationIdentity_39 i v)) := by
      simp only [h, map_sub, map_sum, algebraMapIdentity_435]
    have e2 : onBaseInProof.field b (h v) =
        ∑ a', φ.onFun (𝒟.field a' (𝒟.red v)) ^ p * onBaseInProof.field b (γ a') := by
      rw [hexpImpl v, map_sum]
      simp only [powIdentity_1122, hx]
    have e3Impl : ∀ i, onBaseInProof.field b (φ.onFun (hValuationIdentity_39 i v)) + algebraMap R' K' (φ.mvPolynomialInProof_36 (ε i)) *
        φ.onFun (𝒟.red v) ^ (p - 1) * onBaseInProof.field b (φ.onFun (𝒟.red v)) =
        ∑ a', φ.onFun (𝒟.field a' (𝒟.red v)) ^ p *
          ∑ d, algebraMap R' K' (φ.matrix b d) * φ.onFun ((ϖ i a' : Fin g → K) d) := by
      intro i
      rw [φ.hFieldEqMatrix, φ.hFieldEqMatrix]
      simp only [Algebra.smul_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      have := congrArg φ.onFun (hform i v d)
      simp only [map_add, map_mul, map_pow, map_sum, φ.hOnFunEqAlgebraMap] at this
      simp only [mul_left_comm _ (algebraMap R' K' (φ.matrix b d)), ← Finset.mul_sum]
      linear_combination algebraMap R' K' (φ.matrix b d) * this
    have e3' : ∑ i, algebraMap R' K' (t i) * onBaseInProof.field b (φ.onFun (hValuationIdentity_39 i v)) =
        ∑ i, algebraMap R' K' (t i) * ∑ a', φ.onFun (𝒟.field a' (𝒟.red v)) ^ p *
          ∑ d, algebraMap R' K' (φ.matrix b d) * φ.onFun ((ϖ i a' : Fin g → K) d) -
        (∑ i, algebraMap R' K' (t i) * algebraMap R' K' (φ.mvPolynomialInProof_36 (ε i))) *
          (φ.onFun (𝒟.red v) ^ (p - 1) * onBaseInProof.field b (φ.onFun (𝒟.red v))) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← e3Impl i]; ring
    have e4 : ∑ c, onBaseInProof.field c (φ.onFun (𝒟.red v)) ^ p * (formsInProof_11 c : Fin g → K') b =
        ∑ a', φ.onFun (𝒟.field a' (𝒟.red v)) ^ p *
          ∑ c, algebraMap R' K' (φ.matrix c a') ^ p * (formsInProof_11 c : Fin g → K') b := by
      simp only [fieldEqAlgebraMap, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have e5 := sumIdentity_375 (fun i => algebraMap R' K' (t i))
      (fun a' => φ.onFun (𝒟.field a' (𝒟.red v)) ^ p)
      fun i a' => ∑ d, algebraMap R' K' (φ.matrix b d) * φ.onFun ((ϖ i a' : Fin g → K) d)
    simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (algebraMap R' K' w),
      ← Finset.mul_sum]
    linear_combination e5 + e2 - e1 + e3' - (φ.onFun (𝒟.red v) ^ (p - 1) *
      onBaseInProof.field b (φ.onFun (𝒟.red v))) * hε' - algebraMap R' K' w * hOnFun_2 v b -
      algebraMap R' K' w * e4
  refine ⟨⟨γ a, hγ⟩, ?_⟩
  ext b
  have hX := valueEqZero_188 𝒟 _ _ (key · b) a
  simp only [SetLike.val_smul, AddSubmonoidClass.coe_finsetSum, Algebra.smul_def, map_pow,
    Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Pi.algebraMap_apply,
    OnFunMatrixMatrixOnFunData.push, SetLike.mk_smul_mk, formsInProof, LinearMap.coe_mk, AddHom.coe_mk,
    Submodule.coe_add, Pi.add_apply]
  linear_combination hX

end Arithmetic.AbelianHeights.PDerivationLifts

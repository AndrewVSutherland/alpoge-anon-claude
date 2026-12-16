module
public import P.EllipticGaloisImages.AuxiliaryFunctions.HahnSeriesEqZero

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : matrixZMod_3 p}
  {F : matrixZMod_2 p → matrixZMod_2 p → ℍ → ℂ} {ψ : matrixZMod_2 p}

private theorem finsuppSingleIdentity_3 (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.det = t) (a : ℤ)
    (b : ZMod p) (d : ℤ) : finsuppSingle c ψ.adjugate a b d = finsuppSingle c ψ d (-b) a := by
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1 (-(a * d)) (matrixZMod_4 d (-b) a)
  have hX : (matrixZMod_4 d (-b) a : matrixZMod_2 p).adjugate = matrixZMod_4 a b d := by
    simp [matrixZMod_4, Matrix.adjugate_fin_two_of]
  rw [hX] at h
  simp only [finsuppSingle]
  rw [h, mul_comm a d]

private theorem finsuppSingleIdentity_5 (hF : PrimeMatrixCondition_3) (H : DetModularGroupCondition t N₀ m₀ c F)
    (hψ : ψ.det = t) (a : ℤ) (b : ZMod p) (d : ℤ) :
    finsuppSingle c ψ.adjugate a b (-d) = finsuppSingle c ψ d b (-a) := by
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1 (-(a * -d)) (-matrixZMod_4 d b (-a))
  have hX : (-matrixZMod_4 d b (-a) : matrixZMod_2 p).adjugate = matrixZMod_4 a b (-d) := by
    simp [matrixZMod_4, Matrix.adjugate_fin_two_of]
  rw [hX, H.hahnSeriesEqZero hF hψ] at h
  simp only [finsuppSingle]
  rw [h]
  congr 1
  ring

private theorem zModIdentity_141 {e : ℤ} (he : (2 * p : ℤ) ∣ e) (b : ZMod p) (u v : ℂ) :
    (u - ZMod.stdAddChar b * v) ^ e = (v - ZMod.stdAddChar (-b) * u) ^ e := by
  obtain ⟨k, rfl⟩ := he
  have h1 : (ZMod.stdAddChar b : ℂ) * ZMod.stdAddChar (-b) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hp : (ZMod.stdAddChar b : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  have hfac : u - ZMod.stdAddChar b * v =
      -(ZMod.stdAddChar b : ℂ) * (v - ZMod.stdAddChar (-b) * u) := by
    linear_combination (-u) * h1
  have h2 : (-(ZMod.stdAddChar b : ℂ)) ^ (2 * (p : ℤ)) = 1 := by
    rw [show (2 * (p : ℤ)) = ((2 * p : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul, neg_sq,
      ← pow_mul, mul_comm, pow_mul, hp, one_pow]
  rw [hfac, mul_zpow, _root_.zpow_mul, h2, _root_.one_zpow, one_mul]

private theorem iccZModIdentity_4 (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.det = t) :
    iccZMod 0 c ψ.adjugate m₀ = iccZMod 1 c ψ m₀ := by
  simp only [iccZMod, finsuppSingleIdentity_3 H hψ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  exact Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun b => by simp

private theorem iccZModIdentity_3 (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.det = t) :
    iccZMod 1 c ψ.adjugate m₀ = iccZMod 0 c ψ m₀ := by
  simp only [iccZMod, finsuppSingleIdentity_3 H hψ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  exact Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun b => by simp

private theorem iccZModIdentity_5 (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.det = t)
    (τ₁ τ₂ : ℍ) : iccZMod_3 c ψ.adjugate m₀ τ₂ τ₁ = iccZMod_3 c ψ m₀ τ₁ τ₂ := by
  simp only [iccZMod_3, finsuppSingleIdentity_3 H hψ]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun d _ => ?_
  refine Fintype.prod_equiv (Equiv.neg (ZMod p)) _ _ fun b => ?_
  exact zModIdentity_141 ((H.2.2 ψ hψ).2.2.1 _ _) b _ _

private def zMod_177 (p : ℕ) : ℕ × ZMod p × ℕ ≃ ℕ × ZMod p × ℕ where
  toFun x := (x.2.2, x.2.1, x.1)
  invFun x := (x.2.2, x.2.1, x.1)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem adjugateIdentity_7 (hF : PrimeMatrixCondition_3) (H : DetModularGroupCondition t N₀ m₀ c F)
    (hψ : ψ.det = t) (τ₁ τ₂ : ℍ) : zModFinsuppSingle c ψ.adjugate τ₂ τ₁ = zModFinsuppSingle c ψ τ₁ τ₂ := by
  unfold zModFinsuppSingle
  conv_rhs => rw [← (zMod_177 p).tsum_eq]
  congr 1
  funext x
  rw [finsuppSingleIdentity_5 hF H hψ]
  simp only [zMod_177, Equiv.coe_fn_mk]
  rw [mul_right_comm (ZMod.stdAddChar x.2.1 : ℂ)]

private theorem adjugateIdentity_9 (hF : PrimeMatrixCondition_3) (H : DetModularGroupCondition t N₀ m₀ c F)
    (hψ : ψ.det = t) (τ₁ τ₂ : ℍ) : qParamIccZMod c ψ.adjugate m₀ τ₂ τ₁ = qParamIccZMod c ψ m₀ τ₁ τ₂ := by
  simp only [qParamIccZMod]
  rw [iccZModIdentity_4 H hψ, iccZModIdentity_3 H hψ,
    iccZModIdentity_5 H hψ, adjugateIdentity_7 hF H hψ,
    mul_comm (qParam p τ₂ ^ (-iccZMod 1 c ψ m₀))]

private theorem adjugateIdentity_21 (τ : ℍ) : modularFormDiscriminant_4 0 ψ.adjugate τ = modularFormDiscriminant_4 1 ψ τ := by
  simp [modularFormDiscriminant_4, Matrix.adjugate_fin_two, div_neg, neg_div]

private theorem adjugateIdentity_14 (τ : ℍ) : modularFormDiscriminant_4 1 ψ.adjugate τ = modularFormDiscriminant_4 0 ψ τ := by
  simp [modularFormDiscriminant_4, Matrix.adjugate_fin_two, neg_div_neg_eq]

private theorem iccIdentity_3 (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.det = t) :
    icc c ψ.adjugate m₀ = icc c ψ m₀ := by
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1
  simp only [icc]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simpa using h (-((p * k : ℕ) : ℤ) ^ 2) 0

theorem DetModularGroupCondition.adjugateIdentity (hF : PrimeMatrixCondition_3) (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.det = t)
    (τ₁ τ₂ : ℍ) : modularFormDiscriminant_3 c ψ m₀ N₀ τ₁ τ₂ = modularFormDiscriminant_3 c ψ.adjugate m₀ N₀ τ₂ τ₁ := by
  have h10Impl : ψ.adjugate 1 0 = -ψ 1 0 := by simp [Matrix.adjugate_fin_two]
  have he : Even (icc c ψ m₀) := ⟨12 * ∑ k ∈ Finset.Icc 1 m₀,
    c ψ (-((p * k : ℕ) : ℤ) ^ 2) 0, by simp only [icc]; ring⟩
  simp only [modularFormDiscriminant_3]
  rw [adjugateIdentity_9 hF H hψ, adjugateIdentity_21, adjugateIdentity_14,
    iccIdentity_3 H hψ, ← neg_sub (modularFormDiscriminant τ₁) (modularFormDiscriminant τ₂), he.neg_zpow]
  simp only [h10Impl, neg_eq_zero]
  ring

end Corollaries

module

public import P.EllipticGaloisImages.AuxiliaryFunctions.DetEqMvPowerSeries2
public import P.EllipticGaloisImages.AuxiliaryFunctions.Isomorphic2

@[expose] public section

namespace LargeGaloisImage.E
open Corollaries hiding matrixZMod_3 DetModularGroupCondition finsuppSingle iccZMod_3 zModFinsuppSingle zModMatrixZMod iccZMod qParamIccZMod qParamIccZMod_2
  icc modularFormDiscriminant_3 iccZMod_2 iccZModIcc mvPowerSeriesSubring zModStdAddChar_2 mvPolynomialInProof_27 univFilter CoreMatrixZModSubringQParamData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : matrixZMod_3 p}
  {F : CardZModCondition p → matrixZMod_2 p → ℍ → ℂ} {ψ : CardZModCondition p}

private lemma subringEqOne_2 : subringInProof_48 p ^ p = 1 := by
  apply Subtype.ext
  have h : (p • (1 : ZMod p)) = 0 := by simp
  change (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1
  rw [← AddChar.map_nsmul_eq_pow, h, AddChar.map_zero_eq_one]

private lemma subringIdentity_18 (n : ℕ) : subringInProof_48 p ^ n = subringInProof_48 p ^ (n % p) := by
  conv_lhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, subringEqOne_2, one_pow, one_mul]

private lemma subringIdentity_31 (σ : subringInProof_6 p ≃+* subringInProof_6 p) {s : ZMod p}
    (hσ : σ (subringInProof_48 p) = subringInProof_48 p ^ s.val) (b : ZMod p) :
    σ (subringInProof_48 p ^ b.val) = subringInProof_48 p ^ (s * b).val := by
  rw [map_pow, hσ, ← pow_mul, ZMod.val_mul, ← subringIdentity_18]

private lemma DetModularGroupCondition.finsuppSingleIdentity_7 {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : matrixZMod_3 p}
    {F : CardZModCondition p → matrixZMod_2 p → ℍ → ℂ} {ψ : CardZModCondition p} (H : DetModularGroupCondition t N₀ m₀ c F)
    (hψ : ψ.subalgebraInProof t) {s : ZMod p} (hs : s ≠ 0) (a : ℤ) (b : ZMod p) (d : ℤ) :
    finsuppSingle c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) a (s * b) d =
      finsuppSingle c ψ a b d := by
  have hconj := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.2
  let u : GL (Fin 2) (ZMod p) := ⟨!![1, 0; 0, s⁻¹], !![1, 0; 0, s], by
    simp [Matrix.one_fin_two, inv_mul_cancel₀ hs], by simp [Matrix.one_fin_two, mul_inv_cancel₀ hs]⟩
  have htriImpl : matrixZMod_4 a (s * b) d = !![1, 0; 0, s⁻¹] * matrixZMod_4 a b d * !![1, 0; 0, s] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrixZMod_4] <;> field_simp
  rw [finsuppSingle, finsuppSingle, htriImpl]
  exact hconj u _ _

private lemma DetModularGroupCondition.mvPowerSeriesEqMul {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : matrixZMod_3 p}
    {F : CardZModCondition p → matrixZMod_2 p → ℍ → ℂ} {ψ : CardZModCondition p} (H : DetModularGroupCondition t N₀ m₀ c F)
    (hψ : ψ.subalgebraInProof t) (σ : subringInProof_6 p ≃+* subringInProof_6 p) {s : ZMod p} (hs : s ≠ 0)
    (hσ : σ (subringInProof_48 p) = subringInProof_48 p ^ s.val) :
    MvPowerSeries.map σ.toRingHom (mvPowerSeriesSubring c ψ m₀) =
      mvPowerSeriesSubring c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ := by
  simp only [mvPowerSeriesSubring, map_prod]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun d _ => ?_
  refine Fintype.prod_equiv (Equiv.mulLeft₀ s hs) _ _ fun b => ?_
  have hb : s * b = 0 ↔ b = 0 := by simp [hs]
  simp only [Equiv.mulLeft₀_apply, hb, H.finsuppSingleIdentity_7 hψ hs]
  split_ifs
  · exact map_one _
  · rw [← subringIdentity_31 σ hσ b]
    simp [MvPowerSeries.map_X, MvPowerSeries.map_C]

theorem DetModularGroupCondition.mvPowerSeriesIdentity_4 (H : DetModularGroupCondition t N₀ m₀ c F) (ht : t ≠ 0) (hψ : ψ.subalgebraInProof t)
    {A : ℕ}
    (σ : subringInProof_6 p ≃+* subringInProof_6 p) {s : ZMod p} (hs : s ≠ 0)
    (hσ : σ (subringInProof_48 p) = subringInProof_48 p ^ s.val) {S S' : MvPowerSeries (Fin 2) (subringInProof_6 p)}
    (hS : HasSumMvPowerSeriesCondition A (modularFormDiscriminant_3 c ψ m₀ N₀) S)
    (hS' : HasSumMvPowerSeriesCondition A (modularFormDiscriminant_3 c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ N₀) S') :
    MvPowerSeries.map σ.toRingHom S = S' := by
  have hbdd : ∃ k : ℕ, ∀ φ : CardZModCondition p, φ.subalgebraInProof t → ∀ i, iccZModIcc i c φ m₀ N₀ ≤ (A + k : ℕ) := by
    obtain ⟨B, hB⟩ := (Set.finite_range
      fun x : CardZModCondition p × Fin 2 => iccZModIcc x.2 c x.1 m₀ N₀).bddAbove
    refine ⟨B.toNat, fun φ _ i => ?_⟩
    have h := hB ⟨(φ, i), rfl⟩
    simp only at h
    omega
  obtain ⟨k, hk⟩ := hbdd
  obtain ⟨G, hG, hShape_4⟩ := H.detEqMvPowerSeries ht hk
  have hψ' : (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s] : CardZModCondition p).subalgebraInProof t := hψ.conj hs
  have h₁ := (hS.mvPowerSeriesMonomial k).isomorphicImpl (hG ψ hψ)
  have h₂ := (hS'.mvPowerSeriesMonomial k).isomorphicImpl (hG _ hψ')
  have h₃ := congrArg (MvPowerSeries.map σ.toRingHom) h₁
  rw [map_mul, map_mul, H.mvPowerSeriesEqMul hψ σ hs hσ, hShape_4 σ s hs hσ ψ hψ, ← h₂,
    MvPowerSeries.map_monomial, map_one] at h₃
  ext1 e
  have h₄ := congrArg
    (MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 k + e)) h₃
  simpa only [MvPowerSeries.coeff_add_monomial_mul, one_mul] using h₄

end LargeGaloisImage.E

module
public import P.EllipticGaloisImages.AuxiliaryFunctions.ExistsZMod
public import P.EllipticGaloisImages.AuxiliaryFunctions.DetEqMvPowerSeries

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : matrixZMod_3 p}
  {F : matrixZMod_2 p → matrixZMod_2 p → ℍ → ℂ} {ψ : matrixZMod_2 p}

private lemma isCoprimeInProof_6 {x : ℤ} (hx : (x : ZMod p) ≠ 0) :
    IsCoprime x p := by
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
  exact ((hp.irreducible.coprime_iff_not_dvd).mpr hx).symm

private lemma zModEqIsCoprime {x : ℤ} (hx : IsCoprime x p) (y : ℤ) :
    ∃ y' : ℤ, (y' : ZMod p) = y ∧ IsCoprime x y' := by
  obtain ⟨u, v, h⟩ := hx
  refine ⟨y + (1 - y) * v * p, by simp, (1 - y) * u, 1, ?_⟩
  linear_combination (1 - y) * h

private lemma zModIdentity_54 {x y : ZMod p} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ x₀ y₀ : ℤ, (x₀ : ZMod p) = x ∧ (y₀ : ZMod p) = y ∧ IsCoprime x₀ y₀ := by
  rcases h with hx | hy
  · obtain ⟨y₀, hy₀, hcoImpl⟩ := zModEqIsCoprime
      (isCoprimeInProof_6 (p := p) (x := (x.val : ℤ))
        (by rwa [Int.cast_natCast, ZMod.natCast_zmod_val])) (y.val : ℤ)
    refine ⟨x.val, y₀, by rw [Int.cast_natCast, ZMod.natCast_zmod_val], ?_, hcoImpl⟩
    rwa [Int.cast_natCast, ZMod.natCast_zmod_val] at hy₀
  · obtain ⟨x₀, hx₀, hcoImpl⟩ := zModEqIsCoprime
      (isCoprimeInProof_6 (p := p) (x := (y.val : ℤ))
        (by rwa [Int.cast_natCast, ZMod.natCast_zmod_val])) (x.val : ℤ)
    refine ⟨x₀, y.val, ?_, by rw [Int.cast_natCast, ZMod.natCast_zmod_val], hcoImpl.symm⟩
    rwa [Int.cast_natCast, ZMod.natCast_zmod_val] at hx₀

private lemma zModEqM {M : matrixZMod_2 p} (hM : M.det = 1) :
    ∃ g : SL(2, ℤ), g.1.map ((↑) : ℤ → ZMod p) = M := by
  have mulLeAdd : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0 := by
    by_contra h
    push Not at h
    rw [det_fin_two, h.1, h.2] at hM
    simp at hM
  obtain ⟨c₀, d₀, hc, hd, hcoImpl⟩ := zModIdentity_54 mulLeAdd
  obtain ⟨g₀, -, hg₀⟩ := ModularGroup.bottom_row_surj (R := ℤ)
    (show ![c₀, d₀] ∈ {cd : Fin 2 → ℤ | IsCoprime (cd 0) (cd 1)} from hcoImpl)
  have h10Impl : g₀.1 1 0 = c₀ := congrFun hg₀ 0
  have h11Impl : g₀.1 1 1 = d₀ := congrFun hg₀ 1
  have hN : g₀.1 0 0 * g₀.1 1 1 - g₀.1 0 1 * g₀.1 1 0 = 1 := by
    have := g₀.2
    rwa [det_fin_two] at this
  rw [h10Impl, h11Impl] at hN
  have hN' : ((g₀.1 0 0 : ℤ) : ZMod p) * M 1 1 - ((g₀.1 0 1 : ℤ) : ZMod p) * M 1 0 = 1 := by
    rw [← hc, ← hd]
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) hN
  rw [det_fin_two] at hM
  set x : ZMod p := M 0 1 * ((g₀.1 0 0 : ℤ) : ZMod p) - M 0 0 * ((g₀.1 0 1 : ℤ) : ZMod p) with hx
  let T : SL(2, ℤ) := ⟨!![1, (x.val : ℤ); 0, 1], by simp [det_fin_two]⟩
  refine ⟨T * g₀, ?_⟩
  rw [show (T * g₀).1 = T.1 * g₀.1 from rfl]
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [T, h10Impl, h11Impl, hc, hd, ZMod.intCast_cast, ZMod.cast_id']
  · linear_combination (-((g₀.1 0 0 : ℤ) : ZMod p)) * hM + M 0 0 * hN'
  · linear_combination (-((g₀.1 0 1 : ℤ) : ZMod p)) * hM + M 0 1 * hN'

private lemma matrixZModIdentity_18 (a : ℤ) (b : ZMod p) (d : ℤ) :
    (matrixZMod_4 a b d : matrixZMod_2 p).adjugate = matrixZMod_4 d (-b) a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixZMod_4, adjugate_fin_two]

private lemma iccZModIdentity (ψ : matrixZMod_2 p) :
    iccZModIcc 0 c ψ m₀ N₀ = 2 * p * N₀ - iccZMod_2 c ψ m₀ N₀ - p * icc c ψ m₀ := by
  simp only [iccZModIcc, iccZMod_2]
  ring

private lemma iccIdentity_5
    (hL : ∀ (g h : SL(2, ZMod p)) m X, c (g.1 * ψ * h.1) m (g.1 * X * h.1) = c ψ m X)
    {M : matrixZMod_2 p} (hM : M.det = 1) : icc c (M * ψ) m₀ = icc c ψ m₀ := by
  simp only [icc]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have := hL ⟨M, hM⟩ 1 (-((p * k : ℕ) : ℤ) ^ 2) 0
  simpa using this

private lemma iccIdentity_3 (hA : ∀ m X, c ψ.adjugate m X.adjugate = c ψ m X) :
    icc c ψ.adjugate m₀ = icc c ψ m₀ := by
  simp only [icc]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have := hA (-((p * k : ℕ) : ℤ) ^ 2) 0
  rwa [adjugate_zero] at this

private lemma adjugateIdentity_10 (ψ : matrixZMod_2 p) : corollariesInProof_8 ψ.adjugate = corollariesInProof_8 ψ := by
  simp [corollariesInProof_8, adjugate_fin_two]

private lemma iccZModIdentity_2 (hA : ∀ m X, c ψ.adjugate m X.adjugate = c ψ m X) :
    iccZMod 1 c ψ m₀ = iccZMod 0 c ψ.adjugate m₀ := by
  simp only [iccZMod, finsuppSingle, ite_true, ite_false,
    one_ne_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  calc ∑ b : ZMod p, (x : ℤ) * c ψ (-((y : ℤ) * x)) (matrixZMod_4 (y : ℤ) b (x : ℤ))
      = ∑ b : ZMod p, (x : ℤ) * c ψ.adjugate (-((x : ℤ) * y)) (matrixZMod_4 (x : ℤ) (-b) (y : ℤ)) :=
        Finset.sum_congr rfl fun b _ => by rw [← matrixZModIdentity_18, hA, mul_comm (y : ℤ)]
    _ = ∑ b : ZMod p, (x : ℤ) * c ψ.adjugate (-((x : ℤ) * y)) (matrixZMod_4 (x : ℤ) b (y : ℤ)) :=
        Fintype.sum_equiv (Equiv.neg _) _ _ fun b => rfl

private lemma adjugateIdentity_8 (hA : ∀ m X, c ψ.adjugate m X.adjugate = c ψ m X) :
    iccZModIcc 1 c ψ m₀ N₀ = iccZModIcc 0 c ψ.adjugate m₀ N₀ := by
  simp only [iccZModIcc]
  rw [iccZModIdentity_2 hA, adjugateIdentity_10, iccIdentity_3 hA]

theorem DetModularGroupCondition.hunitIsUnitEq (hF : PrimeMatrixCondition_3) (H : DetModularGroupCondition t N₀ m₀ c F) (hp : 1000 ≤ p)
    (ht : t ≠ 0) {ψ ψ' : matrixZMod_2 p} (hψ : ψ.det = t) (hψ' : ψ'.det = t) (k k' : Fin 2) :
    iccZModIcc k c ψ m₀ N₀ = iccZModIcc k' c ψ' m₀ N₀ := by
  obtain ⟨-, -, -, -, -, -, -, hL, -, -⟩ := H.2.2 ψ hψ
  have hunit : IsUnit ψ.det := by rw [hψ]; exact ht.isUnit
  have P0 : ∀ φ : matrixZMod_2 p, φ.det = t → iccZModIcc 0 c φ m₀ N₀ = iccZModIcc 0 c ψ m₀ N₀ := by
    intro φ hφ
    have hM : (φ * ψ⁻¹).det = 1 := by
      have h1 : (φ * ψ⁻¹).det * ψ.det = 1 * ψ.det := by
        rw [← det_mul, nonsing_inv_mul_cancel_right ψ φ hunit, hφ, hψ, one_mul]
      exact mul_right_cancel₀ (hψ ▸ ht) h1
    obtain ⟨g, hg⟩ := zModEqM hM
    have hφ' : φ = g.1.map ((↑) : ℤ → ZMod p) * ψ := by
      rw [hg]
      exact (nonsing_inv_mul_cancel_right ψ φ hunit).symm
    rw [iccZModIdentity, iccZModIdentity, hφ', H.zModEqIccZMod hF hp ht hψ g, hg,
      iccIdentity_5 hL hM]
  have P : ∀ (j : Fin 2) (φ : matrixZMod_2 p), φ.det = t →
      iccZModIcc j c φ m₀ N₀ = iccZModIcc 0 c ψ m₀ N₀ := by
    intro j φ hφ
    fin_cases j
    · exact P0 φ hφ
    · obtain ⟨-, -, -, -, -, -, -, -, hA, -⟩ := H.2.2 φ hφ
      rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, adjugateIdentity_8 hA]
      exact P0 _ (by simp [det_adjugate, hφ])
  rw [P k ψ hψ, P k' ψ' hψ']

end Corollaries

import P.MixedShimuraVarieties.MixedShimuraData.BijOnConnectedComponentIn

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.Q.InvInvZpowNegOneTheory
open Matrix Complex PureShimura MixedShimura
open SiegelModularVarieties (idealMvPowerSeries_2 matrixSymplecticGroup Pt SubringIsHomogeneousOneData matrixInProof_37)
open OptimalSubvarieties (e3Impl low)
variable {g r : ℕ}

def η (g r : ℕ) : Fin (g + r) → ℤ := Fin.append (fun _ => 0) fun _ => 1
def ω (g r : ℕ) : idealMvPowerSeries_2 (g + r) → ℤ := Sum.elim (η g r) fun i => -η g r i
theorem castAddEqZero (i : Fin g) : η g r (Fin.castAdd r i) = 0 := Fin.append_left _ _ i
theorem natAddEqOne (j : Fin r) : η g r (Fin.natAdd g j) = 1 := Fin.append_right _ _ j
theorem inlIdentity_73 (i : Fin (g + r)) : ω g r (.inl i) = η g r i := rfl
theorem inrIdentity_73 (i : Fin (g + r)) : ω g r (.inr i) = -η g r i := rfl
theorem inlEqZero (i : idealMvPowerSeries_2 g) : ω g r (e3Impl g r (.inl i)) = 0 := by
  rcases i with i | i
  exacts [castAddEqZero i, neg_eq_zero.2 (castAddEqZero i)]
theorem inrEqOne (j : Fin r) : ω g r (e3Impl g r (.inr (.inl j))) = 1 := natAddEqOne j
theorem inrIdentity_14 (j : Fin r) : ω g r (e3Impl g r (.inr (.inr j))) = -1 := congrArg Neg.neg (natAddEqOne j)
theorem ofFnIdentity_2 : -OptimalSubvarieties.submatrixIdentity_2 g r = diagonal fun a => (ω g r a : ℚ) := by
  ext a b
  obtain ⟨a, rfl⟩ := (e3Impl g r).surjective a
  obtain ⟨b, rfl⟩ := (e3Impl g r).surjective b
  rw [diagonal_apply]
  rcases a with a | a | a <;> rcases b with b | b | b <;> simp [OptimalSubvarieties.submatrixIdentity_2, OptimalSubvarieties.analyticAtIdentity, OptimalSubvarieties.detEqFromCols, inlEqZero, inrEqOne, inrIdentity_14, one_apply]
  split_ifs <;> simp

section
variable {K : Type} [Field K] {s t : K}
def prodMemF (t : K) : matrixSymplecticGroup (g + r) K := diagonal fun a => t ^ ω g r a
theorem addEqOne_16 (h : s * t = 1) : (prodMemF s : matrixSymplecticGroup (g + r) K) * prodMemF t = 1 := by
  simp only [prodMemF, diagonal_mul_diagonal, ← mul_zpow, h, _root_.one_zpow, diagonal_one]
def cjImpl (t : K) : matrixSymplecticGroup (g + r) K →ₗ[K] matrixSymplecticGroup (g + r) K := LinearMap.mulLeftRight K (prodMemF t, prodMemF t⁻¹)
theorem ofRealIdentity_8 (A : matrixSymplecticGroup (g + r) K) : cjImpl t A = prodMemF t * A * prodMemF t⁻¹ := LinearMap.mulLeftRight_apply _ _ _
theorem hJImpl : (prodMemF t : matrixSymplecticGroup (g + r) K) * J _ K = J _ K * prodMemF t⁻¹ := by
  ext (i | i) (j | j) <;> by_cases e : i = j <;> simp [prodMemF, J, inlIdentity_73, inrIdentity_73, one_apply, e]
theorem hlowImpl (j : Fin r) : prodMemF t *ᵥ low K g j = t • low K g j := funext fun a => by
  rw [prodMemF, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases e : a = .inl (Fin.natAdd g j)
  · rw [e, inlIdentity_73, natAddEqOne, zpow_one]
  · rw [low, Pi.single_eq_of_ne e, mul_zero, mul_zero]
variable (h : t ≠ 0)
include h
theorem powIdentity_202 (A : matrixSymplecticGroup (g + r) K) (a b) : cjImpl t A a b = t ^ (ω g r a - ω g r b) * A a b := by
  rw [ofRealIdentity_8, prodMemF, prodMemF, mul_diagonal, diagonal_mul, zpow_sub₀ h, _root_.inv_zpow, div_eq_mul_inv, mul_right_comm]
theorem mulIdentity_51 (A C : matrixSymplecticGroup (g + r) K) : cjImpl t (A * C) = cjImpl t A * cjImpl t C := by
  simp only [ofRealIdentity_8, mul_assoc]
  rw [← mul_assoc (prodMemF t⁻¹) (prodMemF t), addEqOne_16 (inv_mul_cancel₀ h), one_mul]
theorem zIdentity_13 (A : matrixSymplecticGroup (g + r) K) : cjImpl t⁻¹ (cjImpl t A) = A := Matrix.ext fun a b => by
  rw [powIdentity_202 (inv_ne_zero h), powIdentity_202 h, ← mul_assoc, ← mul_zpow, inv_mul_cancel₀ h, _root_.one_zpow, one_mul]
end

theorem evalIffAeval {t : ℚ} (h : t ≠ 0) {A : matrixSymplecticGroup (g + r) ℚ} (p : OptimalSubvarieties.LowLieCondition A) : OptimalSubvarieties.LowLieCondition (cjImpl t A) := by
  obtain ⟨a, c, b⟩ := p
  refine ⟨?_, c, fun j => ?_⟩
  · have u : ∀ s : ℚ, (prodMemF s : matrixSymplecticGroup (g + r) ℚ)ᵀ = prodMemF s := fun s => diagonal_transpose _
    have v := hJImpl (g := g) (r := r) (t := t⁻¹)
    have := congrArg (fun X => prodMemF t⁻¹ * X * prodMemF t⁻¹) a
    rw [inv_inv] at v
    simp only [mul_add, add_mul, mul_zero, zero_mul] at this
    rw [SubringIsHomogeneousOneData, ofRealIdentity_8, transpose_mul, transpose_mul, u, u, ← this, mul_assoc, mul_assoc, hJImpl, ← mul_assoc (J _ ℚ), ← mul_assoc (J _ ℚ), ← v]
    simp only [mul_assoc]
  · rw [ofRealIdentity_8, ← mulVec_mulVec, ← mulVec_mulVec, hlowImpl, mulVec_smul, b, mulVec_smul, mulVec_smul, hlowImpl, smul_comm c, inv_smul_smul₀ h]
theorem toCIdentity_18 {t : ℚ} (h : t ≠ 0) (A : matrixSymplecticGroup (g + r) ℚ) : OptimalSubvarieties.toC (cjImpl t A) = cjImpl (t : ℂ) (OptimalSubvarieties.toC A) := Matrix.ext fun a b => by
  rw [powIdentity_202 (Rat.cast_ne_zero.2 h), OptimalSubvarieties.toC, OptimalSubvarieties.toC, map_apply, map_apply, powIdentity_202 h]
  push_cast
  rfl

section
variable {s t : ℂ} {T : Pt (g + r)}
def aevalEqPolynomial_2 (t : ℂ) (T : Pt (g + r)) : Pt (g + r) := of fun i j => t ^ η g r i * T i j * t ^ η g r j
theorem tIdentity_3 (h : s * t = 1) : aevalEqPolynomial_2 s (aevalEqPolynomial_2 t T) = T := Matrix.ext fun i j => by
  have e : ∀ k : ℤ, s ^ k * t ^ k = 1 := fun k => by rw [← mul_zpow, h, _root_.one_zpow]
  simp only [aevalEqPolynomial_2, of_apply]
  linear_combination (T i j * (s ^ η g r j * t ^ η g r j)) * e (η g r i) + T i j * e (η g r j)
theorem normLeBoundedContinuousFunction (m : T ∈ OptimalSubvarieties.detEqUniv g r) : aevalEqPolynomial_2 t T ∈ OptimalSubvarieties.detEqUniv g r := ⟨Matrix.ext fun i j => by
  simp only [aevalEqPolynomial_2, transpose_apply, of_apply, m.1.apply i j]
  ring, by
  rw [show (aevalEqPolynomial_2 t T).submatrix (Fin.castAdd r) (Fin.castAdd r) = T.submatrix (Fin.castAdd r) (Fin.castAdd r) from
    Matrix.ext fun i j => by simp [aevalEqPolynomial_2, castAddEqZero]]
  exact m.2⟩
variable (h : t ≠ 0)
include h
theorem subringIdentity (a j) : matrixInProof_37 (aevalEqPolynomial_2 t T) a j = t ^ ω g r a * matrixInProof_37 T a j * t ^ η g r j := by
  rcases a with i | i
  · rfl
  · by_cases e : i = j <;> simp [matrixInProof_37, inrIdentity_73, one_apply, e, zpow_ne_zero _ h]
theorem mulDiagonalDiagonalMulEq_2 (u : star t = t) : OptimalSubvarieties.grImpl (aevalEqPolynomial_2 t T) = cjImpl t (OptimalSubvarieties.grImpl T) := by
  have f : OptimalSubvarieties.vEqZero (aevalEqPolynomial_2 t T) = prodMemF t * OptimalSubvarieties.vEqZero T * prodMemF t := by
    ext a (j | j)
    · rw [prodMemF, mul_diagonal, diagonal_mul]
      exact subringIdentity h a j
    · rw [prodMemF, mul_diagonal, diagonal_mul, inrIdentity_73]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [OptimalSubvarieties.vEqZero, fromCols_apply_inr, of_apply, Fin.addCases_left]
        rw [subringIdentity h, star_mul', star_mul', star_zpow₀, star_zpow₀, u, castAddEqZero, neg_zero]
      · have := congrFun (hlowImpl (g := g) (t := t) j) a
        rw [prodMemF, mulVec_diagonal] at this
        simp only [OptimalSubvarieties.vEqZero, fromCols_apply_inr, of_apply, Fin.addCases_right]
        rw [this, natAddEqOne, Pi.smul_apply, smul_eq_mul, _root_.zpow_neg_one, mul_right_comm, mul_inv_cancel₀ h, one_mul]
  have c : (prodMemF t : matrixSymplecticGroup (g + r) ℂ) * fromBlocks (I • 1) 0 0 (-I • 1) = fromBlocks (I • 1) 0 0 (-I • 1) * prodMemF t := by
    ext (i | i) (j | j) <;> by_cases e : i = j <;> simp [prodMemF, one_apply, e, mul_comm]
  have i := addEqOne_16 (g := g) (r := r) (mul_inv_cancel₀ h)
  rw [OptimalSubvarieties.grImpl, OptimalSubvarieties.grImpl, f, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv i, ofRealIdentity_8, mul_assoc _ (prodMemF t), c]
  simp only [mul_assoc]
  rw [← mul_assoc (prodMemF t) (prodMemF t⁻¹), i, one_mul]
end

variable {n : ℕ} {D : Datum n} {μ₀ : MatrixMvPolynomialCondition n ℂ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} (e : RankMatrixCondition D μ₀ r B 𝔲) {t : ℚ} (h : t ≠ 0)
include h in
theorem matrixValuationSubring {k : ℕ} {x : MatrixMvPolynomialCondition n ℚ} (m : x ∈ grImpl D.L D.w ℚ k) : cjImpl t (e.ρ x) = e.ρ (t ^ k • x) := Matrix.ext fun a b => by
  have q := (e.colIdentity D.w).2.2 x
  rw [show ad D.L ℚ D.w *ᵥ x = _ from m, map_smul, e.inj.2.2.1, ofFnIdentity_2] at q
  replace q := congrFun (congrFun q a) b
  rw [Matrix.sub_apply, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul] at q
  rw [powIdentity_202 h, map_smul, Matrix.smul_apply, smul_eq_mul]
  by_cases z : e.ρ x a b = 0
  · rw [z, mul_zero, mul_zero]
  · rw [show ω g r a - ω g r b = k from Int.cast_injective (α := ℚ) (mul_right_cancel₀ z (by push_cast; linear_combination -q)),
      zpow_natCast]
def linearIndependentGtSubmodule (i : t⁻¹.den = 1) : RankMatrixCondition D μ₀ r B 𝔲 where
  ρ := cjImpl t ∘ₗ e.ρ
  α := e.α
  σ μ := (aevalEqPolynomial_2 t (e.σ μ).1, (e.σ μ).2)
  subIsSymm := ⟨e.subIsSymm.1, fun A => (e.subIsSymm.2 A).trans ⟨fun ⟨x, m, q⟩ => have m' := D.u.smul_mem (t ^ 2)⁻¹ m
    ⟨_, m', q.trans (((matrixValuationSubring e h (D.low m')).trans (by rw [smul_inv_smul₀ (pow_ne_zero 2 h)])).symm)⟩,
    fun ⟨x, m, q⟩ => ⟨_, D.u.smul_mem (t ^ 2) m, q.trans (matrixValuationSubring e h (D.low m))⟩⟩⟩
  colIdentity x := ⟨evalIffAeval h (e.colIdentity x).1, (e.colIdentity x).2.1, fun y => by
    simp only [LinearMap.comp_apply]
    rw [(e.colIdentity x).2.2, map_sub, mulIdentity_51 h, mulIdentity_51 h]⟩
  inj := ⟨e.inj.1, fun x p => e.inj.2.1 x (by rw [← zIdentity_13 h (e.ρ x), show cjImpl t (e.ρ x) = 0 from p, map_zero]), by
    rw [LinearMap.comp_apply, e.inj.2.2.1, ofFnIdentity_2]
    ext a b
    rw [powIdentity_202 h]
    by_cases z : a = b <;> simp [z], e.inj.2.2.2⟩
  pt μ x := by
    have h' : (t : ℂ) ≠ 0 := Rat.cast_ne_zero.2 h
    have k : cjImpl (t : ℂ) ((2 * I) • ∑ i, μ i • OptimalSubvarieties.toC (e.ρ (Pi.single i 1))) =
        (2 * I) • ∑ i, μ i • OptimalSubvarieties.toC ((cjImpl t ∘ₗ e.ρ) (Pi.single i 1)) := by
      simp only [map_smul, map_sum, LinearMap.comp_apply, toCIdentity_18 h]
    constructor
    · rintro ⟨m, rfl⟩
      obtain ⟨a, b, c⟩ := (e.pt μ _).1 ⟨m, rfl⟩
      exact ⟨⟨normLeBoundedContinuousFunction a.1, a.2⟩, b, (mulDiagonalDiagonalMulEq_2 h' (star_ratCast t)).trans ((congrArg _ c).trans k)⟩
    · rintro ⟨a, b, c⟩
      obtain ⟨m, q⟩ := (e.pt μ (aevalEqPolynomial_2 (t : ℂ)⁻¹ x.1, x.2)).2 ⟨⟨normLeBoundedContinuousFunction a.1, a.2⟩, b,
        (mulDiagonalDiagonalMulEq_2 (inv_ne_zero h') (by rw [star_inv₀, star_ratCast])).trans (by rw [c, ← k, zIdentity_13 h'])⟩
      exact ⟨m, by rw [← q]; exact Prod.ext (tIdentity_3 (mul_inv_cancel₀ h')).symm rfl⟩
  col := ((MulAction.bijective₀ (α := idealMvPowerSeries_2 g → ℚ) h).bijOn_univ.comp e.col).congr fun v _ => funext fun i => by
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, LinearMap.comp_apply, powIdentity_202 h, inlEqZero, inrIdentity_14, Finset.mul_sum]
    simp
  weierstrassPIdentity s m p j := by
    have := e.weierstrassPIdentity (t ^ 2 • s) (show _ *ᵥ _ = _ by rw [mulVec_smul, show _ *ᵥ s = _ from m, smul_comm]) (fun a b => matrixValuationSubring e h m ▸ p a b) j
    rw [show s j = ((t⁻¹.num ^ 2 * ((t ^ 2 • s) j).num : ℤ) : ℚ) by
      push_cast
      rw [(Rat.den_eq_one_iff _).1 i, (Rat.den_eq_one_iff _).1 this, Pi.smul_apply, smul_eq_mul]
      field_simp]
    exact Rat.den_intCast _

end MixedShimuraBounds.Q.InvInvZpowNegOneTheory

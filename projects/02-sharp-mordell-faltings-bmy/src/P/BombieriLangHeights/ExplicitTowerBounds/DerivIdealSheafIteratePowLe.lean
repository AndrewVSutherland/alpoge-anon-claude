module
public import P.BombieriLangHeights.ExplicitTowerBounds.ErrPair
public import P.BombieriLangHeights.DivisorialModels.LogNonneg

public section

namespace Arithmetic.TowerFactorials
open AbcStatement MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.ExplicitHeights.LiftLangCondition

variable {a : ℕ} {G G' : ℕ → ℕ}

namespace lamInProof

theorem add_memInProof (h : lamInProof a G) (b : ℕ) : a + b + 2 ≤ G b := (Nat.le_self_pow (by norm_num) _).trans (h.matrixEqFinitePlace b)

theorem powBoundInProof_6 (h : lamInProof a G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  have le : id ≤ G := fun x => le_trans (by change x ≤ a + x + 2; omega) (h.add_memInProof x)
  (h.mono.iterate i hb).trans (Function.monotone_iterate_of_id_le le hij b')

theorem bLePow (h : lamInProof a G) (i b : ℕ) : b ≤ G^[i] b := h.powBoundInProof_6 (Nat.zero_le i) le_rfl

theorem addLeMax (h : lamInProof a G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := h.add_memInProof (G^[i] b)
    rw [Function.iterate_succ_apply']
    omega

theorem powBoundInProof_4 (h : lamInProof a G) {x i b : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.mono hx

theorem derivIdealSheafIterate_pow_le (h : lamInProof a G) {x i b : ℕ} (hx : x ≤ a + G^[i] b + 2) : x ^ 4 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.pow_le_pow_left hx 4).trans (h.matrixEqFinitePlace _)

theorem addLeMax_3 (h : lamInProof a G) {x y i b : ℕ} (hx : x ≤ a + G^[i] b) (hy : y ≤ a + G^[i] b) :
    4 * (x * y + x + y + 1) ≤ G^[i + 1] b := by
  refine le_trans ?_ (h.derivIdealSheafIterate_pow_le le_rfl)
  generalize a + G^[i] b = t at hx hy
  have h₁ : (x + 1) * (y + 1) ≤ (t + 2) * (t + 2) := Nat.mul_le_mul (by omega) (by omega)
  have h₂ : 2 * 2 ≤ (t + 2) * (t + 2) := Nat.mul_le_mul (by omega) (by omega)
  calc 4 * (x * y + x + y + 1) = 2 * 2 * ((x + 1) * (y + 1)) := by ring
    _ ≤ (t + 2) * (t + 2) * ((t + 2) * (t + 2)) := Nat.mul_le_mul h₂ h₁
    _ = (t + 2) ^ 4 := by ring

theorem valuationNeZero (h : lamInProof a G) {K F τ : Type} [Field K] [CharZero K] [Field F] [Fintype τ] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {g s : ℕ} (hs : G g ≤ s) {z : PointImpl K F} (hz : AlgOfSizeCondition s y z) {x : K}
    (hx : AlgOfSize g y x) (hx₀ : x ≠ 0) : z.val x * z.val x⁻¹ = 1 := by
  have inv := (h.algOfSizeNatAbs ⟨K, τ, y, hy⟩ g x x hx hx).2.2.2.1
  have hg : g ≤ s := le_trans (by have := h.add_memInProof g; omega) hs
  have h₁ := hz x (algOfSize hg hx)
  have h₂ := hz x⁻¹ (algOfSize hs inv)
  rw [pointEq z h₁, pointEq z h₂, ← map_mul, ← map_one z.φ]
  exact congrArg z.φ (Subtype.ext (mul_inv_cancel₀ hx₀))

theorem algOfSizeGen (h : lamInProof a G) {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : IsTranscendenceBasisCondition a P T)
    (hD : HeightBounds.ArithmeticEffectiveFormCondition P T) {g : ℕ} {u : Fin P.n → P.K} (hu : ∀ l, AlgOfSize g (P.x ∘ T) (u l)) :
    AlgOfSize (G^[4] g) (P.x ∘ T) (P.matrixDet u) := by
  have law := h.field P.K P.n (P.x ∘ T) hT.1 hT.2.1
  have am := h.algOfSizeNatAbs ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
  have entry : ∀ i j, AlgOfSize (G (G (G g))) (P.x ∘ T) (P.aevalEqPolynomial j (u i) / u i) := fun i j => by
    obtain ⟨-, -, -, inv, -, int⟩ := am g (u i) (u i) (hu i) (hu i)
    have aevalEqPolynomial := law.deriv (G g) (P.aevalEqPolynomial j) (u i) (fun l => by
      change AlgOfSize _ _ (P.aevalEqPolynomial j (P.x (T l)))
      rw [hD l j]
      split_ifs
      · simpa using int 1 Nat.one_le_two_pow
      · simpa using int 0 (Nat.zero_le _)) (algOfSize (h.bLePow 1 g) (hu i))
    rw [div_eq_mul_inv]
    exact (am _ _ _ aevalEqPolynomial (algOfSize (h.bLePow 1 _) inv)).2.1
  exact law.det _ _ fun i j => entry _ _

end lamInProof

namespace MatrixTranslateIsSymmPhaseCases

theorem le (h : MatrixTranslateIsSymmPhaseCases a G G') {i b b' : ℕ} (hi : i ≤ 99) (hb : b ≤ b') : G^[i] b ≤ G' b' :=
  (h.1.powBoundInProof_6 hi hb).trans (h.2 b')

theorem powLeSize (h : MatrixTranslateIsSymmPhaseCases a G G') {i L : ℕ} (hi : i ≤ 99 * L) (b : ℕ) : G^[i] b ≤ G'^[L] b := by
  refine (h.1.powBoundInProof_6 hi le_rfl).trans ?_
  rw [Function.iterate_mul]
  exact (h.1.mono.iterate 99).iterate_le_of_le h.2 L b

end MatrixTranslateIsSymmPhaseCases

end Arithmetic.TowerFactorials

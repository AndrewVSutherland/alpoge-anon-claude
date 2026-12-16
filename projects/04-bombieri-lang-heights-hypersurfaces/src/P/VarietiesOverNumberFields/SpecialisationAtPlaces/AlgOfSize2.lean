module
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.MatrixEqProd
public import P.EffectiveVojtaInequality.SizeCalculusRules.Count

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.LiftCondition_21
open Arithmetic.CompleteVarieties Arithmetic.V.EffectiveForm

private theorem mulLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((le_self_pow (by omega) (by omega)).trans (hG.2 b))

private theorem powBoundInProof_6 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (mulLePow_3 hG) h b

private theorem algOfSize_6 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem rangeIdentity_23 {n : ℕ} {K : Type} [Field K] [CharZero K] {τ : Fin n → K}
    {aevalEqPolynomial : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (hderImpl : ∀ a b, aevalEqPolynomial b (τ a) = if a = b then 1 else 0)
    (D : Derivation ℚ K K) (x : K) : D x = ∑ j, aevalEqPolynomial j x * D (τ j) := by
  conv_lhs => rw [algebraMapIdentity_63 hderImpl D]
  rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.coeFn_coe, Derivation.smul_apply, smul_eq_mul, mul_comm]

theorem algOfSize_29 {G : ℕ → ℕ} (hG : ValuationCondition G) (hL : SizeCalculus.ModelCondition G) {K : Type} [Field K]
    [CharZero K] {n g : ℕ} {τ : Fin n → K} (hτ : AlgebraicIndependent ℚ τ) (hn : n ≤ g)
    {aevalEqPolynomial : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (hderImpl : ∀ a b, aevalEqPolynomial b (τ a) = if a = b then 1 else 0)
    {y : Fin n → K} (hy : ∀ i, AlgOfSize g τ (y i)) (d : Fin n → Derivation ℚ K K)
    (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) (l j : Fin n) :
    AlgOfSize (G^[6] g) τ (d l (τ j)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn0Impl
  · exact l.elim0
  let E : FieldCharZeroCharZeroQuotData := { K := K, τ := Fin n, y := τ, indep := hτ }
  have hG1Impl : ∀ b, b ≤ G b := mulLePow_3 hG
  have hng : ∀ i, n ≤ G^[i] g := fun i => hn.trans (powBoundInProof_6 hG (Nat.zero_le i) g)
  have hconst : ∀ m : ℤ, m.natAbs ≤ 1 → AlgOfSize (G g) τ (m : K) := fun m hm =>
    (hL.1 E g _ _ (hy ⟨0, hn0Impl⟩) (hy ⟨0, hn0Impl⟩)).2.2.2.2.2 m (hm.trans Nat.one_le_two_pow)
  have h0 : AlgOfSize (G g) τ (0 : K) := by simpa using hconst 0 (by norm_num)
  have h1 : AlgOfSize (G g) τ (1 : K) := by simpa using hconst 1 (by norm_num)
  have hNormLeX : ∀ i k, AlgOfSize (G (G g)) τ (aevalEqPolynomial k (y i)) := by
    intro i k
    have hfam : E.FamImpl (G g) (fun a => aevalEqPolynomial k (E.y a)) := by
      refine ⟨?_, ?_, fun a => ?_⟩
      · change Fintype.card (Fin n) ≤ G g
        rw [Fintype.card_fin]; exact hng 1
      · rw [Fintype.card_fin]; exact hng 1
      · change AlgOfSize (G g) τ (aevalEqPolynomial k (τ a))
        rw [hderImpl a k]
        split_ifs
        exacts [h1, h0]
    exact hL.2.2.2.2.2.2.2.1 E (G g) (aevalEqPolynomial k) (y i) hfam (algOfSize_6 (hG1Impl g) (hy i))
  set M : Matrix (Fin n) (Fin n) K := Matrix.of fun i k => aevalEqPolynomial k (y i)
  have hMN : M * Matrix.of (fun k l => d l (τ k)) = 1 := by
    ext i l'
    rw [Matrix.mul_apply, Matrix.one_apply, ← hd i l', rangeIdentity_23 hderImpl (d l') (y i)]
    rfl
  have hvalImpl : d l (τ j) = (M.det)⁻¹ * (M.updateRow l (Pi.single j 1)).det := by
    have h := congrFun (congrFun (Matrix.inv_eq_right_inv hMN) j) l
    rw [Matrix.of_apply] at h
    rw [← h, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_apply]
  have hdetImpl : AlgOfSize (G (G (G g))) τ M.det :=
    (hL.2.1 E (G (G g)) (Fin n)).2 M (by rw [Fintype.card_fin]; exact hng 2) fun i k => hNormLeX i k
  have hupd : AlgOfSize (G (G (G g))) τ (M.updateRow l (Pi.single j 1)).det := by
    refine (hL.2.1 E (G (G g)) (Fin n)).2 _ (by rw [Fintype.card_fin]; exact hng 2) fun i k => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      exacts [algOfSize_6 (hG1Impl _) h1, algOfSize_6 (hG1Impl _) h0]
    · exact hNormLeX i k
  have hinv : AlgOfSize (G (G (G (G g)))) τ (M.det)⁻¹ := (hL.1 E _ _ _ hdetImpl hdetImpl).2.2.2.1
  have hprodImpl :
      AlgOfSize (G (G (G (G (G g))))) τ ((M.det)⁻¹ * (M.updateRow l (Pi.single j 1)).det) :=
    (hL.1 E _ _ _ hinv (algOfSize_6 (hG1Impl _) hupd)).2.1
  rw [hvalImpl]
  exact algOfSize_6 (powBoundInProof_6 hG (by norm_num : 5 ≤ 6) g) hprodImpl

end Arithmetic.CompleteVarieties.LiftCondition_21

module
public import P.ThetaNullHeights.PDerivationLifts.CharZeroPrimeCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_14.CharZeroPrimeCondition_2
open MvPolynomial Arithmetic.V.EffectiveForm

variable {S : Type} [Field S]

theorem castRingHomNeZero {k : Type} [Ring k] (p : ℕ) [CharP k p] {c : ℤ} (hc : c ≠ 0) (hlt : c.natAbs < p) :
    (c : k) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff k p]
  intro h
  exact hc (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by simpa using hlt))

theorem coeffLeSupport {σ : Type} {s : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded s P) (m : σ →₀ ℕ) :
    (P.coeff m).natAbs ≤ 2 ^ s := by
  by_cases hm : m ∈ P.support
  · exact le_trans (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm) h.2
  · simp [MvPolynomial.notMem_support_iff.mp hm]

theorem castRingHomNeZero_4 {σ k : Type} [Field k] (p : ℕ) [CharP k p] {s : ℕ} {P : MvPolynomial σ ℤ}
    (h : Bounded s P) (hp : 2 ^ s < p) {m : σ →₀ ℕ} (hm : P.coeff m ≠ 0) :
    (map (Int.castRingHom k) P).coeff m ≠ 0 := by
  rw [coeff_map]
  simpa using castRingHomNeZero (k := k) p hm (lt_of_le_of_lt (coeffLeSupport h m) hp)

theorem castRingHomNeZero_2 {σ k : Type} [Field k] (p : ℕ) [CharP k p] {s : ℕ} {P : MvPolynomial σ ℤ}
    (h : Bounded s P) (hp : 2 ^ s < p) (hP : P ≠ 0) : map (Int.castRingHom k) P ≠ 0 := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hP
  intro h0
  exact castRingHomNeZero_4 p h hp hm (by rw [h0]; simp)

theorem mvPolynomialIdentity_7 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : σ → A)
    (g : MvPolynomial σ ℤ) : φ (aeval x g) = aeval (fun i => φ (x i)) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

theorem oMembership_21 (p : ℕ) [Fact p.Prime] [CharP S p] (O : ValuationSubring S) (n : ℕ) :
    (n : S)⁻¹ ∈ O := by
  have : (n : S)⁻¹ = (((n : ZMod p)⁻¹).val : S) := by
    rw [← map_natCast (ZMod.castHom (dvd_refl p) S) n, ← map_inv₀, ← map_natCast (ZMod.castHom (dvd_refl p) S),
      ZMod.natCast_zmod_val]
  rw [this]
  exact natCast_mem O _

theorem oMembership_68 {A : Type} [CommRing A] {p : ℕ} (O : ValuationSubring S) {π : A →+* S} {δ : A → S}
    (h : PDerivationLifts.MapAddDepMapMulLeftEqAddData p π 1 δ) (n : ℕ) : δ n ∈ O := by
  induction n with
  | zero => rw [Nat.cast_zero, h.toFunEqZero]; exact zero_mem O
  | succ n ih =>
    rw [Nat.cast_succ, h.map_add, h.matrixEqS, map_natCast, map_one]
    refine sub_mem (add_mem ih (zero_mem _)) (mul_mem (one_mem _) ?_)
    unfold PDerivationLifts.depInProof_6
    exact sum_mem fun i _ => mul_mem (mul_mem (pow_mem (natCast_mem _ _) _) (pow_mem (one_mem _) _)) (natCast_mem _ _)

theorem oMembership_17 {A : Type} [CommRing A] (p : ℕ) [Fact p.Prime] [CharP S p] (O : ValuationSubring S)
    {π : A →+* S} {δ : A → S} (h : PDerivationLifts.MapAddDepMapMulLeftEqAddData p π 1 δ) (n : ℕ) (e : A) (hn : (n : S) ≠ 0)
    (he : π e ∈ O) (hNeInProof : δ (n * e) ∈ O) : δ e ∈ O := by
  have key : δ e = (δ (n * e) - π e ^ p * δ n) * ((n : S)⁻¹) ^ p := by
    rw [h.map_mul, map_natCast, add_sub_cancel_right, inv_pow, mul_comm ((n : S) ^ p),
      mul_inv_cancel_right₀ (pow_ne_zero p hn)]
  rw [key]
  exact mul_mem (sub_mem hNeInProof (mul_mem (pow_mem he _) (oMembership_68 O h n))) (pow_mem (oMembership_21 p O n) _)

theorem bMemO_2 (O : ValuationSubring S) {q : Polynomial S} (hq : q.Monic) (hc : ∀ i, q.coeff i ∈ O)
    {r : S} (hr : q.eval r = 0) : r ∈ O := by
  have hl : q ∈ Polynomial.lifts (algebraMap O S) :=
    (Polynomial.lifts_iff_coeff_lifts q).2 fun i => ⟨⟨q.coeff i, hc i⟩, rfl⟩
  obtain ⟨q', hRep, -, hq'⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hq
  have hint : IsIntegral O r := ⟨q', hq', by rw [← Polynomial.eval_map, hRep, hr]⟩
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← ha]
  exact a.2

theorem relIdentity_71 {κ μ : Type} [Fintype κ] [DecidableEq κ] (O : ValuationSubring S) (r : ℕ)
    (rel : μ → MvPolynomial κ ℤ) (z : κ → O) (h : CardMatrixCondition_2 r rel (fun k => IsLocalRing.residue O (z k)) (· ≠ 0)) :
    CardMatrixCondition_2 r rel (fun k => (z k : S)) (O.valuation · = 1) := by
  obtain ⟨B, e, hcard, hdetImpl⟩ := h
  refine ⟨B, e, hcard, ?_⟩
  set subringInProof_17 : Matrix B B O := Matrix.of fun i j : B => aeval z (pderiv (j : κ) (rel (e i)))
  have hS : (Matrix.of fun i j : B => aeval (fun k => (z k : S)) (pderiv (j : κ) (rel (e i)))).det =
      algebraMap O S subringInProof_17.det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, subringInProof_17]
    rw [mvPolynomialIdentity_7]
    rfl
  have hR : IsLocalRing.residue O subringInProof_17.det ≠ 0 := by
    rw [RingHom.map_det]
    convert hdetImpl using 2
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, subringInProof_17]
    rw [mvPolynomialIdentity_7]
  rw [hS]
  refine le_antisymm (O.valuation_le_one _) (not_lt.mp fun hlt => hR ?_)
  exact (IsLocalRing.residue_eq_zero_iff _).2 ((O.valuation_lt_one_iff _).2 hlt)

theorem valuationEqOne_90 {Q : Type} [Fintype Q] (O : ValuationSubring S) (e : Q → S) (l : Q → ℤ)
    (he : ∀ q, e q ∈ O) (h : ¬ O.valuation (∑ q, (l q : S) * e q) < 1) : ∃ q, O.valuation (e q) = 1 := by
  by_contra hNeInProof
  push_neg at hNeInProof
  apply h
  refine Valuation.map_sum_lt _ one_ne_zero fun q _ => ?_
  rw [map_mul]
  calc O.valuation (l q : S) * O.valuation (e q) ≤ 1 * O.valuation (e q) :=
        mul_le_mul_left ((O.valuation_le_one_iff _).2 (intCast_mem O _)) _
    _ = O.valuation (e q) := one_mul _
    _ < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (he q)) (hNeInProof q)

theorem ratFuncMembership (O : ValuationSubring S) (p : ℕ) {m xa submoduleInProof_41 hIsAlgebraicIdentity_2 finiteIndexInProof_30 μ : S} (hM : O.valuation (m * xa) = 1)
    (hEa : m ^ p * hIsAlgebraicIdentity_2 + xa ^ p * μ ∈ O) (hEb : m ^ p * finiteIndexInProof_30 + submoduleInProof_41 ^ p * μ ∈ O) (hsbImpl : m * submoduleInProof_41 ∈ O) :
    (xa ^ p * finiteIndexInProof_30 - submoduleInProof_41 ^ p * hIsAlgebraicIdentity_2) / xa ^ (2 * p) ∈ O := by
  have hM0Impl : m * xa ≠ 0 := by
    intro h
    rw [h, map_zero] at hM
    exact zero_ne_one hM
  have hm : m ≠ 0 := left_ne_zero_of_mul hM0Impl
  have hxa : xa ≠ 0 := right_ne_zero_of_mul hM0Impl
  have hinv : (m * xa)⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, hM, inv_one]
  have hMaxEqMax'Mem : m * xa ∈ O := O.mem_of_valuation_le_one _ hM.le
  have key : (xa ^ p * finiteIndexInProof_30 - submoduleInProof_41 ^ p * hIsAlgebraicIdentity_2) / xa ^ (2 * p) =
      ((m * xa) ^ p * (m ^ p * finiteIndexInProof_30 + submoduleInProof_41 ^ p * μ) - (m * submoduleInProof_41) ^ p * (m ^ p * hIsAlgebraicIdentity_2 + xa ^ p * μ)) *
        (m * xa)⁻¹ ^ (2 * p) := by
    rw [inv_pow, ← div_eq_mul_inv, div_eq_div_iff (pow_ne_zero _ hxa) (pow_ne_zero _ hM0Impl)]
    ring
  rw [key]
  exact mul_mem (sub_mem (mul_mem (pow_mem hMaxEqMax'Mem _) hEb) (mul_mem (pow_mem hsbImpl _) hEa)) (pow_mem hinv _)

theorem powMemO_4 (O : ValuationSubring S) (p ρ b : ℕ) {c' nodeInProof matrixInProof_30 ta lamGt hHyperfilterLowIdentity T : S}
    (hsmImpl : O.valuation (c' * nodeInProof ^ p) ≤ O.valuation (hHyperfilterLowIdentity ^ p * ta ^ (p * ρ + b)))
    (hθ : O.valuation matrixInProof_30 ≤ O.valuation ta) (h1 : 1 ≤ O.valuation ta)
    (hs1 : T * hHyperfilterLowIdentity * ta ^ ρ * ta ∈ O) (hs2Impl : T * lamGt * ta ^ ρ * ta ∈ O) :
    c' * (nodeInProof * matrixInProof_30) ^ p * lamGt ^ b * T ^ (p + b) ∈ O := by
  rw [← O.valuation_le_one_iff]
  have e1 : c' * (nodeInProof * matrixInProof_30) ^ p * lamGt ^ b * T ^ (p + b) * ta ^ (ρ * b) =
      (c' * nodeInProof ^ p) * (matrixInProof_30 ^ p * lamGt ^ b * T ^ (p + b) * ta ^ (ρ * b)) := by ring
  have e2 : (hHyperfilterLowIdentity ^ p * ta ^ (p * ρ + b)) * (ta ^ p * lamGt ^ b * T ^ (p + b) * ta ^ (ρ * b)) =
      (T * hHyperfilterLowIdentity * ta ^ ρ * ta) ^ p * (T * lamGt * ta ^ ρ * ta) ^ b := by ring
  have hle : O.valuation (c' * (nodeInProof * matrixInProof_30) ^ p * lamGt ^ b * T ^ (p + b) * ta ^ (ρ * b)) ≤ 1 := by
    rw [e1, map_mul]
    calc O.valuation (c' * nodeInProof ^ p) * O.valuation (matrixInProof_30 ^ p * lamGt ^ b * T ^ (p + b) * ta ^ (ρ * b))
        ≤ O.valuation (hHyperfilterLowIdentity ^ p * ta ^ (p * ρ + b)) *
            O.valuation (ta ^ p * lamGt ^ b * T ^ (p + b) * ta ^ (ρ * b)) := by
          refine mul_le_mul' hsmImpl ?_
          simp only [map_mul, map_pow]
          exact mul_le_mul_left (mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hθ p) _) _) _
      _ = O.valuation ((T * hHyperfilterLowIdentity * ta ^ ρ * ta) ^ p * (T * lamGt * ta ^ ρ * ta) ^ b) := by rw [← map_mul, e2]
      _ ≤ 1 := by
          rw [map_mul, map_pow, map_pow]
          exact (mul_le_mul' (pow_le_one₀ zero_le' ((O.valuation_le_one_iff _).2 hs1))
            (pow_le_one₀ zero_le' ((O.valuation_le_one_iff _).2 hs2Impl))).trans_eq (one_mul 1)
  rw [map_mul] at hle
  calc O.valuation (c' * (nodeInProof * matrixInProof_30) ^ p * lamGt ^ b * T ^ (p + b))
      = O.valuation (c' * (nodeInProof * matrixInProof_30) ^ p * lamGt ^ b * T ^ (p + b)) * 1 := (mul_one _).symm
    _ ≤ O.valuation (c' * (nodeInProof * matrixInProof_30) ^ p * lamGt ^ b * T ^ (p + b)) * O.valuation (ta ^ (ρ * b)) := by
        refine mul_le_mul_right ?_ _
        rw [map_pow]
        exact one_le_pow₀ h1
    _ ≤ 1 := hle

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_14.CharZeroPrimeCondition_2

module
public import P.EffectiveFaltingsCosets.FiniteRankCosets.PowLtAddOrderOf
public import P.EffectiveFaltingsCosets.FiniteRankCosets.PolynomialAeval
public import P.EffectiveFaltingsCosets.FiniteRankCosets.LawNatDegree

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition_4
open MvPolynomial CorollariesLogCotangentCondition_4

private theorem cardLeM_3 {g q E C maxInProof_13 l b d J k K e Z D : ℕ} (hK : K = 16 * g ^ 3)
    (he : e = K * J + Z)
    (hE1 : 1 ≤ E) (hE : E ≤ 2 ^ g) (hq1Impl : 1 ≤ q) (hq : q ≤ 2 ^ g) (hd : d ≤ g)
    (hD : D = E ^ (3 * K + 2) * (q ^ J) ^ K * (E ^ 4) ^ e)
    (hZImpl : maxInProof_13 * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * K + 2) * g ^ 3) < Z)
    (hk : l ^ k ≤ l * (C * D ^ d)) :
    maxInProof_13 * (l ^ (k + b)) ^ g < 2 ^ (e * (K + 1)) := by
  have hD1 : 1 ≤ D := by
    rw [hD]
    exact Nat.mul_pos (Nat.mul_pos (pow_pos hE1 _) (pow_pos (pow_pos hq1Impl _) _))
      (pow_pos (pow_pos hE1 _) _)
  have hbalanced : D ≤ (2 ^ g) ^ (3 * K + 2 + J * K + 4 * e) := by
    calc D = E ^ (3 * K + 2) * (q ^ J) ^ K * (E ^ 4) ^ e := hD
      _ ≤ (2 ^ g) ^ (3 * K + 2) * ((2 ^ g) ^ J) ^ K * ((2 ^ g) ^ 4) ^ e := by gcongr
      _ = (2 ^ g) ^ (3 * K + 2 + J * K + 4 * e) := by ring
  have hA : (C * D ^ d) ^ g ≤ C ^ g * 2 ^ (g ^ 3 * (3 * K + 2 + J * K + 4 * e)) := by
    calc (C * D ^ d) ^ g = C ^ g * D ^ (d * g) := by ring
      _ ≤ C ^ g * D ^ (g * g) := by gcongr
      _ ≤ C ^ g * ((2 ^ g) ^ (3 * K + 2 + J * K + 4 * e)) ^ (g * g) := by gcongr
      _ = C ^ g * 2 ^ (g ^ 3 * (3 * K + 2 + J * K + 4 * e)) := by ring
  have hJK : J * K ≤ e := by rw [he, mul_comm J]; exact Nat.le_add_right _ _
  have hexpImpl : e + g ^ 3 * (J * K + 4 * e) ≤ e * (K + 1) := by
    have h1 : g ^ 3 * (J * K) ≤ g ^ 3 * e := Nat.mul_le_mul_left _ hJK
    subst hK
    have key : ∀ G e J : ℕ, G * (J * (16 * G)) ≤ G * e →
        e + G * (J * (16 * G) + 4 * e) ≤ e * (16 * G + 1) :=
      fun G e J h => by nlinarith [h, Nat.zero_le (G * e)]
    exact key _ _ _ h1
  have hZe : maxInProof_13 * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * K + 2) * g ^ 3) < 2 ^ e :=
    hZImpl.trans_le ((he ▸ Nat.le_add_left Z (K * J)).trans Nat.lt_two_pow_self.le)
  calc maxInProof_13 * (l ^ (k + b)) ^ g = maxInProof_13 * l ^ (b * g) * (l ^ k) ^ g := by ring
    _ ≤ maxInProof_13 * l ^ (b * g) * (l * (C * D ^ d)) ^ g := by gcongr
    _ = maxInProof_13 * l ^ ((b + 1) * g) * (C * D ^ d) ^ g := by ring
    _ ≤ maxInProof_13 * l ^ ((b + 1) * g) * (C ^ g * 2 ^ (g ^ 3 * (3 * K + 2 + J      * K + 4 * e))) := by gcongr
    _ = maxInProof_13 * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * K + 2) * g ^ 3) *
        2 ^ (g ^ 3 * (J * K + 4 * e)) := by ring
    _ < 2 ^ e * 2 ^ (g ^ 3 * (J * K + 4 * e)) := Nat.mul_lt_mul_of_pos_right    hZe (by positivity)
    _ ≤ 2 ^ (e * (K + 1)) := by rw [← pow_add]; exact Nat.pow_le_pow_right      (by norm_num) hexpImpl

private theorem addLePow_57 {g : ℕ} (hg : 2 ≤ g) : g + 2 ≤ 2 ^ g := by
  have h1 : g - 2 < 2 ^ (g - 2) := Nat.lt_two_pow_self
  have h4 : 2 ^ (g - 2) * 2 ^ 2 = 2 ^ g := by rw [← pow_add, Nat.sub_add_cancel hg]
  omega

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  (c : LawMvPolynomialExistsPointFixingData law V)

theorem natDegreeDistinct (hdegImpl : IntermediateFieldAdjoinCondition_9) {g q : ℕ} (hq : 2 ≤ q) (hrq : r + q ≤ g) (hPowEqMatrix : factorialInProof_35 law ≤ g)
    (π : Module.End ℤ V) (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) {W : Type} [AddCommGroup W]
    (s : Module.End ℤ W) (φ : W →+ V) (hφ : ∀ w, φ (s w) = π (φ w)) (hdivImpl : NumberFieldCondition (⊤ : AddSubgroup W))
    (isOfFinAddOrderInProof_6 : ∀ w : W, IsOfFinAddOrder w) (hfin : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) {maxInProof_13 : ℕ}
    (smoothCurve_4 : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.ncard ≤ maxInProof_13 * m ^ g) (hNeInProof : ∃ w, φ w ≠ 0) :
    ∃ C₀ : ℕ, ∀ J : ℕ, 0 < J → ∃ ψ : Polynomial ℤ, ψ ≠ 0 ∧ ψ.natDegree ≤ 16 * g ^ 3 ∧
      (∀ i, |ψ.coeff i| < 2 ^ (16 * g ^ 3 * J + C₀)) ∧
      dim c (⇑(Polynomial.aeval (π ^ J) ψ) '' Set.range φ) < dim c (Set.range φ) := by
  classical
  obtain ⟨C, hC0Impl, hC⟩ := dimStrictBound_2 c hdegImpl φ
  obtain ⟨l, b, w₀, hl, hPowEqSmulSmul, -, hordImpl⟩ := powLtAddOrderOf φ isOfFinAddOrderInProof_6 hNeInProof
  have hg : 2 ≤ g := by omega
  have hdim : dim c (Set.range φ) ≤ g := by
    have : dim c (Set.range φ) ≤ r + 1 := by unfold dim; exact Nat.findGreatest_le _
    omega
  have hE : factorialInProof_35 law + 2 ≤ 2 ^ g := (Nat.add_le_add_right hPowEqMatrix 2).trans (addLePow_57 hg)
  have hq2Impl : q ≤ 2 ^ g := (show q ≤ g by omega).trans Nat.lt_two_pow_self.le
  refine ⟨maxInProof_13 * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * (16 * g ^ 3) + 2) * g ^ 3) + 1, fun J hJImpl => ?_⟩
  set Z := maxInProof_13 * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * (16 * g ^ 3) + 2) * g ^ 3) + 1 with hZImpl
  set K := 16 * g ^ 3 with hK
  set e := K * J + Z with he
  set D := (factorialInProof_35 law + 2) ^ (3 * K + 2) * (q ^ J) ^ K * ((factorialInProof_35 law + 2) ^ 4) ^ e with hD
  have hD0 : 0 < D := by positivity
  set A := C * D ^ dim c (Set.range φ) with hA
  have hA0Impl : 0 < A := by positivity
  set k := Nat.log l A + 1 with hk
  have hCoefEqSumNonneg : A < l ^ k := Nat.lt_pow_succ_log_self hl.one_lt A
  have hkA : l ^ k ≤ l * A := by
    rw [hk, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left l (Nat.pow_log_le_self l hA0Impl.ne')
  obtain ⟨w, -, hw⟩ := hdivImpl (l ^ k) (pow_ne_zero _ hl.ne_zero) w₀ (AddSubgroup.mem_top _)
  let B : AddSubgroup W :=
    { carrier := {x | l ^ (k + b) • x = 0}
      add_mem' := fun {x y} hx hy => by simp_all [smul_add]
      zero_mem' := by simp
      neg_mem' := fun {x} hx => by simp_all [smul_neg] }
  have : Finite B := (hfin _ (pow_ne_zero _ hl.ne_zero)).to_subtype
  have hB : ∀ x ∈ B, (s ^ J) x ∈ B := fun x hx => by
    change l ^ (k + b) • (s ^ J) x = 0
    rw [← map_nsmul, show l ^ (k + b) • x = 0 from hx, map_zero]
  have hwB : w ∈ B := by
    change l ^ (k + b) • w = 0
    rw [pow_add, mul_comm, ← smul_smul, hw, hPowEqSmulSmul]
  have hcard : Nat.card B < 2 ^ (e * (K + 1)) := by
    have h1 : Nat.card B ≤ maxInProof_13 * (l ^ (k + b)) ^ g := smoothCurve_4 _ (pow_ne_zero _ hl.ne_zero)
    exact h1.trans_lt (cardLeM_3 hK he (by omega) hE (by omega) hq2Impl hdim hD (Nat.lt_succ_self _) hkA)
  obtain ⟨ψ, finsuppSingle_54, hAlgebraicIndependentEqMap, hLamMembership_2, incInProof_3⟩ := pNeNatDegree_7 (s ^ J) B hB hwB K e hcard
  refine ⟨ψ, finsuppSingle_54, hAlgebraicIndependentEqMap, hLamMembership_2, ?_⟩
  have aevalEqEvalEval : MvPolynomialTotalDegreeCondition_24 c ⇑(Polynomial.aeval (π ^ J) ψ) D :=
    polynomialAeval_3 c (Nat.one_le_pow _ _ (by omega)) (π ^ J)
      (fun _ _ h => PolynomialConditionCondition_2.powGt_65 c hπ J h) K e ψ hAlgebraicIndependentEqMap hLamMembership_2
  have hcomm : ∀ x, φ ((s ^ J) x) = (π ^ J) (φ x) := fun x => by
    simpa using (polynomialIdentity_51 s π φ hφ (Polynomial.X ^ J) x).symm
  have ht₀ : Polynomial.aeval (π ^ J) ψ (φ w) = 0 := by
    rw [polynomialIdentity_51 (s ^ J) (π ^ J) φ hcomm ψ w, incInProof_3, map_zero]
  exact hC D (Polynomial.aeval (π ^ J) ψ).toAddMonoidHom hD0 aevalEqEvalEval (φ w) ⟨w, rfl⟩ ht₀
    (hCoefEqSumNonneg.trans (hordImpl k w hw))

end Corollaries.LogCotangent.GPointConditionCondition_4

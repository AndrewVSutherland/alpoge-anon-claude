module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.MvPolynomialIsHomogeneousCondition6Mono
public import P.EffectiveFaltingsCosets.FiniteRankCosets.HdenseHc

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Polynomial Arithmetic.V.EffectiveForm

namespace GCondition_12

theorem powEqRange_21 {j : ℕ} (hj : j ≠ 0) (p : ℤ[X]) (k : ℕ) :
    (p * X ^ k) %ₘ (X ^ j - 1) = ∑ l ∈ Finset.range (p.natDegree + 1), C (p.coeff l) * X ^ ((l + k) % j) := by
  have hg : (X ^ j - 1 : ℤ[X]).Monic := by simpa using monic_X_pow_sub_C (1 : ℤ) hj
  rw [modByMonic_eq_of_dvd_sub hg (p₂ := ∑ l ∈ Finset.range (p.natDegree + 1), C (p.coeff l) * X ^ ((l + k) % j)),
    (modByMonic_eq_self_iff hg).2]
  · rw [show (X ^ j - 1 : ℤ[X]) = X ^ j - C 1 by rw [C_1], degree_X_pow_sub_C (Nat.pos_of_ne_zero hj),
      degree_lt_iff_coeff_zero]
    intro m hm
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [coeff_C_mul_X_pow, ite_eq_right]
    have := Nat.mod_lt (l + k) (Nat.pos_of_ne_zero hj)
    omega
  · rw [show p * X ^ k = ∑ l ∈ Finset.range (p.natDegree + 1), C (p.coeff l) * X ^ l * X ^ k by
      rw [← Finset.sum_mul, ← p.as_sum_range_C_mul_X_pow], ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun l _ => ?_
    rw [mul_assoc, ← pow_add, ← mul_sub]
    refine dvd_mul_of_dvd_right ?_ _
    rw [show (X : ℤ[X]) ^ (l + k) = X ^ ((l + k) % j) * (X ^ j) ^ ((l + k) / j) by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div], ← mul_sub_one]
    refine dvd_mul_of_dvd_right ?_ _
    simpa using sub_dvd_pow_sub_pow (X ^ j : ℤ[X]) 1 ((l + k) / j)

theorem coeffFinsetSumCoeff {j c : ℕ} (hj : j ≠ 0) {p : ℤ[X]} (hp : ValuationCoeffTaylorData c p) (k i : ℕ) :
    |((p * X ^ k) %ₘ (X ^ j - 1)).coeff i| ≤ (((c + 1) * c : ℕ) : ℤ) := by
  rw [powEqRange_21 hj, finsetSum_coeff]
  have htermImpl : ∀ l ∈ Finset.range (p.natDegree + 1), |(C (p.coeff l) * X ^ ((l + k) % j)).coeff i| ≤ (c : ℤ) := by
    intro l _
    rw [coeff_C_mul_X_pow]
    split_ifs
    · rw [Int.abs_eq_natAbs]; exact_mod_cast hp.2 l
    · simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum htermImpl).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact_mod_cast Nat.mul_le_mul_right c (Nat.succ_le_succ hp.1)

theorem rNeNatAbs {Φ : ℤ[X]} (hΦ : PolynomialCondition_3 Φ) {c j : ℕ} (hc : ValuationCoeffTaylorData c Φ) (hj : j ≠ 0) :
    ∃ (a b : ℤ[X]) (R : ℤ), R ≠ 0 ∧ R.natAbs ≤ j.factorial * ((c + 1) * c) ^ j ∧
      a * Φ + b * (X ^ j - 1) = C R := by
  classical
  have hg : (X ^ j - 1 : ℤ[X]).Monic := by simpa using monic_X_pow_sub_C (1 : ℤ) hj
  let pb := AdjoinRoot.powerBasis' hg
  have hdim : pb.dim = j := by
    rw [AdjoinRoot.powerBasis'_dim, show (X ^ j - 1 : ℤ[X]) = X ^ j - C 1 by rw [C_1], natDegree_X_pow_sub_C]
  let L := Algebra.leftMulMatrix pb.basis (AdjoinRoot.mk (X ^ j - 1) Φ)
  have hch : aeval (AdjoinRoot.mk (X ^ j - 1) Φ) L.charpoly = 0 := by
    apply Algebra.leftMulMatrix_injective pb.basis
    rw [← Polynomial.aeval_algHom_apply, map_zero]
    exact Matrix.aeval_self_charpoly L
  have hmkImpl : ∀ r : ℤ[X], aeval (AdjoinRoot.mk (X ^ j - 1) Φ) r = AdjoinRoot.mk (X ^ j - 1) (aeval Φ r) := by
    intro r
    rw [aeval_def, aeval_def, Polynomial.hom_eval₂]
    congr 1
  obtain ⟨b, hb⟩ : (X ^ j - 1 : ℤ[X]) ∣ Φ * aeval Φ L.charpoly.divX + C (L.charpoly.coeff 0) := by
    have h := hch
    rw [← X_mul_divX_add L.charpoly, map_add, map_mul, aeval_X, aeval_C, hmkImpl, AdjoinRoot.algebraMap_eq] at h
    rw [← AdjoinRoot.mk_eq_zero, map_add, map_mul, AdjoinRoot.mk_C]
    exact h
  have hdetImpl : L.det ≠ 0 := by
    obtain ⟨a₀, b₀, R₀, hR₀, h₀⟩ := hΦ j hj
    have e := congrArg (AdjoinRoot.mk (X ^ j - 1)) h₀
    rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, AdjoinRoot.mk_C,
      ← AdjoinRoot.algebraMap_eq] at e
    have en := congrArg (Algebra.norm ℤ) e
    have hn : Algebra.norm ℤ (AdjoinRoot.mk (X ^ j - 1) Φ) = L.det := Algebra.norm_eq_matrix_det pb.basis _
    rw [map_mul, Algebra.norm_algebraMap_of_basis pb.basis, hn] at en
    intro h0
    rw [h0, mul_zero] at en
    exact pow_ne_zero _ hR₀ en.symm
  have hLtInProof_10 := Matrix.det_eq_sign_charpoly_coeff L
  refine ⟨-aeval Φ L.charpoly.divX, b, L.charpoly.coeff 0, fun h0 => hdetImpl (by rw [hLtInProof_10, h0, mul_zero]), ?_,
    by linear_combination -hb⟩
  have hNormLeX : ∀ i k, AbsoluteValue.abs (L i k) ≤ (((c + 1) * c : ℕ) : ℤ) := by
    intro i k
    change |Algebra.leftMulMatrix pb.basis (AdjoinRoot.mk (X ^ j - 1) Φ) i k| ≤ _
    rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, ← AdjoinRoot.mk_X]
    dsimp only
    rw [← map_pow, ← map_mul]
    change |((AdjoinRoot.powerBasisAux' hg).repr _ i)| ≤ _
    have hr := AdjoinRoot.powerBasisAux'_repr_apply_to_fun hg (AdjoinRoot.mk (X ^ j - 1) (Φ * X ^ (k : ℕ))) i
    rw [AdjoinRoot.modByMonicHom_mk] at hr
    erw [hr]
    exact coeffFinsetSumCoeff hj hc _ _
  have hle := Matrix.det_le hNormLeX
  have hcard : Fintype.card (Fin pb.dim) = j := by rw [Fintype.card_fin, hdim]
  rw [hLtInProof_10, hcard, AbsoluteValue.abs_apply, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul] at hle
  rw [← Int.ofNat_le, Int.natCast_natAbs]
  push_cast at hle ⊢
  rwa [nsmul_eq_mul] at hle

section Conjugate
variable {W : Type} [AddCommGroup W] {e e' f : Module.End ℤ W}

theorem powIdentity_209 (h₁ : e' * e = 1) (h₂ : e * e' = 1) (n : ℕ) : (e' * f * e) ^ n = e' * f ^ n * e := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mul_one, h₁]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [mul_assoc]
    rw [← mul_assoc e e', h₂, one_mul]

theorem mvPolynomialIdentity_85 (h₁ : e' * e = 1) (h₂ : e * e' = 1) (p : ℤ[X]) :
    aeval (e' * f * e) p = e' * aeval f p * e := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, mul_add, add_mul]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, powIdentity_209 h₁ h₂]
    simp only [← mul_assoc]
    rw [Algebra.commutes a e']

end Conjugate

theorem natDegreeMulLeNatDegreeXSubCLe {c : ℕ} {Φ : ℤ[X]} (hΦ : ValuationCoeffTaylorData c Φ) : ValuationCoeffTaylorData (2 * c + 1) (Φ * (X - C 1)) := by
  refine ⟨natDegree_mul_le.trans (by have := natDegree_X_sub_C_le (1 : ℤ); have := hΦ.1; omega), fun i => ?_⟩
  rw [mul_sub, mul_comm Φ, coeff_sub, mul_comm, C_1, mul_one]
  rcases i with _ | i
  · rw [coeff_mul_X_zero, zero_sub, Int.natAbs_neg]; have := hΦ.2 0; omega
  · rw [coeff_mul_X]
    have := Int.natAbs_sub_le (Φ.coeff i) (Φ.coeff (i + 1))
    have := hΦ.2 i; have := hΦ.2 (i + 1); omega

end GCondition_12

open GCondition_12 in
theorem valuationCondition_28 : GCondition_12 := by
  intro G G' hJImpl subfieldInvFun hDW S g θ hab Ω _ _ _ _ _ _ P o ξ T Ψ F finiteDimensionalInProof_43 hFg
  classical
  have hG : ValuationCondition G := hJImpl.1
  obtain ⟨V, σ, Φ, hV, hAdjoinRoot_13, hIntermediateFieldIdentity_2, hTIdentity, hΦ, hΦs, hrel⟩ := subfieldInvFun S g θ hab Ω P o ξ T Ψ F finiteDimensionalInProof_43 hFg
  have hlev : ∀ {i x : ℕ}, i ≤ 99 → x ≤ G^[i] g → x ≤ G' g := fun hi hx =>
    hx.trans ((hG.powLeSize hi le_rfl).trans ((hG.powLeJump_2 (n := 99)
      (by have := hG.addLeMax 99 g; omega)).trans (by simpa using hJImpl.2 g)))
  set c := G g
  have hc1 : c ≤ G^[1] g := le_rfl
  have hc2Impl : c ≤ G^[2] g := hG.up hc1 (by norm_num)
  have hg1 : g ≤ 2 * c + 1 := by have := hG.valuationStrictBound_2 g; omega
  have hc3 : 2 * c + 1 ≤ G^[3] g := by
    have h3 : 3 * c ≤ G^[3] g := hG.mulLeMax (x := 3) (le_trans (by norm_num) (hG.powBoundInProof_7 g)) hc2Impl
    have := hG.valuationStrictBound_2 g
    omega
  set j := (G (2 * c + 1)).factorial
  have hPowEqPowBound_38 : j ≤ G^[5] g := hG.factorialLeExp (hG.powBoundInProof_4 hc3)
  have h1 : 1 ≤ G^[1] g := by have := hG.valuationStrictBound_2 g; change 1 ≤ G g; omega
  have hB : (c + 1) * c ≤ G^[5] g := hG.up (hG.mulLeMax (hG.add_memInProof hc1 h1) hc2Impl) (by norm_num)
  · have hR := hG.mulLeMax (hG.factorialLeExp hPowEqPowBound_38) (hG.up (hG.derivIdealSheafIterate_pow_le hB hPowEqPowBound_38) (by norm_num))
    have mvPowerSeriesConstantCoeff_4 : Φ ≠ 0 := by
      rintro rfl
      obtain ⟨a, b, R, hR, h⟩ := hΦ 1 one_ne_zero
      have h1 := congrArg (Polynomial.eval 1) h
      have h2 : (0 : ℤ) = R := by simpa using h1
      exact hR h2.symm
    obtain ⟨a, b, R, hR0Impl, factorialInProof_189, hab'⟩ := rNeNatAbs hΦ hΦs (Nat.factorial_ne_zero (G (2 * c + 1)))
    refine ⟨V, R.natAbs, hV.mono (hlev (i := 1) (by norm_num) hc1), hAdjoinRoot_13, Int.natAbs_ne_zero.2 hR0Impl,
      hlev (i := 7) (by norm_num) (factorialInProof_189.trans hR), ?_⟩
    intro x w n hx hgen hn hfix τ hFixingSubgroupEqIntermediateField hCls_4
    have hstab : ∀ ρ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V, ρ t = t) → ∀ h ∈ Ψ.H, S.arithmeticActionImpl ρ h ∈ Ψ.H :=
      fun ρ hρ h hh => ((Ψ.ofBasisInProof ρ fun t ht => hρ t (hAdjoinRoot_13 ht)) h).2.1 hh
    have hEvalIdentity_2 : ∀ ρ ∈ F.fixingSubgroup, (∀ t ∈ V, ρ t = t) →
        Polynomial.aeval (S.arithmeticActionImpl σ) Φ (S.arithmeticActionImpl ρ x - x) ∈ Ψ.H := fun ρ toWInProof hEquivFinIdentity_4 =>
      hrel x w n hx (hgen.mono (hlev (i := 1) (by norm_num) hc1)) hn hfix ρ toWInProof hEquivFinIdentity_4
    have hper : ∀ ρ ∈ F.fixingSubgroup, (∀ t ∈ V, ρ t = t) →
        (S.arithmeticActionImpl σ ^ j) (S.arithmeticActionImpl ρ x) - S.arithmeticActionImpl ρ x ∈ Ψ.H := by
      intro ρ toWInProof hEquivFinIdentity_4
      have hAdjoinRoot_8 : ∀ t ∈ V, ρ⁻¹ t = t := fun t ht => by
        rw [AlgEquiv.aut_inv]; exact ρ.symm_apply_eq.2 (hEquivFinIdentity_4 t ht).symm
      have e₁ : S.arithmeticActionImpl ρ⁻¹ * S.arithmeticActionImpl ρ = 1 := by rw [← S.arithmeticActionIdentity, inv_mul_cancel, S.arithmeticActionEqEval]
      have e₂ : S.arithmeticActionImpl ρ * S.arithmeticActionImpl ρ⁻¹ = 1 := by rw [← S.arithmeticActionIdentity, mul_inv_cancel, S.arithmeticActionEqEval]
      have hE : ∀ z, S.arithmeticActionImpl ρ (S.arithmeticActionImpl ρ⁻¹ z) = z := fun z => by
        rw [← Module.End.mul_apply, e₂, Module.End.one_apply]
      have hconj : S.arithmeticActionImpl (ρ⁻¹ * σ * ρ) = S.arithmeticActionImpl ρ⁻¹ * S.arithmeticActionImpl σ * S.arithmeticActionImpl ρ := by rw [S.arithmeticActionIdentity, S.arithmeticActionIdentity]
      have hx₁ : Polynomial.aeval (S.arithmeticActionImpl (ρ⁻¹ * σ * ρ)) (Φ * (X - C 1)) x ∈ Ψ.H := by
        rw [hconj, mvPolynomialIdentity_85 e₁ e₂, Module.End.mul_apply, Module.End.mul_apply, map_mul, Module.End.mul_apply]
        refine hstab _ hAdjoinRoot_8 _ ?_
        have hd : Polynomial.aeval (S.arithmeticActionImpl σ) (X - C 1 : ℤ[X]) (S.arithmeticActionImpl ρ x) = (S.arithmeticActionImpl (σ * ρ) x - x) - (S.arithmeticActionImpl ρ x - x) := by
          rw [S.arithmeticActionIdentity]; simp
        rw [hd, map_sub]
        exact Ψ.H.sub_mem (hEvalIdentity_2 _ (F.fixingSubgroup.mul_mem hIntermediateFieldIdentity_2 toWInProof) fun t ht => by
          rw [AlgEquiv.mul_apply, hEquivFinIdentity_4 t ht, hTIdentity t ht]) (hEvalIdentity_2 ρ toWInProof hEquivFinIdentity_4)
      have hd := hDW S (2 * c + 1) θ (hab.1.mono hg1) Ω P o ξ T (Ψ.mono hg1) (ρ⁻¹ * σ * ρ) (Φ * (X - C 1)) x w
        (fun t ht => by
          have ht' := hAdjoinRoot_13 ht
          rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hEquivFinIdentity_4 t ht', hTIdentity t ht', hAdjoinRoot_8 t ht'])
        (mul_ne_zero mvPowerSeriesConstantCoeff_4 (X_sub_C_ne_zero 1)) (natDegreeMulLeNatDegreeXSubCLe hΦs) hx
        (hgen.mono (hlev (i := 4) (by norm_num) (hG.powBoundInProof_4 hc3))) hx₁
      change (S.arithmeticActionImpl (ρ⁻¹ * σ * ρ) ^ j) x - x ∈ Ψ.H at hd
      rw [hconj, powIdentity_209 e₁ e₂] at hd
      have := hstab ρ hEquivFinIdentity_4 _ hd
      rwa [map_sub, Module.End.mul_apply, Module.End.mul_apply, hE] at this
    have h₁ := hper τ hFixingSubgroupEqIntermediateField hCls_4
    have h₀ := hper 1 (one_mem _) fun t _ => rfl
    rw [S.arithmeticActionEqEval, Module.End.one_apply] at h₀
    have h₂ : (S.arithmeticActionImpl σ ^ j) (S.arithmeticActionImpl τ x - x) - (S.arithmeticActionImpl τ x - x) ∈ Ψ.H := by
      rw [map_sub]
      convert Ψ.H.sub_mem h₁ h₀ using 1
      abel
    have natAddInProof_5 := CorollariesLogCotangentCondition_25.hMembership_3 Ψ.H (hstab σ hTIdentity) hab' (hEvalIdentity_2 τ hFixingSubgroupEqIntermediateField hCls_4) h₂
    have hnatImpl : ((R.natAbs : ℤ)) • (S.arithmeticActionImpl τ x - x) ∈ Ψ.H := by
      rcases Int.natAbs_eq R with h | h
      · rwa [← h]
      · rw [show (R.natAbs : ℤ) = -R by omega, neg_zsmul]
        exact Ψ.H.neg_mem natAddInProof_5
    rwa [natCast_zsmul] at hnatImpl

end Corollaries.LogCotangent

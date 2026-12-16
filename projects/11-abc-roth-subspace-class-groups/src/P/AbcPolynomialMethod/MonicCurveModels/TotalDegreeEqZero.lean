import P.AbcPolynomialMethod.MonicCurveModels.PolynomialMvPolynomial
import P.AbcPolynomialMethod.MonicCurveModels.AevalIdentity

noncomputable section
namespace ExplicitBounds.CurveHeights.SmoothEtaleChart
open Arithmetic
open D Polynomial

variable {F : Type} [Field F]

private theorem evalEqMvPolynomial_2 {K : Type} [Field K] (P : subringInProof_4 K) (s : K) :
    (mvPolynomialPolynomial_5 P).eval s = MvPolynomial.eval ![1, s] P := by
  have key : (Polynomial.evalRingHom s).comp mvPolynomialPolynomial_5 = MvPolynomial.eval ![1, s] := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [mvPolynomialPolynomial_5]
    · intro i
      fin_cases i <;> simp [mvPolynomialPolynomial_5]
  exact RingHom.congr_fun key P

private theorem mvPolynomialIdentity_23 {K : Type} [Field K] (g : Fin 2 → subringInProof_4 K) (v : Fin 2 → K) (P : subringInProof_4 K) :
    MvPolynomial.eval v (MvPolynomial.aeval g P) =
        MvPolynomial.eval (fun i => MvPolynomial.eval v (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]

theorem totalDegreeEqZero_4 {D : ℕ} {Δ Φ : subringInProof_4 F} (hΔ : Δ.IsHomogeneous D) (hValueNonneg_26 : Δ ≠ 0)
    (hz : ∀ x z : AlgebraicClosure F, x ≠ 0 ∨ z ≠ 0 →
      MvPolynomial.eval ![x, z] (MvPolynomial.map (algebraMap F _) Δ) = 0 →
        MvPolynomial.eval ![x, z] (MvPolynomial.map (algebraMap F _) Φ) ≠ 0)
    {h : subringInProof_4 F} (h1 : h ∣ Δ) (h2 : h ∣ Φ) : h.totalDegree = 0 := by
  by_contra hdegImpl
  have hinj : Function.Injective (MvPolynomial.map (σ := Fin 2)
      (algebraMap F (AlgebraicClosure F))) :=
    MvPolynomial.map_injective _ (algebraMap F (AlgebraicClosure F)).injective
  set Δ' := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) Δ with hValueNeZero_15
  set Φ' := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) Φ with latticeInProof_18
  set h' := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) h with hh'
  have hMapZeroDistinct_4 : Δ' ≠ 0 := fun h0 => hValueNonneg_26 (hinj (by rw [← hValueNeZero_15, h0, map_zero]))
  have hIsHomogeneousIdentity_5 : Δ'.IsHomogeneous D := hΔ.map _
  have hEvalDistinctEqDeg : mvPolynomialPolynomial_5 Δ' ≠ 0 := fun h0 =>
    hMapZeroDistinct_4 (pEqQ_3 hIsHomogeneousIdentity_5 (MvPolynomial.isHomogeneous_zero _ _ D) (by rw [h0, map_zero]))
  obtain ⟨c, hc⟩ : ∃ c, (mvPolynomialPolynomial_5 Δ').eval c ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hEvalDistinctEqDeg (Polynomial.funext fun r => by simp [hc r])
  rw [evalEqMvPolynomial_2] at hc
  set g : Fin 2 → subringInProof_4 (AlgebraicClosure F) :=
    ![MvPolynomial.X 1, MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1] with hg
  have hback : ∀ P : subringInProof_4 (AlgebraicClosure F),
      MvPolynomial.aeval ![MvPolynomial.X 1 - MvPolynomial.C c * MvPolynomial.X 0, MvPolynomial.X 0]
        (MvPolynomial.aeval g P) = P := by
    intro P
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    conv_rhs => rw [← MvPolynomial.aeval_X_left_apply P]
    congr 2
    funext i
    fin_cases i <;> simp [hg]
  have hgh : ∀ i, (g i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact MvPolynomial.isHomogeneous_X _ _
    · exact (MvPolynomial.isHomogeneous_X _ _).add (MvPolynomial.isHomogeneous_C_mul_X _ _)
  have hMvPolynomialEqAeval : (MvPolynomial.aeval g Δ').IsHomogeneous (1 * D) := hIsHomogeneousIdentity_5.aeval g hgh
  have h01Impl : MvPolynomial.eval ![0, 1] (MvPolynomial.aeval g Δ') ≠ 0 := by
    have hvalImpl : (fun i => MvPolynomial.eval ![0, 1] (g i)) = ![1, c] := by
      funext i
      fin_cases i <;> simp [hg]
    rw [mvPolynomialIdentity_23, hvalImpl]
    exact hc
  have hdvd : MvPolynomial.aeval g h' ∣ MvPolynomial.aeval g Δ' :=
    map_dvd _ (map_dvd (MvPolynomial.map (algebraMap F (AlgebraicClosure F))) h1)
  have hpos : (MvPolynomial.aeval g h').totalDegree ≠ 0 := by
    intro h0
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
    have hmapImpl : h' = MvPolynomial.C ((MvPolynomial.aeval g h').coeff 0) := by
      rw [← hback h', h0]
      simp
    have hC : h = MvPolynomial.C (h.coeff 0) := hinj (by
      rw [← hh', hmapImpl, MvPolynomial.map_C]
      congr 1
      simpa [hh', MvPolynomial.coeff_map] using
          (congrArg (fun p : subringInProof_4 (AlgebraicClosure F) => p.coeff 0) hmapImpl).symm)
    exact hdegImpl (by rw [hC, MvPolynomial.totalDegree_C])
  have hle := totalDegreeLeNatDegree hMvPolynomialEqAeval h01Impl hdvd
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (mvPolynomialPolynomial_5 (MvPolynomial.aeval g h')) (fun hd => by
    have h0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 hd.le
    omega)
  have hptImpl : (fun i => MvPolynomial.eval ![1, t] (g i)) = ![t, 1 + c * t] := by
    funext i
    fin_cases i <;> simp [hg]
  have hzeroImpl : MvPolynomial.eval ![t, 1 + c * t] h' = 0 := by
    rw [← hptImpl, ← mvPolynomialIdentity_23, ← evalEqMvPolynomial_2]
    exact ht
  have hnz : t ≠ 0 ∨ 1 + c * t ≠ 0 := by
    by_cases ht0Impl : t = 0
    · right
      simp [ht0Impl]
    · exact Or.inl ht0Impl
  obtain ⟨q, hq⟩ := h1
  obtain ⟨r, hr⟩ := h2
  refine hz t (1 + c * t) hnz ?_ ?_
  · rw [hValueNeZero_15, hq, map_mul, map_mul, ← hh', hzeroImpl, zero_mul]
  · rw [latticeInProof_18, hr, map_mul, map_mul, ← hh', hzeroImpl, zero_mul]

end ExplicitBounds.CurveHeights.SmoothEtaleChart

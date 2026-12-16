import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData
import P.ShafarevichVarieties.AlternantForms.Solve
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace ProjectiveVarieties

namespace MulInvSolveTheory
variable {s n : ℕ} {k L : Type} [Field k] [Field L] [Algebra k L]

theorem rangeNonneg (O : ValuationSubring L) (G : LieSubmoduleSubmoduleCondition_2 s n L) (hG : ∀ α, G.coeff α ∈ O) (i j : Fin n)
    (α : elimInr s n →₀ ℕ) : (∑ l, X (l, j) * pderiv (l, i) G).coeff α ∈ O := by
  classical
  rw [coeff_sum]
  refine sum_mem fun l _ => ?_
  rw [coeff_X_mul']
  split_ifs
  · rw [coeff_pderiv]
    exact mul_mem (hG _) (add_mem (natCast_mem O _) (one_mem O))
  · exact zero_mem O

theorem coeffEqPderiv (Y : Matrix (Fin n) (Fin n) L) (G : LieSubmoduleSubmoduleCondition_2 s n L) (α : elimInr s n →₀ ℕ) :
    (instMulActionInProof Y G).coeff α = ∑ r : Fin n × Fin n, (∑ l, X (l, r.2) * pderiv (l, r.1) G).coeff α * Y r.1 r.2 := by
  rw [instMulActionInProof, Fintype.sum_prod_type, Finset.sum_comm, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, coeff_C_mul, mul_comm]

theorem aevalEqSupport_8 (D : Derivation k L L) (g : Matrix (Fin n) (Fin n) L) (F : LieSubmoduleSubmoduleCondition_2 s n L)
    (γ : elimInr s n →₀ ℕ) : (aevalInProof g (supportMonomial_4 D F)).coeff γ =
      ∑ β ∈ F.support, (aevalInProof g (monomial β (1 : L))).coeff γ * D (F.coeff β) := by
  unfold supportMonomial_4 aevalInProof
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have e : (monomial β (D (F.coeff β)) : LieSubmoduleSubmoduleCondition_2 s n L) = D (F.coeff β) • monomial β (1 : L) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul, coeff_smul, smul_eq_mul, mul_comm]

end MulInvSolveTheory

theorem memCoeffMap : AevalCondition_4 → ValuationSubringMvPolynomial_3 := by
  classical
  intro constantCoeffEqAdd s n k L _ _ _ O F g I hs hF
  obtain ⟨hg, hc, hd⟩ := hs
  have mem : ∀ P : LieSubmoduleSubmoduleCondition_2 s n L, (∀ α, P.coeff α ∈ O) → ∀ α, (aevalInProof g.val P).coeff α ∈ O := fun P hP =>
    (constantCoeffEqAdd s n L P).2.2.2.2.2.2.2.2.1 O.toSubring g.val hP fun i j => (hg i j).1
  have hG := mem F hF
  have hm : ∀ β γ : elimInr s n →₀ ℕ, (aevalInProof g.val (monomial β (1 : L))).coeff γ ∈ O := fun β => mem _ fun α => by
    rw [coeff_monomial]
    split_ifs
    · exact one_mem O
    · exact zero_mem O
  obtain ⟨U, hU, hUT⟩ := SmoothHypersurfaces.MvPowerSeriesMonomialCondition.matrixEqMul_5 O (matrixInProof_85 I (aevalInProof g.val F)) (fun q r => MulInvSolveTheory.rangeNonneg O _ hG r.1 r.2 (I q)) hd
  have supportEqUpdate : ∀ (D : Derivation k L L) (P : LieSubmoduleSubmoduleCondition_2 s n L) (α : elimInr s n →₀ ℕ), (supportMonomial_4 D P).coeff α = D (P.coeff α) :=
    fun D P => ((constantCoeffEqAdd s n L P).2.2.2.2.2.2.2.2.2 k D).1
  have d0 : ∀ (D : Derivation k L L) q, (supportMonomial_4 D (aevalInProof g.val F)).coeff (I q) = 0 := fun D q => by
    obtain ⟨a, ha⟩ := hc q
    rw [supportEqUpdate, ← ha, Derivation.map_algebraMap]
  have ch : ∀ D : Derivation k L L, supportMonomial_4 D (aevalInProof g.val F) =
      aevalInProof g.val (supportMonomial_4 D F) + instMulActionInProof ((g⁻¹).val * g.val.map D) (aevalInProof g.val F) :=
    fun D => ((constantCoeffEqAdd s n L F).2.2.2.2.2.2.2.2.2 k D).2.2.2 g
  have hy : ∀ (D : Derivation k L L) (r : Fin n × Fin n), ((g⁻¹).val * g.val.map D) r.1 r.2 =
      -∑ q, U r q * (aevalInProof g.val (supportMonomial_4 D F)).coeff (I q) := fun D =>
    SmoothHypersurfaces.MvPowerSeriesMonomialCondition.solve _ U hUT (fun r => ((g⁻¹).val * g.val.map D) r.1 r.2) (fun q => (aevalInProof g.val (supportMonomial_4 D F)).coeff (I q))
      fun q => by
        have := d0 D q
        rw [ch, MvPolynomial.coeff_add, MulInvSolveTheory.coeffEqPderiv] at this
        exact this
  refine ⟨fun α => ?_, fun D h0 i j => ?_, fun D Y hY => ?_⟩
  · refine ⟨fun β => (aevalInProof g.val (monomial β (1 : L))).coeff α - ∑ r : Fin n × Fin n,
      (∑ l, X (l, r.2) * pderiv (l, r.1) (aevalInProof g.val F)).coeff α * ∑ q, U r q * (aevalInProof g.val (monomial β (1 : L))).coeff (I q),
      fun β => sub_mem (hm β α) (sum_mem fun r _ => mul_mem (MulInvSolveTheory.rangeNonneg O _ hG r.1 r.2 α)
        (sum_mem fun q _ => mul_mem (hU r q) (hm β _))), fun D => ?_⟩
    rw [← supportEqUpdate, ch, MvPolynomial.coeff_add, MulInvSolveTheory.coeffEqPderiv]
    simp only [hy, MulInvSolveTheory.aevalEqSupport_8, sub_mul, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
    rw [sub_eq_add_neg]
    congr 2
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm (s := F.support)]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := F.support)]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun β _ => ?_
    ring
  · have e : (g⁻¹).val * g.val.map D = 0 := by
      ext a b
      have := hy D (a, b)
      rw [h0] at this
      refine this.trans ?_
      simp [aevalInProof]
    have e2 : g.val.map D = 0 := by
      have : g.val * ((g⁻¹).val * g.val.map D) = g.val.map D := by
        rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
      rw [← this, e, Matrix.mul_zero]
    exact congrFun (congrFun e2 i) j
  · have e : ∀ r : Fin n × Fin n, Y r.1 r.2 = 0 := fun r => by
      have := SmoothHypersurfaces.MvPowerSeriesMonomialCondition.solve _ U hUT (fun r => Y r.1 r.2) (fun _ => 0) (fun q => by
        have := d0 D q
        rw [hY, MulInvSolveTheory.coeffEqPderiv] at this
        rw [zero_add]
        exact this) r
      simpa using this
    rw [hY]
    refine MvPolynomial.ext _ _ fun α => ?_
    rw [MulInvSolveTheory.coeffEqPderiv]
    exact (Finset.sum_eq_zero fun r _ => by rw [e r, mul_zero]).trans (by simp)

end ProjectiveVarieties

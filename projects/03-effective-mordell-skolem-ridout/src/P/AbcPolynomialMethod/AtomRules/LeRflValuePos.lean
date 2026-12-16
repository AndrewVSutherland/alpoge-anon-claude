import P.AbcPolynomialMethod.AtomRules.ArithmeticCondition

noncomputable section
namespace Arithmetic.E.AtomRulesTheory
open ArithmeticProofFramework
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

private theorem sumBound_70 {α : Type} (l : List α) (X Y : α → ℝ) (c : ℝ)
    (h : ∀ f ∈ l, X f ≤ Y f + c) : (l.map X).sum ≤ (l.map Y).sum + l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := h a (by simp)
    have h2 := ih fun f hf => h f (by simp [hf])
    linarith

private theorem sumIdentity_193 {α : Type} (l : List α) (u : α → ℝ) (N : ℝ) :
    (l.map fun f => u f * N).sum = (l.map u).sum * N := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

theorem leRflValuePos : ArithmeticCondition_189 := by
  intro hPl hTSubsetIcc hValuationIdentity_2 hZInProof hWs hUp hML ruleInProof_3 hW1Impl ruleInProof_2
  intro T s m dp w ε L hH hε hw r hr
  obtain ⟨-, -, hKBound_3, -, -, hlen, -⟩ := hW1Impl T hH.wf T.k le_rfl r hr
  have hN := s.valuePos_7
  have hm1 : (1 : ℝ) ≤ m := by
    have h1 := hH.subsetAdjoinInlMem
    have h2 := hH.N
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h2)]
  have hAStrictBound : 1 ≤ m := by exact_mod_cast hm1
  have injRingHom := hH.k
  have hForAllDataIdentity_4 : (up T s true r.S).ForAllDataInProof (fun a => RelativeInequalityAt.SubringLamCondition T m a ∧ RelativeInequalityAt.relativeInequalityAt_2 T (some r.z) a) :=
    hZInProof T s m hH r.z r.T r.θ (hH.wf.rule r hr).1
  have hForAllDataIdentity : (up T s false (r.K T.o)).ForAllDataInProof (fun a => RelativeInequalityAt.SubringLamCondition T m a ∧ RelativeInequalityAt.relativeInequalityAt_2 T none a) :=
    hValuationIdentity_2 T s m hH (r.K T.o) (hH.wf.rule r hr).2.1
  have hPowEqBy_10 : subalgebraMvPolynomial_2 (up T s true r.S) ≤ 7 * m ^ 2 := by
    simpa [Arithmetic.SubmoduleAtomRulesData.S, subalgebraMvPolynomial_2] using hWs T s m hH true r.S
  have hPowEqBy_9 : subalgebraMvPolynomial_2 (up T s false (r.K T.o)) ≤ 7 * m ^ 3 := by
    have h1 := hWs T s m hH false (r.K T.o)
    have h2 : subalgebraMvPolynomial_2 (r.K T.o) ≤ m := hKBound_3.trans injRingHom
    calc subalgebraMvPolynomial_2 (up T s false (r.K T.o)) ≤ 7 * m ^ 2 * subalgebraMvPolynomial_2 (r.K T.o) := h1
      _ ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ h2
      _ = 7 * m ^ 3 := by ring
  have hMaxEqDivEqOneIffEq : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hAStrictBound (by norm_num)
  have heightLeFinrank : subalgebraMvPolynomial_2 (up T s true r.S) + subalgebraMvPolynomial_2 (up T s false (r.K T.o)) ≤ w := by omega
  have hCutEqMin : ((up T s true r.S).eval L.val ⊔ (up T s false (r.K T.o)).eval L.val) ⊓
      L.val (G.UltrafilterTendstoAtTopRepData.aevalEqRange T.dep s r.ω r.γ) ≤ (up T s false (r.K T.o)).eval L.val := by
    have hc : ((G.UltrafilterTendstoAtTopRepData.M T.dep s : submoduleInProof_6 (RelativeInequalityAt T)).eval L.val ⊓ L.val (G.UltrafilterTendstoAtTopRepData.aevalEqRange T.dep s r.ω r.γ)) ⊔
        (G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries T.dep s : submoduleInProof_6 (RelativeInequalityAt T)).eval L.val ≤ (up T s false (r.K T.o)).eval L.val :=
      (ruleInProof_2 T s L.val r).1
    exact (inf_le_inf_right _ (sup_le (hUp T s L.val true r.S) (hUp T s L.val false (r.K T.o)))).trans
      (le_sup_left.trans hc)
  have hl : ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
      RealValuedLattice.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => L.ixImpl r f (L.ev T true r.S) (L.ev T false (r.K T.o))).sum -
        L.Ψ (some r.z) (L.ev T true r.S) - L.Ψ none (L.ev T false (r.K T.o)) + ε :=
    L.bLeFinrank r hr _ _ (hForAllDataIdentity_4.mono fun _ h => h.1) (hForAllDataIdentity.mono fun _ h => h.1) (hForAllDataIdentity_4.mono fun _ h => h.2)
      (hForAllDataIdentity.mono fun _ h => h.2) heightLeFinrank
      (fun β => (hUp T s L.val true r.S).trans (hML T s L.val β)) hCutEqMin
  have hTS : -((3 * (subalgebraMvPolynomial_2 (up T s true r.S) : ℝ) - 2) * ε) ≤ L.Ψ (some r.z) (L.ev T true r.S) :=
    hTSubsetIcc T s m dp w ε L (some r.z) _ hForAllDataIdentity_4 (by omega)
  have hTK : -((3 * (subalgebraMvPolynomial_2 (up T s false (r.K T.o)) : ℝ) - 2) * ε) ≤ L.Ψ none (L.ev T false (r.K T.o)) :=
    hTSubsetIcc T s m dp w ε L none _ hForAllDataIdentity (by omega)
  have hAddIdentity_67 : (subalgebraMvPolynomial_2 (up T s true r.S) : ℝ) + subalgebraMvPolynomial_2 (up T s false (r.K T.o)) ≤ w := by exact_mod_cast heightLeFinrank
  have equationInProof : -L.Ψ (some r.z) (L.ev T true r.S) - L.Ψ none (L.ev T false (r.K T.o)) + ε ≤ 3 * w * ε := by
    have := mul_le_mul_of_nonneg_right hAddIdentity_67 hε
    nlinarith
  have hSumBound_3 : (r.pl.map fun f => L.ixImpl r f (L.ev T true r.S) (L.ev T false (r.K T.o))).sum ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (RealValuedLattice.rel (L.ev T true r.S) (L.ev T false f.P) +
        RealValuedLattice.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N +
      r.pl.length * (10 * w * ε) := by
    have h := sumBound_70 r.pl (fun f => L.ixImpl r f (L.ev T true r.S) (L.ev T false (r.K T.o)))
      (fun f => dp r.z f.ϖ * f.g * (RealValuedLattice.rel (L.ev T true r.S) (L.ev T false f.P) +
        RealValuedLattice.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) * s.N) (10 * w * ε) fun f hf => by
        have := hPl T s m dp w ε L hH hε hw r hr f hf
        linarith
    rwa [sumIdentity_193] at h
  have hC : (r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum = (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N := by
    simp only [← mul_assoc]
    exact sumIdentity_193 _ _ _
  rw [hC] at hl
  have hToNatEqAdd : (r.pl.length : ℝ) ≤ m := by exact_mod_cast hlen.trans injRingHom
  have hwe : 0 ≤ (w : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have hMulEqBy_39 : (r.pl.length : ℝ) * (10 * w * ε) ≤ 10 * m * w * ε := by
    have := mul_le_mul_of_nonneg_right hToNatEqAdd hwe
    nlinarith
  have h3 : 3 * (w : ℝ) * ε ≤ 4 * m * w * ε := by nlinarith [mul_le_mul_of_nonneg_right hm1 hwe]
  have hdivImpl : s.N * (14 * (m : ℝ) * (w : ℝ) * ε / s.N) = 14 * (m : ℝ) * (w : ℝ) * ε := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hN
  rw [mul_add, hdivImpl]
  have hrw : s.N * (((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) *
      RealValuedLattice.rel (L.ev T true r.S) (L.ev T false (r.K T.o))) =
      ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N - r.γ * s.N) *
      RealValuedLattice.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) := by ring
  rw [hrw]
  linarith

end Arithmetic.E.AtomRulesTheory

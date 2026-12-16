import P.SiegelThetaBounds.ThetaMapImages.WithReducibleLtAckRight
import P.SiegelThetaBounds.IntegralClosureBounds.SubgroupForAllData

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.TowEqFalseIffTheory.EqFalseIffHqTheory
open MvPolynomial SiegelModularVarieties.IntegralClosureBounds.hMap_9 PureShimura.H.SubringClassBasTheory
open SiegelModularVarieties.IntegralClosureBounds hiding PbImpl
open SiegelOptimalBounds (E)
open PureShimuraBounds.IdealMvPolynomialCondition_6 (subringInProof_5 expIdentity_5 matrixMonomial matrixRename)

theorem ackBound {B N M n : ℕ} (hB : SiegelOptimalBounds.ContainsSpecialLinearImpl B) (h1 : N ≤ B) (h2 : M ≤ B) (h3 : n ≤ B) : ∃ W ofNatCond dvdRflAlg, SiegelOptimalBounds.ContainsSpecialLinearImpl W ∧ B + 9 ≤ W ∧
    E 1 B + N * M + 1 ≤ W ∧ n ^ n ≤ W ∧ W ≤ ofNatCond ∧ E 1 W = ofNatCond ∧ ofNatCond ≤ E 9 B ∧ E 5 (E 1 B) = dvdRflAlg ∧ dvdRflAlg ≤ E 9 B := by
  have l := SiegelOptimalBounds.rBound 1 B
  have a1 := h1.trans l
  have a2 := h2.trans l
  have a3 := h3.trans l
  refine ⟨E 1 (E 1 B), _, _, (hB.E 1).E 1, expIdentity_5 (hB.E 1), expIdentity_5 (hB.E 1), expIdentity_5 (hB.E 1), SiegelOptimalBounds.rBound 1 _, rfl, ?_, rfl, ?_⟩
  · rw [SiegelOptimalBounds.addIdentity_3, SiegelOptimalBounds.addIdentity_3]; exact SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by decide) B
  · rw [SiegelOptimalBounds.addIdentity_3]; exact SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by decide) B
theorem rel {σ L : Type} [Field L] {T : σ → L} {a : L} {N B : ℕ} (hB : SiegelOptimalBounds.ContainsSpecialLinearImpl B) (inlInr_2 : 0 < N) (hN : N ≤ B) (h : subringInProof_5 T (N * a) B) :
    ∃ P : MvPolynomial (Option σ) ℤ, P ≠ 0 ∧ matrixInProof_9 P (E 1 B) ∧ aeval (fun o : Option σ => o.elim a T) P = 0 := by
  obtain ⟨p, u, z⟩ := h
  have ev : ∀ {F : Type} [Field F] (v : F) (w : σ → F), mvPolynomialInProof_8 (fun o : Option σ => o.elim v w)
      (p.eval₂ (rename some : _ →ₐ[ℤ] _).toRingHom (C (N : ℤ) * X none)) = p.eval₂ (mvPolynomialInProof_8 w) (N * v) := fun v w => by
    rw [Polynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext fun f => aeval_rename _ _ f
    · simp [mvPolynomialInProof_8]
  refine ⟨_, fun e => (u.1.map (mvPolynomialInProof_8 fun _ : σ => (0 : ℂ))).ne_zero (Polynomial.zero_of_eval_zero _ fun x => ?_), ?_, (ev a T).trans z⟩
  · rw [Polynomial.eval_map, ← mul_div_cancel₀ x (Nat.cast_ne_zero.2 inlInr_2.ne' : (N : ℂ) ≠ 0), ← ev, e, map_zero]
  · rw [Polynomial.eval₂_eq_sum_range]
    refine matrixInProof_46 (matrixMonomial (X := B) (Y := B + B * (B + 1)) (fun i m => matrixInProof_46 (matrixInProof_99 (matrixRename some (u.2.2 i))
      (matrixInProof_265 (matrixInProof_99 (matrixMvPolynomial_8 (hN.trans Nat.lt_two_pow_self.le)) (matrixMvPolynomial_2 none)) i)) ?_) ?_) (expIdentity_5 hB)
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Nat.lt_succ_iff.1 (Finset.mem_range.1 m)).trans u.2.1)) _
    · rw [Finset.card_range]
      exact u.2.1.trans_lt Nat.lt_two_pow_self
theorem aevalEqRange {K σ : Type} [Field K] [CharZero K] {N B : ℕ} (hB : SiegelOptimalBounds.ContainsSpecialLinearImpl B) (j : K →+* ℂ) (Ψ : Finset K) {t : σ → K}
    (ht : AlgebraicIndependent ℚ t) (m : ∀ r, t r ∈ Ψ) (c : Ψ.card ≤ B) (inlInr_2 : 0 < N) (hN : N ≤ B) (h : ∀ ψ ∈ Ψ, subringInProof_5 t (N * ψ) B) :
    ∃ 𝓔 : Finset (MvPolynomial Ψ ℤ), (∀ f ∈ 𝓔, matrixInProof_9 f (E 5 (E 1 B)) ∧ aeval Subtype.val f = 0) ∧
      ∀ (F : Type) [Field F] [CharZero F] (_ : F →+* ℂ) (x : Ψ → F), (∀ f ∈ 𝓔, aeval x f = 0) →
        ∀ f : MvPolynomial Ψ ℤ, aeval Subtype.val f = 0 → aeval x f = 0 := by
  obtain ⟨𝓔, a, b⟩ := SiegelOptimalBounds.Q.subgroupForAllData_2 Ψ σ (fun ψ => j ψ) (fun r => ⟨t r, m r⟩) (E 1 B) (hB.E 1)
    ((Fintype.card_coe Ψ).trans_le (c.trans (SiegelOptimalBounds.rBound 1 B))) (ht.map' (f := j.toRatAlgHom) j.injective) fun ψ => by
      obtain ⟨P, p, q, r⟩ := rel hB inlInr_2 hN (h ψ ψ.2)
      refine ⟨P, p, q, Eq.trans ?_ ((aevalIdentity_56 j _ P).symm.trans (by rw [r, map_zero]))⟩
      exact congrArg (aeval · P) (funext fun o => by cases o <;> rfl)
  refine ⟨𝓔, fun f m => ⟨(a f m).1, (map_eq_zero j).1 ((aevalIdentity_56 j _ f).trans (a f m).2)⟩, fun F _ _ J x u f v =>
    (map_eq_zero J).1 ((aevalIdentity_56 J _ f).trans (b _ (fun g m => ?_) f ?_))⟩
  · rw [← aevalIdentity_56, u g m, map_zero]
  · rw [← aevalIdentity_56 j Subtype.val, v, map_zero]

end PureShimura.H.TowEqFalseIffTheory.EqFalseIffHqTheory

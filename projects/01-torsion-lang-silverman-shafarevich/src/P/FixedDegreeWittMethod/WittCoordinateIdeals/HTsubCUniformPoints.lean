import P.FixedDegreeWittMethod.WittCoordinateIdeals.Index
import P.FixedDegreeWittMethod.BlowupSubstitution.EvalIdentityAevalCoeff
import P.FixedDegreeWittMethod.WittCoordinateIdeals.NatAbsLtPow
import P.FixedDegreeWittMethod.WittCoordinateIdeals.CoeffCard
import P.FixedDegreeWittMethod.WittCoordinateIdeals.MvPolynomialWittVector

namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V.GrowthSteps Arithmetic.WittVectorMethod.CharPAuxiliary WittVectorDegrees
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector)
open Fintype (card)

private lemma detLeMul_2 {R : Type} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) (d : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ n * d := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  have hprodImpl : (∏ i, M (π i) i).totalDegree ≤ n * d :=
    (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => hM (π i) i).trans (by simp))
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, totalDegree_neg]

private lemma pderivLeTotalDegree_2 {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (P : MvPolynomial (Fin n) R) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [pderiv_monomial]
  have h1 : ((s - Finsupp.single i 1).sum fun _ => id) ≤ s.sum fun _ e => e := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.sum_le_sum fun k _ => by simp
  exact (totalDegree_monomial_le _ _).trans (h1.trans (le_totalDegree hs))

private lemma algebraMapLeTotalDegree {R S ι : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial ι R) : (map f P).totalDegree ≤ P.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset f P)

private lemma mvPolynomialInProof_655 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n d : ℕ}
    (f : Fin n → MvPolynomial (Fin n) (WittVector p K)) (hf : ∀ i, (f i).totalDegree ≤ d) :
    (mvPolynomialInProof_85 (p := p) f).totalDegree ≤ n * d := by
  unfold mvPolynomialInProof_85
  exact (algebraMapLeTotalDegree _ _).trans
    (detLeMul_2 _ _ fun i j => (pderivLeTotalDegree_2 _ _).trans (hf i))

private lemma totalDegreeLePow_3 {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] {n δ : ℕ}
    (e : σ ⊕ ν ≃ Fin n) (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (hρ : ∀ i, (ρ i).totalDegree ≤ 2 ^ δ) (i : Fin n) : (mvPolynomialWittVector_7 e ρ i).totalDegree ≤ 2 ^ δ := by
  unfold mvPolynomialWittVector_7
  rcases e.symm i with s | k
  · simp only [Sum.elim_inl, totalDegree_X]
    exact Nat.one_le_two_pow
  · simp only [Sum.elim_inr]
    exact (totalDegree_rename_le _ _).trans (hρ k)

private lemma totalDegreeUnfold {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    (hn : 0 < n) (a : Fin n → ℕ) (i : Fin n) :
    (mvPolynomialWittVector_11 (p := p) (K := K) hn a i).totalDegree ≤ 1 := by
  unfold mvPolynomialWittVector_11
  split_ifs
  · exact (totalDegree_X _).le
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])

private noncomputable def mvPolynomialWittVector_14 {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] {n B : ℕ}
    (hn : 0 < n) (e : σ ⊕ ν ≃ Fin n) (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    Option (Fin n → Fin B) → Fin n → MvPolynomial (Fin n) (WittVector p K)
  | none => mvPolynomialWittVector_7 e ρ
  | some a => mvPolynomialWittVector_11 hn fun i => (a i : ℕ) + 1

private lemma addBound_310 {n g l y : ℕ} (hn : 0 < n) (hg : n ≤ g) (uniformPoints_2 : y + 4 ≤ l) :
    n * (l + 10 * g + 10 + 1) ≤ (l + g * (10 * g + 15 + y)) + (n - 1) * (l - y - 4) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨t, ht⟩ : ∃ t, l = t + y + 4 := ⟨l - y - 4, by omega⟩
  subst ht
  rw [show t + y + 4 - y - 4 = t by omega]
  nlinarith

theorem hTsubCUniformPoints : NcardConditionCardConditionCondition := by
  intro hTsubC hinv p _ K σ ν _ _ _ _ _ _ ρ g δ l y B hν hg hρ hp hB uniformPoints_2 hy
  set n := card (σ ⊕ ν) with denInProof_13
  set e := Fintype.equivFin (σ ⊕ ν)
  have hn : 0 < n := by
    rw [denInProof_13, Fintype.card_sum]
    omega
  set D := l + 10 * g + 10 with hD
  set W := g * 2 ^ l * D with hW
  let sys : Option (Fin n → Fin B) → Fin n → MvPolynomial (Fin n) (WittVector p K) :=
    mvPolynomialWittVector_14 hn e ρ
  have hAevalIdentity_6 : ∀ o i, (sys o i).totalDegree ≤ 2 ^ δ := by
    rintro (_ | a) i
    · exact totalDegreeLePow_3 e ρ hρ i
    · exact (totalDegreeUnfold (p := p) (K := K) hn (fun i => (a i : ℕ) + 1) i).trans
        Nat.one_le_two_pow
  choose η hη using fun o => hinv p K n (2 ^ l) (2 ^ δ) (sys o) (hAevalIdentity_6 o)
  have hΔ : ∀ o, (mvPolynomialInProof_85 (p := p) (sys o)).totalDegree ≤ n * 2 ^ δ :=
    fun o => mvPolynomialInProof_655 _ (hAevalIdentity_6 o)
  have hAddLeFoldl := powBoundInProof_349 g δ l y n B hg hB (by nlinarith)
  have hcardJ : Fintype.card (Option (Fin n → Fin B)) = B ^ n + 1 := by
    simp [Fintype.card_option]
  obtain ⟨q, hq0Impl, hc, ht, hw, hbasisInProof_3, hk⟩ := natAbsLtPow p K hTsubC n l y g (2 ^ δ)
    (Option (Fin n → Fin B)) (fun o => mvPolynomialInProof_85 (p := p) (sys o)) η
    (fun o v => (hη o).1 v) hΔ hn hg hp (by rw [hcardJ]; exact hAddLeFoldl)
  have ht' : ∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ D * p ^ 2 ^ l :=
    fun b hb i => (ht b hb i).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨supportRename p K e (2 ^ l) D q, ⟨neZeroIffMvPolynomial p K _ _ e _ _ q ht' hq0Impl,
    elimInrFinsupp p K _ _ e _ _ q hc ht',
    aevalIdentityCard p K σ ν ρ l y _ _ e (η none) (hη none).2 q ht' hw (hk none), ?_⟩,
    ?_, ?_⟩
  · exact hchartNatAbs p K ⟨Arithmetic.WittVectorMethod.BlowupSubstitution.primeCharP_5 p K Arithmetic.WittVectorMethod.BlowupSubstitution.rangeNatDegree,
      Arithmetic.WittVectorMethod.BlowupSubstitution.primeCharP_6 p K (Arithmetic.WittVectorMethod.BlowupSubstitution.primeInProof_4 p) Arithmetic.WittVectorMethod.BlowupSubstitution.rangeNatDegree,
      Arithmetic.WittVectorMethod.BlowupSubstitution.primeCharP_4 p K (Arithmetic.WittVectorMethod.BlowupSubstitution.primeInProof_4 p) Arithmetic.WittVectorMethod.BlowupSubstitution.rangeNatDegree⟩
      _ e l g _ _ _ q hg (by omega)
      (le_trans hg (by rw [hW, mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)))
      hc ht' hw hbasisInProof_3
  · exact coeffCard p K σ ν ρ g δ l y e (η none) (hη none).2
      (fun v => (hη none).1 v) hg hρ q hc hw (hk none)
  · intro a ha
    have hpos : ∀ i, 0 < a (e.symm i) := fun i => (ha _).1
    let a' : Fin n → Fin B := fun i => ⟨a (e.symm i) - 1, by have := ha (e.symm i); omega⟩
    have ha' : (fun i => ((a' i : ℕ) + 1)) = a ∘ e.symm := by
      funext i
      simp only [a', Function.comp_apply]
      have := hpos i
      omega
    have hSysIdentity : sys (some a') = mvPolynomialWittVector_11 hn (a ∘ e.symm) := by
      simp only [sys, mvPolynomialWittVector_14]
      rw [ha']
    have hp2 : 2 ^ l < p := by have := Nat.one_le_two_pow (n := l); omega
    have ha0 : (a (e.symm ⟨0, hn⟩) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      intro hdvd
      have h1 := (ha (e.symm ⟨0, hn⟩)).1
      have h2 := (ha (e.symm ⟨0, hn⟩)).2
      have := Nat.le_of_dvd h1 hdvd
      omega
    intro I hI
    have key := coeffFilter p K (σ ⊕ ν) hn e (2 ^ l) D
      (W * p ^ 2 ^ l) (l - y - 4) a ha0 (η (some a'))
      (by intro A _ _ x v; have := (hη (some a')).2 A x v; rwa [hSysIdentity] at this) q hc ht' hw
      (by
        intro b hb
        have := hk (some a') b
        rw [hSysIdentity] at this
        refine this ?_
        obtain ⟨i, hi⟩ := hb
        refine ⟨i, ?_⟩
        have : (l - y - 4) * p ^ 2 ^ l + (y + 4) * p ^ 2 ^ l = l * p ^ 2 ^ l := by
          rw [← add_mul]; congr 1; omega
        omega) I hI
    have hnum := addBound_310 hn hg uniformPoints_2
    have h2 := Nat.mul_le_mul_right (p ^ 2 ^ l) hnum
    calc mapDomainEqDegree p I () ≤ n * ((D + 1) * p ^ 2 ^ l) - (n - 1) * ((l - y - 4) * p ^ 2 ^ l) := by omega
      _ ≤ (l + g * (10 * g + 15 + y)) * p ^ 2 ^ l := by
        rw [← mul_assoc, ← mul_assoc, Nat.sub_le_iff_le_add]
        rw [add_mul] at h2
        simpa [hD, mul_comm, mul_assoc, mul_left_comm] using h2

end Arithmetic.FixedDegree

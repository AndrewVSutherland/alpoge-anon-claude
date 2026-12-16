module

public import P.GaloisPrimeEstimates.ChebyshevIntegrals.SubLeRexp

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter

variable {Γ : Type*} [Fintype Γ] {sh : Γ → ℕ → ℝ}

theorem PrimeCondition_3.finitePlaceLeOne (h : PrimeCondition_3 sh) (c : Γ) (p : ℕ) : sh c p ≤ 1 :=
  (Finset.single_le_sum (fun c' _ => h.1 c' p) (Finset.mem_univ c)).trans (h.2.1 p)

theorem iocPrimeIdentity {a b : ℕ → ℝ} (hab : ∀ p, p.Prime → a p = b p) :
    iocPrime_2 a = iocPrime_2 b := by
  funext X
  unfold iocPrime_2
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [hab p (Finset.mem_filter.1 hp).2]

theorem unfoldEqInProof_59 {a b : ℕ → ℝ} (α : ℝ) (hab : ∀ p, p.Prime → a p = b p) :
    ioiRexp_3 a α = ioiRexp_3 b α := by
  unfold ioiRexp_3 iocPrimeRexp
  rw [iocPrimeIdentity hab]

theorem ioiRexpIdentity : ioiRexp_3 (fun _ => 1) 1 = ioiRexp := by
  unfold ioiRexp_3 ioiRexp iocPrimeRexp iocPrimeExp
    iocPrime_2 iocPrime
  simp only [one_mul]

theorem PrimeCondition_3.primeNonneg (h : PrimeCondition_3 sh) (p : ℕ) :
    0 ≤ (if p.Prime then 1 - ∑ c, sh c p else 0) ∧
      (if p.Prime then 1 - ∑ c, sh c p else 0) ≤ 1 := by
  split_ifs
  · exact ⟨by linarith [h.2.1 p], by linarith [Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => h.1 c p]⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem PrimeCondition_3.supportGtPrime (h : PrimeCondition_3 sh) :
    (Function.support fun p : ℕ => if p.Prime then 1 - ∑ c, sh c p else 0).Finite := by
  refine h.2.2.subset fun p hp => ?_
  simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hp
  exact ⟨hp.1, fun h1 => hp.2 (by rw [h1]; ring)⟩

theorem ioiRexpEqCard [Nonempty Γ] (h : PrimeCondition_3 sh) {t : ℝ} (ht : 0 ≤ t) :
    ioiRexp t = ∑ c, ioiRexp_3 (sh c) (1 / Fintype.card Γ) t +
      ioiRexp_3 (fun p => if p.Prime then 1 - ∑ c, sh c p else 0) 0 t := by
  have hn : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  have hsum := sumIdentity_372 (ι := Option Γ) Finset.univ
    (a := fun i => Option.elim i (fun p => if p.Prime then 1 - ∑ c, sh c p else 0) sh)
    (α := fun i => Option.elim i 0 fun _ => 1 / (Fintype.card Γ : ℝ))
    (fun i p => by cases i <;> simp only [Option.elim] <;> first | exact (h.primeNonneg p).1 | exact h.1 _ p)
    (fun i p => by cases i <;> simp only [Option.elim] <;> first | exact (h.primeNonneg p).2 | exact h.finitePlaceLeOne _ p)
    (fun i => by cases i <;> simp only [Option.elim] <;> first | exact le_rfl | positivity)
    (fun i => by
      cases i <;> simp only [Option.elim]
      · exact zero_le_one
      · rw [div_le_one hn]
        exact_mod_cast Fintype.card_pos)
    ht
  simp only [Fintype.sum_option, Option.elim] at hsum
  have hα : (0 : ℝ) + ∑ _c : Γ, 1 / (Fintype.card Γ : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, zero_add, mul_one_div_cancel hn.ne']
  rw [hα, unfoldEqInProof_59 1 (b := fun _ => 1) (fun p hp => by simp [hp]),
    ioiRexpIdentity] at hsum
  rw [hsum, add_comm]

end ZeroFreeHalfPlane

import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm
import P.PointedCurveHeights.PointedCurveNormalForms.CoeffOrderCondition

noncomputable section

open scoped LaurentSeries
open Classical Polynomial

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms.MetricBallTheory.SubalgebraOrderCondition.SubModEqZeroOfModEqSingleZeroMulEqTheory
open Arithmetic.MilnorWood.GenusImpl
open Arithmetic.MilnorWood.GenusImpl.NormalForms.MetricBallTheory.SubalgebraOrderCondition.OrderMulOrderLeOfCoeffNeZeroTheory

variable {K : Type} [Field K]

theorem xNeOrder {k : ℕ} {x : K⸨X⸩} (hx : CoeffCondition_2 k x) :
    x ≠ 0 ∧ x.order = -(k : ℤ) ∧ x.leadingCoeff = 1 := by
  have h1 : x.coeff (-(k : ℤ)) ≠ 0 := by rw [hx.1]; exact one_ne_zero
  have hNeInProof : x ≠ 0 := by rintro rfl; simp at h1
  have ho := orderEqLeadingCoeff_2 hx.2 h1
  exact ⟨hNeInProof, ho, by rw [HahnSeries.leadingCoeff_eq, ho, hx.1]⟩

theorem coeffCondition_74 {k : ℕ} {x : K⸨X⸩} (ho : x.order = -(k : ℤ))
    (hl : x.leadingCoeff = 1) : CoeffCondition_2 k x :=
  ⟨by rw [← ho, ← HahnSeries.leadingCoeff_eq, hl],
    fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (ho ▸ hn)⟩

theorem coeffCondition_2 {p q : ℕ} {x z : K⸨X⸩} (hx : CoeffCondition_2 p x) (hz : CoeffCondition_2 q z) :
    CoeffCondition_2 (p + q) (x * z) := by
  obtain ⟨hx0, hxo, hxl⟩ := xNeOrder hx
  obtain ⟨hz0Impl, hzo, hzlImpl⟩ := xNeOrder hz
  apply coeffCondition_74
  · rw [HahnSeries.order_mul hx0 hz0Impl, hxo, hzo]; push_cast; ring
  · rw [HahnSeries.leadingCoeff_mul, hxl, hzlImpl, one_mul]

theorem coeffCondition_6 {a : ℕ} {y : K⸨X⸩} (hy : CoeffCondition_2 a y) (i : ℕ) :
    CoeffCondition_2 (a * i) (y ^ i) := by
  induction i with
  | zero =>
    rw [pow_zero, mul_zero]
    apply coeffCondition_74
    · simp
    · simp
  | succ i ih =>
    rw [pow_succ, mul_add, mul_one]
    exact coeffCondition_2 ih hy

theorem aevalEqSupport_3 {a : ℕ} (ha : 0 < a) {y : K⸨X⸩} (hy : CoeffCondition_2 a y) (P : K[X]) :
    (∀ n < -((a * P.natDegree : ℕ) : ℤ), (aeval y P).coeff n = 0) ∧
      (aeval y P).coeff (-((a * P.natDegree : ℕ) : ℤ)) = P.leadingCoeff := by
  rw [Polynomial.aeval_eq_sum_range]
  simp only [HahnSeries.coeff_sum, Algebra.smul_def, algebraMapEqHahnSeries,
    HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul]
  constructor
  · intro n hn
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : a * i ≤ a * P.natDegree :=
      Nat.mul_le_mul_left _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have hle' : ((a * i : ℕ) : ℤ) ≤ ((a * P.natDegree : ℕ) : ℤ) := by exact_mod_cast hle
    rw [(coeffCondition_6 hy i).2 n (by linarith), mul_zero]
  · rw [Finset.sum_eq_single P.natDegree]
    · rw [(coeffCondition_6 hy _).1, mul_one]; rfl
    · intro i hi hNeInProof
      have hlt : a * i < a * P.natDegree := Nat.mul_lt_mul_of_pos_left
        (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hNeInProof) ha
      have hlt' : ((a * i : ℕ) : ℤ) < ((a * P.natDegree : ℕ) : ℤ) := by exact_mod_cast hlt
      rw [(coeffCondition_6 hy i).2 _ (by linarith), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

theorem valueEqZero_1383 {ι : Type} (s : Finset ι)
    (z : ι → K⸨X⸩)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, z i ≠ 0 → z j ≠ 0 → (z i).order = (z j).order → i = j)
    (hsum : ∑ i ∈ s, z i = 0) : ∀ i ∈ s, z i = 0 := by
  by_contra hcon
  push Not at hcon
  have ht : (s.filter (fun i => z i ≠ 0)).Nonempty := by
    obtain ⟨i, hi, hz⟩ := hcon
    exact ⟨i, Finset.mem_filter.2 ⟨hi, hz⟩⟩
  obtain ⟨i₀, hi₀, hminImpl⟩ := (s.filter (fun i => z i ≠ 0)).exists_min_image (fun i => (z i).order) ht
  rw [Finset.mem_filter] at hi₀
  have hc := congrArg (fun x : K⸨X⸩ => x.coeff (z i₀).order) hsum
  simp only [HahnSeries.coeff_sum] at hc
  rw [Finset.sum_eq_single i₀] at hc
  · exact (mt HahnSeries.coeff_order_eq_zero.mp hi₀.2) (by simpa using hc)
  · intro j hj hji
    by_cases hzjImpl : z j = 0
    · simp [hzjImpl]
    · apply HahnSeries.coeff_eq_zero_of_lt_order
      refine lt_of_le_of_ne (hminImpl j (Finset.mem_filter.2 ⟨hj, hzjImpl⟩)) ?_
      intro heq
      exact hji (hinj j hj i₀ hi₀.1 hzjImpl hi₀.2 heq.symm)
  · intro h
    exact absurd hi₀.1 h

theorem adjoinEqA_2 {A : Subalgebra K K⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    {M : ℕ} (hbig : ∀ k, k ∉ orderInProof_8 A → k ≤ M) {a : ℕ} (y : A) (hy : CoeffCondition_2 a y.1)
    (ha : 0 < a) : Module.Finite (Algebra.adjoin K {y}) A ∧
      Module.finrank (Algebra.adjoin K {y}) A = a := by
  choose! E hE using existsStrongInductionOnCoeff A
  have hex : ∀ r : Fin a, ∃ k, k ∈ orderInProof_8 A ∧ k % a = r := by
    intro r
    refine ⟨r + a * (M + 1), ?_, ?_⟩
    · by_contra hk
      have h1 := hbig _ hk
      have h2 : M + 1 ≤ a * (M + 1) := Nat.le_mul_of_pos_left _ ha
      omega
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
  let h : Fin a → ℕ := fun r => Nat.find (hex r)
  have hmem : ∀ r, h r ∈ orderInProof_8 A := fun r => (Nat.find_spec (hex r)).1
  have hmodImpl : ∀ r, h r % a = r := fun r => (Nat.find_spec (hex r)).2
  have hle : ∀ (r : Fin a) k, k ∈ orderInProof_8 A → k % a = r → h r ≤ k :=
    fun r k hk hMulNonneg => Nat.find_min' (hex r) ⟨hk, hMulNonneg⟩
  have hmonImpl : ∀ r, CoeffCondition_2 (h r) (E (h r)) := fun r => ⟨(hE _ (hmem r)).2.2.1, (hE _ (hmem r)).2.1⟩
  let b : Fin a → A := fun r => ⟨E (h r), (hE _ (hmem r)).1⟩
  set R : Subalgebra K A := Algebra.adjoin K {y} with hR
  have aevalEqEvalEval : ∀ p : R, ∃ Q : K[X], ((p : A) : K⸨X⸩) = aeval y.1 Q := by
    intro p
    have hp : (p : A) ∈ (aeval (R := K) y).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact p.2
    obtain ⟨Q, hQ⟩ := hp
    refine ⟨Q, ?_⟩
    rw [← hQ]
    exact (Polynomial.aeval_algHom_apply A.val y Q).symm
  have hli : LinearIndependent R b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc' : ∑ r, ((c r : A) : K⸨X⸩) * E (h r) = 0 := by
      have := congrArg (fun v : A => (v : K⸨X⸩)) hc
      simpa [Subalgebra.smul_def] using this
    have horder : ∀ r, ((c r : A) : K⸨X⸩) * E (h r) ≠ 0 →
        ∃ d : ℕ, (((c r : A) : K⸨X⸩) * E (h r)).order = -((a * d + h r : ℕ) : ℤ) := by
      intro r hr
      obtain ⟨Q, hQ⟩ := aevalEqEvalEval (c r)
      have hc0 : ((c r : A) : K⸨X⸩) ≠ 0 := left_ne_zero_of_mul hr
      have hAevalGtElim : Q ≠ 0 := by rintro rfl; simp [hQ] at hc0
      obtain ⟨hlowImpl, hlead⟩ := aevalEqSupport_3 ha hy Q
      have hcoImpl : ((c r : A) : K⸨X⸩).order = -((a * Q.natDegree : ℕ) : ℤ) := by
        rw [hQ]
        refine orderEqLeadingCoeff_2 hlowImpl ?_
        rw [hlead]; exact Polynomial.leadingCoeff_ne_zero.mpr hAevalGtElim
      obtain ⟨hE0, hPowIdentity_19, -⟩ := xNeOrder (hmonImpl r)
      refine ⟨Q.natDegree, ?_⟩
      rw [HahnSeries.order_mul hc0 hE0, hcoImpl, hPowIdentity_19]
      push_cast; ring
    have hzeroImpl := valueEqZero_1383 Finset.univ
      (fun r => ((c r : A) : K⸨X⸩) * E (h r)) (by
        intro r _ r' _ hr hr' heq
        obtain ⟨d, hd⟩ := horder r hr
        obtain ⟨d', hd'⟩ := horder r' hr'
        rw [hd, hd'] at heq
        have heq' : h r + a * d = h r' + a * d' := by
          have : ((a * d + h r : ℕ) : ℤ) = ((a * d' + h r' : ℕ) : ℤ) := by linarith
          have := Int.ofNat.inj this
          omega
        have := congrArg (· % a) heq'
        simp only [Nat.add_mul_mod_self_left, hmodImpl] at this
        exact Fin.ext this) hc' i (Finset.mem_univ _)
    obtain ⟨hE0, -, -⟩ := xNeOrder (hmonImpl i)
    have h0 : ((c i : A) : K⸨X⸩) = 0 := (mul_eq_zero.mp hzeroImpl).resolve_right hE0
    exact Subtype.ext (Subtype.ext h0)
  have yR : y ∈ R := Algebra.self_mem_adjoin_singleton K y
  have hlead : ∀ N ∈ orderInProof_8 A, ∃ u ∈ Submodule.span R (Set.range b), CoeffCondition_2 N (u : K⸨X⸩) := by
    intro N hN
    set r : Fin a := ⟨N % a, Nat.mod_lt _ ha⟩
    have hrN : h r ≤ N := hle r N hN rfl
    have hdvd : a ∣ N - h r := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (by rw [hmodImpl]))
    set m := (N - h r) / a
    have hm : a * m = N - h r := Nat.mul_div_cancel' hdvd
    refine ⟨(⟨y, yR⟩ : R) ^ m • b r, Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩), ?_⟩
    have hmul := coeffCondition_2 (coeffCondition_6 hy m) (hmonImpl r)
    rw [hm, Nat.sub_add_cancel hrN] at hmul
    simpa [Subalgebra.smul_def] using hmul
  have hstepImpl : ∀ N : ℕ, ∀ v : A, (∀ n : ℤ, n < 1 - (N : ℤ) → (v : K⸨X⸩).coeff n = 0) →
      v ∈ Submodule.span R (Set.range b) := by
    intro N
    induction N with
    | zero =>
      intro v hvImpl
      have : (v : K⸨X⸩) = 0 := xEqZero_27 hA v.2 0
        (fun n hn => hvImpl n (by omega)) (fun i hi _ => hvImpl _ (by omega))
      rw [show v = 0 from Subtype.ext this]
      exact Submodule.zero_mem _
    | succ N ih =>
      intro v hvImpl
      by_cases hN : N ∈ orderInProof_8 A
      · obtain ⟨u, hu, hum⟩ := hlead N hN
        set c := (v : K⸨X⸩).coeff (-(N : ℤ))
        have hw : v - c • u ∈ Submodule.span R (Set.range b) := by
          apply ih
          intro n hn
          have hcoe : ((v - c • u : A) : K⸨X⸩).coeff n =
              (v : K⸨X⸩).coeff n - c * (u : K⸨X⸩).coeff n := by
            simp [Algebra.smul_def, algebraMapEqHahnSeries, HahnSeries.single_zero_mul_eq_smul]
          rw [hcoe]
          rcases lt_or_eq_of_le (show n ≤ -(N : ℤ) by omega) with hlt | heq
          · rw [hvImpl n (by push_cast; omega), hum.2 n hlt, mul_zero, sub_zero]
          · rw [heq, hum.1, mul_one, sub_self]
        have := Submodule.add_mem _ hw (Submodule.smul_of_tower_mem _ c hu)
        simpa using this
      · apply ih
        intro n hn
        rcases lt_or_eq_of_le (show n ≤ -(N : ℤ) by omega) with hlt | heq
        · exact hvImpl n (by push_cast; omega)
        · subst heq
          by_contra hNeInProof
          exact hN ⟨v, v.2, orderEqLeadingCoeff_2 (fun n hn => hvImpl n (by push_cast; omega)) hNeInProof⟩
  have hspImpl : ⊤ ≤ Submodule.span R (Set.range b) := by
    intro v _
    obtain ⟨N, hN⟩ := coeffEqZero_36 hA v.2
    exact hstepImpl (N + 1) v (fun n hn => hN n (by push_cast at hn; omega))
  let basis := Module.Basis.mk hli hspImpl
  exact ⟨Module.Finite.of_basis basis, by rw [Module.finrank_eq_card_basis basis, Fintype.card_fin]⟩

end Arithmetic.MilnorWood.GenusImpl.NormalForms.MetricBallTheory.SubalgebraOrderCondition.SubModEqZeroOfModEqSingleZeroMulEqTheory

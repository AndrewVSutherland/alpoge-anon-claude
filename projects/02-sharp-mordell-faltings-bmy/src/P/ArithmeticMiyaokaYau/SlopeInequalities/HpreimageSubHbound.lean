import P.ArithmeticMiyaokaYau.SlopeInequalities.DimFinitePlace

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module FunctionFieldCurves NumberField DynamicalSetting
open scoped Classical

namespace hpreimageSubHbound

variable {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K]

theorem algebraMapInProof_22 (hC : CardInjectiveSupportMonomialPrimes) (Q : PlaceImpl AlgebraicClosureCarrier K) {n : ℤ} (c : AlgebraicClosureCarrier) {a : K} (h : Q.oneLeFinrank n a) :
    Q.oneLeFinrank n (algebraMap AlgebraicClosureCarrier K c * a) := by
  by_cases hc : c = 0
  · left; simp [hc]
  by_cases ha : a = 0
  · left; simp [ha]
  rcases h with h | h
  · exact absurd h ha
  right
  have hc' : algebraMap AlgebraicClosureCarrier K c ≠ 0 := (map_ne_zero _).mpr hc
  rw [hC.unfoldVAdd AlgebraicClosureCarrier K Q _ _ hc' ha, hC.ratFunc AlgebraicClosureCarrier K Q c hc, zero_add]
  exact h

theorem subEqAddNeg (hC : CardInjectiveSupportMonomialPrimes) (Q : PlaceImpl AlgebraicClosureCarrier K) {n : ℤ} {a b : K} (ha : Q.oneLeFinrank n a)
    (hb : Q.oneLeFinrank n b) : Q.oneLeFinrank n (a - b) := by
  have hb' : Q.oneLeFinrank n (-b) := by simpa using algebraMapInProof_22 hC Q (-1) hb
  rw [sub_eq_add_neg]
  exact hC.addValuationWithTop AlgebraicClosureCarrier K Q n a (-b) ha hb'

theorem sumMembership (hC : CardInjectiveSupportMonomialPrimes) (Q : PlaceImpl AlgebraicClosureCarrier K) {n : ℤ} {ι : Type} (s : Finset ι) (g : ι → K)
    (h : ∀ i ∈ s, Q.oneLeFinrank n (g i)) : Q.oneLeFinrank n (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact hC.addValuationWithTop AlgebraicClosureCarrier K Q n _ _ (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem aevalEqC (hC : CardInjectiveSupportMonomialPrimes) (Q : PlaceImpl AlgebraicClosureCarrier K) {a : K} {c : AlgebraicClosureCarrier}
    (h : Q.oneLeFinrank 1 (a - algebraMap AlgebraicClosureCarrier K c)) : Q.val a = c := by
  have hex : ∃ c : AlgebraicClosureCarrier, Q.oneLeFinrank 1 (a - algebraMap AlgebraicClosureCarrier K c) := ⟨c, h⟩
  have hspec := Classical.choose_spec hex
  have hvImpl : Q.val a = Classical.choose hex := by
    unfold PlaceImpl.val
    rw [dite_eq_left_of_eq_true (eq_true hex)]
  rw [hvImpl]
  by_contra hNeInProof
  have hcd : c - Classical.choose hex ≠ 0 := sub_ne_zero.mpr (Ne.symm hNeInProof)
  have h2 : Q.oneLeFinrank 1 (algebraMap AlgebraicClosureCarrier K (c - Classical.choose hex)) := by
    have h3 := subEqAddNeg hC Q hspec h
    rwa [show a - algebraMap AlgebraicClosureCarrier K (Classical.choose hex) - (a - algebraMap AlgebraicClosureCarrier K c) =
      algebraMap AlgebraicClosureCarrier K (c - Classical.choose hex) by rw [map_sub]; ring] at h3
  rcases h2 with h2 | h2
  · exact hcd ((map_eq_zero _).mp h2)
  · rw [hC.ratFunc AlgebraicClosureCarrier K Q _ hcd] at h2
    norm_num at h2

theorem algebraMapEqSum (hC : CardInjectiveSupportMonomialPrimes) (Q : PlaceImpl AlgebraicClosureCarrier K) {r : ℕ} (f : Fin r → K) (a : Fin r → AlgebraicClosureCarrier)
    (hf : ∀ k, Q.oneLeFinrank 0 (f k)) : Q.val (∑ k, a k • f k) = ∑ k, a k * Q.val (f k) := by
  apply aevalEqC hC
  have e : ∑ k, a k • f k - algebraMap AlgebraicClosureCarrier K (∑ k, a k * Q.val (f k)) =
      ∑ k, algebraMap AlgebraicClosureCarrier K (a k) * (f k - algebraMap AlgebraicClosureCarrier K (Q.val (f k))) := by
    simp only [Algebra.smul_def, map_sum, map_mul, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  exact sumMembership hC Q _ _ fun k _ => algebraMapInProof_22 hC Q _ (hC.ratFunc_2 AlgebraicClosureCarrier K Q _ (hf k))

theorem sumLeB_14 (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (hvImpl : IsNonarchimedean v) {ι : Type} (s : Finset ι)
    (g : ι → AlgebraicClosureCarrier) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, v (g i) ≤ B) : v (∑ i ∈ s, g i) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hvImpl _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

end hpreimageSubHbound

theorem hpreimageSubHbound : ArithmeticCondition_301 := by
  intro hC hpreimageSub K _ _ _ X s b hb v m r f γ A hm hA hf hbound Q hQ
  have kInProof : ∀ j, 0 ≤ ⨅ l, v ((Q j).val X.x - b l) :=
    fun j => Real.iInf_nonneg fun l => v.nonneg _
  have hExpEqMinLeRight : ∀ j l, (⨅ l, v ((Q j).val X.x - b l)) ≤ v ((Q j).val X.x - b l) :=
    fun j l => ciInf_le (Set.finite_range _).bddBelow l
  have hfac : (0 : ℝ) ≤ r.factorial * A ^ r := by positivity
  by_cases hpos : ∀ j, 0 < ⨅ l, v ((Q j).val X.x - b l)
  swap
  · push Not at hpos
    obtain ⟨j, hj⟩ := hpos
    have hj0 : (⨅ l, v ((Q j).val X.x - b l)) = 0 := le_antisymm hj (kInProof j)
    have hz : natDegreeEqDet v X b m f Q = 0 := by
      unfold natDegreeEqDet
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj0]; exact zero_pow hm.ne'), mul_zero]
    rw [hz, mul_zero]
    exact ⟨hfac, fun _ => by positivity⟩
  have hgeImpl : ∀ j k, (Q j).oneLeFinrank 0 (f k) := by
    intro j k
    have hnot : (Q j).val X.x ∉ Set.range b := by
      rintro ⟨l, hl⟩
      have h1 := (hpos j).trans_le (hExpEqMinLeRight j l)
      rw [hl, sub_self, map_zero] at h1
      exact lt_irrefl _ h1
    exact (hpreimageSub K X s b hb m (f k) (hf k) (Q j) (hQ j) hnot).1
  set ρ : Fin r → ℝ := fun j => ⨅ l, v ((Q j).val X.x - b l) with hρ
  set N : Matrix (Fin r) (Fin r) AlgebraicClosureCarrier := Matrix.of fun i j => (Q j).val (∑ k, γ i k • f k) with hN
  have hmul : γ * Matrix.of (fun i j => (Q j).val (f i)) = N := by
    ext i j
    rw [Matrix.mul_apply, hN, Matrix.of_apply, hpreimageSubHbound.algebraMapEqSum hC (Q j) f (γ i) (fun k => hgeImpl j k)]
    simp
  have hP : 0 < ∏ j, ρ j ^ m := Finset.prod_pos fun j _ => pow_pos (hpos j) m
  have heq : v γ.det * natDegreeEqDet v X b m f Q = v N.det * ∏ j, ρ j ^ m := by
    unfold natDegreeEqDet
    rw [← mul_assoc, ← map_mul, ← Matrix.det_mul, hmul]
  have htermImpl : ∀ σ : Equiv.Perm (Fin r),
      v (((Equiv.Perm.sign σ : ℤ) : AlgebraicClosureCarrier) * ∏ i, N (σ i) i) * ∏ j, ρ j ^ m ≤ A ^ r := by
    intro σ
    have hs : v (((Equiv.Perm.sign σ : ℤ) : AlgebraicClosureCarrier) * ∏ i, N (σ i) i) = v (∏ i, N (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, map_prod, ← Finset.prod_mul_distrib]
    calc ∏ i, v (N (σ i) i) * ρ i ^ m ≤ ∏ _i : Fin r, A :=
          Finset.prod_le_prod₀ (fun i _ => mul_nonneg (v.nonneg _) (pow_nonneg (kInProof i) m))
            fun i _ => hbound (σ i) (Q i) (hQ i) (ρ i) (hpos i) (hExpEqMinLeRight i)
      _ = A ^ r := by simp
  rw [heq, Matrix.det_apply']
  refine ⟨?_, fun hvImpl => ?_⟩
  · calc v (∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : AlgebraicClosureCarrier) * ∏ i, N (σ i) i) *
          ∏ j, ρ j ^ m
        ≤ (∑ σ : Equiv.Perm (Fin r), v (((Equiv.Perm.sign σ : ℤ) : AlgebraicClosureCarrier) * ∏ i, N (σ i) i)) *
          ∏ j, ρ j ^ m := mul_le_mul_of_nonneg_right (v.sum_le _ _) hP.le
      _ = ∑ σ : Equiv.Perm (Fin r), v (((Equiv.Perm.sign σ : ℤ) : AlgebraicClosureCarrier) * ∏ i, N (σ i) i) *
          ∏ j, ρ j ^ m := Finset.sum_mul _ _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin r), A ^ r := Finset.sum_le_sum fun σ _ => htermImpl σ
      _ = r.factorial * A ^ r := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  · rw [← le_div_iff₀ hP]
    exact hpreimageSubHbound.sumLeB_14 v hvImpl _ _ _ (div_nonneg (by positivity) hP.le)
      fun σ _ => (le_div_iff₀ hP).mpr (htermImpl σ)

end Arithmetic.Parshin.PluricanonicalDegree

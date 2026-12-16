module
public import P.FixedDegreeWittMethod.LocalValuationBounds.ArithmeticSubmoduleMatrixCondition

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.Loc.ArithmeticCondition_263
open Polynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V.UniformlyEncardCondition

section genInProof
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]

theorem comapLinearMap (hSLImpl : PrimeCharPCondition_2) {x : η → WittVector p S} {s : S} {d : ℝ} (h : s ∈ submoduleInProof_17 p K n x d) (e : ℕ) :
    s ^ e ∈ submoduleInProof_17 p K n x (e * d) := by
  induction e with
  | zero => simpa using (hSLImpl p K n η S x).2.1
  | succ e ih => simpa [pow_succ, add_mul] using (hSLImpl p K n η S x).2.2.1 _ _ _ _ ih h

theorem prodMemDep_2 (hSLImpl : PrimeCharPCondition_2) {x : η → WittVector p S} {V : Type} (s : Finset V) (f : V → S) (d : V → ℝ)
    (h : ∀ v ∈ s, f v ∈ submoduleInProof_17 p K n x (d v)) : ∏ v ∈ s, f v ∈ submoduleInProof_17 p K n x (∑ v ∈ s, d v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hSLImpl p K n η S x).2.1
  | insert v s hvImpl ih =>
    rw [Finset.prod_insert hvImpl, Finset.sum_insert hvImpl]
    exact (hSLImpl p K n η S x).2.2.1 _ _ _ _ (h v (Finset.mem_insert_self v s))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

theorem sMemSubmodule (hSLImpl : PrimeCharPCondition_2) {x : η → WittVector p S} {s : S} {d d' : ℝ} (h : s ∈ submoduleInProof_17 p K n x d)
    (hd : d ≤ d') : s ∈ submoduleInProof_17 p K n x d' := (hSLImpl p K n η S x).1 hd h

theorem gcongrInProof (hSLImpl : PrimeCharPCondition_2) {x : η → WittVector p S} {c c' : ℝ} {a : WittVector p S}
    (h : OfEquivEquivCondition p K n x c a) (hc : c ≤ c') : OfEquivEquivCondition p K n x c' a := fun j hj =>
  sMemSubmodule hSLImpl (h j hj) (by gcongr)

theorem wittVector_12 (hSLImpl : PrimeCharPCondition_2) (x : η → WittVector p S) (c : ℕ) : OfEquivEquivCondition p K n x c 0 :=
  gcongrInProof hSLImpl (by simpa using (hSLImpl p K n η S x).2.2.2.2.1 0) (Nat.cast_nonneg c)

theorem sumMembership_4 (hSLImpl : PrimeCharPCondition_2) (x : η → WittVector p S) (c : ℕ) {V : Type} (s : Finset V)
    (f : V → WittVector p S) (h : ∀ v ∈ s, OfEquivEquivCondition p K n x c (f v)) : OfEquivEquivCondition p K n x c (∑ v ∈ s, f v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wittVector_12 hSLImpl x c
  | insert v s hvImpl ih =>
    rw [Finset.sum_insert hvImpl]
    exact ((hSLImpl p K n η S x).2.2.2.2.2.1 c _ _ (h v (Finset.mem_insert_self v s))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))).1

theorem wittVectorSucc (hSLImpl : PrimeCharPCondition_2) (x : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (h : OfEquivEquivCondition p K n x c a) (e : ℕ) : OfEquivEquivCondition p K n x (e * c : ℕ) (a ^ e) := by
  induction e with
  | zero => simpa using (hSLImpl p K n η S x).2.2.2.2.1 1
  | succ e ih => simpa [pow_succ, add_mul] using (hSLImpl p K n η S x).2.2.2.2.2.2.1 _ _ _ _ ih h

theorem evalInProof_3 (hSLImpl : PrimeCharPCondition_2) (x : η → WittVector p S) {c c₁ G : ℕ} (P : (WittVector p S)[X])
    (hP : P.natDegree ≤ G) (hc : ∀ k, OfEquivEquivCondition p K n x c (P.coeff k)) {θ : WittVector p S}
    (hθ : OfEquivEquivCondition p K n x c₁ θ) : OfEquivEquivCondition p K n x (c + G * c₁ : ℕ) (P.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  refine sumMembership_4 hSLImpl x _ _ _ fun k hk => ?_
  have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  exact gcongrInProof hSLImpl ((hSLImpl p K n η S x).2.2.2.2.2.2.1 _ _ _ _ (hc k) (wittVectorSucc hSLImpl x hθ k))
    (by push_cast; gcongr)

omit [CharP K p] in
theorem wittVectorTeichmuller_8 {x : η → WittVector p S} {c : ℝ} {a : WittVector p S}
    (h : OfEquivEquivCondition p K n x c a) : OfEquivEquivCondition p K n x c (WittVector.teichmuller p (a.coeff 0)) := fun j hj => by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simpa using h 0 hj
  · rw [WittVector.teichmuller_coeff_pos p _ j hj0]; exact Submodule.zero_mem _

end genInProof


section idealInProof_16
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S]

omit [Fact p.Prime] in
theorem depEqSupport (F : Pt p ι S) (m : ProjectiveVarietiesCondition dep) (c : K) :
    ev K dep F (MvPolynomial.monomial m c) = c • ∏ v ∈ m.support, (F v.1.1).coeff v.1.2 ^ m v := by
  rw [ev, MvPolynomial.aeval_monomial, Algebra.smul_def, Finsupp.prod]

omit [Fact p.Prime] in
theorem supportIdentity_6 (ω : ι → ℝ) (m : ProjectiveVarietiesCondition dep) :
    asIdealEqP p ω m = ∑ v ∈ m.support, (m v : ℝ) * (ω v.1.1 * natDegreeBound p v) := by
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

end idealInProof_16

section clear
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

theorem elimMemAdd (hSLImpl : PrimeCharPCondition_2) (hCIImpl : PrimeCharPCondition_41) {ι η ζ S : Type} [CommRing S] [Algebra K S] (hn : 0 < n)
    (x : ι → WittVector p S) (v u : S) (hvu : v * u = 1) (hvImpl : OfEquivEquivCondition p K n x 1 (WittVector.teichmuller p v))
    (Y : η → WittVector p S) (hY : ∀ j, OfEquivEquivCondition p K n x 1 (Y j)) (Z : ζ → WittVector p S) (c : ℕ)
    (hZImpl : ∀ i, OfEquivEquivCondition p K n (fun o : Option ι => o.elim (WittVector.teichmuller p u) x) c (Z i))
    (R : idealMvPowerSeries K fun _ : η ⊕ ζ => n) (k infinitePlaceInProof : ℕ) (hk : R ∈ submoduleDep p _ K 1 k) (hκ : R ∈ submoduleDep p _ K (Sum.elim 0 1) infinitePlaceInProof) :
    v ^ (c * infinitePlaceInProof * p ^ (n - 1)) * ev K _ (Sum.elim Y Z) R ∈ submoduleInProof_17 p K n x (k + 2 * (c * infinitePlaceInProof) : ℕ) := by
  classical
  rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [depEqSupport, mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  rw [← Finset.prod_filter_mul_prod_filter_not m.support (fun w => w.1.1.isLeft)]
  have hL : ∏ w ∈ m.support with w.1.1.isLeft, (Sum.elim Y Z w.1.1).coeff w.1.2 ^ m w ∈
      submoduleInProof_17 p K n x (∑ w ∈ m.support with w.1.1.isLeft, (m w : ℝ) * natDegreeBound p w) := by
    refine prodMemDep_2 hSLImpl _ _ _ fun w hw => ?_
    rcases w with ⟨⟨j | i, l⟩, hl⟩
    · exact comapLinearMap hSLImpl (by simpa [natDegreeBound] using hY j l hl) _
    · cases (Finset.mem_filter.1 hw).2
  have hR : ∏ w ∈ m.support with ¬ w.1.1.isLeft, (Sum.elim Y Z w.1.1).coeff w.1.2 ^ m w ∈
      submoduleInProof_17 p K n (fun o : Option ι => o.elim (WittVector.teichmuller p u) x)
        (∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * (c * natDegreeBound p w)) := by
    refine prodMemDep_2 hSLImpl _ _ _ fun w hw => ?_
    rcases w with ⟨⟨j | i, l⟩, hl⟩
    · exact ((Finset.mem_filter.1 hw).2 rfl).elim
    · exact comapLinearMap hSLImpl (by simpa [natDegreeBound, mul_div_assoc] using hZImpl i l hl) _
  have hsum := depIffSupport.1 hk m hm
  have hEp_3 := depIffSupport.1 hκ m hm
  rw [supportIdentity_6, ← Finset.sum_filter_add_sum_filter_not m.support (fun w => w.1.1.isLeft)] at hsum
  rw [supportIdentity_6, ← Finset.sum_filter_add_sum_filter_not m.support (fun w => w.1.1.isLeft)] at hEp_3
  have e1 : ∑ w ∈ m.support with w.1.1.isLeft, (m w : ℝ) * (Sum.elim (0 : η → ℝ) 1 w.1.1 * natDegreeBound p w) = 0 :=
    Finset.sum_eq_zero fun w hw => by
      rcases w with ⟨⟨j | i, l⟩, hl⟩
      · simp
      · cases (Finset.mem_filter.1 hw).2
  have e2 : ∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * (Sum.elim (0 : η → ℝ) 1 w.1.1 * natDegreeBound p w) =
      ∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * natDegreeBound p w :=
    Finset.sum_congr rfl fun w hw => by
      rcases w with ⟨⟨j | i, l⟩, hl⟩
      · exact ((Finset.mem_filter.1 hw).2 rfl).elim
      · simp
  simp only [Pi.one_apply, one_mul] at hsum
  rw [e1, e2, zero_add] at hEp_3
  have hnn : 0 ≤ ∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * natDegreeBound p w :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (valuePos_16 w).le
  have hR' := hCIImpl p K n ι S x v u 1 (c * infinitePlaceInProof) hn hvu (by simpa using hvImpl) _ (sMemSubmodule hSLImpl hR (by
    simp only [mul_left_comm _ (c : ℝ), ← Finset.mul_sum]; push_cast; gcongr))
  have hmul := (hSLImpl p K n ι S x).2.2.1 _ _ _ _ hL hR'
  refine sMemSubmodule hSLImpl (by rw [mul_left_comm]; exact hmul) ?_
  push_cast; linarith

end clear

section trace
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {Ω : Type} [Field Ω] [Algebra K Ω]
  {η' J A : Type} [Fintype J] [Fintype A] [DecidableEq J]

def finsuppMembership (r : η' → WittVector p Ω) (t : J → A → Ω) : η' ⊕ J → WittVector p (A → Ω) :=
  Sum.elim (fun l => WittVector.map (Pi.constRingHom A Ω) (r l)) fun j => WittVector.teichmuller p (t j)

theorem inrIdentity_5 (hn : 0 < n) {ι : Type} (w : elimInr fun _ : ι => n) : natDegreeBound p w = (p : ℝ) ^ w.1.2 / (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [natDegreeBound, Nat.add_sub_cancel, pow_succ]
  field_simp

theorem traceMembership (hSLImpl : PrimeCharPCondition_2) (hTB : SubmoduleMonotoneCondition) [CharP K p] (hn : 0 < n) (r : η' → WittVector p Ω)
    (t : J → A → Ω) (e : A → Ω) (j₀ : J) (ht : ∀ a, t j₀ a = 1)
    (hchar : ∀ j k, (∏ a, (X - C (e a * t j a))).coeff k ∈ submoduleInProof_17 p K n r (1 / (p : ℝ) ^ (n - 1)))
    (htrImpl : ∀ μ : J → ℕ, (∀ j, μ j < Fintype.card A) →
      ∑ a, ∏ j, (e a * t j a) ^ μ j ∈ submoduleInProof_17 p K n r (1 / (p : ℝ) ^ (n - 1)))
    (Q : idealMvPowerSeries K fun _ : η' ⊕ J => n) (D : ℕ) (hQ : Q ∈ submoduleDep p _ K 1 D) :
    ∑ a, e a ^ (p ^ (n - 1) * D) * ev K _ (finsuppMembership r t) Q a ∈ submoduleInProof_17 p K n r (2 * D + 1 : ℕ) := by
  classical
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hι : (1 : ℝ) ≤ (p : ℝ) ^ (n - 1) := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hAlgebraMapNeRoot : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by linarith
  set N := p ^ (n - 1) * D with hN
  let FInProof : ℕ → Submodule K Ω := fun d => submoduleInProof_17 p K n r (d / (p : ℝ) ^ (n - 1))
  have hMatrixBound_2 : Monotone FInProof := fun a b h => (hSLImpl p K n η' Ω r).1 (by gcongr)
  have hB1 : (1 : Ω) ∈ FInProof 0 := by simpa [FInProof] using (hSLImpl p K n η' Ω r).2.1
  have hAddEqSubmodule_2 : ∀ a b, FInProof a * FInProof b ≤ FInProof (a + b) := fun a b => Submodule.mul_le.2 fun y hy z hz => by
    simpa [FInProof, add_div] using (hSLImpl p K n η' Ω r).2.2.1 _ _ y z hy hz
  rw [Q.as_sum, map_sum]
  simp_rw [Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hdegImpl := depIffSupport.1 hQ m hm
  simp_rw [depEqSupport, Pi.smul_apply, Finset.prod_apply, Pi.pow_apply, mul_smul_comm, ← Finset.smul_sum]
  refine Submodule.smul_mem _ _ ?_
  by_cases hz : ∃ w ∈ m.support, w.1.1.isRight ∧ w.1.2 ≠ 0
  · obtain ⟨⟨⟨l | j, lv⟩, hl⟩, hw, h1, h2⟩ := hz
    · cases h1
    have h0 : ∀ a, ((finsuppMembership r t (Sum.inr j)).coeff lv a) ^ m ⟨(Sum.inr j, lv), hl⟩ = 0 := fun a => by
      simp [finsuppMembership, WittVector.teichmuller_coeff_pos p _ lv (Nat.pos_of_ne_zero h2),
        zero_pow (Finsupp.mem_support_iff.1 hw)]
    rw [Finset.sum_eq_zero fun a _ => by rw [Finset.prod_eq_zero hw (h0 a), mul_zero]]
    exact Submodule.zero_mem _
  push Not at hz
  set linearMapFstAdd := m.support.filter fun w => w.1.1.isLeft
  set matrixInProof_54 := m.support.filter fun w => ¬ w.1.1.isLeft
  let g : (elimInr fun _ : η' ⊕ J => n) → J := fun w => w.1.1.elim (fun _ => j₀) id
  let μ₀ : J → ℕ := fun j => ∑ w ∈ matrixInProof_54 with g w = j, m w
  let cardFactorial : ℕ := ∑ w ∈ linearMapFstAdd, m w * p ^ w.1.2
  let B : Ω := ∏ w ∈ linearMapFstAdd, (w.1.1.elim (fun l => (r l).coeff w.1.2) fun _ => 0) ^ m w
  have hμ₀ : ∑ j, μ₀ j = ∑ w ∈ matrixInProof_54, m w := Finset.sum_fiberwise matrixInProof_54 g _
  have coeffInProof_54 : ((cardFactorial + ∑ j, μ₀ j : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ D := by
    refine le_trans (le_of_eq ?_) hdegImpl
    rw [supportIdentity_6, ← Finset.sum_filter_add_sum_filter_not m.support (fun w => w.1.1.isLeft), hμ₀]
    simp only [cardFactorial, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, add_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [Pi.one_apply, one_mul, inrIdentity_5 hn]; ring
    · refine Finset.sum_congr rfl fun w hw => ?_
      rw [Pi.one_apply, one_mul, inrIdentity_5 hn]
      rcases w with ⟨⟨l | j, lv⟩, hl⟩
      · exact ((Finset.mem_filter.1 hw).2 rfl).elim
      · rw [hz _ (Finset.mem_filter.1 hw).1 rfl]; simp [div_eq_mul_inv]
  have hkN : cardFactorial + ∑ j, μ₀ j ≤ N := by
    have := (div_le_iff₀ hAlgebraMapNeRoot).1 coeffInProof_54
    rw [hN]; exact_mod_cast (by linarith : ((cardFactorial + ∑ j, μ₀ j : ℕ) : ℝ) ≤ (p : ℝ) ^ (n - 1) * D)
  let μ : J → ℕ := fun j => μ₀ j + if j = j₀ then N - ∑ j, μ₀ j else 0
  have hμ : ∑ j, μ j = N := by
    simp only [μ, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    omega
  have hB : B ∈ FInProof cardFactorial := by
    have := prodMemDep_2 (K := K) (n := n) hSLImpl (x := r) linearMapFstAdd
      (fun w => (w.1.1.elim (fun l => (r l).coeff w.1.2) fun _ => 0) ^ m w) (fun w => (m w : ℝ) * natDegreeBound p w) fun w hw => by
      rcases w with ⟨⟨l | j, lv⟩, hl⟩
      · have h := (hSLImpl p K n η' Ω r).2.2.2.1 l lv hl
        rw [one_mul] at h
        exact comapLinearMap hSLImpl h _
      · cases (Finset.mem_filter.1 hw).2
    refine sMemSubmodule hSLImpl this (le_of_eq ?_)
    simp only [cardFactorial, inrIdentity_5 hn]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun w _ => by ring
  have key := hTB K Ω FInProof J A (fun j a => e a * t j a) hMatrixBound_2 hB1 hAddEqSubmodule_2
    (fun j k => by simpa [FInProof] using hchar j k) (fun μ hμ => by simpa [FInProof] using htrImpl μ hμ) B cardFactorial μ hB
  rw [hμ] at key
  have hsum : ∑ a, e a ^ N * ∏ w ∈ m.support, (finsuppMembership r t w.1.1).coeff w.1.2 a ^ m w =
      ∑ a, B * ∏ j, (e a * t j a) ^ μ j := Finset.sum_congr rfl fun a _ => by
    rw [← Finset.prod_filter_mul_prod_filter_not m.support (fun w => w.1.1.isLeft)]
    have hL : ∏ w ∈ linearMapFstAdd, ((finsuppMembership r t w.1.1).coeff w.1.2 a) ^ m w = B :=
      Finset.prod_congr rfl fun w hw => by
        rcases w with ⟨⟨l | j, lv⟩, hl⟩
        · simp [finsuppMembership, WittVector.map_coeff]
        · cases (Finset.mem_filter.1 hw).2
    have hR : ∏ w ∈ matrixInProof_54, ((finsuppMembership r t w.1.1).coeff w.1.2 a) ^ m w = ∏ j, t j a ^ μ₀ j := by
      rw [← Finset.prod_fiberwise matrixInProof_54 g]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun w hw => ?_
      obtain ⟨hw1, hw2Impl⟩ := Finset.mem_filter.1 hw
      rcases w with ⟨⟨l | j', lv⟩, hl⟩
      · exact ((Finset.mem_filter.1 hw1).2 rfl).elim
      · obtain rfl : lv = 0 := hz _ (Finset.mem_filter.1 hw1).1 rfl
        obtain rfl : j' = j := hw2Impl
        simp [finsuppMembership]
    rw [hL, hR]
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hμ]
    rw [mul_left_comm]
    congr 2
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = j₀
    · subst hj; simp [ht]
    · simp [μ, hj]
  rw [hsum]
  refine sMemSubmodule hSLImpl key ?_
  rw [div_le_iff₀ hAlgebraMapNeRoot]
  have h1 : ((cardFactorial : ℕ) : ℝ) ≤ N := by exact_mod_cast le_trans (Nat.le_add_right _ _) hkN
  have h2 : (N : ℝ) = (p : ℝ) ^ (n - 1) * D := by rw [hN]; push_cast; ring
  push_cast
  nlinarith

end trace

section clusterInProof
variable {p : ℕ} [Fact p.Prime] {Ω A : Type} [CommRing Ω]

def wittVector_11 (w : A → WittVector p Ω) : WittVector p (A → Ω) := WittVector.mk p fun j a => (w a).coeff j

def proj (a : A) : WittVector p (A → Ω) →+* WittVector p Ω := WittVector.map (Pi.evalRingHom (fun _ : A => Ω) a)

theorem projIdentity_12 (w : A → WittVector p Ω) (a : A) : proj a (wittVector_11 w) = w a := by
  ext j; simp [proj, wittVector_11, WittVector.map_coeff]

theorem projInProof_4 (a : A) : (proj (p := p) a).comp (WittVector.map (Pi.constRingHom A Ω)) = RingHom.id _ :=
  RingHom.ext fun w => by ext j; simp [proj, WittVector.map_coeff]

theorem projEqWittVector (a : A) (f : A → Ω) : proj a (WittVector.teichmuller p f) = WittVector.teichmuller p (f a) :=
  WittVector.map_teichmuller _ _ _

theorem coeffEqProj (w : WittVector p (A → Ω)) (j : ℕ) (a : A) : w.coeff j a = (proj a w).coeff j := by
  simp [proj, WittVector.map_coeff]

theorem wIdentity_3 {w w' : WittVector p (A → Ω)} (h : ∀ a, proj a w = proj a w') : w = w' :=
  WittVector.ext fun j => funext fun a => by rw [coeffEqProj, coeffEqProj, h]

theorem projEqEval (a : A) (P : (WittVector p Ω)[X]) (w : WittVector p (A → Ω)) :
    proj a ((P.map (WittVector.map (Pi.constRingHom A Ω))).eval w) = P.eval (proj a w) := by
  rw [← eval_map_apply, Polynomial.map_map, projInProof_4, Polynomial.map_id]

theorem depIdentity_2 {K : Type} [Field K] [Algebra K Ω] {ι : Type} {dep : ι → ℕ} (F : Pt p ι (A → Ω)) (Q : idealMvPowerSeries K dep)
    (a : A) : ev K dep F Q a = ev K dep (fun l => proj a (F l)) Q := by
  have : (Pi.evalAlgHom K (fun _ : A => Ω) a).comp (ev K dep F) = ev K dep (fun l => proj a (F l)) :=
    MvPolynomial.algHom_ext fun v => by simp [ev, coeffEqProj]
  exact DFunLike.congr_fun this Q

end clusterInProof

theorem coeffIdentity_4 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (w : WittVector p R) (m : ℕ) :
    (w ^ m).coeff 0 = w.coeff 0 ^ m := map_pow WittVector.constantCoeff w m

theorem coeffMemPow_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
    (hn : 0 < n) {x : η → WittVector p S} {w : WittVector p S} (h : OfEquivEquivCondition p K n x 1 w) :
    w.coeff 0 ∈ submoduleInProof_17 p K n x (1 / (p : ℝ) ^ (n - 1)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have := h 0 hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : (1 : ℝ) * p ^ (0 + 1) / p ^ (m + 1) = 1 / p ^ (m + 1 - 1) := by
    rw [Nat.add_sub_cancel, pow_succ]; field_simp; ring
  rw [e] at this; exact this

theorem powEqOne_16 {p : ℕ} [Fact p.Prime] (n : ℕ) : ((p ^ (n - 1) : ℕ) : ℝ) * (1 / (p : ℝ) ^ (n - 1)) = 1 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  push_cast; field_simp

theorem univLeCard_4 {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (θ a : ι → R) :
    (∑ σ, C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (θ σ'))).natDegree ≤ Fintype.card ι :=
  natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_C_mul_le _ _).trans <| (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun _ _ => natDegree_X_sub_C_le _).trans <| by
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      exact (Finset.card_erase_le).trans (Finset.card_univ (α := ι)).le

theorem natDegreeLeCard_2 {R ι : Type} [CommRing R] [Fintype ι] (θ : ι → R) :
    (∏ σ, (X - C (θ σ))).natDegree ≤ Fintype.card ι :=
  (natDegree_prod_le _ _).trans <| (Finset.sum_le_sum fun _ _ => natDegree_X_sub_C_le _).trans <| by simp

end Arithmetic.WittVectorMethod.Loc.ArithmeticCondition_263

namespace Arithmetic.WittVectorMethod.Loc
open Polynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V.UniformlyEncardCondition Arithmetic.WittVectorMethod.Loc.ArithmeticCondition_263

theorem charPCharPOfInjectiveAlge : ArithmeticCondition_263 := by
  intro hSLImpl hIdealEqSubmonoid hCIImpl epInProof_4 hTB δ n
  obtain ⟨c₁, hc₁⟩ := hIdealEqSubmonoid δ 2 n
  obtain ⟨c₂, hc₂⟩ := hIdealEqSubmonoid 1 (3 + δ * c₁) n
  refine ⟨c₂ + 1, ?_⟩
  intro p _ K Ω _ _ _ _ infinitePlaceInProof k η ζ A η' E _ _ _ _ _ _ T r c₀ R hn hE epInProof_3 hvp idealSpan_48 aevalCoeff_5 hTrdegEqBy_2 hc₀
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set q := p ^ (n - 1) with hq
  set coeffInProof_68 := T.vp.coeff 0 with hCoeffDistinct_4
  set k₂ := k2Impl (c₂ + 1) infinitePlaceInProof k with hk₂
  let st : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → WittVector p Ω := fun j a =>
    j.elim ![1, T.vp, T.aLePow a] (Sum.elim (T.y · a) fun v => ![T.polynomialMvPolynomial v.2 (T.s v.2 a), T.ia v.2 a, T.ib v.2 a] v.1)
  let t : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → Ω := fun j a => (st j a).coeff 0
  let x := finsuppMembership r t
  let u : A → Ω := fun _ => coeffInProof_68⁻¹
  let x' : Option (η' ⊕ (Fin 3 ⊕ η ⊕ Fin 3 × ζ)) → WittVector p (A → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u) x
  have hx : ∀ l, OfEquivEquivCondition p K n x 1 (x l) := (hSLImpl p K n _ _ x).2.2.2.1
  have hx' : ∀ o, OfEquivEquivCondition p K n x' 1 (x' o) := (hSLImpl p K n _ _ x').2.2.2.1
  have hmul' : ∀ (c c' : ℕ) a b, OfEquivEquivCondition p K n x' c a → OfEquivEquivCondition p K n x' c' b →
      OfEquivEquivCondition p K n x' (c + c' : ℕ) (a * b) := (hSLImpl p K n _ _ x').2.2.2.2.2.2.1
  have hconst : ∀ l, OfEquivEquivCondition p K n x' (1 : ℕ) (WittVector.map (Pi.constRingHom A Ω) (r l)) := fun l => by
    rw [Nat.cast_one]; exact hx' (some (.inl l))
  have hWittVectorIdentity_3 : ∀ j, OfEquivEquivCondition p K n x' (1 : ℕ) (WittVector.teichmuller p (t j)) := fun j => by
    rw [Nat.cast_one]; exact hx' (some (.inr j))
  have hu : OfEquivEquivCondition p K n x' (1 : ℕ) (WittVector.teichmuller p u) := by rw [Nat.cast_one]; exact hx' none
  have hinv : ∀ j, OfEquivEquivCondition p K n x' (2 : ℕ) (WittVector.teichmuller p fun a => t j a * coeffInProof_68⁻¹) := fun j => by
    have := hmul' 1 1 _ _ (hWittVectorIdentity_3 j) hu
    rw [← map_mul] at this
    exact this
  let Θ : ζ → WittVector p (A → Ω) := fun i => wittVector_11 fun a => T.polynomialMvPolynomial i (T.s i a)
  have hProjEqProjIdentity : ∀ i a, proj a (Θ i) = T.polynomialMvPolynomial i (T.s i a) := fun i a => projIdentity_12 _ a
  have hderImpl : ∀ i τ, (derivative (∏ σ, (X - C (T.polynomialMvPolynomial i σ)))).eval (T.polynomialMvPolynomial i τ) = T.g' i τ := fun i τ => by
    have := epInProof_4 _ _ (T.polynomialMvPolynomial i) 1 τ
    simp only [Pi.one_apply, map_one, one_mul] at this
    rw [derivative_prod_finset, MatrixInProof.g', ← this]
    simp
  have hΘ : ∀ i, OfEquivEquivCondition p K n x' c₁ (Θ i) := fun i => by
    refine hc₁ p K _ (A → Ω) x' ((∏ σ, (X - C (T.polynomialMvPolynomial i σ))).map (WittVector.map (Pi.constRingHom A Ω))) (Θ i)
      (fun a => t (.inr (.inr (1, i))) a * coeffInProof_68⁻¹) ?_ ?_ ?_ ?_ ?_ ?_
    · exact natDegree_map_le.trans ((natDegreeLeCard_2 _).trans (hE i))
    · intro m
      obtain ⟨l, hl⟩ := idealSpan_48 (Or.inr (Or.inl ⟨i, m, Or.inl rfl⟩))
      rw [coeff_map, ← hl]
      exact gcongrInProof hSLImpl (hconst l) (by norm_num)
    · refine wIdentity_3 fun a => ?_
      rw [projEqEval, map_zero, hProjEqProjIdentity, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (T.s i a)) (by simp)
    · funext a
      have h := congrArg (fun w => w.coeff 0) (epInProof_3.1 i a).1
      simp only [WittVector.mul_coeff_zero] at h
      rw [Pi.mul_apply, Pi.one_apply, coeffEqProj, derivative_map, projEqEval, hProjEqProjIdentity, hderImpl]
      show (T.ia i a).coeff 0 * coeffInProof_68⁻¹ * (T.g' i (T.s i a)).coeff 0 = 1
      rw [mul_right_comm, h, mul_inv_cancel₀ hvp]
    · exact gcongrInProof hSLImpl (hWittVectorIdentity_3 (.inr (.inr (0, i)))) (by norm_num)
    · exact hinv _
  let wittVector_123 : ∀ i, (E i → WittVector p Ω) → (WittVector p (A → Ω))[X] :=
    fun i b => (T.zeroLocusNeEval i b).map (WittVector.map (Pi.constRingHom A Ω))
  let L' : ζ → WittVector p (A → Ω) := fun i => (wittVector_123 i (T.ep' i)).eval (Θ i)
  let L : ζ → WittVector p (A → Ω) := fun i => (wittVector_123 i (T.ep' i * T.z i)).eval (Θ i)
  let Z : ζ → WittVector p (A → Ω) := fun i => wittVector_11 fun a => T.z i (T.s i a)
  have realInProof_45 : ∀ i a, proj a (Z i) = T.z i (T.s i a) := fun i a => projIdentity_12 _ a
  have hProjEqEp : ∀ i a, proj a (L' i) = T.ep' i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [projEqEval, hProjEqProjIdentity]; exact epInProof_4 _ _ (T.polynomialMvPolynomial i) (T.ep' i) (T.s i a)
  have hpL : ∀ i a, proj a (L i) = T.ep' i (T.s i a) * T.z i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [projEqEval, hProjEqProjIdentity]; exact epInProof_4 _ _ (T.polynomialMvPolynomial i) (T.ep' i * T.z i) (T.s i a)
  have hL' : ∀ i, OfEquivEquivCondition p K n x' (1 + δ * c₁ : ℕ) (L' i) := fun i =>
    evalInProof_3 hSLImpl x' _ (natDegree_map_le.trans ((univLeCard_4 _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := idealSpan_48 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inl rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have hL : ∀ i, OfEquivEquivCondition p K n x' (1 + δ * c₁ : ℕ) (L i) := fun i =>
    evalInProof_3 hSLImpl x' _ (natDegree_map_le.trans ((univLeCard_4 _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := idealSpan_48 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inr rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have hZImpl : ∀ i, OfEquivEquivCondition p K n x' c₂ (Z i) := fun i => by
    have hb : ∀ a, (T.ib i a).coeff 0 * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = coeffInProof_68 := by
      intro a
      have h := congrArg (fun w => w.coeff 0) (epInProof_3.1 i a).2
      simpa only [WittVector.mul_coeff_zero] using h
    refine hc₂ p K _ (A → Ω) x' (C (L' i) * X + C (-L i)) (Z i)
      (fun a => t (.inr (.inr (2, i))) a * coeffInProof_68⁻¹) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      split_ifs with h1 h0
      · omega
      · rw [add_zero]; exact gcongrInProof hSLImpl (hL' i) (by push_cast; linarith)
      · rw [zero_add]
        exact gcongrInProof hSLImpl (((hSLImpl p K n _ _ x').2.2.2.2.2.1 _ _ _ (hL i) (hL i)).2) (by push_cast; linarith)
      · rw [add_zero]; exact gcongrInProof hSLImpl (wittVector_12 hSLImpl x' 0) (by push_cast; positivity)
    · refine wIdentity_3 fun a => ?_
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_neg, map_add, map_mul, map_neg, map_zero, hProjEqEp, hpL, realInProof_45]
      ring
    · funext a
      simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [Pi.mul_apply, Pi.one_apply, coeffEqProj, hProjEqEp, WittVector.mul_coeff_zero]
      show (T.ib i a).coeff 0 * coeffInProof_68⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = 1
      rw [mul_right_comm, hb, mul_inv_cancel₀ hvp]
    · have he : (Z i).coeff 0 = (fun a => t (.inr (.inr (2, i))) a * coeffInProof_68⁻¹) * (L i).coeff 0 := by
        funext a
        rw [Pi.mul_apply, coeffEqProj (L i), hpL, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero]
        show (T.z i (T.s i a)).coeff 0 = (T.ib i a).coeff 0 * coeffInProof_68⁻¹ *
          ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)
        rw [show (T.ib i a).coeff 0 * coeffInProof_68⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 *
          (T.g' i (T.s i a)).coeff 0) = (T.z i (T.s i a)).coeff 0 * ((T.ib i a).coeff 0 *
          ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)) * coeffInProof_68⁻¹ by ring, hb, mul_assoc,
          mul_inv_cancel₀ hvp, mul_one]
      rw [he, map_mul]
      exact gcongrInProof hSLImpl (hmul' _ _ _ _ (hinv _) (wittVectorTeichmuller_8 (hL i))) (by push_cast; linarith)
    · exact gcongrInProof hSLImpl (hinv _) (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (δ * c₁)])
  let Y : η → WittVector p (A → Ω) := fun j => x (.inr (.inr (.inl j)))
  have hvImpl : OfEquivEquivCondition p K n x 1 (WittVector.teichmuller p fun _ : A => coeffInProof_68) := hx (.inr (.inl 1))
  have hclear := elimMemAdd hSLImpl hCIImpl hn x (fun _ => coeffInProof_68) u (funext fun _ => mul_inv_cancel₀ hvp) hvImpl Y (fun j => hx _)
    Z c₂ hZImpl R k infinitePlaceInProof aevalCoeff_5 hTrdegEqBy_2
  have hLogBound_46 := comapLinearMap hSLImpl (coeffMemPow_2 hn (hx (.inr (.inl 2)))) q
  have hvv := comapLinearMap hSLImpl (coeffMemPow_2 hn hvImpl) (infinitePlaceInProof * q)
  rw [powEqOne_16] at hLogBound_46
  rw [Nat.cast_mul, mul_assoc, powEqOne_16, mul_one] at hvv
  have hW := (hSLImpl p K n _ _ x).2.2.1 _ _ _ _ ((hSLImpl p K n _ _ x).2.2.1 _ _ _ _ hLogBound_46 hvv) hclear
  obtain ⟨RingExpCharExpCharTheory, hQW, hWeq⟩ := Submodule.mem_map.1 (sMemSubmodule hSLImpl hW (show _ ≤ ((k₂ : ℕ) : ℝ) by
    simp only [hk₂, k2Impl]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) infinitePlaceInProof,
      Nat.cast_nonneg (α := ℝ) c₂, Nat.cast_nonneg (α := ℝ) (c₂ * infinitePlaceInProof)]))
  have hWa : ∀ a, ev K _ x RingExpCharExpCharTheory a = (T.aLePow a).coeff 0 ^ q * coeffInProof_68 ^ (infinitePlaceInProof * q) * (coeffInProof_68 ^ (c₂ * infinitePlaceInProof * q) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) := by
    intro a
    have h := congrFun hWeq a
    rw [AlgHom.toLinearMap_apply] at h
    rw [h, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, depIdentity_2]
    congr 3
    refine congrArg _ (funext fun l => ?_)
    rcases l with j | i
    · simp [Y, x, finsuppMembership, projEqWittVector, t, st]
    · exact realInProof_45 i a
  have htrace := traceMembership hSLImpl hTB hn r t (fun a => (T.epImpl a).coeff 0) (.inl 0)
    (fun a => WittVector.one_coeff_zero p Ω) (fun j m => by
      obtain ⟨l, hl⟩ := idealSpan_48 (Or.inr (Or.inr (Or.inl ⟨j, m, rfl⟩)))
      have hmapImpl : (∏ a, (X - C (T.matrixInProof_43 j a))).map WittVector.constantCoeff =
          ∏ a, (X - C ((T.epImpl a).coeff 0 * t j a)) := by
        rw [Polynomial.map_prod]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [Polynomial.map_sub, map_X, map_C]
        exact congrArg (fun c => X - C c) (WittVector.mul_coeff_zero _ _)
      rw [← hmapImpl, coeff_map, ← hl]
      exact coeffMemPow_2 hn ((hSLImpl p K n _ _ r).2.2.2.1 l)) (fun μ hμ => by
      obtain ⟨l, hl⟩ := idealSpan_48 (Or.inr (Or.inr (Or.inr ⟨μ, hμ, rfl⟩)))
      have h : ∑ a, ∏ j, ((T.epImpl a).coeff 0 * t j a) ^ μ j =
          WittVector.constantCoeff (∑ a, ∏ j, T.matrixInProof_43 j a ^ μ j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_pow]
        exact congrArg (· ^ μ j) (WittVector.mul_coeff_zero _ _).symm
      rw [h, ← hl]
      exact coeffMemPow_2 hn ((hSLImpl p K n _ _ r).2.2.2.1 l)) RingExpCharExpCharTheory k₂ hQW
  obtain ⟨l₀, hl₀⟩ := idealSpan_48 (Or.inl rfl)
  have hValuationLeOne := comapLinearMap hSLImpl (coeffMemPow_2 hn ((hSLImpl p K n _ _ r).2.2.2.1 l₀)) q
  rw [powEqOne_16, hl₀] at hValuationLeOne
  refine ⟨T.normedFieldEqNorm.coeff 0 ^ q * ∑ a, (T.epImpl a).coeff 0 ^ (q * k₂) * ev K _ x RingExpCharExpCharTheory a,
    sMemSubmodule hSLImpl ((hSLImpl p K n _ _ r).2.2.1 _ _ _ _ hValuationLeOne htrace) (by push_cast; linarith), ?_⟩
  have hbe : ∀ a, (T.be a).coeff 0 = (T.aLePow a).coeff 0 * T.β.coeff 0 * coeffInProof_68 ^ ((c₂ + 1) * infinitePlaceInProof + 1) := fun a => by
    rw [← (epInProof_3.2.1 a), WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, coeffIdentity_4]
  have hCoeffIdentity_32 : coeffInProof_68 = T.normedFieldEqNorm.coeff 0 * ∑ a, (T.epImpl a).coeff 0 ^ k₂ := by
    have h := congrArg WittVector.constantCoeff epInProof_3.2.2
    simp only [map_mul, map_sum, map_pow] at h
    exact h.symm
  have key : ∀ a, c₀ = T.β.coeff 0 ^ q * coeffInProof_68 ^ q * ev K _ x RingExpCharExpCharTheory a := fun a => by
    rw [hWa a, hc₀ a, hbe a]
    ring
  have isIntegralInProof_184 : (∑ a, (T.epImpl a).coeff 0 ^ k₂) ^ q = ∑ a, (T.epImpl a).coeff 0 ^ (q * k₂) := by
    rw [hq, sum_pow_char_pow]
    exact Finset.sum_congr rfl fun a _ => by rw [← pow_mul, mul_comm]
  apply mul_right_cancel₀ (pow_ne_zero q hvp)
  rw [show c₀ * coeffInProof_68 ^ q = c₀ * (T.normedFieldEqNorm.coeff 0 ^ q * ∑ a, (T.epImpl a).coeff 0 ^ (q * k₂)) by
    rw [hCoeffIdentity_32, mul_pow, isIntegralInProof_184]]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [key a]
  ring

end Arithmetic.WittVectorMethod.Loc

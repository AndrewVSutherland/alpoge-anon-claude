module
public import P.VarietiesOverNumberFields.LogWronskianCovers.Model

@[expose] public section

noncomputable section
namespace Arithmetic.V.PairForm
open AbcStatement MvPolynomial

namespace PairCondition_6

variable (P : Pair)

theorem mulIdentity_567 (b : Fin (P.M + 1)) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ) :
    specIdentity_3 P b (p * p') = specIdentity_3 P b p * specIdentity_3 P b p' := map_mul _ _ _

theorem powIdentity_884 (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) (e : ℕ) :
    specIdentity_3 P b (p ^ e) = specIdentity_3 P b p ^ e := map_pow _ _ _

theorem addIdentity_797 (b : Fin (P.M + 1)) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ) :
    specIdentity_3 P b (p + p') = specIdentity_3 P b p + specIdentity_3 P b p' := map_add _ _ _

theorem specIdentityEqZ (b : Fin (P.M + 1)) (z : ℤ) : specIdentity_3 P b (C z) = z := by
  simp [specIdentity_3]

theorem chartMembership_3 (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : specIdentity_3 P b p ∈ P.chart b := by
  have h : specIdentity_3 P b p = aeval (fun i => P.x i / P.x b) (map (algebraMap ℤ ℚ) p) :=
    (aeval_map_algebraMap ℚ _ p).symm
  rw [h, Pair.chart, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

theorem mvPolynomialEqMul_27 (b : Fin (P.M + 1)) {y : P.K} (hy : y ∈ P.chart b) :
    ∃ E : ℕ, 0 < E ∧ ∃ p : MvPolynomial (Fin (P.M + 1)) ℤ, specIdentity_3 P b p = E * y := by
  let A : Subalgebra ℚ P.K :=
    { carrier := {y | ∃ E : ℕ, 0 < E ∧ ∃ p : MvPolynomial (Fin (P.M + 1)) ℤ, specIdentity_3 P b p = E * y}
      mul_mem' := by
        rintro y z ⟨E, hE, p, hp⟩ ⟨F, hF, p', hp'⟩
        refine ⟨E * F, Nat.mul_pos hE hF, p * p', ?_⟩
        rw [mulIdentity_567, hp, hp']
        push_cast
        ring
      add_mem' := by
        rintro y z ⟨E, hE, p, hp⟩ ⟨F, hF, p', hp'⟩
        refine ⟨E * F, Nat.mul_pos hE hF, C (F : ℤ) * p + C (E : ℤ) * p', ?_⟩
        rw [addIdentity_797, mulIdentity_567, mulIdentity_567, specIdentityEqZ, specIdentityEqZ, hp, hp']
        push_cast
        ring
      algebraMap_mem' := fun r => by
        refine ⟨r.den, r.den_pos, C r.num, ?_⟩
        have hd : (r.den : P.K) ≠ 0 := by exact_mod_cast r.den_nz
        rw [specIdentityEqZ, eq_ratCast, Rat.cast_def, mul_div_cancel₀ _ hd] }
  have hle : P.chart b ≤ A := Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    exact ⟨1, one_pos, X i, by simp [specIdentity_3]⟩)
  exact hle hy

theorem mvPolynomialEqMul_19 {ι : Type*} [Fintype ι] (β : ι → Fin (P.M + 1)) (y : ι → P.K)
    (hy : ∀ i, y i ∈ P.chart (β i)) :
    ∃ E : ℕ, 0 < E ∧ ∃ p : ι → MvPolynomial (Fin (P.M + 1)) ℤ, ∀ i, specIdentity_3 P (β i) (p i) = E * y i := by
  classical
  choose E hE p hp using fun i => mvPolynomialEqMul_27 P (β i) (hy i)
  refine ⟨∏ i, E i, Finset.prod_pos fun i _ => hE i,
    fun i => C ((∏ j ∈ Finset.univ.erase i, E j : ℕ) : ℤ) * p i, fun i => ?_⟩
  rw [mulIdentity_567, specIdentityEqZ, hp i, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  push_cast
  ring

theorem isPrimeNeTop_2 (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.chart b)) : P.ChartAsIdealCondition b q 0 :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), by simpa using (P.chart b).zero_mem⟩

theorem sNotMemAsIdeal {ι : Type*} [Fintype ι] (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.chart b))
    (y : ι → P.K) (hy : ∀ i, P.ChartAsIdealCondition b q (y i)) :
    ∃ s : P.chart b, s ∉ q.asIdeal ∧ ∀ i, (s : P.K) * y i ∈ P.chart b := by
  classical
  choose s hs hsy using hy
  refine ⟨∏ i, s i, ?_, fun i => ?_⟩
  · rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨i, -, hi⟩
    exact hs i hi
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Subalgebra.coe_mul, mul_assoc]
    exact (P.chart b).mul_mem (∏ j ∈ Finset.univ.erase i, s j).2 (hsy i)

theorem sumIdentity_738 {A : Type*} [AddCommMonoid A] {T T' : ℕ} (h : T ≤ T') (F : ℕ → A)
    (hF : ∀ a, T ≤ a → F a = 0) : ∑ a : Fin T', F a = ∑ a : Fin T, F a := by
  rw [Fin.sum_univ_eq_sum_range F T', Fin.sum_univ_eq_sum_range F T]
  exact (Finset.sum_subset (Finset.range_mono h) fun a _ ha => hF a (by simpa using ha)).symm

theorem powerSeriesEqMvPolynomial {m k N : ℕ} {f : Fin N → P.K} (hf : ∀ i, P.AevalConditionMatrixDetCondition m k (f i)) (b : Fin (P.M + 1))
    (q : PrimeSpectrum (P.chart b)) :
    ∃ s : P.chart b, s ∉ q.asIdeal ∧ ∃ S : MvPolynomial (Fin (P.M + 1)) ℤ, specIdentity_3 P b S = s ∧
      ∃ (T : ℕ) (C : Fin N → ℕ → MvPolynomial (Fin (P.M + 1)) ℤ) (U : ℕ → Fin m → Fin P.n → P.K),
        (∀ T', T ≤ T' → ∀ i, specIdentity_3 P b S * (f i / P.x b ^ k) =
          ∑ a : Fin T', specIdentity_3 P b (C i a) * ∏ l, P.matrixDet (U a l)) ∧
        ∀ a l i, U a l i ≠ 0 ∧ ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
          specIdentity_3 P b (S * P.g j ^ n) * U a l i = specIdentity_3 P b p ∧
          specIdentity_3 P b (S * P.g j ^ n) * (U a l i)⁻¹ = specIdentity_3 P b p' := by
  classical
  choose t c u hc hu heq using fun i => hf i b q
  have hu' : ∀ i a e i', u i a e i' ≠ 0 ∧ ∀ j, ∃ n : ℕ,
      P.ChartAsIdealCondition b q (specIdentity_3 P b (P.g j) ^ n * u i a e i') ∧
      P.ChartAsIdealCondition b q (specIdentity_3 P b (P.g j) ^ n * (u i a e i')⁻¹) := hu
  choose hNeInProof n hn₁ hn₂ using hu'
  let ι := Σ i, Fin (t i)
  let y : (Fin N × ι) ⊕ ((ι × Fin m × Fin P.n × Fin P.r) ⊕ (ι × Fin m × Fin P.n × Fin P.r)) → P.K :=
    Sum.elim (fun z => if z.2.1 = z.1 then c z.2.1 z.2.2 else 0)
      (Sum.elim (fun z => specIdentity_3 P b (P.g z.2.2.2) ^ n z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2 *
          u z.1.1 z.1.2 z.2.1 z.2.2.1)
        (fun z => specIdentity_3 P b (P.g z.2.2.2) ^ n z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2 *
          (u z.1.1 z.1.2 z.2.1 z.2.2.1)⁻¹))
  have hy : ∀ z, P.ChartAsIdealCondition b q (y z) := by
    rintro (⟨i, x⟩ | ⟨x, l, i', j⟩ | ⟨x, l, i', j⟩)
    · show P.ChartAsIdealCondition b q (if x.1 = i then c x.1 x.2 else 0)
      split_ifs
      exacts [hc x.1 x.2, isPrimeNeTop_2 P b q]
    · exact hn₁ x.1 x.2 l i' j
    · exact hn₂ x.1 x.2 l i' j
  obtain ⟨s₀, hs₀, hHeq_4⟩ := sNotMemAsIdeal P b q y hy
  obtain ⟨E, hE, p, hp⟩ := mvPolynomialEqMul_19 P (fun _ => b)
    (fun o => Option.elim o (s₀ : P.K) fun z => (s₀ : P.K) * y z)
    (by rintro (_ | z); exacts [s₀.2, hHeq_4 z])
  have hS : specIdentity_3 P b (p none) = (E : P.K) * s₀ := hp none
  have hpz : ∀ z, specIdentity_3 P b (p (some z)) = (E : P.K) * (s₀ * y z) := fun z => hp (some z)
  let e := Fintype.equivFin ι
  let subringMvPolynomial_2 : Fin N → ℕ → MvPolynomial (Fin (P.M + 1)) ℤ := fun i a =>
    if h : a < Fintype.card ι then p (some (Sum.inl (i, e.symm ⟨a, h⟩))) else 0
  let mvPolynomialEqDet : ι → Fin m → Fin P.n → P.K := fun x => u x.1 x.2
  let MemToSubringFacToSubringData : ℕ → Fin m → Fin P.n → P.K := fun a =>
    if h : a < Fintype.card ι then mvPolynomialEqDet (e.symm ⟨a, h⟩) else fun _ _ => 1
  refine ⟨⟨_, chartMembership_3 P b (p none)⟩, ?_, p none, rfl, Fintype.card ι, subringMvPolynomial_2, MemToSubringFacToSubringData, ?_, ?_⟩
  · intro hmem
    have heq' : (⟨_, chartMembership_3 P b (p none)⟩ : P.chart b) = (E : P.chart b) * s₀ :=
      Subtype.ext (by show specIdentity_3 P b (p none) = _; rw [hS]; norm_cast)
    rw [heq'] at hmem
    rcases q.isPrime.mem_or_mem hmem with h | h
    · have squarefreeInProof_10 : IsUnit (E : P.chart b) := by
        have h0 : IsUnit (E : ℚ) := (Nat.cast_ne_zero.2 hE.ne').isUnit
        simpa using h0.map (algebraMap ℚ (P.chart b))
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h squarefreeInProof_10)
    · exact hs₀ h
  · intro T' hT' i
    have hzeroImpl : ∀ a, Fintype.card ι ≤ a → specIdentity_3 P b (subringMvPolynomial_2 i a) * ∏ l, P.matrixDet (MemToSubringFacToSubringData a l) = 0 := by
      intro a ha
      simp [subringMvPolynomial_2, not_lt.2 ha, specIdentity_3]
    rw [sumIdentity_738 hT' (fun a => specIdentity_3 P b (subringMvPolynomial_2 i a) * ∏ l, P.matrixDet (MemToSubringFacToSubringData a l)) hzeroImpl]
    calc specIdentity_3 P b (p none) * (f i / P.x b ^ k)
        = (E : P.K) * s₀ * ∑ a, c i a * ∏ l, P.matrixDet (u i a l) := by rw [hS, ← heq i]
      _ = ∑ x : ι, (E : P.K) * s₀ * ((if x.1 = i then c x.1 x.2 else 0) * ∏ l, P.matrixDet (u x.1 x.2 l)) := by
          rw [← Finset.mul_sum, Fintype.sum_sigma, Fintype.sum_eq_single i (fun i' hi' => by simp [hi'])]
          simp
      _ = ∑ a : Fin (Fintype.card ι), specIdentity_3 P b (subringMvPolynomial_2 i a) * ∏ l, P.matrixDet (MemToSubringFacToSubringData a l) := by
          refine Fintype.sum_equiv e _ _ fun x => ?_
          have hlt : ((e x : Fin (Fintype.card ι)) : ℕ) < Fintype.card ι := (e x).2
          have hx : e.symm ⟨(e x : ℕ), hlt⟩ = x := by simp
          have hC : subringMvPolynomial_2 i (e x) = p (some (Sum.inl (i, x))) := by simp only [subringMvPolynomial_2, dif_pos hlt, hx]
          have hU : MemToSubringFacToSubringData (e x) = mvPolynomialEqDet x := by simp only [MemToSubringFacToSubringData, dif_pos hlt, hx]
          beta_reduce
          rw [hC, hU, hpz]
          simp only [y, mvPolynomialEqDet, Sum.elim_inl]
          ring
  · intro a l i'
    by_cases h : a < Fintype.card ι
    · have hU : MemToSubringFacToSubringData a = mvPolynomialEqDet (e.symm ⟨a, h⟩) := by simp only [MemToSubringFacToSubringData, dif_pos h]
      rw [hU]
      refine ⟨hNeInProof _ _ l i', fun j => ⟨n (e.symm ⟨a,    h⟩).1 (e.symm ⟨a, h⟩).2 l i' j,
        p (some (Sum.inr (Sum.inl (e.symm ⟨a, h⟩,          l, i', j)))),
        p (some (Sum.inr (Sum.inr (e.symm ⟨a, h⟩,          l, i', j)))), ?_, ?_⟩⟩
      · rw [hpz, mulIdentity_567, powIdentity_884, hS]
        simp only [y, mvPolynomialEqDet, Sum.elim_inr, Sum.elim_inl]
        ring
      · rw [hpz, mulIdentity_567, powIdentity_884, hS]
        simp only [y, mvPolynomialEqDet, Sum.elim_inr]
        ring
    · have hU : MemToSubringFacToSubringData a = fun _ _ => 1 := by simp only [MemToSubringFacToSubringData, dif_neg h]
      rw [hU]
      exact ⟨one_ne_zero, fun j => ⟨0, p none   * P.g j ^ 0, p none * P.g j ^ 0, mul_one _,
        by rw [inv_one, mul_one]⟩⟩

end PairCondition_6

open PairCondition_6 in
theorem hunitPrimeSpectrum : PairCondition_6 := by
  classical
  intro P m k N f hf
  choose s hs S hS T C U hexpImpl hunit using fun b q => powerSeriesEqMvPolynomial P hf b q
  have honeImpl : ∀ b, ∃ c : PrimeSpectrum (P.chart b) →₀ P.chart b, (c.sum fun q a => a • s b q) = 1 := by
    intro b
    have htop : Ideal.span (Set.range (s b)) = ⊤ := by
      by_contra hNeInProof
      obtain ⟨M', hM, hle⟩ := Ideal.exists_le_maximal _ hNeInProof
      exact hs b ⟨M', hM.isPrime⟩ (hle (Ideal.subset_span (Set.mem_range_self _)))
    have h1 : (1 : P.chart b) ∈ Ideal.span (Set.range (s b)) := htop ▸ Submodule.mem_top
    exact Finsupp.mem_span_range_iff_exists_finsupp.1 h1
  choose c hc using honeImpl
  let ι := Σ b, (c b).support
  obtain ⟨E, hE, R, hR⟩ := mvPolynomialEqMul_19 P (fun x : ι => x.1)
    (fun x => (c x.1 x.2 : P.K)) (fun x => (c x.1 x.2).2)
  let e := Fintype.equivFin ι
  refine ⟨{ measurableSetLeVolume := Fintype.card ι
            algebraMapIff := Finset.univ.sup fun x : ι => T x.1 x.2
            chartImpl := fun t => (e.symm t).1
            s := fun t => S (e.symm t).1 (e.symm t).2
            r := fun t => R (e.symm t)
            den := E
            den_pos := hE
            partition := ?_
            c := fun t i a => C (e.symm t).1 (e.symm t).2 i a
            u := fun t a => U (e.symm t).1 (e.symm t).2 a
            expand := ?_
            unit := ?_ }⟩
  · intro b
    rw [Finset.sum_filter, Fintype.sum_equiv e.symm _
      (fun x : ι => if x.1 = b then specIdentity_3 P b (R x * S x.1 x.2) else 0) (fun _ => rfl),
      Fintype.sum_sigma, Fintype.sum_eq_single b (fun b' hb' => by simp [hb'])]
    simp only [if_true]
    have h1 : ∑ q ∈ (c b).support, (c b q : P.K) * s b q = 1 := by
      have := congrArg (fun z : P.chart b => (z : P.K)) (hc b)
      simpa [Finsupp.sum] using this
    calc ∑ q : (c b).support, specIdentity_3 P b (R ⟨b, q⟩ * S b q)
        = ∑ q : (c b).support, (E : P.K) * ((c b q : P.K) * s b q) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          have hAevalIdentity_18 : specIdentity_3 P b (R ⟨b, q⟩) = E * (c b q : P.K) := hR ⟨b, q⟩
          rw [mulIdentity_567, hAevalIdentity_18, hS]
          ring
      _ = E := by
          rw [← Finset.mul_sum, Finset.sum_coe_sort (c b).support (fun q => (c b q : P.K) * s b q), h1, mul_one]
  · intro t i
    exact hexpImpl _ _ _ (Finset.le_sup (f := fun x : ι => T x.1 x.2) (Finset.mem_univ (e.symm t))) i
  · intro t a l i
    exact hunit _ _ a l i

end Arithmetic.V.PairForm

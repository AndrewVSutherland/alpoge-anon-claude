import P.ArithmeticHyperbolicity.StalksLocalRings.StalkIdeal

namespace Arithmetic.Hyperbolic.Log.StalkMapStalkTheory

theorem idealEqP_3 {R : Type} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] {x p : R} (hp : Prime p) {P : Ideal R}
    (hP : P ∈ (Ideal.span {x}).minimalPrimes) (hpP : p ∈ P) : Ideal.span {p} = P := by
  have hPp : P.IsPrime := hP.isPrime
  have hQ : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  have hle : Ideal.span {p} ≤ P := (Ideal.span_singleton_le_iff_mem _).2 hpP
  have h1 : P.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP
  have h2 : 1 ≤ (Ideal.span {p}).height :=
    Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hp.ne_zero)
  have hfin : (Ideal.span {p}).FiniteHeight := by
    rw [Ideal.finiteHeight_iff]
    exact Or.inr (ne_top_of_le_ne_top ENat.one_ne_top ((Ideal.height_mono hle).trans h1))
  exact Ideal.eq_of_le_of_height_le (I := Ideal.span {p}) (J := P) hle (h1.trans h2)

theorem prodIdentity_163 {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {n : ℕ} (z : Fin n → R) (hp : ∀ i, Prime (z i)) (S : Finset (Fin n)) {h : R}
    (hradImpl : (Ideal.span {h}).radical = Ideal.span {∏ i ∈ S, z i}) (x : R) (hx0 : x ≠ 0)
    (hxh : x ∣ h) : ∃ (u : Rˣ) (a : Fin n → ℕ), x = u * ∏ i, z i ^ a i := by
  classical
  refine (wellFounded_dvdNotUnit (α := R)).induction
    (C := fun x => x ≠ 0 → x ∣ h → ∃ (u : Rˣ) (a : Fin n → ℕ), x = u * ∏ i, z i ^ a i)
    x ?_ hx0 hxh
  intro x ih hx0 hxh
  by_cases hu : IsUnit x
  · exact ⟨hu.unit, 0, by simp⟩
  have hNeInProof : Ideal.span {x} ≠ ⊤ := by rwa [Ne, Ideal.span_singleton_eq_top]
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hNeInProof
  have hPp : P.IsPrime := hP.isPrime
  have hRenameIdentity_2 : h ∈ P := hP.1.2 (Ideal.mem_span_singleton.2 hxh)
  have hprodImpl : ∏ i ∈ S, z i ∈ P := by
    have hle : (Ideal.span {h}).radical ≤ P :=
      (Ideal.IsPrime.radical_le_iff hPp).2 ((Ideal.span_singleton_le_iff_mem _).2 hRenameIdentity_2)
    exact hle (hradImpl ▸ Ideal.mem_span_singleton_self _)
  obtain ⟨i, -, hi⟩ := hPp.prod_mem_iff.1 hprodImpl
  have hPeq := idealEqP_3 (hp i) hP hi
  have hxP : x ∈ P := hP.1.2 (Ideal.mem_span_singleton_self x)
  rw [← hPeq, Ideal.mem_span_singleton] at hxP
  obtain ⟨y, rfl⟩ := hxP
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hx0
  obtain ⟨u, a, hya⟩ := ih y ⟨hy0, z i, (hp i).not_isUnit, mul_comm _ _⟩ hy0
    (dvd_trans (dvd_mul_left y (z i)) hxh)
  refine ⟨u, a + Pi.single i 1, ?_⟩
  have hsingle : ∏ j, z j ^ (Pi.single i 1 : Fin n → ℕ) j = z i := by
    rw [Fintype.prod_eq_single i (fun j hj => by simp [hj])]
    simp
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, hsingle, hya]
  ring

theorem prodIdentity_77 {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {n : ℕ} (z : Fin n → R) (hp : ∀ i, Prime (z i)) (S : Finset (Fin n)) {h : R} (h0 : h ≠ 0)
    (hradImpl : (Ideal.span {h}).radical = Ideal.span {∏ i ∈ S, z i}) :
    ∃ (u : Rˣ) (a : Fin n → ℕ), h = u * ∏ i, z i ^ a i := by
  exact prodIdentity_163 z hp S hradImpl h h0 dvd_rfl

theorem mulIdentity_537 {R : Type} [CommRing R] [IsLocalRing R] {s : ℕ}
    (g : Fin s → R) {h : R} (hh : h ∈ nonZeroDivisors R)
    (hs : Ideal.span (Set.range g) = Ideal.span {h}) : ∃ l, ∃ u : Rˣ, g l = u * h := by
  classical
  have hmem : h ∈ Ideal.span (Set.range g) := hs ▸ Ideal.mem_span_singleton_self h
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  have hg : ∀ l, ∃ e, g l = e * h := fun l => by
    have hl : g l ∈ Ideal.span {h} := hs ▸ Ideal.subset_span ⟨l, rfl⟩
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 hl
    exact ⟨e, he.symm⟩
  choose e he using hg
  have hsum : ∑ l, c l * e l = 1 := by
    have hch : ∑ l, c l * e l * h = h := by
      conv_rhs => rw [← hc]
      exact Finset.sum_congr rfl (fun l _ => by rw [he l, mul_assoc])
    have hz : h * (∑ l, c l * e l - 1) = 0 := by
      rw [mul_comm, sub_mul, Finset.sum_mul, hch, one_mul, sub_self]
    exact sub_eq_zero.1 ((mul_left_mem_nonZeroDivisors_eq_zero_iff hh).1 hz)
  obtain ⟨l, hl⟩ : ∃ l, IsUnit (c l * e l) := by
    by_contra hno
    simp only [not_exists] at hno
    have hinImpl : ∑ l, c l * e l ∈ IsLocalRing.maximalIdeal R :=
      Ideal.sum_mem _ (fun l _ => (IsLocalRing.mem_maximalIdeal _).2 (hno l))
    rw [hsum] at hinImpl
    exact (IsLocalRing.mem_maximalIdeal _).1 hinImpl isUnit_one
  have hOneIdentity_13 : IsUnit (e l) := isUnit_of_mul_isUnit_right hl
  exact ⟨l, hOneIdentity_13.unit, by rw [he l, IsUnit.unit_spec]⟩

end Arithmetic.Hyperbolic.Log.StalkMapStalkTheory

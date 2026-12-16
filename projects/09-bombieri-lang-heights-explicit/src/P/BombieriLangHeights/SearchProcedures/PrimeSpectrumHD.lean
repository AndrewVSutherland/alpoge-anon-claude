import P.BombieriLangHeights.SearchProcedures.IsAdmissible

noncomputable section

namespace Arithmetic.SearchHeights

open MvPolynomial Module V.SchemeSetting

namespace PrimeArithmeticCondition

variable {K : Type} [Field K] [CharZero K]

def SubmonoidEtaleCoordinatesIsOpenData (A : Subalgebra ℚ K) (q : PrimeSpectrum A) (y : K) : Prop :=
  ∃ s : A, s ∉ q.asIdeal ∧ (s : K) * y ∈ A

def AsIdealCondition_3 (A : Subalgebra ℚ K) (q : PrimeSpectrum A) (L : Submodule A K) (y : K) : Prop :=
  ∃ s : A, s ∉ q.asIdeal ∧ (s : K) * y ∈ L

variable {A : Subalgebra ℚ K} {q : PrimeSpectrum A}

theorem asIdealNotMem_5 (q : PrimeSpectrum A) : (1 : A) ∉ q.asIdeal :=
  (Ideal.ne_top_iff_one _).1 q.2.ne_top

theorem mulNotMemAsIdeal_2 {s s' : A} (hs : s ∉ q.asIdeal) (hs' : s' ∉ q.asIdeal) :
    s * s' ∉ q.asIdeal := fun h => (q.2.mem_or_mem h).elim hs hs'

theorem primeSpectrum {y : K} (h : y ∈ A) : SubmonoidEtaleCoordinatesIsOpenData A q y :=
  ⟨1, asIdealNotMem_5 q, by simpa using h⟩

theorem SubmonoidEtaleCoordinatesIsOpenData.mul {y y' : K} (h : SubmonoidEtaleCoordinatesIsOpenData A q y) (h' : SubmonoidEtaleCoordinatesIsOpenData A q y') : SubmonoidEtaleCoordinatesIsOpenData A q (y * y') := by
  obtain ⟨s, hs, hsy⟩ := h
  obtain ⟨s', hs', hValuationLeOneIffIdentity_5⟩ := h'
  refine ⟨s * s', mulNotMemAsIdeal_2 hs hs', ?_⟩
  have := A.mul_mem hsy hValuationLeOneIffIdentity_5
  push_cast
  convert this using 1
  ring

theorem prodMembership_15 {ι : Type} (t : Finset ι) (y : ι → K) (h : ∀ i ∈ t, SubmonoidEtaleCoordinatesIsOpenData A q (y i)) :
    SubmonoidEtaleCoordinatesIsOpenData A q (∏ i ∈ t, y i) :=
  Finset.prod_induction _ _ (fun _ _ ha hb => ha.mul hb) (primeSpectrum A.one_mem) h

theorem primeSpectrum_3 {L : Submodule A K} {y : K} (h : y ∈ L) : AsIdealCondition_3 A q L y :=
  ⟨1, asIdealNotMem_5 q, by simpa using h⟩

theorem AsIdealCondition_3.add {L : Submodule A K} {y y' : K} (h : AsIdealCondition_3 A q L y)
    (h' : AsIdealCondition_3 A q L y') : AsIdealCondition_3 A q L (y + y') := by
  obtain ⟨s, hs, hsy⟩ := h
  obtain ⟨s', hs', hValuationLeOneIffIdentity_5⟩ := h'
  refine ⟨s * s', mulNotMemAsIdeal_2 hs hs', ?_⟩
  have := L.add_mem (L.smul_mem s' hsy) (L.smul_mem s hValuationLeOneIffIdentity_5)
  rw [Subalgebra.smul_def, Subalgebra.smul_def] at this
  convert this using 1
  push_cast
  ring

theorem AsIdealCondition_3.mul {L : Submodule A K} {c y : K} (hc : SubmonoidEtaleCoordinatesIsOpenData A q c) (h : AsIdealCondition_3 A q L y) :
    AsIdealCondition_3 A q L (c * y) := by
  obtain ⟨s, hs, hscImpl⟩ := hc
  obtain ⟨s', hs', hsy⟩ := h
  refine ⟨s * s', mulNotMemAsIdeal_2 hs hs', ?_⟩
  have := L.smul_mem (⟨_, hscImpl⟩ : A) hsy
  rw [Subalgebra.smul_def] at this
  convert this using 1
  push_cast
  ring

theorem sumMembership_93 {L : Submodule A K} {ι : Type} (t : Finset ι) (y : ι → K)
    (h : ∀ i ∈ t, AsIdealCondition_3 A q L (y i)) : AsIdealCondition_3 A q L (∑ i ∈ t, y i) :=
  Finset.sum_induction _ _ (fun _ _ ha hb => ha.add hb) (primeSpectrum_3 L.zero_mem) h

theorem yMemL (L : Submodule A K) (y : K) (h : ∀ q, AsIdealCondition_3 A q L y) : y ∈ L := by
  let J : Ideal A := L.comap (LinearMap.toSpanSingleton A K y)
  have hJImpl : J = ⊤ := by
    by_contra hJImpl
    obtain ⟨m, hm, hJLeIsLocalRing⟩ := Ideal.exists_le_maximal J hJImpl
    obtain ⟨s, hs, hsy⟩ := h ⟨m, hm.isPrime⟩
    exact hs (hJLeIsLocalRing (Submodule.mem_comap.2 (by simpa [Subalgebra.smul_def] using hsy)))
  have h1 : (1 : A) ∈ J := hJImpl ▸ Submodule.mem_top
  simpa [J, Submodule.mem_comap] using h1

theorem adjoinEqSum_3 {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → K) {p : K}
    (hp : p ∈ Algebra.adjoin ℚ (Set.range u)) :
    ∃ c : ι → K, (∀ j, c j ∈ Algebra.adjoin ℚ (Set.range u)) ∧
      ∀ D : Derivation ℚ K K, D p = ∑ j, c j * D (u j) := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    refine ⟨Pi.single j 1, fun i => ?_, fun D => by simp [Pi.single_apply]⟩
    by_cases h : i = j
    · simp [h]
    · simp [h]
  | algebraMap r =>
    exact ⟨0, fun _ => Subalgebra.zero_mem _, fun D => by rw [D.map_algebraMap]; simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hD⟩ := hx
    obtain ⟨c', hc', hD'⟩ := hy
    exact ⟨c + c', fun j => Subalgebra.add_mem _ (hc j) (hc' j),
      fun D => by simp [hD, hD', add_mul, Finset.sum_add_distrib]⟩
  | mul x y hxm hymImpl hx hy =>
    obtain ⟨c, hc, hD⟩ := hx
    obtain ⟨c', hc', hD'⟩ := hy
    refine ⟨fun j => x * c' j + y * c j, fun j => Subalgebra.add_mem _
      (Subalgebra.mul_mem _ hxm (hc' j)) (Subalgebra.mul_mem _ hymImpl (hc j)), fun D => ?_⟩
    rw [Derivation.leibniz, hD, hD', smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem derivationEqSum_9 {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → K)
    {q : PrimeSpectrum (Algebra.adjoin ℚ (Set.range u))} {z : K} (hz : SubmonoidEtaleCoordinatesIsOpenData _ q z) :
    ∃ c : ι → K, (∀ j, SubmonoidEtaleCoordinatesIsOpenData _ q (c j)) ∧ ∀ D : Derivation ℚ K K, D z = ∑ j, c j * D (u j) := by
  obtain ⟨s, hs, heightLeFinrank⟩ := hz
  obtain ⟨c, hc, hD⟩ := adjoinEqSum_3 u heightLeFinrank
  obtain ⟨c', hc', hD'⟩ := adjoinEqSum_3 u s.2
  have hs0 : (s : K) ≠ 0 := fun h => hs (by rw [show s = 0 from Subtype.ext h]; exact zero_mem _)
  refine ⟨fun j => (c j * s - s * z * c' j) / s ^ 2, fun j => ⟨s * s, mulNotMemAsIdeal_2 hs hs, ?_⟩,
    fun D => ?_⟩
  · have : ((s * s : Algebra.adjoin ℚ (Set.range u)) : K) * ((c j * s - s * z * c' j) / s ^ 2) =
        c j * s - (s * z) * c' j := by
      push_cast
      field_simp
    rw [this]
    exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (hc j) s.2) (Subalgebra.mul_mem _ heightLeFinrank (hc' j))
  · have h1 := hD D
    rw [Derivation.leibniz, hD' D, smul_eq_mul, smul_eq_mul] at h1
    have h2 : D z = (∑ j, c j * D (u j) - z * ∑ j, c' j * D (u j)) / s := by
      rw [eq_div_iff hs0]
      linear_combination h1
    rw [h2, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp

theorem matrixDependentGt_2 {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (δ : Fin n → Derivation ℚ K K) (u : ι → K) (z : Fin n → K) (c : Fin n → ι → K)
    (h : ∀ a l, δ l (z a) = ∑ j, c a j * δ l (u j)) :
    matrixDependent δ z = ∑ J : Fin n → ι, (∏ a, c a (J a)) * matrixDependent δ fun a => u (J a) := by
  unfold matrixDependent
  have hM : (Matrix.of fun i j => δ j (z i)) = fun i => ∑ k, c i k • fun j => δ j (u k) := by
    ext i j
    simp [h]
  rw [hM]
  refine ((Matrix.detRowAlternating (R := K) (n := Fin n)).toMultilinearMap.map_sum
    (fun i k => c i k • fun j => δ j (u k))).trans (Finset.sum_congr rfl fun J _ => ?_)
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

theorem matrixDependentGt {n m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (δ : Fin n → Derivation ℚ K K) (u : ι → K) (q : PrimeSpectrum (Algebra.adjoin ℚ (Set.range u)))
    {t : ℕ} (c : Fin t → K) (z : Fin t → Fin m → Fin n → K) (hc : ∀ a, SubmonoidEtaleCoordinatesIsOpenData _ q (c a))
    (hz : ∀ a e i, SubmonoidEtaleCoordinatesIsOpenData _ q (z a e i)) :
    AsIdealCondition_3 _ q (Submodule.span (Algebra.adjoin ℚ (Set.range u))
      (Set.range fun I : Fin m → Fin n → ι => ∏ e, matrixDependent δ fun a => u (I e a)))
      (∑ a, c a * ∏ e, matrixDependent δ (z a e)) := by
  refine sumMembership_93 _ _ fun a _ => AsIdealCondition_3.mul (hc a) ?_
  choose C hC hCD using fun e i => derivationEqSum_9 u (hz a e i)
  have hexpImpl : ∀ e, matrixDependent δ (z a e) =
      ∑ J : Fin n → ι, (∏ i, C e i (J i)) * matrixDependent δ fun i => u (J i) :=
    fun e => matrixDependentGt_2 δ u (z a e) (C e) fun i l => hCD e i (δ l)
  simp_rw [hexpImpl]
  rw [Finset.prod_univ_sum]
  refine sumMembership_93 _ _ fun I _ => ?_
  rw [Finset.prod_mul_distrib]
  exact AsIdealCondition_3.mul (prodMembership_15 _ _ fun e _ => prodMembership_15 _ _ fun i _ => hC e i (I e i))
    (primeSpectrum_3 (Submodule.subset_span ⟨I, rfl⟩))

end PrimeArithmeticCondition

end Arithmetic.SearchHeights

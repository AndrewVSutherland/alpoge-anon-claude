import P.BombieriLangHeights.SearchProcedures.PrimeSpectrumHD

noncomputable section

namespace Arithmetic.SearchHeights

open MvPolynomial Module V.SchemeSetting

namespace PrimeArithmeticCondition

variable {K : Type} [Field K] [CharZero K] {n m : ℕ}

def natDegreeIdentity {t : ℕ} (c : Fin t → K) (z : Fin t → Fin m → Fin n → K) : PluriForm ℚ K n m :=
  ∑ a, c a • (PiTensorProduct.tprod K fun e => wedgeD ℚ n (z a e) : PluriForm ℚ K n m)

theorem sumIdentity_413 (δ : Basis (Fin n) K (Derivation ℚ K K)) (ev : PluriForm ℚ K n m →ₗ[K] K)
    (logHeightLeFinrank : ∀ z : Fin m → Fin n → K, ev (PiTensorProduct.tprod K fun e => wedgeD ℚ n (z e)) =
      ∏ e, (Matrix.of fun i j => δ j (z e i)).det)
    {t : ℕ} (c : Fin t → K) (z : Fin t → Fin m → Fin n → K) :
    ev (natDegreeIdentity c z) = ∑ a, c a * ∏ e, matrixDependent δ (z a e) := by
  simp [natDegreeIdentity, map_sum, map_smul, logHeightLeFinrank, matrixDependent]

theorem analyticOnNhdLeDeriv (δ : Basis (Fin n) K (Derivation ℚ K K)) (O : ValuationSubring K) {y : K}
    (h : y ∈ Submodule.span O {w | ∃ z : Fin m → Fin n → O, w = ∏ e, matrixDependent δ fun a => z e a}) :
    ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ O) ∧
      (∀ a e i, z a e i ∈ O) ∧ y = ∑ a, c a * ∏ e, matrixDependent δ (z a e) := by
  obtain ⟨t, c, g, hg⟩ := Submodule.mem_span_set'.1 h
  choose zzImpl hzzImpl using fun a => (g a).2
  refine ⟨t, fun a => c a, fun a e i => zzImpl a e i, fun a => (c a).2, fun a e i => (zzImpl a e i).2, ?_⟩
  rw [← hg]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hzzImpl a, Algebra.smul_def]
  rfl

open Classical in
def imLmEqReLm {N : ℕ} (η : Fin N → K) : Fin (N + 1) → K := Fin.cons 1 fun i => if η i = 0 then 1 else η i

omit [CharZero K] in
theorem valueNeZero_478 {N : ℕ} (η : Fin N → K) (b : Fin (N + 1)) : imLmEqReLm η b ≠ 0 := by
  refine Fin.cases ?_ (fun i => ?_) b
  · simp [imLmEqReLm]
  · by_cases h : η i = 0 <;> simp [imLmEqReLm, h]

theorem intermediateFieldMembership_11 {N : ℕ} (η : Fin N → K) (i : Fin N) :
    η i ∈ IntermediateField.adjoin ℚ (Set.range (imLmEqReLm η)) := by
  by_cases h : η i = 0
  · rw [h]
    exact zero_mem _
  · exact IntermediateField.subset_adjoin _ _ ⟨i.succ, by simp [imLmEqReLm, h]⟩

def modelElim {N : ℕ} (η : Fin N → K) (hη : IntermediateField.adjoin ℚ (Set.range η) = ⊤) :
    Model ℚ K where
  M := N
  x := imLmEqReLm η
  x_zero := by simp [imLmEqReLm]
  x_ne := valueNeZero_478 η
  adjoin_x := by
    rw [eq_top_iff, ← hη, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact intermediateFieldMembership_11 η i

theorem mvPolynomialNeAeval_3 (logHeightLeFinrank : NumberFieldCharZeroCondition_2) (δ : Basis (Fin n) K (Derivation ℚ K K))
    (f : Fin (n + 1) → K) (hreg : ∀ i (O : ValuationSubring K), (∀ q : ℚ, (q : K) ∈ O) →
      f i ∈ Submodule.span O {w | ∃ z : Fin m → Fin n → O, w = ∏ e, matrixDependent δ fun a => z e a}) :
    ∃ (ev : PluriForm ℚ K n m →ₗ[K] K) (ω : Fin (n + 1) → PluriForm ℚ K n m),
      (∀ z : Fin m → Fin n → K, ev (PiTensorProduct.tprod K fun e => wedgeD ℚ n (z e)) =
        ∏ e, (Matrix.of fun i j => δ j (z e i)).det) ∧ (∀ i, ev (ω i) = f i) ∧
      ∀ i (O : ValuationSubring K), (∀ a : ℚ, algebraMap ℚ K a ∈ O) →
        IsRegularOn ℚ n m (O : Set K) (ω i) := by
  choose t c z hc hz hf using fun i => analyticOnNhdLeDeriv δ ⊤ (hreg i ⊤ fun _ => trivial)
  obtain ⟨ev, hinj, hPiTensorProductGtWedgeD⟩ := logHeightLeFinrank ℚ K n m δ
  have hω : ∀ i, ev (natDegreeIdentity (c i) (z i)) = f i := fun i => (sumIdentity_413 δ ev hPiTensorProductGtWedgeD _ _).trans (hf i).symm
  refine ⟨ev, fun i => natDegreeIdentity (c i) (z i), hPiTensorProductGtWedgeD, hω, fun i O hO => ?_⟩
  obtain ⟨t', c', z', hc', hz', hf'⟩ :=
    analyticOnNhdLeDeriv δ O (hreg i O fun q => by simpa using hO q)
  exact ⟨t', c', z', hc', hz', hinj ((hω i).trans (hf'.trans (sumIdentity_413 δ ev hPiTensorProductGtWedgeD c' z').symm))⟩

omit [CharZero K] in
theorem surjectiveEqMul {N M : ℕ} (y : Fin (M + 1) → K) (hy : ∀ b, y b ≠ 0)
    (η : Fin N → K) : ∃ (M' : ℕ) (x : Fin (M' + 1) → K) (e : Fin (M + 1) × Fin (N + 1) → Fin (M' + 1)),
      Function.Surjective e ∧ e (0, 0) = 0 ∧ (∀ b, x b ≠ 0) ∧
        ∀ a d, x (e (a, d)) = y a * imLmEqReLm η d := by
  have hcard : (M + 1) * (N + 1) = M * (N + 1) + N + 1 := by ring
  let e : Fin (M + 1) × Fin (N + 1) ≃ Fin (M * (N + 1) + N + 1) :=
    finProdFinEquiv.trans (finCongr hcard)
  refine ⟨M * (N + 1) + N, fun j => y (e.symm j).1 * imLmEqReLm η (e.symm j).2, e, e.surjective,
    Fin.ext ?_, fun b => mul_ne_zero (hy _) (valueNeZero_478 η _), fun a d => ?_⟩
  · simp [e]
  · simp

theorem matrixDependentIdentity (δ : Basis (Fin n) K (Derivation ℚ K K)) (ev : PluriForm ℚ K n m →ₗ[K] K)
    (hPiTensorProductGtWedgeD : ∀ z : Fin m → Fin n → K, ev (PiTensorProduct.tprod K fun e => wedgeD ℚ n (z e)) =
      ∏ e, (Matrix.of fun i j => δ j (z e i)).det) {S : Set K} {ω : PluriForm ℚ K n m}
    (h : IsRegularOn ℚ n m S ω) : ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K),
      (∀ a, c a ∈ S) ∧ (∀ a e i, z a e i ∈ S) ∧ ev ω = ∑ a, c a * ∏ e, matrixDependent δ (z a e) := by
  obtain ⟨t, c, z, hc, hz, hω⟩ := h
  exact ⟨t, c, z, hc, hz, (congrArg ev hω).trans (sumIdentity_413 δ ev hPiTensorProductGtWedgeD c z)⟩

def heightOneSpectrum_10 {A B : Subalgebra ℚ K} (hle : A ≤ B) (q : PrimeSpectrum B) : PrimeSpectrum A :=
  ⟨q.asIdeal.comap (Subalgebra.inclusion hle), inferInstance⟩

theorem subalgebraInclusion_3 (Y : Model ℚ K) (b₁ : Fin (Y.M + 1)) {B : Subalgebra ℚ K}
    (hle : Y.chartImpl b₁ ≤ B) (q : PrimeSpectrum B) {y : K}
    (hy : y ∈ Y.localRingImpl b₁ (heightOneSpectrum_10 hle q)) : SubmonoidEtaleCoordinatesIsOpenData B q y := by
  obtain ⟨s, hs, hsy⟩ := hy
  exact ⟨Subalgebra.inclusion hle s, hs, hle hsy⟩

theorem addGtMatrixDependent (δ : Basis (Fin n) K (Derivation ℚ K K)) (ev : PluriForm ℚ K n m →ₗ[K] K)
    (hPiTensorProductGtWedgeD : ∀ z : Fin m → Fin n → K, ev (PiTensorProduct.tprod K fun e => wedgeD ℚ n (z e)) =
      ∏ e, (Matrix.of fun i j => δ j (z e i)).det) (Y : Model ℚ K) (ω : PluriForm ℚ K n m)
    (hY : ∀ b (q : PrimeSpectrum (Y.chartImpl b)), IsRegularOn ℚ n m (Y.localRingImpl b q) ω)
    {M : ℕ} (x : Fin (M + 1) → K) (b : Fin (M + 1)) (b₁ : Fin (Y.M + 1))
    (hle : Y.chartImpl b₁ ≤ Algebra.adjoin ℚ (Set.range fun j => x j / x b)) :
    ev ω ∈ Submodule.span (Algebra.adjoin ℚ (Set.range fun j => x j / x b))
      (Set.range fun I : Fin m → Fin n → Fin (M + 1) => ∏ e, matrixDependent δ fun a => x (I e a) / x b) := by
  refine yMemL _ _ fun q' => ?_
  obtain ⟨t', c', z', hc', hz', hScIdentity_4⟩ := matrixDependentIdentity δ ev hPiTensorProductGtWedgeD (hY b₁ (heightOneSpectrum_10 hle q'))
  rw [hScIdentity_4]
  exact matrixDependentGt δ (fun j => x j / x b) q' c' z'
    (fun a => subalgebraInclusion_3 Y b₁ hle q' (hc' a))
    fun a e' j => subalgebraInclusion_3 Y b₁ hle q' (hz' a e' j)

end PrimeArithmeticCondition

open PrimeArithmeticCondition in
theorem modelElimXNe : PrimeArithmeticCondition := by
  intro logHeightLeFinrank hmodImpl K _ _ n N δ η hn hη hgen
  obtain ⟨m, f, hind, hreg⟩ := hgen n δ hn
  obtain ⟨ev, ω, hPiTensorProductGtWedgeD, hω, hvalImpl⟩ := mvPolynomialNeAeval_3 logHeightLeFinrank δ f hreg
  obtain ⟨Y, hY⟩ := hmodImpl ℚ K n m (n + 1) ω ⟨modelElim η hη⟩ hvalImpl
  obtain ⟨M, x, e, he, he0, hxneImpl, hx⟩ := surjectiveEqMul Y.x Y.x_ne η
  refine ⟨M, m, x, f, ?_, hxneImpl, fun i => ?_, hind, fun i b => ?_⟩
  · rw [← he0, hx, Y.x_zero]
    simp [imLmEqReLm]
  · by_cases h : η i = 0
    · exact Or.inl h
    · refine Or.inr ⟨e (0, i.succ), ?_⟩
      rw [hx, Y.x_zero]
      simp [imLmEqReLm, h]
  · obtain ⟨⟨b₁, d₁⟩, rfl⟩ := he b
    rw [← hω i]
    refine addGtMatrixDependent δ ev hPiTensorProductGtWedgeD Y (ω i) (hY i) x _ b₁ (Algebra.adjoin_le ?_)
    rintro _ ⟨a, rfl⟩
    refine Algebra.subset_adjoin ⟨e (a, d₁), ?_⟩
    show x (e (a, d₁)) / x (e (b₁, d₁)) = Y.x a / Y.x b₁
    rw [hx, hx]
    exact mul_div_mul_right _ _ (valueNeZero_478 η d₁)

end Arithmetic.SearchHeights

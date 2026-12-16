module
public import P.DiophantineApplications.PlaneModelHeights.LiftCondition
public import P.DiophantineApplications.PlaneModelHeights.Constants2

@[expose] public section

noncomputable section
namespace Corollaries.Curves.InvFunOnEqPosOfGtTheory
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData

section encardInProof_8
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def DegreeLeNatDegreeCondition (F : Type) [Field F] [Algebra F K] (t y : K) (n d : ℕ) (f : K) : Prop :=
  ∃ (A : F[X][X]) (B : F[X]), B ≠ 0 ∧ DegreeLe A n ∧ B.natDegree ≤ d ∧
    aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y

private theorem DegreeLeNatDegreeCondition.mono {t y f : K} {n d n' d' : ℕ} (h : DegreeLeNatDegreeCondition F t y n d f) (hn : n ≤ n') (hd
    : d ≤ d') :
    DegreeLeNatDegreeCondition F t y n' d' f := by
  obtain ⟨A, B, hB, hA, hBd, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hn, fun i => (hA.2 i).trans hn⟩, hBd.trans hd, he⟩

private theorem corollariesCurves_25 [NumberField F] {t y f : K} {g : ℕ} {H : ℝ} (h : InlCondition F t y g H f) :
    DegreeLeNatDegreeCondition F t y g g f := by
  obtain ⟨A, B, hB, hA, hBd, -, -, he⟩ := h
  exact ⟨A, B, hB, hA, hBd, he⟩

private theorem valueNonneg_18 [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem valueEqZero_318 [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

private theorem idealBound_2 [NumberField F] {t y f : K} {g : ℕ} (h : DegreeLeNatDegreeCondition F t y g g f) : ∃ H : ℝ,
    InlCondition F t y g H f := by
  classical
  obtain ⟨A, B, hB, hA, hBd, he⟩ := h
  set H : ℝ := (∑ i ∈ A.support, ∑ j ∈ (A.coeff i).support, ht ((A.coeff i).coeff j)) +
    ∑ j ∈ B.support, ht (B.coeff j)
  have h1 : 0 ≤ ∑ i ∈ A.support, ∑ j ∈ (A.coeff i).support, ht ((A.coeff i).coeff j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => valueNonneg_18 _
  have h2 : 0 ≤ ∑ j ∈ B.support, ht (B.coeff j) := Finset.sum_nonneg fun j _ => valueNonneg_18 _
  refine ⟨H, A, B, hB, hA, hBd, fun i j => ?_, fun j => ?_, he⟩
  · by_cases hij : (A.coeff i).coeff j = 0
    · rw [hij, valueEqZero_318]; linarith
    · have hi : i ∈ A.support := by
        rw [Polynomial.mem_support_iff]; intro h0; rw [h0] at hij; exact hij (coeff_zero j)
      have hj : j ∈ (A.coeff i).support := Polynomial.mem_support_iff.mpr hij
      have := (Finset.single_le_sum (fun j _ => valueNonneg_18 ((A.coeff i).coeff j)) hj).trans
        (Finset.single_le_sum (f := fun i => ∑ j ∈ (A.coeff i).support, ht ((A.coeff i).coeff j))
          (fun i _ => Finset.sum_nonneg fun j _ => valueNonneg_18 _) hi)
      linarith
  · by_cases hj : B.coeff j = 0
    · rw [hj, valueEqZero_318]; linarith
    · have := Finset.single_le_sum (fun j _ => valueNonneg_18 (B.coeff j))
          (Polynomial.mem_support_iff.mpr hj)
      linarith

private theorem oneNeZeroInProof_8 (t y : K) (n d : ℕ) : DegreeLeNatDegreeCondition F t y n d 0 :=
  ⟨0, 1, one_ne_zero, ⟨by simp, fun i => by simp⟩, by simp, by simp⟩

private theorem DegreeLeNatDegreeCondition.add {t y a b : K} {n n₁ n₂ d₁ d₂ : ℕ} (ha : DegreeLeNatDegreeCondition F t y n₁ d₁ a)
    (hb : DegreeLeNatDegreeCondition F t y n₂ d₂ b) (h₁ : n₁ + d₂ ≤ n) (h₂ : n₂ + d₁ ≤ n) :
    DegreeLeNatDegreeCondition F t y n (d₁ + d₂) (a + b) := by
  obtain ⟨A₁, B₁, hB₁, hA₁, hd₁, he₁⟩ := ha
  obtain ⟨A₂, B₂, hB₂, hA₂, hd₂, he₂⟩ := hb
  refine ⟨C B₂ * A₁ + C B₁ * A₂, B₁ * B₂, mul_ne_zero hB₁ hB₂, ⟨?_, fun i => ?_⟩, ?_, ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (hA₁.1.trans (by omega))
    · exact (natDegree_C_mul_le _ _).trans (hA₂.1.trans (by omega))
  · rw [coeff_add, coeff_C_mul, coeff_C_mul]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by have := hA₁.2 i; omega)
    · exact natDegree_mul_le.trans (by have := hA₂.2 i; omega)
  · exact natDegree_mul_le.trans (by omega)
  · simp only [eval₂_add, eval₂_mul, eval₂_C, map_mul, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom] at he₁ he₂ ⊢
    linear_combination (aeval t B₂) * he₁ + (aeval t B₁) * he₂

private theorem DegreeLeNatDegreeCondition.algebraMapInProof_75 {t y f : K} {n d : ℕ} (h : DegreeLeNatDegreeCondition F t y n d f) (c : F) (j : ℕ)
    :
    DegreeLeNatDegreeCondition F t y (n + j) d (algebraMap F K c * t ^ j * f) := by
  obtain ⟨A, B, hB, hA, hBd, he⟩ := h
  refine ⟨C (C c * X ^ j) * A, B, hB, ⟨?_, fun i => ?_⟩, hBd, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (hA.1.trans (by omega))
  · rw [coeff_C_mul]
    exact natDegree_mul_le.trans (by have := hA.2 i; have := natDegree_C_mul_X_pow_le c j; omega)
  · simp only [eval₂_mul, eval₂_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at he ⊢
    simp only [map_mul, map_pow, aeval_C, aeval_X]
    linear_combination (algebraMap F K c * t ^ j) * he

private theorem cardMembership_32 {ι : Type} (s : Finset ι) (t y : K) (f : ι → K) {n₀ d₀ : ℕ}
    (h : ∀ i ∈ s, DegreeLeNatDegreeCondition F t y n₀ d₀ (f i)) :
    DegreeLeNatDegreeCondition F t y (n₀ + s.card * d₀) (s.card * d₀) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using oneNeZeroInProof_8 (F := F) t y n₀ 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have := DegreeLeNatDegreeCondition.add h1 h2 (n := n₀ + (s.card + 1) * d₀) (by nlinarith) (by nlinarith)
    convert this using 1
    ring

private theorem encardBound_14 {ι α : Type} (s : Finset ι) (A : ι → Set α) :
    (⋃ i ∈ s, A i).encard ≤ ∑ i ∈ s, (A i).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)

private theorem valueIdentity_62 [NumberField F] (hVMemL : DerivationValuationCondition) (O : pointsImpl F K) {a b : K} (ha :
    a ∈ O.1) (hb : b ∈ O.1) :
    valueImpl O (a + b) = valueImpl O a + valueImpl O b := by
  obtain ⟨φ, hφ, -, -⟩ := (hVMemL F K).1 O
  rw [← hφ ⟨a + b, add_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_add]
  rfl

private theorem valueIdentity_24 [NumberField F] (hVMemL : DerivationValuationCondition) (O : pointsImpl F K) {a b : K} (ha :
    a ∈ O.1) (hb : b ∈ O.1) :
    valueImpl O (a * b) = valueImpl O a * valueImpl O b := by
  obtain ⟨φ, hφ, -, -⟩ := (hVMemL F K).1 O
  rw [← hφ ⟨a * b, mul_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_mul]
  rfl

private theorem valueIdentity_63 [NumberField F] (hVMemL : DerivationValuationCondition) (O : pointsImpl F K) {ι : Type} (s :
    Finset ι) (c : ι → F)
    (f : ι → K) (hf : ∀ i ∈ s, f i ∈ O.1) :
    valueImpl O (∑ i ∈ s, algebraMap F K (c i) * f i) = ∑ i ∈ s, c i * valueImpl O (f i) := by
  classical
  have hc : ∀ c : F, algebraMap F K c ∈ O.1 := O.2.1
  induction s using Finset.induction_on with
  | empty =>
    simpa using (hVMemL F K).1 O |>.elim fun φ h => h.2.1 0
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ∈ O.1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, valueIdentity_62 hVMemL O
      (mul_mem (hc _) (hf a (Finset.mem_insert_self a s)))
      (Subring.sum_mem _ fun i hi => mul_mem (hc _) (hs i hi)), ih hs,
      valueIdentity_24 hVMemL O (hc _) (hf a (Finset.mem_insert_self a s))]
    obtain ⟨φ, -, hvImpl, -⟩ := (hVMemL F K).1 O
    rw [hvImpl]

private theorem pointsLePow_4 [NumberField F] (flatAlgebraMap : CharZeroLinearIndependentCondition) {G : ℕ → ℕ} (hunitInProof_4 : SubmonoidConditionRepCondition G)
    {𝓑 : MatrixIsSymmHermiteHermiteData F K} {P₁ : F[X][X]} {y : K} {g₂ : ℕ} {H₁ : ℝ} (hS : SizedImpl 𝓑 P₁ y g₂ H₁)
    (c : 𝓑.CardCarrier → F) (hc : c ≠ 0) :
    {O : pointsImpl F K | valueImpl O (∑ b, algebraMap F K (c b) * 𝓑.s b) = 0}.encard ≤ G ((g₂ + 2) ^ 2) :=
        by
  classical
  set f := ∑ b, algebraMap F K (c b) * 𝓑.s b
  have rEqZero : f ≠ 0 := by
    intro h0
    apply hc
    have hli := (flatAlgebraMap F K 𝓑).1
    rw [Fintype.linearIndependent_iff] at hli
    funext b
    refine hli c ?_ b
    simpa [f, Algebra.smul_def] using h0
  have htermImpl : ∀ b ∈ (Finset.univ : Finset 𝓑.CardCarrier),
      DegreeLeNatDegreeCondition F 𝓑.t y (2 * g₂) g₂ (algebraMap F K (c b) * 𝓑.s b) := by
    intro b _
    have h := (corollariesCurves_25 (hS.basis b.1).2).algebraMapInProof_75 (c b) (b.2 : ℕ)
    have hj : (b.2 : ℕ) ≤ g₂ := by have := b.2.2; have := hS.cardBound_5 b.1; omega
    have h' := h.mono (n' := 2 * g₂) (d' := g₂) (by omega) le_rfl
    simpa [MatrixIsSymmHermiteHermiteData.s, mul_assoc] using h'
  have hsum := cardMembership_32 Finset.univ 𝓑.t y _ htermImpl
  have hcard : (Finset.univ : Finset 𝓑.CardCarrier).card ≤ g₂ := hS.card_le
  have hR := hsum.mono (n' := (g₂ + 2) ^ 2) (d' := (g₂ + 2) ^ 2) (by nlinarith) (by nlinarith)
  obtain ⟨rangeInProof_4, hRankLtAleph0IffIdentity⟩ := idealBound_2 hR
  set H' := max H₁ rangeInProof_4
  have hSubalgebraEndMembership : InlCondition F 𝓑.t y ((g₂ + 2) ^ 2) H' f := by
    obtain ⟨A, B, hB, hA, hBd, coeffInProof_56, coeffInProof_57, he⟩ := hRankLtAleph0IffIdentity
    exact ⟨A, B, hB, hA, hBd, fun i j => (coeffInProof_56 i j).trans (le_max_right _ _),
      fun j => (coeffInProof_57 j).trans (le_max_right _ _), he⟩
  have hdegImpl : DegreeLe P₁ ((g₂ + 2) ^ 2) :=
    ⟨hS.degree.1.trans (by nlinarith), fun i => (hS.degree.2 i).trans (by nlinarith)⟩
  have hL := ((hunitInProof_4 F K P₁ 𝓑.t y 𝓑.D ((g₂ + 2) ^ 2) H' hS.model 𝓑.hOneIdentity hdegImpl
    (hS.height_le.trans (le_max_left _ _))).2 f f hSubalgebraEndMembership hSubalgebraEndMembership).2.1 rEqZero
  exact (Set.encard_le_encard fun O hO => Or.inl hO).trans hL

end encardInProof_8

section Points
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]


private theorem valueEqZero_220 : ht (1 : F) = 0 := by
  simp [ht, Height.logHeight₁_one]

private theorem heightNonneg_4 (P : F[X][X]) : 0 ≤ height P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => valueNonneg_18 _

private theorem valueEqZero_550 (hVMemL : DerivationValuationCondition) (O : pointsImpl F K) : valueImpl O 0 = 0 := by
  obtain ⟨φ, hφ, -, -⟩ := (hVMemL F K).1 O
  have := hφ 0
  simpa using this.symm

omit [NumberField F] in
private theorem fMembership_10 {O : pointsImpl F K} {f : K} (h : valueImpl O f ≠ 0) : f ∈ O.1 := by
  by_contra hf
  exact h (by simp [valueImpl, hf])

private theorem encardBound_7 {ι α : Type} (s : Finset ι) (A : ι → Set α) (c : ℕ∞)
    (h : ∀ i ∈ s, (A i).encard ≤ c) : (⋃ i ∈ s, A i).encard ≤ s.card * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
    refine (Set.encard_union_le _ _).trans ?_
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    push_cast
    ring

private theorem encardLeAdd {α : Type} {s t : Set α} {a b : ℕ∞} (hs : s.encard ≤ a)
    (ht : t.encard ≤ b) : (s ∪ t).encard ≤ a + b :=
  (Set.encard_union_le s t).trans (add_le_add hs ht)

omit [NumberField F] [Field K] [Algebra F K] in
private theorem detLeCard_31 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n F[X]) {b :
    ℕ}
    (h : ∀ i j, (A i j).natDegree ≤ b) : A.det.natDegree ≤ Fintype.card n * b := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  calc ∑ i, (A (σ i) i).natDegree ≤ ∑ _i : n, b := Finset.sum_le_sum fun i _ => h _ _
    _ = Fintype.card n * b := by simp

omit [NumberField F] in
private theorem traceEqAeval_12 (𝓑 : MatrixIsSymmHermiteHermiteData F K) (l l' : Fin (𝓑.m + 1)) :
    Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω l') =
      ((𝓑.m + 1 : ℕ) : F⟮𝓑.t⟯) * aeval (AdjoinSimple.gen F 𝓑.t) (𝓑.table l l' 0) := by
  have hgen : ∀ p : F[X], algebraMap F⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen F 𝓑.t) p) = aeval 𝓑.t p :=
    fun p => by rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  rw [𝓑.mul_eq, map_sum, Finset.sum_eq_single 0]
  · rw [𝓑.hOneIdentity_2, mul_one, ← hgen, Algebra.trace_algebraMap, finrank_eq_card_basis 𝓑.ω,
        Fintype.card_fin,
      nsmul_eq_mul]
  · intro a _ ha
    rw [← hgen, ← Algebra.smul_def, LinearMap.map_smul, 𝓑.algebraMapEqAeval_2 a ha, smul_zero]
  · simp

private theorem matrixNeZero_13 (𝓑 : MatrixIsSymmHermiteHermiteData F K) :
    (Matrix.of fun l l' => 𝓑.table l l' 0).det ≠ 0 := by
  intro h
  have : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have : Algebra.IsSeparable F⟮𝓑.t⟯ K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  apply Algebra.discr_not_zero_of_basis F⟮𝓑.t⟯ 𝓑.ω
  set ψ := (aeval (AdjoinSimple.gen F 𝓑.t) : F[X] →ₐ[F] F⟮𝓑.t⟯).toRingHom
  have hM : Algebra.traceMatrix F⟮𝓑.t⟯ 𝓑.ω =
      ((𝓑.m + 1 : ℕ) : F⟮𝓑.t⟯) • (Matrix.of fun l l' => 𝓑.table l l' 0).map ψ := by
    ext l l'
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, traceEqAeval_12]
    simp [ψ, Matrix.smul_apply]
  rw [Algebra.discr_def, hM, Matrix.det_smul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h,
      map_zero,
    mul_zero]

def lamInProof (𝓑 : MatrixIsSymmHermiteHermiteData F K) (y t₀ y₀ : K) (A H₁ : ℝ) (O : pointsImpl F K) : Prop :=
  (∀ f ∈ O.1, 𝓑.D f ∈ O.1) ∧
  (Matrix.of fun l l' => 𝓑.table l l' 0).det.eval (valueImpl O 𝓑.t) ≠ 0 ∧
  (∀ e ≤ Fintype.card 𝓑.CardCarrier, valueImpl O 𝓑.t ≠ (e : ℕ)) ∧
  (∀ f, f = 𝓑.t ∨ f = y ∨ f ∈ Set.range 𝓑.ω ∨ f ∈ Set.range 𝓑.dual → f ∈ O.1) ∧
  ht (valueImpl O y) ≤ A * (1 + H₁ + ht (valueImpl O 𝓑.t)) ∧
  (∀ l, ht (valueImpl O (𝓑.ω l)) ≤ A * (1 + H₁ + ht (valueImpl O 𝓑.t) + ht (valueImpl O y)) ∧
    ht (valueImpl O (𝓑.dual l)) ≤ A * (1 + H₁ + ht (valueImpl O 𝓑.t) + ht (valueImpl O y))) ∧
  ht (valueImpl O 𝓑.t) ≤ A * (1 + H₁ + ht (valueImpl O t₀)) ∧
  ht (valueImpl O t₀) ≤ A * (1 + H₁ + ht (valueImpl O 𝓑.t) + ht (valueImpl O y)) ∧
  ht (valueImpl O y₀) ≤ A * (1 + H₁ + ht (valueImpl O 𝓑.t) + ht (valueImpl O y))

theorem notInPrimeBound (hVMemL : DerivationValuationCondition) {G : ℕ → ℕ} (hunitInProof_4 : SubmonoidConditionRepCondition G)
    (hC : IsCurveFunctionField F K) {𝓑 : MatrixIsSymmHermiteHermiteData F K} {P₁ : F[X][X]} {y t₀ y₀ : K} {g₂ : ℕ} {H₁ : ℝ}
    (hS : SizedImpl 𝓑 P₁ y g₂ H₁) (ht₀ : InlCondition F 𝓑.t y g₂ H₁ t₀) (hy₀ : InlCondition F 𝓑.t y g₂ H₁ y₀)
    (htrImpl : Transcendental F t₀) (hG : 1 ≤ G g₂) :
    ∃ notInPrime : Set (pointsImpl F K), notInPrime.encard ≤ ((8 * g₂ ^ 3 + 8) * G g₂ : ℕ) ∧
      ∀ O ∉ notInPrime, lamInProof 𝓑 y t₀ y₀ (G g₂) H₁ O := by
  classical
  have hfd : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hrank : finrank F⟮𝓑.t⟯ K = 𝓑.m + 1 := by
    rw [finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  have hm : 𝓑.m + 1 ≤ g₂ := by
    rw [← hrank, ← hS.model.natDegree_eq]; exact hS.degree.1
  have hH₁ : 0 ≤ H₁ := (heightNonneg_4 P₁).trans hS.height_le
  have h01Impl : ∀ x : F, x = 0 ∨ x = 1 → ht x ≤ H₁ := by
    rintro x (rfl | rfl)
    · rw [valueEqZero_318]; exact hH₁
    · rw [valueEqZero_220]; exact hH₁
  have hValuationEqBy : InlCondition F 𝓑.t y g₂ H₁ 𝓑.t := by
    refine ⟨C X, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => h01Impl _ ?_, fun j => h01Impl
        _ ?_, by simp⟩
    · rw [coeff_C]; split_ifs <;> simp; omega
    · rw [coeff_C]; split_ifs
      · rw [coeff_X]; split_ifs <;> simp
      · simp
    · rw [coeff_one]; split_ifs <;> simp
  have natAddInProof_5 : InlCondition F 𝓑.t y g₂ H₁ y := by
    refine ⟨X, 1, one_ne_zero, ⟨by simp; omega, fun i => ?_⟩, by simp, fun i j => h01Impl _ ?_, fun j
        => h01Impl _ ?_, by simp⟩
    · rw [coeff_X]; split_ifs <;> simp
    · rw [coeff_X]; split_ifs
      · rw [coeff_one]; split_ifs <;> simp
      · simp
    · rw [coeff_one]; split_ifs <;> simp
  obtain ⟨hLeadingCoeffNeMulNeZero, hframesInProof⟩ := hunitInProof_4 F K P₁ 𝓑.t y 𝓑.D g₂ H₁ hS.model 𝓑.hOneIdentity hS.degree hS.height_le
  have b2Impl : ∀ a, InlCondition F 𝓑.t y g₂ H₁ a → a ≠ 0 → ∃ S : Set (pointsImpl F K), S.encard ≤ G g₂ ∧ ∀ O ∉ S,
      valueImpl O a ≠ 0 ∧ ht (valueImpl O a) ≤ G g₂ * (1 + H₁ + ht (valueImpl O 𝓑.t) + ht (valueImpl O y)) := by
    intro a ha ha0
    refine ⟨_, (hframesInProof a a ha ha).2.1 ha0, fun O hO => ?_⟩
    simpa only [Set.mem_ofPred_eq, not_or, not_lt] using hO
  have b3Impl : ∀ a b, InlCondition F 𝓑.t y g₂ H₁ a → InlCondition F 𝓑.t y g₂ H₁ b → 𝓑.D a ≠ 0 → ∃ S : Set (pointsImpl F K),
      S.encard ≤ G g₂ ∧ ∀ O ∉ S, ht (valueImpl O b) ≤ G g₂ * (1 + H₁ + ht (valueImpl O a)) := by
    intro a b ha hb hDa
    refine ⟨_, (hframesInProof a b ha hb).2.2 hDa, fun O hO => ?_⟩
    simpa only [Set.mem_ofPred_eq, not_lt] using hO
  have hSLeUniv : ∀ c : F, {O : pointsImpl F K | valueImpl O 𝓑.t = c}.encard ≤ ((2 * g₂ : ℕ) : ℕ∞) := fun c =>
    ((hVMemL F K).2 𝓑.t 𝓑.transcendental hfd c).trans (by rw [hrank]; exact_mod_cast (by omega))
  have hEncard_2 : 𝓑.D t₀ ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := CorollariesCurvesCondition_6.cMemRange hC 𝓑 h
    exact htrImpl (hc ▸ isAlgebraic_algebraMap c)
  have hCastNonnegIdentity_2 : t₀ ≠ 0 := by
    rintro rfl; exact htrImpl isAlgebraic_zero
  obtain ⟨hOneNeZero_3, hOneNeZero_2, hOneNeZero_4⟩ := b3Impl _ _ hValuationEqBy natAddInProof_5 (by rw [𝓑.hOneIdentity]; exact one_ne_zero)
  obtain ⟨hEncard_5, hEncard_8, hEncard_3⟩ := b3Impl _ _ ht₀ hValuationEqBy hEncard_2
  obtain ⟨hEncard_4, hEncard_6, hEncard_7⟩ := b2Impl _ ht₀ hCastNonnegIdentity_2
  obtain ⟨hPointsEncard_2, hPointsEncard, hPointsEncard_3⟩ : ∃ S : Set (pointsImpl F K), S.encard ≤ G g₂ ∧ ∀ O ∉ S,
      ht (valueImpl O y₀) ≤ G g₂ * (1 + H₁ + ht (valueImpl O 𝓑.t) + ht (valueImpl O y)) := by
    by_cases hy0 : y₀ = 0
    · refine ⟨∅, by simp, fun O _ => ?_⟩
      rw [hy0, valueEqZero_550 hVMemL, valueEqZero_318]
      exact mul_nonneg (Nat.cast_nonneg _)
        (by linarith [valueNonneg_18 (valueImpl O 𝓑.t), valueNonneg_18 (valueImpl O y)])
    · obtain ⟨S, h1, h2⟩ := b2Impl y₀ hy₀ hy0
      exact ⟨S, h1, fun O hO => (h2 O hO).2⟩
  have hω : ∀ l, ∃ S : Set (pointsImpl F K), S.encard ≤ G g₂ ∧ ∀ O ∉ S, valueImpl O (𝓑.ω l) ≠ 0 ∧
      ht (valueImpl O (𝓑.ω l)) ≤ G g₂ * (1 + H₁ + ht (valueImpl O 𝓑.t) + ht (valueImpl O y)) :=
    fun l => b2Impl _ (hS.basis l).1 (𝓑.ω.ne_zero l)
  have hd : ∀ l, ∃ S : Set (pointsImpl F K), S.encard ≤ G g₂ ∧ ∀ O ∉ S, valueImpl O (𝓑.dual l) ≠ 0 ∧
      ht (valueImpl O (𝓑.dual l)) ≤ G g₂ * (1 + H₁ + ht (valueImpl O 𝓑.t) + ht (valueImpl O y)) := by
    intro l
    refine b2Impl _ (hS.basis l).2 fun h => ?_
    have := 𝓑.traceEqRepr l l
    simp [h] at this
  choose encardInProof_14 encardInProof_11 encardInProof_9 using hω
  choose mvPowerSeries_3 hSd encardInProof_7 using hd
  set p := (Matrix.of fun l l' => 𝓑.table l l' 0).det with optionEquivLeftInProof_9
  have hp : p ≠ 0 := matrixNeZero_13 𝓑
  have hpdeg : p.natDegree ≤ (𝓑.m + 1) * (2 * g₂) := by
    refine (detLeCard_31 _ fun l l' => ?_).trans (by rw [Fintype.card_fin])
    simp only [Matrix.of_apply]
    by_cases h : 𝓑.table l l' 0 = 0
    · simp [h]
    · have := 𝓑.hTableLeAdd l l' 0 h
      have := hS.cardBound_5 l
      have := hS.cardBound_5 l'
      omega
  set rootsToFinset_4 := ⋃ c ∈ p.roots.toFinset, {O : pointsImpl F K | valueImpl O 𝓑.t = c}
  set rangeCard_5 := ⋃ e ∈ Finset.range (Fintype.card 𝓑.CardCarrier + 1), {O : pointsImpl F K | valueImpl O 𝓑.t = ((e :
      ℕ) : F)}
  set S0 := {O : pointsImpl F K | ¬ (𝓑.t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1)}
  refine ⟨S0 ∪ hOneNeZero_3 ∪ (⋃ l ∈ Finset.univ, encardInProof_14 l) ∪ (⋃ l ∈ Finset.univ, mvPowerSeries_3 l) ∪ hEncard_5 ∪ hEncard_4 ∪ hPointsEncard_2 ∪ rootsToFinset_4
      ∪ rangeCard_5,
    ?_, fun O hO => ?_⟩
  · have cardInProof_137 : Fintype.card 𝓑.CardCarrier ≤ g₂ := hS.card_le
    have hroots : p.roots.toFinset.card ≤ (𝓑.m + 1) * (2 * g₂) :=
      (Multiset.toFinset_card_le _).trans ((card_roots' p).trans hpdeg)
    have e1 := encardBound_7 Finset.univ encardInProof_14 _ fun l _ => encardInProof_11 l
    have e2 := encardBound_7 Finset.univ mvPowerSeries_3 _ fun l _ => hSd l
    have e3Impl := encardBound_7 p.roots.toFinset (fun c => {O : pointsImpl F K | valueImpl O 𝓑.t = c})
        _
      fun c _ => hSLeUniv c
    have e4 := encardBound_7 (Finset.range (Fintype.card 𝓑.CardCarrier + 1))
      (fun e => {O : pointsImpl F K | valueImpl O 𝓑.t = ((e : ℕ) : F)}) _ fun e _ => hSLeUniv _
    simp only [Finset.card_univ, Fintype.card_fin, Finset.card_range] at e1 e2 e4
    have hallImpl := encardLeAdd (encardLeAdd (encardLeAdd (encardLeAdd
      (encardLeAdd (encardLeAdd (encardLeAdd (encardLeAdd hLeadingCoeffNeMulNeZero
          hOneNeZero_2) e1) e2)
        hEncard_8) hEncard_6) hPointsEncard) e3Impl) e4
    refine hallImpl.trans ?_
    have hnatImpl : G g₂ + G g₂ + (𝓑.m + 1) * G g₂ + (𝓑.m + 1) * G g₂ + G g₂ + G g₂ + G g₂ +
        p.roots.toFinset.card * (2 * g₂) + (Fintype.card 𝓑.CardCarrier + 1) * (2 * g₂) ≤ (8 * g₂ ^ 3 + 8)
            * G g₂ := by
      have h1 : p.roots.toFinset.card * (2 * g₂) ≤ (𝓑.m + 1) * (2 * g₂) * (2 * g₂) :=
        Nat.mul_le_mul_right _ hroots
      have h2 : (𝓑.m + 1) * (2 * g₂) * (2 * g₂) ≤ 4 * g₂ ^ 3 := by
        have := Nat.mul_le_mul_right (4 * g₂ * g₂) hm
        nlinarith
      have h3 : (Fintype.card 𝓑.CardCarrier + 1) * (2 * g₂) ≤ (g₂ + 1) * (2 * g₂) := Nat.mul_le_mul_right
          _ (by omega)
      have h4 : (𝓑.m + 1) * G g₂ ≤ g₂ * G g₂ := Nat.mul_le_mul_right _ hm
      have hg1 : 1 ≤ g₂ := by omega
      have h5 : g₂ ≤ g₂ ^ 3 := by nlinarith
      have mvPowerSeries_50 : 4 * g₂ ^ 3 + (g₂ + 1) * (2 * g₂) ≤ 6 * g₂ ^ 3 + 3 := by
        rcases Nat.lt_or_ge g₂ 2 with h | h
        · interval_cases g₂; norm_num
        · have h' : g₂ + 1 ≤ g₂ * g₂ := by nlinarith
          have h'' : (g₂ + 1) * g₂ ≤ g₂ * g₂ * g₂ := Nat.mul_le_mul_right _ h'
          nlinarith
      have h6Impl : 4 * g₂ ^ 3 + (g₂ + 1) * (2 * g₂) ≤ (6 * g₂ ^ 3 + 3) * G g₂ :=
        mvPowerSeries_50.trans (Nat.le_mul_of_pos_right _ hG)
      have h7 : g₂ * G g₂ ≤ g₂ ^ 3 * G g₂ := Nat.mul_le_mul_right _ h5
      nlinarith
    calc _ = (((G g₂ + G g₂ + (𝓑.m + 1) * G g₂ + (𝓑.m + 1) * G g₂ + G g₂ + G g₂ + G g₂ +
        p.roots.toFinset.card * (2 * g₂) + (Fintype.card 𝓑.CardCarrier + 1) * (2 * g₂) : ℕ)) : ℕ∞) := by
            push_cast; ring
      _ ≤ _ := by exact_mod_cast hnatImpl
  · simp only [Set.mem_union, not_or] at hO
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, hy⟩, hScIdentity_4⟩, hd'⟩, hτ⟩, ht0Impl⟩, hy0⟩, hdetImpl⟩, hint⟩ := hO
    have hMemIUnionIdentity : ∀ l, O ∉ encardInProof_14 l := fun l h => hScIdentity_4 (Set.mem_iUnion₂.mpr ⟨l, Finset.mem_univ l, h⟩)
    have hMulDvdMulIffLeftIdentity : ∀ l, O ∉ mvPowerSeries_3 l := fun l h => hd' (Set.mem_iUnion₂.mpr ⟨l, Finset.mem_univ l, h⟩)
    have h0Impl : 𝓑.t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1 := by
      by_contra h; exact h0 h
    refine ⟨h0Impl.2.2, fun h => hdetImpl (Set.mem_iUnion₂.mpr ⟨valueImpl O 𝓑.t, ?_, rfl⟩), fun e he h => hint
      (Set.mem_iUnion₂.mpr ⟨e, Finset.mem_range.mpr (by omega), h⟩), ?_, hOneNeZero_4 O hy, fun l =>
      ⟨(encardInProof_9 l O (hMemIUnionIdentity l)).2, (encardInProof_7 l O (hMulDvdMulIffLeftIdentity l)).2⟩, hEncard_3 O hτ, (hEncard_7 O ht0Impl).2, hPointsEncard_3 O hy0⟩
    · exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h)
    · rintro f (rfl | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩)
      · exact h0Impl.1
      · exact h0Impl.2.1
      · exact fMembership_10 (encardInProof_9 l O (hMemIUnionIdentity l)).1
      · exact fMembership_10 (encardInProof_7 l O (hMulDvdMulIffLeftIdentity l)).1

theorem pointsMembership (hVMemL : DerivationValuationCondition) (flatAlgebraMap : CharZeroLinearIndependentCondition) {G : ℕ → ℕ} (hunitInProof_4 : SubmonoidConditionRepCondition G)
    {𝓑 : MatrixIsSymmHermiteHermiteData F K} {P₁ : F[X][X]} {y : K} {g₂ : ℕ} {H₁ : ℝ} (hS : SizedImpl 𝓑 P₁ y g₂ H₁)
    (T : Set (pointsImpl F K))
    (hmem : ∀ O ∈ T, ∀ f, f = 𝓑.t ∨ f = y ∨ f ∈ Set.range 𝓑.ω ∨ f ∈ Set.range 𝓑.dual → f ∈ O.1)
    (hCardDistinct : ∀ O ∈ T, ∀ e ≤ Fintype.card 𝓑.CardCarrier, valueImpl O 𝓑.t ≠ (e : ℕ))
    (hcard : ((2 * g₂ * G ((g₂ + 2) ^ 2) : ℕ) : ℕ∞) < T.encard) :
    ∃ q : 𝓑.CardCarrier → pointsImpl F K, (∀ j, q j ∈ T) ∧ ConstAlgebraMapClosedNData 𝓑 q := by
  classical
  have hSLeUniv : ∀ c : F, {O : pointsImpl F K | valueImpl O 𝓑.t = c}.encard ≤ ((2 * g₂ : ℕ) : ℕ∞) := by
    intro c
    have hfin : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
    have hr : finrank F⟮𝓑.t⟯ K ≤ g₂ := by rw [← hS.model.natDegree_eq]; exact hS.degree.1
    exact ((hVMemL F K).2 𝓑.t 𝓑.transcendental hfin c).trans (Nat.cast_le.mpr (by omega))
  set pointsValue_4 : pointsImpl F K → F := fun O => valueImpl O 𝓑.t with hMulIdentity_12
  have hW : ((G ((g₂ + 2) ^ 2) : ℕ) : ℕ∞) < (pointsValue_4 '' T).encard := by
    by_contra hle
    replace hle := not_lt.mp hle
    have hFiniteDimensionalIdentity : (pointsValue_4 '' T).Finite := Set.finite_of_encard_le_coe hle
    have hsub : T ⊆ ⋃ c ∈ hFiniteDimensionalIdentity.toFinset, {O : pointsImpl F K | valueImpl O 𝓑.t = c} := by
      intro O hO
      simp only [Set.mem_iUnion, Set.Finite.mem_toFinset]
      exact ⟨pointsValue_4 O, ⟨O, hO, rfl⟩, rfl⟩
    have h1 := (Set.encard_le_encard hsub).trans (encardBound_14 _ _)
    have h2 : ∑ c ∈ hFiniteDimensionalIdentity.toFinset, {O : pointsImpl F K | valueImpl O 𝓑.t = c}.encard ≤
        hFiniteDimensionalIdentity.toFinset.card • ((2 * g₂ : ℕ) : ℕ∞) := Finset.sum_le_card_nsmul _ _ _ fun c _ => hSLeUniv
            c
    have h3 : (hFiniteDimensionalIdentity.toFinset.card : ℕ∞) ≤ (G ((g₂ + 2) ^ 2) : ℕ) := by
      rw [← hFiniteDimensionalIdentity.encard_eq_coe_toFinset_card]; exact hle
    have h4 : hFiniteDimensionalIdentity.toFinset.card * (2 * g₂) ≤ 2 * g₂ * G ((g₂ + 2) ^ 2) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ (by exact_mod_cast h3)
    have h5 : T.encard ≤ ((2 * g₂ * G ((g₂ + 2) ^ 2) : ℕ) : ℕ∞) := by
      refine (h1.trans h2).trans ?_
      rw [nsmul_eq_mul]
      exact_mod_cast h4
    exact absurd (hcard.trans_le h5) (lt_irrefl _)
  obtain ⟨W', hExistsSubsetEncardEq_2, hExistsSubsetEncardEq⟩ := Set.exists_subset_encard_eq
    (k := ((G ((g₂ + 2) ^ 2) + 1 : ℕ) : ℕ∞)) (by push_cast; exact Order.add_one_le_of_lt hW)
  have hFiniteDimensionalEqSubmodule_2 : W'.Finite := Set.finite_of_encard_eq_coe hExistsSubsetEncardEq
  have : Nonempty (pointsImpl F K) := by
    obtain ⟨O, -⟩ := Set.nonempty_of_encard_ne_zero (pos_of_gt hcard).ne'
    exact ⟨O⟩
  set σ : F → pointsImpl F K := Function.invFunOn pointsValue_4 T
  have hσ : ∀ c ∈ W', σ c ∈ T ∧ valueImpl (σ c) 𝓑.t = c := by
    intro c hc
    obtain ⟨O, hO, hAlgebraMapIffValuation_2⟩ := hExistsSubsetEncardEq_2 hc
    exact ⟨Function.invFunOn_mem ⟨O, hO, hAlgebraMapIffValuation_2⟩, Function.invFunOn_eq ⟨O, hO, hAlgebraMapIffValuation_2⟩⟩
  have hsmemImpl : ∀ O ∈ T, ∀ b, 𝓑.s b ∈ O.1 := by
    intro O hO b
    exact mul_mem (pow_mem (hmem O hO _ (Or.inl rfl)) _)
      (hmem O hO _ (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩))))
  set r : W' → (𝓑.CardCarrier → F) := fun c b => valueImpl (σ c.1) (𝓑.s b)
  have hspanImpl : Submodule.span F (Set.range r) = ⊤ := by
    by_contra hNeInProof
    obtain ⟨φ, hConstantCoeffEqZero, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hNeInProof)
    set c : 𝓑.CardCarrier → F := fun b => φ (fun j => if b = j then 1 else 0)
    have hφ : ∀ v, φ v = ∑ b, c b * v b := by
      intro v
      rw [LinearMap.pi_apply_eq_sum_univ]
      simp [c, smul_eq_mul, mul_comm]
    have hc : c ≠ 0 := by
      intro h0
      apply hConstantCoeffEqZero
      ext v
      simp [hφ, h0]
    have hz : σ '' W' ⊆ {O : pointsImpl F K | valueImpl O (∑ b, algebraMap F K (c b) * 𝓑.s b) = 0} := by
      rintro _ ⟨w, hw, rfl⟩
      have h0 : φ (r ⟨w, hw⟩) = 0 := hle (Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩)
      rw [hφ] at h0
      change valueImpl (σ w) (∑ b, algebraMap F K (c b) * 𝓑.s b) = 0
      rw [valueIdentity_63 hVMemL _ _ _ _ fun b _ => hsmemImpl _ (hσ w hw).1 b]
      exact h0
    have hinj : Set.InjOn σ W' := by
      intro a ha b hb hab
      rw [← (hσ a ha).2, ← (hσ b hb).2, hab]
    have h1 := (Set.encard_le_encard hz).trans (pointsLePow_4 flatAlgebraMap hunitInProof_4 hS c hc)
    rw [hinj.encard_image, hExistsSubsetEncardEq] at h1
    have : G ((g₂ + 2) ^ 2) + 1 ≤ G ((g₂ + 2) ^ 2) := by exact_mod_cast h1
    omega
  obtain ⟨κ, a, ha, hExistsLinearIndependentSpace, hli⟩ := exists_linearIndependent' F r
  have : Finite W' := hFiniteDimensionalEqSubmodule_2.to_subtype
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let basisInProof_19 := Module.Basis.mk hli (by rw [hExistsLinearIndependentSpace, hspanImpl])
  have hCardIdentity_8 : Fintype.card κ = Fintype.card 𝓑.CardCarrier := by
    rw [← Module.finrank_eq_card_basis basisInProof_19, Module.finrank_fintype_fun_eq_card]
  let e : κ ≃ 𝓑.CardCarrier := Fintype.equivOfCardEq hCardIdentity_8
  refine ⟨fun j => σ (a (e.symm j)).1, fun j => (hσ _ (a (e.symm j)).2).1, ?_, fun j => hCardDistinct _
      (hσ _ (a (e.symm j)).2).1, ?_⟩
  · intro i j hij
    simp only at hij
    rw [(hσ _ (a (e.symm i)).2).2, (hσ _ (a (e.symm j)).2).2] at hij
    exact e.symm.injective (ha (Subtype.ext hij))
  · have hrows : LinearIndependent F (Matrix.of fun j b => valueImpl (σ (a (e.symm j)).1) (𝓑.s b)).row
        :=
      hli.comp e.symm e.symm.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp
        hrows)).ne_zero

end Points

end Corollaries.Curves.InvFunOnEqPosOfGtTheory

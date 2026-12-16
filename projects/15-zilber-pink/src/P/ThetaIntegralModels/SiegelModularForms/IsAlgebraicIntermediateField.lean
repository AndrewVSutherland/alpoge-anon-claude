module
public import P.ThetaIntegralModels.SiegelModularForms.NatDegreeIdentity
public import P.ThetaIntegralModels.SiegelModularForms.InfG

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

private def submoduleSubalgebraOpens_2 (g M N : ℕ) : Submodule ℂ (subalgebraOpens g) :=
  Submodule.span ℂ {F | F ∈ subalgebraSubalgebraOpens g M ∧ ∃ e < N, MatrixOpensCondition e F}

private theorem submoduleSpanMonoLe_5 {M A B : ℕ} (h : A ≤ B) : submoduleSubalgebraOpens_2 g M A ≤ submoduleSubalgebraOpens_2 g M B :=
  Submodule.span_mono fun _ ⟨hF, e, he, hd⟩ => ⟨hF, e, he.trans_le h, hd⟩

private theorem fMembership_16 {M N e : ℕ} {F : subalgebraOpens g} (hF : F ∈ subalgebraSubalgebraOpens g M)
    (hd : MatrixOpensCondition e F) (he : e < N) : F ∈ submoduleSubalgebraOpens_2 g M N :=
  Submodule.subset_span ⟨hF, e, he, hd⟩

private theorem botIdentity_29 (g M : ℕ) : submoduleSubalgebraOpens_2 g M 0 = ⊥ := by
  rw [submoduleSubalgebraOpens_2, Submodule.span_eq_bot]
  rintro _ ⟨_, e, he, _⟩
  exact absurd he (Nat.not_lt_zero e)

private theorem addIdentity_553 (g M N : ℕ) : submoduleSubalgebraOpens_2 g M (N + 1) = submoduleSubalgebraOpens_2 g M N ⊔ submoduleSubalgebraOpens g M N := by
  rw [submoduleSubalgebraOpens_2, submoduleSubalgebraOpens_2, submoduleSubalgebraOpens, ← Submodule.span_union]
  congr 1
  ext F
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨hF, e, he, hd⟩
    rcases Nat.lt_add_one_iff_lt_or_eq.1 he with he | rfl
    · exact Or.inl ⟨hF, e, he, hd⟩
    · exact Or.inr ⟨hF, hd⟩
  · rintro (⟨hF, e, he, hd⟩ | ⟨hF, hd⟩)
    · exact ⟨hF, e, he.trans (Nat.lt_add_one N), hd⟩
    · exact ⟨hF, N, Nat.lt_add_one N, hd⟩

private theorem finiteDimensionalLePow_2 {M C n : ℕ} (hC : ∀ d : ℕ, FiniteDimensional ℂ (submoduleSubalgebraOpens g M d) ∧
      Module.finrank ℂ (submoduleSubalgebraOpens g M d) ≤ C * (d + 1) ^ n) (N : ℕ) :
    FiniteDimensional ℂ (submoduleSubalgebraOpens_2 g M N) ∧ Module.finrank ℂ (submoduleSubalgebraOpens_2 g M N) ≤ N * (C * N ^ n) := by
  induction N with
  | zero =>
    rw [botIdentity_29]
    exact ⟨inferInstance, by simp⟩
  | succ N ih =>
    obtain ⟨hfin, hle⟩ := ih
    obtain ⟨hfin', hle'⟩ := hC N
    rw [addIdentity_553]
    refine ⟨inferInstance, (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_⟩
    have hp : N ^ n ≤ (N + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ N) n
    calc Module.finrank ℂ (submoduleSubalgebraOpens_2 g M N) + Module.finrank ℂ (submoduleSubalgebraOpens g M N)
        ≤ N * (C * N ^ n) + C * (N + 1) ^ n := add_le_add hle hle'
      _ ≤ N * (C * (N + 1) ^ n) + C * (N + 1) ^ n := by gcongr
      _ = (N + 1) * (C * (N + 1) ^ n) := by ring

private theorem mulMemAdd_15 {M A B : ℕ} {F G : subalgebraOpens g} (hF : F ∈ submoduleSubalgebraOpens_2 g M A)
    (hG : G ∈ submoduleSubalgebraOpens_2 g M B) : F * G ∈ submoduleSubalgebraOpens_2 g M (A + B) := by
  have h : submoduleSubalgebraOpens_2 g M A * submoduleSubalgebraOpens_2 g M B ≤ submoduleSubalgebraOpens_2 g M (A + B) := by
    rw [submoduleSubalgebraOpens_2, submoduleSubalgebraOpens_2, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨F, ⟨hF, e, he, hd⟩, G, ⟨hG, e', heImpl, hd'⟩, rfl⟩
    exact fMembership_16 (mul_mem hF hG) (hd.mul hd') (by omega)
  exact h (Submodule.mul_mem_mul hF hG)

private theorem subalgebraOpensMembership_5 (g M : ℕ) : (1 : subalgebraOpens g) ∈ submoduleSubalgebraOpens_2 g M 1 :=
  fMembership_16 (one_mem _) (by simpa using algebraMapSubalgebraOpens_2 (g := g) 1) Nat.zero_lt_one

private theorem prodMemSum_7 {M : ℕ} {ι : Type*} (s : Finset ι) (F : ι → subalgebraOpens g) (A : ι → ℕ)
    (h : ∀ i ∈ s, F i ∈ submoduleSubalgebraOpens_2 g M (A i)) : ∏ i ∈ s, F i ∈ submoduleSubalgebraOpens_2 g M (∑ i ∈ s, A i + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using subalgebraOpensMembership_5 g M
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, add_assoc]
    exact mulMemAdd_15 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem powMemAdd_5 {M D : ℕ} {F : subalgebraOpens g} (hF : F ∈ submoduleSubalgebraOpens_2 g M D) (a : ℕ) :
    F ^ a ∈ submoduleSubalgebraOpens_2 g M (D * a + 1) := by
  induction a with
  | zero => simpa using subalgebraOpensMembership_5 g M
  | succ a ih =>
    rw [pow_succ]
    have h := mulMemAdd_15 ih hF
    rwa [show D * a + 1 + D = D * (a + 1) + 1 by ring] at h

private theorem fMembership_21 {M : ℕ} {F : subalgebraOpens g} (hF : F ∈ subalgebraSubalgebraOpens g M) :
    ∃ D, F ∈ submoduleSubalgebraOpens_2 g M D := by
  obtain ⟨D, G, hG, rfl⟩ := subalgebraAlgebraMapMem g M F hF
  exact ⟨D, Submodule.sum_mem _ fun d hd => fMembership_16 (hG d).1 (hG d).2 (Finset.mem_range.1 hd)⟩

private theorem fMembership_57 {M : ℕ} {F : subalgebraOpens g} (hF : F ∈ subalgebraInProof_40 g M) :
    ∃ D, F ∈ submoduleSubalgebraOpens_2 g M D := by
  rw [subalgebraInProof_40] at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF => exact fMembership_21 hF
  | algebraMap c =>
    refine ⟨1, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (subalgebraOpensMembership_5 g M)
  | add F G _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨A + B, add_mem (submoduleSpanMonoLe_5 (Nat.le_add_right A B) hA) (submoduleSpanMonoLe_5 (Nat.le_add_left B A) hB)⟩
  | mul F G _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨A + B, mulMemAdd_15 hA hB⟩

private theorem addGtProd {m : ℕ} (k : ℕ) {x : Fin m → subalgebraOpens g}
    (hx : AlgebraicIndependent ℂ x) :
    LinearIndependent ℂ (fun f : Fin m → Fin (k + 1) => ∏ i, x i ^ (f i : ℕ)) := by
  classical
  let e : (Fin m → Fin (k + 1)) → (Fin m →₀ ℕ) := fun f => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
  have he : Function.Injective e := by
    intro f f' h
    funext i
    exact Fin.ext (by simpa [e] using DFunLike.congr_fun h i)
  have h := ((MvPolynomial.basisMonomials (Fin m) ℂ).linearIndependent.comp e he).map'
    (MvPolynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.2 hx)
  convert h using 1
  funext f
  simp [e, MvPolynomial.coe_basisMonomials, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _)]

private theorem algebraicIndependentGtElim_2 {M C n : ℕ}
    (hC : ∀ d : ℕ, FiniteDimensional ℂ (submoduleSubalgebraOpens g M d) ∧
      Module.finrank ℂ (submoduleSubalgebraOpens g M d) ≤ C * (d + 1) ^ n)
    (x : Fin (n + 2) → subalgebraOpens g) (hxR : ∀ i, x i ∈ subalgebraInProof_40 g M) :
    ¬ AlgebraicIndependent ℂ x := by
  intro hx
  choose D hD using fun i => fMembership_57 (hxR i)
  obtain ⟨D', hD'⟩ : ∃ D', D' = ∑ i, D i := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = (n + 2) * (D' + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = C * A ^ (n + 1) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (n + 2) * (D' * k + 1) + 1 := ⟨_, rfl⟩
  let v : (Fin (n + 2) → Fin (k + 1)) → subalgebraOpens g := fun f => ∏ i, x i ^ (f i : ℕ)
  have hNMembership : ∀ f, v f ∈ submoduleSubalgebraOpens_2 g M N := by
    intro f
    have hDi : ∀ i, x i ∈ submoduleSubalgebraOpens_2 g M D' := fun i =>
      submoduleSpanMonoLe_5 (hD'.symm ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (D j)) (Finset.mem_univ i)) (hD i)
    have h1 := prodMemSum_7 Finset.univ (fun i => x i ^ (f i : ℕ)) (fun i => D' * (f i : ℕ) + 1)
      (fun i _ => powMemAdd_5 (hDi i) _)
    refine submoduleSpanMonoLe_5 ?_ h1
    have hf : ∀ i, D' * (f i : ℕ) + 1 ≤ D' * k + 1 := fun i => by
      have := (f i).is_lt
      gcongr
      omega
    calc ∑ i, (D' * (f i : ℕ) + 1) + 1 ≤ ∑ _i : Fin (n + 2), (D' * k + 1) + 1 :=
          Nat.add_le_add_right (Finset.sum_le_sum fun i _ => hf i) 1
      _ = N := by simp [hN]
  have hValueNonneg_34 := addGtProd k hx
  obtain ⟨hfin, hle⟩ := finiteDimensionalLePow_2 hC N
  have hw : LinearIndependent ℂ (fun f => (⟨v f, hNMembership f⟩ : submoduleSubalgebraOpens_2 g M N)) :=
    LinearIndependent.of_comp (submoduleSubalgebraOpens_2 g M N).subtype hValueNonneg_34
  have hcard := hw.fintype_card_le_finrank
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  have hNoetherian : N ≤ A * (k + 1) := by
    rw [hN, hA]
    have : D' * k + 1 ≤ (D' + 1) * (k + 1) := by nlinarith
    nlinarith
  have h2 : N * (C * N ^ n) ≤ A * (k + 1) * (C * (A * (k + 1)) ^ n) := by gcongr
  have h3 : A * (k + 1) * (C * (A * (k + 1)) ^ n) = k * (k + 1) ^ (n + 1) := by
    calc A * (k + 1) * (C * (A * (k + 1)) ^ n) = C * A ^ (n + 1) * (k + 1) ^ (n + 1) := by
          rw [mul_pow]
          ring
      _ = k * (k + 1) ^ (n + 1) := by rw [← hk]
  have hP : 0 < (k + 1) ^ (n + 1) := by positivity
  have h4 : k * (k + 1) ^ (n + 1) < (k + 1) ^ (n + 2) := by
    rw [pow_succ (k + 1) (n + 1)]
    nlinarith
  omega

private theorem CoeffAlgebraicIndependentExpIhzData.symbolGt {M : ℕ} (N : CoeffAlgebraicIndependentExpIhzData g M) (i : arithmeticAbelianHeights_4 g) :
    N.natDegreeIdentity i ∈ subalgebraInProof_40 g M :=
  Subalgebra.sum_mem _ fun a _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (expMembership_3 M a)) _

theorem CoeffAlgebraicIndependentExpIhzData.fMemSubalgebra {M : ℕ} {c : ℝ} (hL : FactorialConditionCondition g c M) :
    ∀ (N : CoeffAlgebraicIndependentExpIhzData g M) (F : subalgebraOpens g), F ∈ subalgebraInProof_40 g M →
      IsAlgebraic (Algebra.adjoin ℂ (Set.range N.natDegreeIdentity)) F := by
  intro N F hF
  obtain ⟨C, hC⟩ := finiteDimensionalLeCard_3 hL
  by_contra hFtImpl
  have hind : AlgebraicIndependent ℂ (fun o : Option (arithmeticAbelianHeights_4 g) => o.elim F N.natDegreeIdentity) :=
    AlgebraicIndependent.option_iff.2 ⟨N.algebraicIndependent_3, hFtImpl⟩
  have hcard : Fintype.card (Option (arithmeticAbelianHeights_4 g)) = Fintype.card (arithmeticAbelianHeights g) + 2 := by
    simp [Fintype.card_option]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine algebraicIndependentGtElim_2 hC (fun i => (e i).elim F N.natDegreeIdentity) (fun i => ?_) (hind.comp e e.injective)
  rcases e i with _ | j
  · exact hF
  · exact N.symbolGt j

theorem CoeffAlgebraicIndependentExpIhzData.isAlgebraicIntermediateField_7 (h : ArithmeticAbelianHeightsCondition_7) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∀ (N : CoeffAlgebraicIndependentExpIhzData g M) (F : subalgebraOpens g), F ∈ subalgebraInProof_40 g M →
      IsAlgebraic (Algebra.adjoin ℂ (Set.range N.natDegreeIdentity)) F := by
  obtain ⟨c, M₀, hOneBound_23⟩ := existsRangeMemRange h g
  exact ⟨M₀, fun M hM hM0Impl h4 => CoeffAlgebraicIndependentExpIhzData.fMemSubalgebra (hOneBound_23 M hM hM0Impl h4)⟩

end Arithmetic.AbelianHeights

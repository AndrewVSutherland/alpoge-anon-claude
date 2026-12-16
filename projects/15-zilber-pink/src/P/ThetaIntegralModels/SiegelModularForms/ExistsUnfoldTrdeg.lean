module
public import P.ThetaIntegralModels.SiegelModularForms.FiniteDimensionalLeCard
public import P.ThetaIntegralModels.SiegelModularForms.IntermediateFieldAdjoin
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

private theorem finiteDimensionalIntermediateField_17 {M : ℕ} (hM : 0 < M) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ {expInProof_7 M}) := by
  have hN : 8 * M ^ 2 ≠ 0 := by positivity
  have hζ : IsPrimitiveRoot (expInProof_7 M) (8 * M ^ 2) := by
    have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hN
    rw [expInProof_7]
    convert h using 3
    push_cast
    ring
  exact IntermediateField.adjoin.finiteDimensional ((hζ.isIntegral (by positivity)).tower_top)

private theorem addGtProd {M : ℕ} (hM : 0 < M) {m : ℕ} (k : ℕ) {x : Fin m → subalgebraOpens g}
    (hx : AlgebraicIndependent ℚ x) :
    LinearIndependent (IntermediateField.adjoin ℚ {expInProof_7 M})
      (fun f : Fin m → Fin (k + 1) => ∏ i, x i ^ (f i : ℕ)) := by
  classical
  set K := IntermediateField.adjoin ℚ {expInProof_7 M}
  have := finiteDimensionalIntermediateField_17 hM
  let φ : K →+* subalgebraOpens g := (algebraMap ℂ (subalgebraOpens g)).comp K.val.toRingHom
  let ψ : MvPolynomial (Fin m) K →+* subalgebraOpens g := MvPolynomial.eval₂Hom φ x
  have hψ : Function.Injective ψ := by
    let _ := MvPolynomial.algebraMvPolynomial (σ := Fin m) (R := ℚ) (S := K)
    have hcomp : ψ.comp (algebraMap (MvPolynomial (Fin m) ℚ) (MvPolynomial (Fin m) K)) =
        (MvPolynomial.aeval x : MvPolynomial (Fin m) ℚ →ₐ[ℚ] subalgebraOpens g).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun q => ?_) (fun i => ?_)
      · simp [ψ, φ, IsScalarTower.algebraMap_apply ℚ ℂ (subalgebraOpens g)]
      · simp [ψ]
    have hint : ∀ p : MvPolynomial (Fin m) K, IsIntegral (MvPolynomial (Fin m) ℚ) p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        have h := (Algebra.IsIntegral.isIntegral (R := ℚ) a).map
          (IsScalarTower.toAlgHom ℚ K (MvPolynomial (Fin m) K))
        exact h.tower_top
      | add p q hp hq => exact hp.add hq
      | mul_X p i hp =>
        have hX : IsIntegral (MvPolynomial (Fin m) ℚ) (MvPolynomial.X i : MvPolynomial (Fin m) K) := by
          simpa using isIntegral_algebraMap (R := MvPolynomial (Fin m) ℚ)
            (A := MvPolynomial (Fin m) K) (x := MvPolynomial.X i)
        exact hp.mul hX
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    apply Ideal.under_ne_bot_of_integral_mem (I := RingHom.ker ψ) hp0 (RingHom.mem_ker.2 hp) (hint p)
    rw [Ideal.under, RingHom.comap_ker, hcomp]
    exact algebraicIndependent_iff_ker_eq_bot.1 hx
  rw [linearIndependent_iff']
  intro s c hc f hf
  let e : (Fin m → Fin (k + 1)) → (Fin m →₀ ℕ) := fun f => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
  have he : Function.Injective e := by
    intro f f' h
    funext i
    exact Fin.ext (by simpa [e] using DFunLike.congr_fun h i)
  let p : MvPolynomial (Fin m) K := ∑ f ∈ s, MvPolynomial.monomial (e f) (c f)
  have hp : ψ p = 0 := by
    rw [← hc, map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    change _ = (c f : ℂ) • ∏ i, x i ^ (f i : ℕ)
    rw [Algebra.smul_def]
    simp [e, φ]
  have hp0 : p = 0 := hψ (hp.trans ψ.map_zero.symm)
  have h := congrArg (fun q : MvPolynomial (Fin m) K => q.coeff (e f)) hp0
  simpa [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, he.eq_iff, hf] using h

private theorem algebraicIndependentGtElim_2 {M C n : ℕ} (hM : 0 < M)
    (hC : ∀ d : ℕ, FiniteDimensional ℂ (submoduleSubalgebraOpens g M d) ∧
      Module.finrank ℂ (submoduleSubalgebraOpens g M d) ≤ C * (d + 1) ^ n)
    (x : Fin (n + 2) → subalgebraOpens g) (hxR : ∀ i, x i ∈ subalgebraSubalgebraOpens g M) :
    ¬ AlgebraicIndependent ℚ x := by
  intro hx
  choose D hD using fun i => fMembership_21 (hxR i)
  obtain ⟨D', hD'⟩ : ∃ D', D' = ∑ i, D i := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = (n + 2) * (D' + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = C * A ^ (n + 1) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (n + 2) * (D' * k + 1) + 1 := ⟨_, rfl⟩
  let v : (Fin (n + 2) → Fin (k + 1)) → subalgebraOpens g := fun f => ∏ i, x i ^ (f i : ℕ)
  have aevalPderiv_4 : ∀ f, v f ∈ subalgebraSubalgebraOpens g M := fun f => prod_mem fun i _ => pow_mem (hxR i) _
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
  have hK := addGtProd hM k hx
  have hValueNonneg_34 := intermediateFieldAdjoin_7 (g := g) hM _ v aevalPderiv_4 hK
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

theorem unfoldTrdeg {g M : ℕ} {c : ℝ} (hL : FactorialConditionCondition g c M) :
    TrdegCardCondition g M := by
  obtain ⟨C, hC⟩ := finiteDimensionalLeCard_3 hL
  unfold TrdegCardCondition Algebra.trdeg
  rw [Fintype.card_option]
  refine ciSup_le' fun s => ?_
  by_contra hs
  push Not at hs
  have hle : ((Fintype.card (arithmeticAbelianHeights g) + 2 : ℕ) : Cardinal) ≤ Cardinal.mk s.1 := by
    have := Order.succ_le_of_lt hs
    rw [Cardinal.succ_natCast] at this
    exact_mod_cast this
  rw [← Cardinal.mk_fin, Cardinal.le_def] at hle
  obtain ⟨e⟩ := hle
  have hx : AlgebraicIndependent ℚ (fun i => ((e i : subalgebraSubalgebraOpens g M) : subalgebraOpens g)) :=
    (s.2.comp e e.injective).map' (f := (subalgebraSubalgebraOpens g M).val) Subtype.val_injective
  exact algebraicIndependentGtElim_2 hL.aIdentity hC _ (fun i => (e i : subalgebraSubalgebraOpens g M).2) hx

theorem existsUnfoldTrdeg (h : ArithmeticAbelianHeightsCondition_7) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    TrdegCardCondition g M := by
  obtain ⟨c, M₀, hOneBound_23⟩ := existsRangeMemRange h g
  exact ⟨M₀, fun M hM hM0Impl h4 => unfoldTrdeg (hOneBound_23 M hM hM0Impl h4)⟩

end Arithmetic.AbelianHeights

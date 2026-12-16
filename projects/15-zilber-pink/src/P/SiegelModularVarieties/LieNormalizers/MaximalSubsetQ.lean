import P.SiegelModularVarieties.LieNormalizers.BinaryPolynomial

set_option autoImplicit false

noncomputable section

namespace OptimalSubvarieties.MulIdentityElimBoundCondition.MultisetInfinitePlaceHGcardTheory
open NumberField Finset

section gen
variable {K : Type} [Field K]

theorem sumLeB_5 {ι : Type} (v : AbsoluteValue K ℝ) (hvImpl : IsNonarchimedean v) (s : Finset ι)
    (f : ι → K) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, v (f i) ≤ B) : v (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hvImpl _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem unitsEqOneOrUnitsEq_2 (v : AbsoluteValue K ℝ) (u : ℤˣ) (p : K) : v (u • p) = v p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.smul_def]; simp

theorem detLeFactorial_6 {r : ℕ} (v : AbsoluteValue K ℝ) (A : Matrix (Fin r) (Fin r) K) (M : Fin r → ℝ)
    (hA : ∀ i j, v (A i j) ≤ M j) : v A.det ≤ r.factorial * ∏ j, M j := by
  rw [Matrix.det_apply]
  calc v (∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ i, A (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin r), v (Equiv.Perm.sign σ • ∏ i, A (σ i) i) := v.sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin r), ∏ j, M j := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [unitsEqOneOrUnitsEq_2, map_prod]
        exact Finset.prod_le_prod₀ (fun i _ => v.nonneg _) (fun i _ => hA (σ i) i)
    _ = r.factorial * ∏ j, M j := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem detLeProd_7 {r : ℕ} (v : AbsoluteValue K ℝ) (hvImpl : IsNonarchimedean v)
    (A : Matrix (Fin r) (Fin r) K) (M : Fin r → ℝ) (hM : ∀ j, 0 ≤ M j)
    (hA : ∀ i j, v (A i j) ≤ M j) : v A.det ≤ ∏ j, M j := by
  rw [Matrix.det_apply]
  refine sumLeB_5 v hvImpl _ _ _ (Finset.prod_nonneg fun j _ => hM j) fun σ _ => ?_
  rw [unitsEqOneOrUnitsEq_2, map_prod]
  exact Finset.prod_le_prod₀ (fun i _ => v.nonneg _) (fun i _ => hA (σ i) i)

theorem prodBound_33 {r : ℕ} {R : Type} [Fintype R] (v : AbsoluteValue K ℝ) (x : Fin r → R → K)
    (f : Fin r → R) : v (∏ j, x j (f j)) ≤ ∏ j, ⨆ a, v (x j a) := by
  rw [map_prod]
  exact Finset.prod_le_prod₀ (fun j _ => v.nonneg _)
    (fun j _ => le_ciSup (Finite.bddAbove_range (fun a => v (x j a))) (f j))

theorem prodBound_51 {r : ℕ} {R : Type} [Fintype R] (v : AbsoluteValue K ℝ) (x : Fin r → R → K)
    (hNeInProof : ∀ j, ∃ a, x j a ≠ 0) : ∃ f : Fin r → R, ∏ j, ⨆ a, v (x j a) ≤ v (∏ j, x j (f j)) := by
  have hm : ∀ j, ∃ a, ∀ a', v (x j a') ≤ v (x j a) := by
    intro j
    obtain ⟨a0, -⟩ := hNeInProof j
    haveI : Nonempty R := ⟨a0⟩
    exact Finite.exists_max (fun a => v (x j a))
  choose f hf using hm
  refine ⟨f, ?_⟩
  rw [map_prod]
  refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
  · obtain ⟨a0, -⟩ := hNeInProof j
    exact (v.nonneg _).trans (le_ciSup (Finite.bddAbove_range (fun a => v (x j a))) a0)
  · obtain ⟨a0, -⟩ := hNeInProof j
    haveI : Nonempty R := ⟨a0⟩
    exact ciSup_le (hf j)

theorem valuePos_50 {R : Type} [Fintype R] (v : AbsoluteValue K ℝ) (y : R → K) (a0 : R) (h : y a0 ≠ 0) :
    0 < ⨆ a, v (y a) := (v.pos h).trans_le (le_ciSup (Finite.bddAbove_range (fun a => v (y a))) a0)

theorem oneLeProd_7 {α : Type} (f : α → ℝ) (h : ∀ a, 1 ≤ f a) : 1 ≤ ∏ᶠ a, f a :=
  finprod_induction (fun t => 1 ≤ t) le_rfl (fun _ _ hx hy => one_le_mul_of_one_le_of_one_le hx hy) h

theorem numberFieldEqInfinitePlace_2 [NumberField K] (g : AbsoluteValue K ℝ → ℝ) :
    ((NumberField.multisetInfinitePlace K).map g).prod =
      ∏ w : InfinitePlace K, g w.1 ^ w.mult := by
  simp only [NumberField.multisetInfinitePlace, Multiset.map_bind, Multiset.prod_bind,
    Multiset.map_replicate, Multiset.prod_replicate]
  rfl

theorem univLeCard {G H : Type} [Group G] [Fintype G] [Group H] [DecidableEq H]
    (s : G →* H) (σ : H) :
    ((Finset.univ : Finset G).filter fun e => s e = σ).card ≤ Nat.card s.ker := by
  classical
  rcases ((Finset.univ : Finset G).filter fun e => s e = σ).eq_empty_or_nonempty with h | ⟨e₀, he₀⟩
  · simp [h]
  · have hk : Nat.card s.ker = ((Finset.univ : Finset G).filter fun e => s e = 1).card := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun e => MonoidHom.mem_ker)
    rw [hk]
    refine card_le_card_of_injOn (fun e => e₀⁻¹ * e) ?_ ?_
    · intro e he
      simp only [mem_coe, Finset.mem_univ, true_and, mem_filter] at he₀ he ⊢
      rw [map_mul, map_inv, he₀, he, inv_mul_cancel]
    · intro a _ b _ hab
      exact mul_left_cancel hab

end gen

section overSpec
variable {K : IntermediateField ℚ ℂ} [NumberField K]

def supIdentity (τ : K ≃ₐ[ℚ] K) : K →+* ℂ := (K.val : K →+* ℂ).comp (τ : K →+* K)

theorem infinitePlaceEqNorm (τ : K ≃ₐ[ℚ] K) (y : K) :
    (InfinitePlace.mk (supIdentity τ)).1 y = ‖((τ y : K) : ℂ)‖ :=
  InfinitePlace.apply _ _

theorem infinitePlaceIdentity_30 [IsGalois ℚ K] (g : AbsoluteValue K ℝ → ℝ) :
    ∑ τ : K ≃ₐ[ℚ] K, g (InfinitePlace.mk (supIdentity τ)).1 =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * g w.1 := by
  classical
  have hinj : Function.Injective (supIdentity : (K ≃ₐ[ℚ] K) → (K →+* ℂ)) := by
    intro τ τ' h
    exact AlgEquiv.ext fun y => Subtype.ext (RingHom.congr_fun h y)
  have hcard : Fintype.card (K ≃ₐ[ℚ] K) = Fintype.card (K →+* ℂ) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, NumberField.Embeddings.card]
  have hb : Function.Bijective (supIdentity : (K ≃ₐ[ℚ] K) → (K →+* ℂ)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩
  calc ∑ τ : K ≃ₐ[ℚ] K, g (InfinitePlace.mk (supIdentity τ)).1
      = ∑ φ : K →+* ℂ, g (InfinitePlace.mk φ).1 :=
        hb.sum_comp (fun φ => g (InfinitePlace.mk φ).1)
    _ = ∑ w : InfinitePlace K, ∑ φ ∈ (Finset.univ : Finset (K →+* ℂ)).filter (fun φ => InfinitePlace.mk φ = w),
          g (InfinitePlace.mk φ).1 :=
        (Finset.sum_fiberwise Finset.univ InfinitePlace.mk _).symm
    _ = ∑ w : InfinitePlace K, (w.mult : ℝ) * g w.1 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_congr rfl fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2], Finset.sum_const,
          nsmul_eq_mul, InfinitePlace.card_filter_mk_eq]

end overSpec

end OptimalSubvarieties.MulIdentityElimBoundCondition.MultisetInfinitePlaceHGcardTheory

namespace OptimalSubvarieties.MulIdentityElimBoundCondition.MultisetInfinitePlaceHGcardTheory

def elimInProof_110 (r : ℕ) (R : Type) : Option (Fin r) → Type := fun o => Option.elim o (Fin r → R) (fun _ => R)

instance instElim_2 (r : ℕ) (R : Type) [Fintype R] : ∀ o, Fintype (elimInProof_110 r R o)
  | none => inferInstanceAs (Fintype (Fin r → R))
  | some _ => inferInstanceAs (Fintype R)

def sigInProof {K : Type} {r : ℕ} {R : Type} (Y : (Fin r → R) → K) (x : Fin r → R → K) : ∀ o, elimInProof_110 r R o → K
  | none => Y
  | some j => x j

def maximalSubsetQ (r : ℕ) : Option (Fin r) → ℤ := fun o => Option.elim o 1 (fun _ => -1)

end OptimalSubvarieties.MulIdentityElimBoundCondition.MultisetInfinitePlaceHGcardTheory

namespace OptimalSubvarieties.MulIdentityElimBoundCondition

open NumberField Finset OptimalSubvarieties.MulIdentityElimBoundCondition.MultisetInfinitePlaceHGcardTheory
open OptimalSubvarieties.ThetaGaloisOrbits (sInfAlg)

theorem binaryPolynomial_3 : OptimalSubvarieties.ThetaGaloisOrbits.submoduleField → OptimalSubvarieties.ThetaGaloisOrbits.BinaryPolynomialImpl := by
  intro hH0 K _ _ G R _ _ _ s d r x A η γ hdegImpl hdetImpl hη hA hx hσ
  classical
  obtain ⟨D, hD⟩ : ∃ D : K, D = A.det := ⟨_, rfl⟩
  rw [← hD] at hdetImpl hσ
  set valueEqZero_27 : AbsoluteValue K ℝ := (InfinitePlace.mk (supIdentity (1 : K ≃ₐ[ℚ] K))).1
  have hNeInProof : ∀ j, ∃ a, x j a ≠ 0 := by
    intro j
    by_contra hc
    push_neg at hc
    apply hdetImpl
    rw [hD]
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    have h1 : valueEqZero_27 (A i j) ≤ 0 :=
      (hA i j valueEqZero_27).trans (Real.iSup_le (fun a => by rw [hc a, map_zero]) le_rfl)
    exact (AbsoluteValue.eq_zero valueEqZero_27).mp (le_antisymm h1 (valueEqZero_27.nonneg _))
  set n : ℕ := Module.finrank ℚ K with denInProof_13
  have hn : 0 < n := Module.finrank_pos
  obtain ⟨Y, hAlgebraMapEqAeval⟩ : ∃ Y : (Fin r → R) → K, Y = fun f => ∏ j, x j (f j) := ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W : (Fin r → R) → K, W = fun f => D⁻¹ * Y f := ⟨_, rfl⟩
  have hsup : ∀ (v : AbsoluteValue K ℝ) j, 0 < ⨆ a, v (x j a) := fun v j => by
    obtain ⟨a, ha⟩ := hNeInProof j
    exact valuePos_50 v (x j) a ha
  have hY : ∀ v : AbsoluteValue K ℝ, ∃ f, ∏ j, ⨆ a, v (x j a) ≤ v (Y f) := fun v => by
    rw [hAlgebraMapEqAeval]; exact prodBound_51 v x hNeInProof
  have hCardEqBy_4 : ∀ (v : AbsoluteValue K ℝ) f, v (Y f) ≤ ∏ j, ⨆ a, v (x j a) := fun v f => by
    rw [hAlgebraMapEqAeval]; exact prodBound_33 v x f
  have hProdIdentity_27 : ∀ v : AbsoluteValue K ℝ, ⨆ f, v (Y f) = ∏ j, ⨆ a, v (x j a) := by
    intro v
    obtain ⟨pairIdentity, rEqZero⟩ := hY v
    haveI : Nonempty (Fin r → R) := ⟨pairIdentity⟩
    exact le_antisymm (ciSup_le (hCardEqBy_4 v)) (rEqZero.trans (le_ciSup (Finite.bddAbove_range (fun f => v (Y f))) pairIdentity))
  have hInfinitePlaceIdentity_4 : ∀ v : AbsoluteValue K ℝ, 0 < ∏ j, ⨆ a, v (x j a) :=
    fun v => Finset.prod_pos fun j _ => hsup v j
  have hYne : Y ≠ 0 := by
    intro h0
    obtain ⟨f, hf⟩ := hY valueEqZero_27
    rw [congrFun h0 f] at hf
    have := hInfinitePlaceIdentity_4 valueEqZero_27
    simp only [Pi.zero_apply, map_zero] at hf
    linarith
  have hDv : ∀ v : AbsoluteValue K ℝ, 0 < v D := fun v => v.pos hdetImpl
  have hWne : W ≠ 0 := by
    intro h0
    apply hYne
    funext f
    have h1 := congrFun h0 f
    rw [hWdef] at h1
    simp only [Pi.zero_apply, mul_eq_zero, inv_eq_zero] at h1 ⊢
    exact h1.resolve_left hdetImpl
  have hWY : ∀ (v : AbsoluteValue K ℝ) f, v (W f) = v (Y f) / v D := by
    intro v f
    rw [hWdef]
    simp only [map_mul, map_inv₀]
    ring
  have hB : sInfAlg (fun f => (Y f : ℂ)) ≤ ∑ j, sInfAlg (fun a => (x j a : ℂ)) := by
    have differentiableOnEqExp : ∀ v : AbsoluteValue K ℝ,
        ∑ o, (maximalSubsetQ r o : ℝ) * Real.log (⨆ k, v (sigInProof Y x o k)) ≤ 0 := by
      intro v
      rw [Fintype.sum_option]
      simp only [maximalSubsetQ, sigInProof, Option.elim, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul,
        Finset.sum_neg_distrib]
      change Real.log (⨆ f : Fin r → R, v (Y f)) + -∑ j, Real.log (⨆ a, v (x j a)) ≤ 0
      rw [hProdIdentity_27 v, Real.log_prod (fun j _ => (hsup v j).ne')]
      linarith
    have h2 := hH0.2 K (Option (Fin r)) (elimInProof_110 r R) (sigInProof Y x) (maximalSubsetQ r) 0
      (fun o => by
        cases o with
        | none => exact hYne
        | some j =>
          intro h
          obtain ⟨a, ha⟩ := hNeInProof j
          exact ha (congrFun h a))
      differentiableOnEqExp (fun v _ => differentiableOnEqExp v)
    rw [Fintype.sum_option] at h2
    simp only [maximalSubsetQ, sigInProof, Option.elim, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul,
      Finset.sum_neg_distrib] at h2
    change sInfAlg (fun f : Fin r → R => (Y f : ℂ)) + -∑ j, sInfAlg (fun a => (x j a : ℂ)) ≤ 0 at h2
    linarith
  have coeffInProof_61 : sInfAlg (fun f => (Y f : ℂ)) = Height.logHeight W / n := by
    refine ((hH0.1 (Fin r → R) (fun f => (Y f : ℂ))).1 (Height.logHeight W / n)
      ⟨K, inferInstance, W, (D : ℂ), by exact_mod_cast hdetImpl, hWne, fun f => ?_, ?_⟩).1
    · have e : D * W f = Y f := by rw [hWdef]; exact mul_inv_cancel_left₀ hdetImpl _
      show ((Y f : K) : ℂ) = (D : ℂ) * ((W f : K) : ℂ)
      rw [← e]
      norm_cast
    · rw [div_mul_cancel₀]
      exact_mod_cast hn.ne'
  have hByIdentity_398 : ∀ v : AbsoluteValue K ℝ, 0 < ⨆ f, v (W f) := by
    intro v
    obtain ⟨pairIdentity, rEqZero⟩ : ∃ f, W f ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hWne (funext hc)
    exact valuePos_50 v W pairIdentity rEqZero
  have finiteIndexInProof_27 : ∀ v : AbsoluteValue K ℝ,
      ∑ j, Real.log (⨆ a, v (x j a)) - Real.log (v D) ≤ Real.log (⨆ f, v (W f)) := by
    intro v
    obtain ⟨f, hf⟩ := hY v
    rw [← Real.log_prod (fun j _ => (hsup v j).ne'), ← Real.log_div (hInfinitePlaceIdentity_4 v).ne' (hDv v).ne']
    apply Real.log_le_log (div_pos (hInfinitePlaceIdentity_4 v) (hDv v))
    calc (∏ j, ⨆ a, v (x j a)) / v D ≤ v (Y f) / v D := div_le_div_of_nonneg_right hf (hDv v).le
      _ = v (W f) := (hWY v f).symm
      _ ≤ ⨆ f, v (W f) := le_ciSup (Finite.bddAbove_range (fun f => v (W f))) f
  have hnon : ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → 1 ≤ ⨆ f, v (W f) := by
    intro v hvImpl
    obtain ⟨f, hf⟩ := hY v
    have hDle : v D ≤ ∏ j, ⨆ a, v (x j a) := by
      rw [hD]; exact detLeProd_7 v hvImpl A _ (fun j => (hsup v j).le) (fun i j => hA i j v)
    calc (1 : ℝ) ≤ v (Y f) / v D := by rw [le_div_iff₀ (hDv v), one_mul]; linarith
      _ = v (W f) := (hWY v f).symm
      _ ≤ ⨆ f, v (W f) := le_ciSup (Finite.bddAbove_range (fun f => v (W f))) f
  have logDiscr_22 : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (⨆ f, w.1 (W f)) ≤
      Height.logHeight W := by
    unfold Height.logHeight
    rw [Height.mulHeight_eq hWne]
    have e : (Height.AdmissibleAbsValues.archAbsVal : Multiset (AbsoluteValue K ℝ)) =
      NumberField.multisetInfinitePlace K := rfl
    rw [e, numberFieldEqInfinitePlace_2]
    have hP : 0 < ∏ w : InfinitePlace K, (⨆ f, w.1 (W f)) ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (hByIdentity_398 _) _
    have hF : 1 ≤ ∏ᶠ v : (Height.AdmissibleAbsValues.nonarchAbsVal : Set (AbsoluteValue K ℝ)),
        ⨆ f, (v : AbsoluteValue K ℝ) (W f) :=
      oneLeProd_7 _ fun v => hnon v (Height.AdmissibleAbsValues.isNonarchimedean _ v.2)
    rw [Real.log_mul hP.ne' (by linarith), Real.log_prod (fun w _ => (pow_pos (hByIdentity_398 _) _).ne')]
    have := Real.log_nonneg hF
    simp only [Real.log_pow]
    linarith
  obtain ⟨SubringMvPolynomialCondition, hGf⟩ : ∃ SubringMvPolynomialCondition : AbsoluteValue K ℝ → ℝ,
      SubringMvPolynomialCondition = fun v => ∑ j, Real.log (⨆ a, v (x j a)) - Real.log (v D) := ⟨_, rfl⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hExteriorPowerMembership : ∑ τ : K ≃ₐ[ℚ] K, SubringMvPolynomialCondition (InfinitePlace.mk (supIdentity τ)).1 ≤ n * (r * η) := by
    rw [infinitePlaceIdentity_30]
    calc ∑ w : InfinitePlace K, (w.mult : ℝ) * SubringMvPolynomialCondition w.1
        ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (⨆ f, w.1 (W f)) :=
          Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (by rw [hGf]; exact finiteIndexInProof_27 w.1) (Nat.cast_nonneg _)
      _ ≤ Height.logHeight W := logDiscr_22
      _ = n * sInfAlg (fun f => (Y f : ℂ)) := by rw [coeffInProof_61]; field_simp
      _ ≤ n * (r * η) := by
          refine mul_le_mul_of_nonneg_left (hB.trans ?_) (Nat.cast_nonneg _)
          calc ∑ j, sInfAlg (fun a => (x j a : ℂ)) ≤ ∑ _j : Fin r, η := Finset.sum_le_sum fun j _ => hx j
            _ = r * η := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrrImpl : Real.log ((r : ℝ) ^ r) = r * Real.log r := Real.log_pow _ _
  have hCompletionIdentityEqUnfold : (0 : ℝ) < (r : ℝ) ^ r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h]; simp
    · exact pow_pos (by exact_mod_cast h) _
  have hLogEqBy_291 : ∀ v : AbsoluteValue K ℝ, 0 ≤ SubringMvPolynomialCondition v + r * Real.log r := by
    intro v
    have h1 := detLeFactorial_6 v A (fun j => ⨆ a, v (x j a)) (fun i j => hA i j v)
    rw [← hD] at h1
    have h2 : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
    have h3 : v D ≤ (r : ℝ) ^ r * ∏ j, ⨆ a, v (x j a) :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (hInfinitePlaceIdentity_4 v).le)
    have h4 := Real.log_le_log (hDv v) h3
    rw [Real.log_mul hCompletionIdentityEqUnfold.ne' (hInfinitePlaceIdentity_4 v).ne', hrrImpl, Real.log_prod (fun j _ => (hsup v j).ne')] at h4
    rw [hGf]
    linarith
  have hγ : ∀ e : G, γ e ≤ SubringMvPolynomialCondition (InfinitePlace.mk (supIdentity (s e))).1 + r * Real.log r := by
    intro e
    have h1 := hσ e
    have hp : 0 < ∏ j, ⨆ a, ‖((s e (x j a) : K) : ℂ)‖ := by
      have := hInfinitePlaceIdentity_4 (InfinitePlace.mk (supIdentity (s e))).1
      simpa only [infinitePlaceEqNorm] using this
    have hAdjoinMembership : 0 < ‖((s e D : K) : ℂ)‖ := by
      have := hDv (InfinitePlace.mk (supIdentity (s e))).1
      simpa only [infinitePlaceEqNorm] using this
    have hsj : ∀ j, 0 < ⨆ a, ‖((s e (x j a) : K) : ℂ)‖ := by
      intro j
      have := hsup (InfinitePlace.mk (supIdentity (s e))).1 j
      simpa only [infinitePlaceEqNorm] using this
    have h4 := Real.log_le_log hAdjoinMembership h1
    rw [Real.log_mul (mul_pos hCompletionIdentityEqUnfold (Real.exp_pos _)).ne' hp.ne',
      Real.log_mul hCompletionIdentityEqUnfold.ne' (Real.exp_pos _).ne', Real.log_exp, hrrImpl,
      Real.log_prod (fun j _ => (hsj j).ne')] at h4
    rw [hGf]
    simp only [infinitePlaceEqNorm]
    linarith
  set Q : (K ≃ₐ[ℚ] K) → ℝ := fun τ => SubringMvPolynomialCondition (InfinitePlace.mk (supIdentity τ)).1 + r * Real.log r
    with hQ
  have hAevalGtElim : ∀ τ, 0 ≤ Q τ := fun τ => hLogEqBy_291 _
  have hSLeUniv : ∑ e, Q (s e) ≤ Nat.card s.ker * ∑ τ, Q τ := by
    rw [← sum_fiberwise (Finset.univ : Finset G) s (fun e => Q (s e)), mul_sum]
    refine sum_le_sum fun τ _ => ?_
    have : ∑ e ∈ (Finset.univ : Finset G) with s e = τ, Q (s e) =
        ((Finset.univ : Finset G).filter fun e => s e = τ).card * Q τ := by
      rw [sum_congr rfl fun e he => by rw [(mem_filter.1 he).2], sum_const, nsmul_eq_mul]
    rw [this]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast univLeCard s τ) (hAevalGtElim τ)
  have hCardIdentity_63 : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ) = n := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have hNatDegreeEqBy_3 : ∑ τ, Q τ ≤ n * (r * (η + Real.log r)) := by
    simp only [hQ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCardIdentity_63]
    linarith [hExteriorPowerMembership]
  have hGcard : Nat.card G = Nat.card s.ker * Nat.card s.range := by
    rw [← Subgroup.index_ker, Subgroup.card_mul_index]
  have hcountImpl : ((Nat.card s.ker : ℝ) * n) ≤ d * Nat.card G := by
    have : Nat.card s.ker * n ≤ d * Nat.card G := by
      rw [hGcard]
      calc Nat.card s.ker * n ≤ Nat.card s.ker * (d * Nat.card s.range) := Nat.mul_le_mul_left _ hdegImpl
        _ = d * (Nat.card s.ker * Nat.card s.range) := by ring
    exact_mod_cast this
  have hr0 : 0 ≤ (r : ℝ) * (η + Real.log r) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg hη (Real.log_natCast_nonneg r))
  calc ∑ e, γ e ≤ ∑ e, Q (s e) := Finset.sum_le_sum fun e _ => hγ e
    _ ≤ Nat.card s.ker * ∑ τ, Q τ := hSLeUniv
    _ ≤ Nat.card s.ker * (n * (r * (η + Real.log r))) :=
        mul_le_mul_of_nonneg_left hNatDegreeEqBy_3 (Nat.cast_nonneg _)
    _ = (Nat.card s.ker * n) * (r * (η + Real.log r)) := by ring
    _ ≤ d * Nat.card G * (r * (η + Real.log r)) := mul_le_mul_of_nonneg_right hcountImpl hr0

end OptimalSubvarieties.MulIdentityElimBoundCondition

end

import P.ArithmeticHyperbolicity.BranchedCovers.Algebraic

noncomputable section

open Set

namespace Arithmetic.MilnorWood.CoversAndRothBounds

open Arithmetic.V.SchemeSetting
open Hyperbolic (DominatesImpl)

variable {k K : Type} [Field k] [Field K] [Algebra k K]

section Products

variable (k) {m : ℕ} (x : Fin m → K)

private def submoduleInProof_82 (E : ℕ) : Submodule k K :=
  Submodule.span k (range fun f : Fin E → Fin m => ∏ l, x (f l))

private def imLmEqReLm (E : ℕ) {J : Type} (b : J → Fin m) (t : J → K) : (Fin E → Fin m) ⊕ J → K :=
  Sum.elim (fun f => ∏ l, x (f l)) fun j => x (b j) ^ E * t j

variable {k x}

private lemma prodMemSubmodule_8 {E : ℕ} (f : Fin E → Fin m) : ∏ l, x (f l) ∈ submoduleInProof_82 k x E :=
  Submodule.subset_span ⟨f, rfl⟩

private lemma mulMemSubmodule_26 {E F : ℕ} {u v : K} (hu : u ∈ submoduleInProof_82 k x E)
    (hvImpl : v ∈ submoduleInProof_82 k x F) : u * v ∈ submoduleInProof_82 k x (E + F) := by
  have h := Submodule.mul_mem_mul hu hvImpl
  rw [submoduleInProof_82, submoduleInProof_82, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨f, rfl⟩, _, ⟨g, rfl⟩, rfl⟩
  exact ⟨Fin.append f g, by simp [Fin.prod_univ_add]⟩

private lemma powMemSubmodule_23 (i : Fin m) (E : ℕ) : x i ^ E ∈ submoduleInProof_82 k x E := by
  simpa using prodMemSubmodule_8 (k := k) (x := x) (fun _ : Fin E => i)

private lemma submoduleMembership_158 : (1 : K) ∈ submoduleInProof_82 k x 0 := by
  simpa using prodMemSubmodule_8 (k := k) (x := x) (Fin.elim0 : Fin 0 → Fin m)

private lemma powMemSubmodule_16 {i : Fin m} {t : K} {e E : ℕ}
    (h : x i ^ e * t ∈ submoduleInProof_82 k x e) (hle : e ≤ E) : x i ^ E * t ∈ submoduleInProof_82 k x E := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hle
  have := mulMemSubmodule_26 (powMemSubmodule_23 (k := k) (x := x) i c) h
  rwa [← mul_assoc, ← pow_add, add_comm c e] at this

end Products

private lemma powMemSubmodule_15 (Y : Model k K) (b : Fin (Y.M + 1)) {t : K}
    (ht : t ∈ Y.chartImpl b) : ∃ e, ∀ E, e ≤ E → Y.x b ^ E * t ∈ submoduleInProof_82 k Y.x E := by
  suffices ∃ e, Y.x b ^ e * t ∈ submoduleInProof_82 k Y.x e from
    this.imp fun e he E hE => powMemSubmodule_16 he hE
  rw [Model.chartImpl] at ht
  induction ht using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    refine ⟨1, ?_⟩
    have h : Y.x b ^ 1 * (Y.x i / Y.x b) = Y.x i ^ 1 := by field_simp [Y.x_ne b]
    rw [h]
    exact powMemSubmodule_23 i 1
  | algebraMap r =>
    refine ⟨0, ?_⟩
    rw [pow_zero, one_mul, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r submoduleMembership_158
  | add u v _ _ hu hvImpl =>
    obtain ⟨e, he⟩ := hu
    obtain ⟨e', heImpl⟩ := hvImpl
    refine ⟨e + e', ?_⟩
    rw [mul_add]
    exact add_mem (powMemSubmodule_16 he (Nat.le_add_right _ _))
      (powMemSubmodule_16 heImpl (Nat.le_add_left _ _))
  | mul u v _ _ hu hvImpl =>
    obtain ⟨e, he⟩ := hu
    obtain ⟨e', heImpl⟩ := hvImpl
    refine ⟨e + e', ?_⟩
    convert mulMemSubmodule_26 he heImpl using 1
    ring

private lemma aevalMemChart (Y : Model k K) (c : Fin (Y.M + 1)) {E : ℕ} {v : K}
    (hvImpl : v ∈ submoduleInProof_82 k Y.x E) : v / Y.x c ^ E ∈ Y.chartImpl c := by
  induction hvImpl using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨f, rfl⟩ := hu
    rw [← Fin.prod_const, ← Finset.prod_div_distrib]
    exact prod_mem fun l _ => Algebra.subset_adjoin ⟨f l, rfl⟩
  | zero => simp
  | add u v _ _ hu hvImpl => rw [add_div]; exact add_mem hu hvImpl
  | smul r u _ hu => rw [smul_div_assoc]; exact Subalgebra.smul_mem _ hu r

private lemma aBound_6 (A : Subalgebra k K) (s : K) : A ≤ localizationAwayMap A s :=
  fun _ h => Algebra.subset_adjoin (mem_insert_of_mem _ h)

private lemma algebraMapMembership_7 (A : Subalgebra k K) (s : K) : s⁻¹ ∈ localizationAwayMap A s :=
  Algebra.subset_adjoin (mem_insert _ _)

private lemma adjoinEqChart (Y : Model k K) {E : ℕ} {J : Type} (b : J → Fin (Y.M + 1))
    (t : J → K) (hdegImpl : ∀ j, Y.x (b j) ^ E * t j ∈ submoduleInProof_82 k Y.x E) (j : J) (htjImpl : t j ≠ 0) :
    Algebra.adjoin k (range fun i => imLmEqReLm Y.x (E + 1) b t i / imLmEqReLm Y.x (E + 1) b t (Sum.inr j)) =
      localizationAwayMap (Y.chartImpl (b j)) (t j) := by
  set σ := imLmEqReLm Y.x (E + 1) b t (Sum.inr j)
  have hσ : σ = Y.x (b j) ^ (E + 1) * t j := rfl
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have key : ∀ v ∈ submoduleInProof_82 k Y.x (E + 1), v / σ ∈ localizationAwayMap (Y.chartImpl (b j)) (t j) := by
      intro v hvImpl
      rw [hσ, div_mul_eq_div_div, div_eq_mul_inv (v / _)]
      exact mul_mem (aBound_6 _ _ (aevalMemChart Y (b j) hvImpl)) (algebraMapMembership_7 _ _)
    rcases i with f | j'
    · exact key _ (prodMemSubmodule_8 _)
    · exact key _ (powMemSubmodule_16 (hdegImpl j') (Nat.le_succ E))
  · set R := Algebra.adjoin k (range fun i => imLmEqReLm Y.x (E + 1) b t i / σ)
    have key : ∀ v ∈ submoduleInProof_82 k Y.x (E + 1), v / σ ∈ R := by
      intro v hvImpl
      induction hvImpl using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨f, rfl⟩ := hu
        exact Algebra.subset_adjoin ⟨Sum.inl f, rfl⟩
      | zero => simp
      | add u v _ _ hu hvImpl => rw [add_div]; exact add_mem hu hvImpl
      | smul r u _ hu => rw [smul_div_assoc]; exact Subalgebra.smul_mem _ hu r
    have hchart : Y.chartImpl (b j) ≤ R := by
      rw [Model.chartImpl, Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have h := key _ (add_comm E 1 ▸ mulMemSubmodule_26 (powMemSubmodule_23 (k := k) i 1) (hdegImpl j))
      have e : Y.x i ^ 1 * (Y.x (b j) ^ E * t j) / σ = Y.x i / Y.x (b j) := by
        rw [hσ]
        field_simp [Y.x_ne (b j), htjImpl]
        ring
      rwa [e] at h
    rw [localizationAwayMap, Algebra.adjoin_le_iff]
    rintro _ (rfl | hu)
    · have e : Y.x (b j) ^ (E + 1) / σ = (t j)⁻¹ := by
        rw [hσ]
        field_simp [Y.x_ne (b j), htjImpl]
      have h := key _ (powMemSubmodule_23 (k := k) (b j) (E + 1))
      rwa [e] at h
    · exact hchart hu

private lemma valuationBound_98 (O : ValuationSubring K) {u v : K} (hvImpl : v ≠ 0)
    (h : u / v ∈ O) : O.valuation u ≤ O.valuation v := by
  have h1 := (O.valuation_le_one_iff _).2 h
  calc O.valuation u = O.valuation (u / v) * O.valuation v := by
        rw [← map_mul, div_mul_cancel₀ _ hvImpl]
    _ ≤ 1 * O.valuation v := mul_le_mul_left h1 _
    _ = O.valuation v := one_mul _

private lemma chartMembership_11 (Y : Model k K) (F : ∀ b, Finset (Y.chartImpl b))
    (hF : ∀ b, Ideal.span (F b : Set (Y.chartImpl b)) = ⊤) (O : ValuationSubring K)
    (hO : ∀ a : k, algebraMap k K a ∈ O) : ∃ b, ∃ t ∈ F b, ∀ u ∈ localizationAwayMap (Y.chartImpl b) t, u ∈ O := by
  obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (Y.x i))
    Finset.univ_nonempty
  let O' : Subalgebra k K := { O.toSubring with algebraMap_mem' := hO }
  have hchart : Y.chartImpl c ≤ O' := by
    rw [Model.chartImpl, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    show Y.x i / Y.x c ∈ O
    have hc0 : O.valuation (Y.x c) ≠ 0 := (Valuation.ne_zero_iff _).2 (Y.x_ne c)
    rw [← O.valuation_le_one_iff]
    calc O.valuation (Y.x i / Y.x c) = O.valuation (Y.x i) * (O.valuation (Y.x c))⁻¹ := by
          rw [map_div₀, div_eq_mul_inv]
      _ ≤ O.valuation (Y.x c) * (O.valuation (Y.x c))⁻¹ :=
          mul_le_mul_left (hc i (Finset.mem_univ _)) _
      _ = 1 := mul_inv_cancel₀ hc0
  have hunit : ∃ t ∈ F c, O.valuation (t : K) = 1 := by
    by_contra! hno
    let φ : Y.chartImpl c →+* O :=
      { toFun := fun u => ⟨u, hchart u.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hle : Ideal.span (F c : Set (Y.chartImpl c)) ≤ (IsLocalRing.maximalIdeal O).comap φ := by
      rw [Ideal.span_le]
      intro t ht
      show φ t ∈ IsLocalRing.maximalIdeal O
      rw [ValuationSubring.valuation_lt_one_iff]
      exact lt_of_le_of_ne (O.valuation_le_one (φ t)) (hno t ht)
    rw [hF c] at hle
    have h1 : φ 1 ∈ IsLocalRing.maximalIdeal O := hle Submodule.mem_top
    rw [map_one] at h1
    exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  obtain ⟨t, ht, hvImpl⟩ := hunit
  refine ⟨c, t, ht, fun u hu => ?_⟩
  have hle : localizationAwayMap (Y.chartImpl c) t ≤ O' := by
    rw [localizationAwayMap, Algebra.adjoin_le_iff]
    rintro _ (rfl | hv')
    · show (t : K)⁻¹ ∈ O
      rw [← O.valuation_le_one_iff, map_inv₀, hvImpl, inv_one]
    · exact hchart hv'
  exact hle hu

private lemma valueEqZero_1361 {ι : Type} [Fintype ι] (i₀ : ι) :
    ∃ (M : ℕ) (τ : ι ≃ Fin (M + 1)), τ i₀ = 0 := by
  have h : Fintype.card ι = Fintype.card ι - 1 + 1 :=
    (Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨i₀⟩)).symm
  let τ₀ : ι ≃ Fin (Fintype.card ι - 1 + 1) := (Fintype.equivFin ι).trans (finCongr h)
  exact ⟨_, τ₀.trans (Equiv.swap (τ₀ i₀) 0), by simp⟩

theorem idealSpan_15 : ModelSubalgebraCondition := by
  intro k K _ _ _ Y P hP
  classical
  have htop : ∀ b, Ideal.span {s : Y.chartImpl b | (s : K) ≠ 0 ∧ P (localizationAwayMap (Y.chartImpl b) s)} = ⊤ := by
    intro b
    by_contra hNeInProof
    obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ hNeInProof
    obtain ⟨s, hs, hPs⟩ := hP b ⟨q, hq.isPrime⟩ hq
    refine hs (hle (Ideal.subset_span ⟨fun h0 => hs ?_, hPs⟩))
    rw [show s = 0 from Subtype.ext h0]
    exact q.zero_mem
  choose F hFsub hEquivFinIdentity_3 using fun b => (Ideal.span_eq_top_iff_finite _).1 (htop b)
  choose deg hdegImpl using fun b (t : Y.chartImpl b) => powMemSubmodule_15 Y b t.2
  set E := ∑ b, ∑ t ∈ F b, deg b t
  have hSupportIdentity_2 : ∀ b, ∀ t ∈ F b, deg b t ≤ E := fun b t ht =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht).trans
      (Finset.single_le_sum (f := fun b => ∑ t ∈ F b, deg b t) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ b))
  let J := Σ b, {t // t ∈ F b}
  let w := imLmEqReLm Y.x (E + 1) (fun j : J => j.1) fun j => (j.2.1 : K)
  have hNeInProof : ∀ j : J, (j.2.1 : K) ≠ 0 := fun j => (hFsub j.1 j.2.2).1
  have infinitePlaceInProof_41 : ∀ j : J,
      Algebra.adjoin k (range fun i => w i / w (Sum.inr j)) = localizationAwayMap (Y.chartImpl j.1) j.2.1 :=
    fun j => adjoinEqChart Y _ _ (fun j => hdegImpl _ _ _ (hSupportIdentity_2 _ _ j.2.2)) j (hNeInProof j)
  have hσ : ∀ j : J, w (Sum.inr j) ≠ 0 := fun j => mul_ne_zero (pow_ne_zero _ (Y.x_ne _)) (hNeInProof j)
  obtain ⟨M', τ, hτ⟩ := valueEqZero_1361 (ι := (Fin (E + 1) → Fin (Y.M + 1)) ⊕ J)
    (Sum.inl fun _ => 0)
  have tendstoAtTop_25 : ∀ j, τ.symm (τ (Sum.inr j)) = Sum.inr j := fun j => τ.symm_apply_apply _
  refine ⟨M', Fintype.card J, w ∘ τ.symm, fun j => τ (Sum.inr ((Fintype.equivFin J).symm j)),
    ?_, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, ← hτ, τ.symm_apply_apply]
    simp [w, imLmEqReLm, Y.x_zero]
  · have hrange : range (w ∘ τ.symm) = range w := EquivLike.range_comp w τ.symm
    rw [hrange, eq_top_iff, ← Y.adjoin_x]
    refine IntermediateField.adjoin.mono _ _ _ ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨Sum.inl (Fin.cons i fun _ => 0), ?_⟩
    simp [w, imLmEqReLm, Fin.prod_univ_succ, Y.x_zero]
  · intro i O hO
    obtain ⟨b, t, ht, hsub⟩ := chartMembership_11 Y F hEquivFinIdentity_3 O hO
    refine ⟨Fintype.equivFin J ⟨b, t, ht⟩, ?_⟩
    simp only [Function.comp_apply, Equiv.symm_apply_apply, tendstoAtTop_25]
    refine valuationBound_98 O (hσ _) (hsub _ ?_)
    rw [← infinitePlaceInProof_41 ⟨b, t, ht⟩]
    exact Algebra.subset_adjoin ⟨τ.symm i, rfl⟩
  · intro j
    simp only [Function.comp_apply, tendstoAtTop_25]
    refine ⟨hσ _, ?_⟩
    have hr : insertDistinct_2 k (w ∘ τ.symm) (w (Sum.inr ((Fintype.equivFin J).symm j))) =
        Algebra.adjoin k (range fun i => w i / w (Sum.inr ((Fintype.equivFin J).symm j))) := by
      rw [insertDistinct_2]
      congr 1
      exact EquivLike.range_comp (fun i => w i / w (Sum.inr ((Fintype.equivFin J).symm j))) τ.symm
    rw [hr, infinitePlaceInProof_41]
    exact (hFsub _ ((Fintype.equivFin J).symm j).2.2).2

end Arithmetic.MilnorWood.CoversAndRothBounds

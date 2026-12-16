module
public import P.BombieriLangHeights.IdealSheafHeights.ExplicitInequalities

@[expose] public section

noncomputable section
namespace Arithmetic.CharZeroIntermediateFieldCondition_4
open Arithmetic.V.EffectiveForm

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : AlgOfSize g y x)
    (hg : g ≤ g') : AlgOfSize g' y x := by
  unfold AlgOfSize Exceptional Bounded at *
  obtain ⟨H, hH, ⟨hd, hs⟩, hx⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hs.trans (Nat.pow_le_pow_right two_pos hg)⟩, hx⟩

private theorem algOfSize_3 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize g y (y i) := by
  classical
  have hNeInProof : (MvPolynomial.X none - MvPolynomial.X (some i) : MvPolynomial (Option τ) ℤ) ≠ 0 :=
    sub_ne_zero.mpr fun h => Option.some_ne_none i (MvPolynomial.X_injective h).symm
  have hdegImpl : (MvPolynomial.X none - MvPolynomial.X (some i) : MvPolynomial (Option τ) ℤ).totalDegree ≤ g :=
    (MvPolynomial.totalDegree_sub _ _).trans (by
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X, max_self]
      exact hg)
  have hcard : (MvPolynomial.X none - MvPolynomial.X (some i) : MvPolynomial (Option τ) ℤ).support.card ≤ 2 := by
    refine (Finset.card_le_card (MvPolynomial.support_sub _ _ _)).trans ((Finset.card_union_le _ _).trans ?_)
    simp [MvPolynomial.support_X]
  have hcoeff : ∀ a, ((MvPolynomial.X none - MvPolynomial.X (some i) : MvPolynomial (Option τ) ℤ).coeff a).natAbs ≤ 1 :=
    fun a => by
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
      split_ifs <;> simp
  have hsum : ∑ a ∈ (MvPolynomial.X none - MvPolynomial.X (some i) : MvPolynomial (Option τ) ℤ).support,
      ((MvPolynomial.X none - MvPolynomial.X (some i) : MvPolynomial (Option τ) ℤ).coeff a).natAbs ≤ 2 ^ g :=
    calc _ ≤ ∑ _a ∈ (MvPolynomial.X none - MvPolynomial.X (some i) : MvPolynomial (Option τ) ℤ).support, 1 :=
          Finset.sum_le_sum fun a _ => hcoeff a
      _ ≤ 2 ^ 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]; exact hcard
      _ ≤ 2 ^ g := Nat.pow_le_pow_right two_pos hg
  have logHeightLeFinrank : MvPolynomial.aeval (fun o : Option τ => o.elim (y i) y)
      (MvPolynomial.X none - MvPolynomial.X (some i) : MvPolynomial (Option τ) ℤ) = 0 := by
    rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact sub_self _
  unfold AlgOfSize Exceptional Bounded
  exact ⟨_, hNeInProof, ⟨hdegImpl, hsum⟩, logHeightLeFinrank⟩

private theorem arithmeticInProof_267 {E : FieldCharZeroCharZeroQuotData} {O : ValuationSubring E.K} {L L' : Set E.K} {g g' : ℕ} {ι : Type}
    {ξ : ι → E.K} {R : Subalgebra ℚ E.K} (h : CharZeroModelCondition E O L g ξ R) (hL : L' ⊆ L) (hg : g' ≤ g) :
    CharZeroModelCondition E O L' g' ξ R :=
  ⟨h.1, h.2.1, fun s hs heightLeFinrank hO => h.2.2.1 s (hL hs) (algOfSize heightLeFinrank hg) hO, fun D hD =>
    ⟨(h.2.2.2 D hD).1, fun s hs heightLeFinrank => (h.2.2.2 D hD).2 s (hL hs) (algOfSize heightLeFinrank hg)⟩⟩

private theorem derivationSubalgebra {E : FieldCharZeroCharZeroQuotData} {O : ValuationSubring E.K} (hq : ∀ q : ℚ, (q : E.K) ∈ O) {L : Set E.K}
    (hL : L ⊆ (⊥ : Subalgebra ℚ E.K)) (g : ℕ) {ι : Type} (ξ : ι → E.K) : CharZeroModelCondition E O L g ξ ⊥ := by
  have hD : ∀ (D : Derivation ℚ E.K E.K) (r : E.K), r ∈ (⊥ : Subalgebra ℚ E.K) → D r = 0 := by
    intro D r hr
    obtain ⟨q, rfl⟩ := Algebra.mem_bot.mp hr
    exact D.map_algebraMap q
  refine ⟨Subalgebra.fg_bot, fun r hr => ?_, fun s hs _ _ => hL hs, fun D _ =>
    ⟨fun r hr => ?_, fun s hs _ => ?_⟩⟩
  · obtain ⟨q, rfl⟩ := Algebra.mem_bot.mp hr
    simpa using hq q
  · rw [hD D r hr]
    exact isIntegral_zero
  · rw [hD D s (hL hs), zero_div]
    exact isIntegral_zero

private theorem genSubsetSubalgebra {K : Type} [Field K] [CharZero K] (c : Fin 0 → K) :
    (gen c : Set K) ⊆ (⊥ : Subalgebra ℚ K) := by
  intro x hx
  rw [SetLike.mem_coe, gen, Set.range_eq_empty, IntermediateField.adjoin_empty, IntermediateField.mem_bot] at hx
  exact Algebra.mem_bot.mpr hx

private theorem isAlgebraicIdentity_6 {K γ : Type} [Field K] [CharZero K] (c : γ → K) (S : Set K)
    (h : Set.range c = S) : {x | IsAlgebraic (gen c) x} = {x : K | IsAlgebraic (Algebra.adjoin ℚ S) x} := by
  ext x
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← h]
  exact IntermediateField.isAlgebraic_adjoin_iff

private theorem isAlgebraicAdjoin_40 {K : Type} [Field K] [CharZero K] {S T : Set K}
    (h : ∀ x ∈ S, IsAlgebraic (Algebra.adjoin ℚ T) x) {a : K} (ha : IsAlgebraic (Algebra.adjoin ℚ S) a) :
    IsAlgebraic (Algebra.adjoin ℚ T) a :=
  ha.adjoin_of_forall_isAlgebraic fun x hx => h x hx.1

private theorem isAlgebraicIntermediateField_7 {K : Type} [Field K] [CharZero K] {S : Set K} {x : K}
    (hx : x ∈ Algebra.adjoin ℚ S) : IsAlgebraic (Algebra.adjoin ℚ S) x :=
  isAlgebraic_algebraMap (⟨x, hx⟩ : Algebra.adjoin ℚ S)

private theorem isAlgebraicAdjoin_7 {K : Type} [Field K] [CharZero K] {S T : Set K} (h : S ⊆ T) {x : K}
    (hx : IsAlgebraic (Algebra.adjoin ℚ S) x) : IsAlgebraic (Algebra.adjoin ℚ T) x :=
  hx.tower_top_of_subalgebra_le (Algebra.adjoin_mono h)

private theorem mulBoundInProof_35 {G : ℕ → ℕ} (h : ValuationCondition G) (b : ℕ) : 2 * b ≤ G b :=
  calc 2 * b ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := h.2 b

theorem liftCondition_139 : LiftCondition_221 := by
  intro G G' hJImpl _ hA hS E _ O g hq hy hcard
  classical
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card E.τ = n := ⟨_, rfl⟩
  have hidImpl : id ≤ G := fun b => (by omega : b ≤ 2 * b).trans (mulBoundInProof_35 hJImpl.1 b)
  have hmono : Monotone fun m => G^[m] g := fun _ _ h => Function.monotone_iterate_of_id_le hidImpl h g
  have hgeImpl : ∀ m, g ≤ G^[m] g := fun m => Function.id_le_iterate_of_id_le hidImpl m g
  have hP : ∀ s : Finset E.τ, ∃ (ι : Type) (_ : Finite ι) (ξ : ι → E.K) (R : Subalgebra ℚ E.K),
      AlgebraicIndependent ℚ ξ ∧ (∀ j, IsAlgebraic (Algebra.adjoin ℚ (E.y '' s)) (ξ j)) ∧
      (∀ i ∈ s, IsAlgebraic (Algebra.adjoin ℚ (Set.range ξ)) (E.y i)) ∧
      (∀ j, AlgOfSize (G^[2 * n] g) E.y (ξ j)) ∧
      CharZeroModelCondition E O {x | IsAlgebraic (Algebra.adjoin ℚ (E.y '' s)) x} (G^[2 * (n - s.card)] g) ξ R := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨R, hR⟩ := hA E O (G^[2 * n] g) (Fin 0) (Fin 0) Fin.elim0 Fin.elim0 ⊥ hq
        ⟨hcard.trans (hgeImpl _), by simp, fun l => l.elim0⟩ (derivationSubalgebra hq (genSubsetSubalgebra _) _ _)
      rw [isAlgebraicIdentity_6 _ (E.y '' ((∅ : Finset E.τ) : Set E.τ)) (by simp)] at hR
      refine ⟨Fin 0, inferInstance, Fin.elim0, R, algebraicIndependent_empty_type, fun j => j.elim0,
        by simp, fun j => j.elim0, ?_⟩
      rw [Finset.card_empty, Nat.sub_zero]
      exact hR
    | insert a s ha ih =>
      obtain ⟨ι, _, ξ, R, hind, hξ, hAevalIdentity_60, heightLeFinrank, hR⟩ := ih
      have hcs : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
      have hle : (insert a s).card ≤ n := hn ▸ Finset.card_le_univ _
      obtain ⟨k, hk⟩ : ∃ k, n - (insert a s).card = k := ⟨_, rfl⟩
      have hk' : n - s.card = k + 1 := by omega
      have hknImpl : k + 1 ≤ n := by omega
      have hg1 : 1 ≤ g := by omega
      rw [hk'] at hR
      have e2 : G^[2 * (k + 1)] g = G (G^[2 * k + 1] g) := by
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Function.iterate_succ_apply']
      have e1 : G^[2 * k + 1] g = G (G^[2 * k] g) := Function.iterate_succ_apply' _ _ _
      let c : Option s → E.K := fun o => o.elim (E.y a) fun i => E.y i
      have hrs : Set.range (c ∘ some) = E.y '' (s : Set E.τ) := by
        ext x
        simp [c]
      have hrc : Set.range c = E.y '' ((insert a s : Finset E.τ) : Set E.τ) := by
        ext x
        simp [c, Option.exists]
        exact or_congr_left eq_comm
      have hfam : ∀ m, g ≤ m → E.FamImpl m c := by
        intro m hm
        refine ⟨hcard.trans hm, ?_, fun l => ?_⟩
        · simp only [Fintype.card_option, Fintype.card_coe]
          omega
        · cases l with
          | none => exact algOfSize_3 E.y a (hg1.trans hm)
          | some i => exact algOfSize_3 E.y i (hg1.trans hm)
      have addBoundCls : Transcendental (Algebra.adjoin ℚ (E.y '' (s : Set E.τ))) (E.y a) :=
        E.indep.transcendental_adjoin (by simpa using ha)
      have htrImpl : Transcendental (gen (c ∘ some)) (c none) := by
        have : Transcendental (Algebra.adjoin ℚ (Set.range (c ∘ some))) (c none) := by
          rw [hrs]
          exact addBoundCls
        exact IntermediateField.transcendental_adjoin_iff.mpr this
      have hR1 : CharZeroModelCondition E O {x | IsAlgebraic (gen (c ∘ some)) x} (G (G^[2 * k + 1] g)) ξ R := by
        rw [isAlgebraicIdentity_6 _ _ hrs, ← e2]
        exact hR
      obtain ⟨α, R', hα, hHR_9, hR'⟩ := hS E O (G^[2 * k + 1] g) s ι c ξ R hq (hfam _ (hgeImpl _)) htrImpl hR1
      obtain ⟨R'', hR''⟩ := hA E O (G^[2 * k] g) (Option s) (Option ι) c _ R' hq (hfam _ (hgeImpl _))
        (by rw [← e1]; exact hR')
      have hα' : IsAlgebraic (Algebra.adjoin ℚ (E.y '' (s : Set E.τ))) α := by
        rw [← hrs]
        exact IntermediateField.isAlgebraic_adjoin_iff.mp hα
      have hAlgOfSizeIdentity_65 : AlgOfSize (G^[2 * (k + 1)] g) E.y (E.y a - α) := e2 ▸ hHR_9
      have hR'' : CharZeroModelCondition E O {x | IsAlgebraic (gen c) x} (G^[2 * k] g)
          (fun o : Option ι => o.elim (E.y a - α) ξ) R'' := hR''
      have hsub : E.y '' (s : Set E.τ) ⊆ E.y '' ((insert a s : Finset E.τ) : Set E.τ) :=
        Set.image_mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
      have hya : E.y a ∈ E.y '' ((insert a s : Finset E.τ) : Set E.τ) := ⟨a, by simp, rfl⟩
      have haddImpl : ∀ T : Set E.K, E.y a - α ∈ T → α ∈ T → E.y a ∈ Algebra.adjoin ℚ T := fun T h1 h2 => by
        simpa using add_mem (Algebra.subset_adjoin h1) (Algebra.subset_adjoin h2)
      refine ⟨Option ι, inferInstance, fun o => o.elim (E.y a - α) ξ, R'', ?_, ?_, ?_, ?_, ?_⟩
      · refine AlgebraicIndependent.option_iff.mpr ⟨hind, fun halg => addBoundCls ?_⟩
        have h1 : IsAlgebraic (Algebra.adjoin ℚ (E.y '' (s : Set E.τ))) (E.y a - α) :=
          isAlgebraicAdjoin_40 (by rintro _ ⟨j, rfl⟩; exact hξ j) halg
        refine isAlgebraicAdjoin_40 (S := {E.y a - α, α}) ?_ (isAlgebraicIntermediateField_7 (haddImpl _ (by simp) (by simp)))
        rintro x (rfl | rfl)
        · exact h1
        · exact hα'
      · rintro (_ | j)
        · refine isAlgebraicAdjoin_40 (S := {E.y a, α}) ?_
            (isAlgebraicIntermediateField_7 (sub_mem (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp))))
          rintro x (rfl | rfl)
          · exact isAlgebraicIntermediateField_7 (Algebra.subset_adjoin hya)
          · exact isAlgebraicAdjoin_7 hsub hα'
        · exact isAlgebraicAdjoin_7 hsub (hξ j)
      · have hRangeEqBy_27 : Set.range ξ ⊆ Set.range fun o : Option ι => o.elim (E.y a - α) ξ := by
          rintro _ ⟨j, rfl⟩
          exact ⟨some j, rfl⟩
        have hs' : ∀ i ∈ s, IsAlgebraic (Algebra.adjoin ℚ (Set.range fun o : Option ι => o.elim (E.y a - α) ξ))
            (E.y i) := fun i hi => isAlgebraicAdjoin_7 hRangeEqBy_27 (hAevalIdentity_60 i hi)
        have hHsIdentity_2 := isAlgebraicAdjoin_40 (by rintro _ ⟨i, hi, rfl⟩; exact hs' i hi) hα'
        intro i hi
        rcases Finset.mem_insert.mp hi with h | hi
        · rw [h]
          refine isAlgebraicAdjoin_40 (S := {E.y a - α, α}) ?_ (isAlgebraicIntermediateField_7 (haddImpl _ (by simp) (by simp)))
          rintro x (rfl | rfl)
          · exact isAlgebraicIntermediateField_7 (Algebra.subset_adjoin ⟨none, rfl⟩)
          · exact hHsIdentity_2
        · exact hs' i hi
      · rintro (_ | j)
        · exact algOfSize hAlgOfSizeIdentity_65 (hmono (by omega))
        · exact heightLeFinrank j
      · rw [hk, ← isAlgebraicIdentity_6 c _ hrc]
        exact hR''
  obtain ⟨ι, hι, ξ, R, hind, -, hAevalIdentity_60, heightLeFinrank, hR⟩ := hP Finset.univ
  have hbound : G^[2 * n] g ≤ G' g := by
    have hj := hJImpl.2 g
    rw [Function.iterate_one] at hj
    refine (hmono ?_).trans hj
    calc 2 * n ≤ G g := (by omega : 2 * n ≤ 2 * g).trans (mulBoundInProof_35 hJImpl.1 g)
      _ = G^[1] g := rfl
      _ ≤ G^[99] g := hmono (by norm_num)
  have hzeroImpl : n - (Finset.univ : Finset E.τ).card = 0 := by simp [Finset.card_univ, hn]
  rw [hzeroImpl, mul_zero, Function.iterate_zero, id] at hR
  refine ⟨ι, hι, ξ, R, ?_, fun j => algOfSize (heightLeFinrank j) hbound, arithmeticInProof_267 hR (fun x _ => ?_) le_rfl⟩
  · refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hind, ⟨fun x => ?_⟩⟩
    refine isAlgebraicAdjoin_40 (S := Set.range E.y) ?_ (hy.isAlgebraic.isAlgebraic x)
    rintro _ ⟨i, rfl⟩
    exact hAevalIdentity_60 i (Finset.mem_univ i)
  · have hu : E.y '' ((Finset.univ : Finset E.τ) : Set E.τ) = Set.range E.y := by
      ext
      simp
    show IsAlgebraic (Algebra.adjoin ℚ (E.y '' ((Finset.univ : Finset E.τ) : Set E.τ))) x
    rw [hu]
    exact hy.isAlgebraic.isAlgebraic x

end Arithmetic.CharZeroIntermediateFieldCondition_4

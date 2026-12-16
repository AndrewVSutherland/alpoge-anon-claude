import P.TranscendenceValuations.MordellLangCurves.AffineHeight
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit
open NumberField Height Module FunctionFieldHeights ENNReal
noncomputable section

section
variable {ι ι' B κ : Type} [Fintype ι] [Fintype ι'] [Fintype B] [Fintype κ]
def LogFinrankCondition_4 (j : B → AlgebraicClosureCarrier) (u : B → κ → AlgebraicClosureCarrier) (c : ℝ) : Prop := ∃ (K : modularFormCard) (j' : B → K.F) (u' : B → κ → K.F),
  (∀ β, j β = j' β) ∧ (∀ β i, u β i = u' β i) ∧ (∀ β, j' β ≠ 0 ∧ ∀ i, u' β i ≠ 0) ∧
    ∀ a b, sumIdentity_5 (fun w => Real.log (idealEqLog w)) j' u' a b ≤ c * finrank ℚ K.F
theorem genOneNeZeroGt : LogFinrankCondition_4 (fun _ : Unit => 1) (fun _ (_ : Unit) => 1) 0 := ⟨modularFormCard.gen fun _ : Unit => 1, fun _ => 1, fun _ _ => 1, fun _ => rfl, fun _ _ => rfl,
  fun _ => ⟨one_ne_zero, fun _ => one_ne_zero⟩, fun a b => by simp [sumIdentity_5]⟩
theorem valuePos_83 {F : Type} [Field F] (w : F → ℝ) (hw : ∀ x, x ≠ 0 → 0 < w x) {a : ι → F} (ha : a ≠ 0) :
    0 < ⨆ i, w (a i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  exact (hw _ hi).trans_le (le_ciSup (f := fun i => w (a i)) (Finite.bddAbove_range _) i)
theorem oneBound_75 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (N : ℕ) : w N ≤ 1 := by
  induction N with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact (w.add_le _ _).trans (max_le ih (map_one w).le)
theorem finitePlaceFilter {F : Type} [Field F] [NumberField F] (j : B → F) (u : B → κ → F) (h0 : ∀ β, j β ≠ 0 ∧ ∀ i, u β i ≠ 0) :
    ∀ᶠ w : FinitePlace F in Filter.cofinite, ∀ β, w (j β) = 1 ∧ ∀ i, w (u β i) = 1 :=
  Filter.eventually_all.2 fun β => (Filter.eventually_cofinite.2 (heightOneSpectrumDistinct_2 (h0 β).1)).and
    (Filter.eventually_all.2 fun i => Filter.eventually_cofinite.2 (heightOneSpectrumDistinct_2 ((h0 β).2 i)))
theorem logHeightBound_33 {F : Type} [Field F] [NumberField F] {a : ι → F} {b : ι' → F} (ha : a ≠ 0) (hb : b ≠ 0) (j : B → F)
    (u : B → κ → F) (h0 : ∀ β, j β ≠ 0 ∧ ∀ i, u β i ≠ 0) (c : ℝ) (hc : ∀ a b, sumIdentity_5 prodIdentity_5 j u a b ≤ c) (r M N : ℕ) (hN : 0 < N)
    (hi : ∀ v : InfinitePlace F, ∃ β, ⨆ i, v (a i) ≤ N * (v (j β ^ r) * ⨆ i, v (b i)))
    (hf : ∀ w : FinitePlace F, ∃ β, w N * ⨆ i, w (a i) ≤ w (j β ^ r) * ⨆ i, w (b i)) (W W' : Finset (FinitePlace F))
    (hW : ∀ w ∈ W, ∃ β, ⨆ i, w (a i) ≤ w (j β ^ r * (sInfProdIdentity w : F) ^ (r + M)) * ⨆ i, w (b i))
    (hW' : ∀ w ∉ W', ∃ β, (∀ i, w (u β i) = 1) ∧ ⨆ i, w (a i) ≤ w (j β ^ r) * ⨆ i, w (b i)) :
    logHeight a + M * ∑ w ∈ W, prodIdentity_5 w ≤ logHeight b + r * c + 2 * finrank ℚ F * Real.log N + r * ∑ w ∈ W', prodIdentity_5 w := by
  classical
  have inlInr_2 : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have tendstoGtAtTop : (0 : ℝ) ≤ r := r.cast_nonneg
  have key : ∀ w : FinitePlace F, ∃ β, Real.log (⨆ i, w (a i)) + M * (if w ∈ W then prodIdentity_5 w else 0) ≤
      Real.log (⨆ i, w (b i)) + r * (Real.log (w (j β)) - if ∃ i, w (u β i) ≠ 1 then prodIdentity_5 w else 0) - Real.log (w N) +
        r * (if w ∈ W' then prodIdentity_5 w else 0) := fun w => by
    have p : ∀ x, x ≠ 0 → 0 < w x := fun x => FinitePlace.pos_iff.2
    have pa := valuePos_83 w p ha
    have pb := valuePos_83 w p hb
    have analyticAtInProof := (logLeProdIdentity w).2.2.le
    have lamIdentity := Real.log_nonpos (p _ inlInr_2).le (oneBound_75 w N)
    have e1 : ∀ β, r * (if ∃ i, w (u β i) ≠ 1 then prodIdentity_5 w else 0) ≤ r * prodIdentity_5 w := fun β =>
      mul_le_mul_of_nonneg_left (by split_ifs; exacts [le_rfl, analyticAtInProof]) tendstoGtAtTop
    have e2 : 0 ≤ r * (if w ∈ W' then prodIdentity_5 w else 0) := mul_nonneg tendstoGtAtTop (by split_ifs; exacts [analyticAtInProof, le_rfl])
    by_cases h1 : w ∈ W
    · obtain ⟨β, h⟩ := hW w h1
      have c0 := p _ (Nat.cast_ne_zero.2 (primeIff_2 w).1.ne_zero)
      have j0Impl := p _ (h0 β).1
      replace h := Real.log_le_log pa h
      rw [map_mul, map_pow, map_pow, Real.log_mul (by positivity) pb.ne', Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, show Real.log (w (sInfProdIdentity w : F)) = -prodIdentity_5 w from (neg_neg _).symm] at h
      refine ⟨β, ?_⟩
      rw [if_pos h1]; push_cast at h; linarith [e1 β]
    rw [if_neg h1]
    by_cases h2 : w ∈ W'
    · obtain ⟨β, h⟩ := hf w
      have j0Impl := p _ (h0 β).1
      replace h := Real.log_le_log (mul_pos (p _ inlInr_2) pa) h
      rw [map_pow, Real.log_mul (p _ inlInr_2).ne' pa.ne', Real.log_mul (by positivity) pb.ne', Real.log_pow] at h
      refine ⟨β, ?_⟩
      rw [if_pos h2]; linarith [e1 β]
    · obtain ⟨β, hu, h⟩ := hW' w h2
      have j0Impl := p _ (h0 β).1
      replace h := Real.log_le_log pa h
      rw [map_pow, Real.log_mul (by positivity) pb.ne', Real.log_pow] at h
      refine ⟨β, ?_⟩
      rw [if_neg fun ⟨i, e⟩ => e (hu i)]; linarith
  choose β hβ using key
  choose α hα using hi
  have nIdentity_3 : ∀ v : InfinitePlace F, v N = N := fun v => by rw [← v.norm_embedding_eq]; simp
  have inf : ∀ v : InfinitePlace F, v.mult * Real.log (⨆ i, v (a i)) ≤ v.mult * Real.log (v N) +
      r * (v.mult * Real.log (v (j (α v)))) + v.mult * Real.log (⨆ i, v (b i)) := fun v => by
    have p : ∀ x, x ≠ 0 → 0 < v x := fun x => InfinitePlace.pos_iff.2
    have pb := valuePos_83 v p hb
    have j0Impl := p _ (h0 (α v)).1
    have h := Real.log_le_log (valuePos_83 v p ha) (hα v)
    rw [map_pow, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) pb.ne', Real.log_pow] at h
    rw [nIdentity_3]; linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg v.mult)]
  obtain ⟨fa, singleIdentity⟩ := supportEqInfinitePlace ha
  obtain ⟨fb, evalIdentity⟩ := supportEqInfinitePlace hb
  have fj := Filter.eventually_cofinite.1 (finitePlaceFilter j u h0)
  obtain ⟨S, hS⟩ := (((fa.union fb).union
    (fj.union (heightOneSpectrumDistinct_2 inlInr_2))).union (W.finite_toSet.union W'.finite_toSet)).exists_finset
  have matrixInProof_52 := infinitePlaceEqZero_6 inlInr_2
  have argInProof := hc α β
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inl (.inl h)))] at singleIdentity
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inl (.inr h)))] at evalIdentity
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inr (.inr fun e => h (by
    simp only [e, Real.log_one]))))] at matrixInProof_52
  rw [sumIdentity_5, finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inr (.inl fun e => h (by
    simp [e]))))] at argInProof
  replace argInProof : ∑ v : InfinitePlace F, v.mult * Real.log (v (j (α v))) +
    ∑ w ∈ S, (Real.log (w (j (β w))) - if ∃ i, w (u (β w) i) ≠ 1 then prodIdentity_5 w else 0) ≤ c := by convert argInProof
  have s1 := Finset.sum_le_sum (s := S) fun w _ => hβ w
  have s2 := Finset.sum_le_sum (s := Finset.univ) fun v _ => inf v
  have s3Impl : ∑ v : InfinitePlace F, v.mult * Real.log (v N) = finrank ℚ F * Real.log N := by
    simp only [nIdentity_3]; rw [← Finset.sum_mul, ← InfinitePlace.sum_mult_eq]; push_cast; rfl
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 fun w h => (hS w).2 (.inr (.inl h)),
    Finset.inter_eq_right.2 fun w h => (hS w).2 (.inr (.inr h))] at s1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at s2
  linarith [mul_le_mul_of_nonneg_left argInProof tendstoGtAtTop]
theorem modularFormCard.finrankBoundIdentity_59 (K : modularFormCard) (O : TorCondition) (a : ι → K.F) : ∃ x : K.F, ⨆ i, K.finrankBound O (a i) = K.finrankBound O x ∧
    valueGroupInProof O.1 (fun i => (a i : AlgebraicClosureCarrier)) = O.v x := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, by simp, by simp [valueGroupInProof]; rfl⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => K.finrankBound O (a i)
  exact ⟨a i, le_antisymm (ciSup_le hi) (le_ciSup (f := fun i => K.finrankBound O (a i)) (Finite.bddAbove_range _) i),
    le_antisymm (Finset.sup_le fun j _ => (K.resultantBound O _ _).1 (hi j))
      (Finset.le_sup (f := fun i => O.v (a i)) (Finset.mem_univ i))⟩
theorem modularFormCard.finrankBoundIffMul (K : modularFormCard) (O : TorCondition) (a : ι → K.F) (b : ι' → K.F) (x y : K.F) :
    K.finrankBound O x * ⨆ i, K.finrankBound O (a i) ≤ K.finrankBound O y * ⨆ i, K.finrankBound O (b i) ↔
      O.v x * valueGroupInProof O.1 (fun i => (a i : AlgebraicClosureCarrier)) ≤ O.v y * valueGroupInProof O.1 fun i => (b i : AlgebraicClosureCarrier) := by
  obtain ⟨a', h1, h2⟩ := K.finrankBoundIdentity_59 O a
  obtain ⟨b', h3, h4⟩ := K.finrankBoundIdentity_59 O b
  rw [h1, h2, h3, h4, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact K.resultantBound O _ _
theorem LogFinrankCondition_4.lift {j : B → AlgebraicClosureCarrier} {u : B → κ → AlgebraicClosureCarrier} {c : ℝ} (hc : LogFinrankCondition_4 j u c) (K₁ : modularFormCard) :
    ∃ (K : modularFormCard) (j' : B → K.F) (u' : B → κ → K.F), K₁.F ≤ K.F ∧ (j = fun β => (j' β : AlgebraicClosureCarrier)) ∧
      (u = fun β i => (u' β i : AlgebraicClosureCarrier)) ∧ (∀ β, j' β ≠ 0 ∧ ∀ i, u' β i ≠ 0) ∧
      ∀ a b, sumIdentity_5 prodIdentity_5 j' u' a b ≤ c * finrank ℚ K.F := by
  obtain ⟨K₀, j', u', hj, hu, h0, h⟩ := hc
  let : Algebra K₀.F (K₀.submoduleEqTop K₁).F :=
    (IntermediateField.inclusion (le_sup_left : K₀.F ≤ (K₀.submoduleEqTop K₁).F)).toRingHom.toAlgebra
  refine ⟨K₀.submoduleEqTop K₁, fun β => algebraMap K₀.F _ (j' β), fun β i => algebraMap K₀.F _ (u' β i), le_sup_right, funext hj,
    funext₂ hu, fun β => ⟨(map_ne_zero _).2 (h0 β).1, fun i => (map_ne_zero _).2 ((h0 β).2 i)⟩, fun a b =>
      (sumIdentityLeFinrank j' u' h0 _ h a b).trans_eq ?_⟩
  rw [← finrank_mul_finrank ℚ K₀.F (K₀.submoduleEqTop K₁).F]; push_cast; ring
theorem eNNRealBound_6 {a : ι → AlgebraicClosureCarrier} {b : ι' → AlgebraicClosureCarrier} (ha : a ≠ 0) {j : B → AlgebraicClosureCarrier} {u : B → κ → AlgebraicClosureCarrier} {c : ℝ}
    (hc : LogFinrankCondition_4 j u c) (r M N : ℕ) (hN : 0 < N)
    (hi : ∀ v : InfinitePlace AlgebraicClosureCarrier, ∃ β, ⨆ i, v (a i) ≤ N * (v (j β ^ r) * ⨆ i, v (b i)))
    (hf : ∀ O : TorCondition, ∃ β, O.v N * valueGroupInProof O.1 a ≤ O.v (j β ^ r) * valueGroupInProof O.1 b) :
    ENNReal.ofReal (affineHeightImpl a) + M * mvPolynomialEqSubtype {O | ∃ β, valueGroupInProof O.1 a ≤ O.v (j β ^ r * (O.subMemSubmodule : AlgebraicClosureCarrier) ^ (r + M)) * valueGroupInProof O.1 b} ≤
      ENNReal.ofReal (affineHeightImpl b + r * c + 2 * Real.log N) +
        r * mvPolynomialEqSubtype {O | ¬ ∃ β, (∀ i, O.v (u β i) = 1) ∧ valueGroupInProof O.1 a ≤ O.v (j β ^ r) * valueGroupInProof O.1 b} := by
  classical
  have hb : b ≠ 0 := by
    rintro rfl
    obtain ⟨v⟩ : Nonempty (InfinitePlace AlgebraicClosureCarrier) := ⟨.mk (IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosureCarrier) (M := ℂ)).toRingHom⟩
    obtain ⟨β, h⟩ := hi v
    simpa using (valuePos_83 v (fun x => InfinitePlace.pos_iff.2) ha).trans_le h
  obtain ⟨K, j, u, hK, rfl, rfl, h0, hc⟩ := hc.lift ((modularFormCard.gen a).submoduleEqTop (modularFormCard.gen b))
  obtain ⟨a, rfl⟩ : ∃ a' : ι → K.F, a = fun i => (a' i : AlgebraicClosureCarrier) :=
    ⟨fun i => ⟨a i, hK ((le_sup_left : (modularFormCard.gen a).F ≤ _) (modularFormCard.genMembership a i))⟩, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b' : ι' → K.F, b = fun i => (b' i : AlgebraicClosureCarrier) :=
    ⟨fun i => ⟨b i, hK ((le_sup_right : (modularFormCard.gen b).F ≤ _) (modularFormCard.genMembership b i))⟩, rfl⟩
  replace ha : a ≠ 0 := by rintro rfl; exact ha rfl
  replace hb : b ≠ 0 := by rintro rfl; exact hb rfl
  have one : ∀ {τ : Type} [Fintype τ] {x : τ → K.F}, x ≠ 0 → ∀ᶠ w : FinitePlace K.F in Filter.cofinite, ⨆ i, w (x i) = 1 :=
    fun hx => Filter.eventually_cofinite.2 ((supportEqInfinitePlace hx).1.subset fun w h e =>
      h (Real.eq_one_of_pos_of_log_eq_zero (valuePos_83 w (fun x => FinitePlace.pos_iff.2) hx) e))
  have valuationLtOne := Filter.eventually_cofinite.1 ((finitePlaceFilter j u h0).and ((one ha).and (one hb)))
  have dom : ∀ O (y : K.F), ⨆ i, K.finrankBound O (a i) ≤ K.finrankBound O y * ⨆ i, K.finrankBound O (b i) ↔
      valueGroupInProof O.1 (fun i => (a i : AlgebraicClosureCarrier)) ≤ O.v y * valueGroupInProof O.1 fun i => (b i : AlgebraicClosureCarrier) := fun O y => by
    simpa using K.finrankBoundIffMul O a b 1 y
  have un : ∀ O (y : K.F), K.finrankBound O y = 1 ↔ O.v y = 1 := fun O y => by
    simpa [le_antisymm_iff] using and_congr (K.resultantBound O y 1) (K.resultantBound O 1 y)
  have d0 : (0 : ℝ) < finrank ℚ K.F := by exact_mod_cast finrank_pos
  have countableInProof : ∀ W, 0 ≤ K.wt W := fun W => div_nonneg (Finset.sum_nonneg fun w _ => (logLeProdIdentity w).2.2.le) d0.le
  obtain ⟨W, hW, eW⟩ : ∃ W : Finset (FinitePlace K.F), (∀ w ∈ W, ∃ β,
      ⨆ i, w (a i) ≤ w (j β ^ r * (sInfProdIdentity w : K.F) ^ (r + M)) * ⨆ i, w (b i)) ∧ M * mvPolynomialEqSubtype {O | ∃ β,
        valueGroupInProof O.1 (fun i => (a i : AlgebraicClosureCarrier)) ≤ O.v ((j β : AlgebraicClosureCarrier) ^ r * (O.subMemSubmodule : AlgebraicClosureCarrier) ^ (r + M)) *
          valueGroupInProof O.1 fun i => (b i : AlgebraicClosureCarrier)} = M * ENNReal.ofReal (K.wt W) := by
    rcases eq_or_ne M 0 with rfl | hM
    · exact ⟨∅, by simp, by simp⟩
    have : {w : FinitePlace K.F | ∃ β, ⨆ i, w (a i) ≤ w (j β ^ r * (sInfProdIdentity w : K.F) ^ (r + M)) * ⨆ i, w (b i)}.Finite :=
      valuationLtOne.subset fun w ⟨β, h⟩ e => by
        rw [e.2.1, e.2.2, map_mul, map_pow, map_pow, (e.1 β).1, one_pow, one_mul, mul_one] at h
        exact (pow_lt_one₀ (apply_nonneg _ _) (((primeIff_2 w).2 _).2 dvd_rfl) (by omega)).not_ge h
    refine ⟨this.toFinset, fun w h => this.mem_toFinset.1 h, ?_⟩
    rw [← finrankBoundEqENNReal]
    congr 3 with O
    rw [this.mem_toFinset]
    refine exists_congr fun β => ?_
    rw [dom, K.finrankBoundIdentity_27]; simp
  obtain ⟨β₀, -⟩ := hf (Classical.arbitrary TorCondition)
  have f' : {w : FinitePlace K.F | ¬ ∃ β, (∀ i, w (u β i) = 1) ∧ ⨆ i, w (a i) ≤ w (j β ^ r) * ⨆ i, w (b i)}.Finite :=
    valuationLtOne.subset fun w h e => h ⟨β₀, (e.1 _).2, by rw [e.2.1, e.2.2, map_pow, (e.1 _).1, one_pow, one_mul]⟩
  have eW' : mvPolynomialEqSubtype {O | ¬ ∃ β, (∀ i, O.v (u β i) = 1) ∧ valueGroupInProof O.1 (fun i => (a i : AlgebraicClosureCarrier)) ≤ O.v ((j β : AlgebraicClosureCarrier) ^ r) *
      valueGroupInProof O.1 fun i => (b i : AlgebraicClosureCarrier)} = ENNReal.ofReal (K.wt f'.toFinset) := by
    rw [← finrankBoundEqENNReal]
    congr 2 with O
    rw [f'.mem_toFinset]
    refine not_congr (exists_congr fun β => and_congr (forall_congr' fun i => (un O _).symm) ?_)
    rw [dom]; simp
  have m := logHeightBound_33 ha hb j u h0 _ hc r M N hN (fun v => by
      obtain ⟨v, rfl⟩ := InfinitePlace.comap_surjective (K := AlgebraicClosureCarrier) v
      simpa using hi v)
    (fun w => by
      obtain ⟨O, rfl⟩ := K.surjectiveFinrankBound_3 w
      exact (hf O).imp fun β h => (K.finrankBoundIffMul O a b N (j β ^ r)).2 (by simpa using h))
    W f'.toFinset hW fun w h => not_not.1 fun e => h (f'.mem_toFinset.2 e)
  rw [eW, eW', ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast r, ← ENNReal.ofReal_mul M.cast_nonneg,
    ← ENNReal.ofReal_mul r.cast_nonneg, ← ENNReal.ofReal_add (affineHeightNonneg _) (mul_nonneg M.cast_nonneg (countableInProof _))]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  rw [affineHeightEqLogHeight_2, affineHeightEqLogHeight_2, modularFormCard.wt, modularFormCard.wt]
  refine le_of_mul_le_mul_right ?_ d0
  field_simp
  linarith
end

end
end ValuationHeightToolkit

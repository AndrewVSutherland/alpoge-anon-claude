import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.ValuedLeMultiplicative
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.SupIdentity

namespace ComputableAlgebraicNumbers.IdComputablePredTheory

open affineHeightIdeal Filter Polynomial

theorem surjectiveBound : ∃ (g : ℕ → ℤ[X]) (d : ℕ → ℕ), Function.Surjective g ∧ Computable d ∧
    (Computable fun x : ℕ × ℕ => (g x.1).coeff x.2) ∧ ∀ n, (g n).natDegree ≤ d n := by
  obtain ⟨f, hf, hf'⟩ : ∃ f : ℕ → List ℤ, Computable f ∧ ∀ q, f (Encodable.encode q) = q :=
    ⟨fun n => (Encodable.decode n).getD default,
      Computable.option_getD Computable.decode (Computable.const _), by simp⟩
  have hc : ∀ (l : List ℤ) i,
      (∑ i ∈ Finset.range l.length, monomial i (l.getD i 0)).coeff i = l.getD i 0 := by
    intro l i
    simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [List.getD_eq_default _ _ (not_lt.1 h)]
  refine ⟨fun n => ∑ i ∈ Finset.range (f n).length, monomial i ((f n).getD i 0),
    fun n => (f n).length, fun P => ⟨Encodable.encode ((List.range (P.natDegree + 1)).map P.coeff), ?_⟩,
    by fun_prop, by simp only [hc]; fun_prop, fun n => natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_⟩
  · ext i
    rw [hc, hf']
    by_cases h : i < P.natDegree + 1
    · simp [h]
    · rw [List.getD_eq_default _ _ (by simpa using h), coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [hc, List.getD_eq_default _ _ hi.le]

section
variable {Ω : Type} [Field Ω] (g : ℕ → ℤ[X]) (d : ℕ → ℕ)

def SubmoduleMatrixCondition (n : ℕ) : Set Ω := {z | z = 0 ∨ g n ≠ 0 ∧ ((g n).map (Int.castRingHom Ω)).IsRoot z}

def PairCondition (n : ℕ) (v : ℕ → Ω) : Prop := ∀ z, (∃ i < d n + 1, z = v (Nat.pair n i)) ↔ z ∈ SubmoduleMatrixCondition g n

def ixImpl (k : ℕ) : ℕ := Nat.pair k.unpair.1 (min k.unpair.2 (d k.unpair.1))

def SubalgebraMatrixCondition_3 (q : Fin 4 → ℕ) (v : ℕ → Ω) : Prop :=
  v (ixImpl d (q 0)) * v (ixImpl d (q 1)) + v (ixImpl d (q 2)) = v (ixImpl d (q 3))

variable {g d}

theorem PairCondition.congr {n : ℕ} {v w : ℕ → Ω} (h : PairCondition g d n v)
    (e : ∀ i < d n + 1, v (Nat.pair n i) = w (Nat.pair n i)) : PairCondition g d n w := fun z =>
  (exists_congr fun i => and_congr_right fun hi => by rw [e i hi]).trans (h z)

theorem PairCondition.zModIff {k : ℕ} {v : ℕ → Ω} (h : PairCondition g d k.unpair.1 v) :
    v (ixImpl d k) ∈ SubmoduleMatrixCondition g k.unpair.1 := (h _).1 ⟨_, by omega, rfl⟩

theorem pairIdentity_15 {n i : ℕ} (h : i < d n + 1) : ixImpl d (Nat.pair n i) = Nat.pair n i := by
  rw [ixImpl, Nat.unpair_pair, min_eq_left (Nat.le_of_lt_succ h)]

variable [CharZero Ω]

theorem subLeRexp (hd : ∀ n, (g n).natDegree ≤ d n) : ∃ v : ℕ → Ω, ∀ n, PairCondition g d n v := by
  refine ⟨fun k => ((g k.unpair.1).map (Int.castRingHom Ω)).roots.toList.getD k.unpair.2 0,
    fun n z => ?_⟩
  have h1 : ((g n).map (Int.castRingHom Ω)).roots.toList.length ≤ d n := by
    rw [Multiset.length_toList]
    exact (card_roots' _).trans (natDegree_map_le.trans (hd n))
  have h2 : z ∈ SubmoduleMatrixCondition g n ↔ z = 0 ∨ z ∈ ((g n).map (Int.castRingHom Ω)).roots.toList := by
    rw [Multiset.mem_toList, mem_roots',
      Polynomial.map_ne_zero_iff (Int.castRingHom Ω).injective_int]
    rfl
  simp only [Nat.unpair_pair, h2]
  generalize ((g n).map (Int.castRingHom Ω)).roots.toList = l at h1
  constructor
  · rintro ⟨i, -, rfl⟩
    by_cases h : i < l.length
    · right; simp [h]
    · exact Or.inl (List.getD_eq_default _ _ (not_lt.1 h))
  · rintro (rfl | h)
    · exact ⟨d n, by omega, (List.getD_eq_default _ _ h1).symm⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
      exact ⟨i, by omega, by simp [hi]⟩

omit [CharZero Ω] in
theorem pairConditionIff (x : ℕ → {v : ℕ → Ω // ∀ n, PairCondition g d n v}) :
    ∃ y : {v : ℕ → Ω // ∀ n, PairCondition g d n v}, ∀ q, ∃ᶠ n in atTop, (SubalgebraMatrixCondition_3 d q (x n).1 ↔ SubalgebraMatrixCondition_3 d q y.1) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have : ∀ k, ∃ c, ∀ᶠ m in U, (x m).1 (ixImpl d k) = c := by
    intro k
    have hf : (SubmoduleMatrixCondition g k.unpair.1 : Set Ω).Finite :=
      (Set.finite_range fun i : Fin (d k.unpair.1 + 1) => (x 0).1 (Nat.pair k.unpair.1 i)).subset
        fun z hz => by
          obtain ⟨i, hi, rfl⟩ := ((x 0).2 _ z).2 hz
          exact ⟨⟨i, hi⟩, rfl⟩
    obtain ⟨c, -, hc⟩ := (Ultrafilter.eventually_exists_mem_iff (f := U)
      (P := fun c m => (x m).1 (ixImpl d k) = c) hf).1
      (Eventually.of_forall fun m => ⟨_, ((x m).2 _).zModIff, rfl⟩)
    exact ⟨c, hc⟩
  choose y hy using this
  have hy' : ∀ k, ∀ᶠ m in U, (x m).1 (ixImpl d k) = y (ixImpl d k) := fun k => by
    have := hy (ixImpl d k)
    rwa [show ixImpl d (ixImpl d k) = ixImpl d k from pairIdentity_15 (by omega)] at this
  refine ⟨⟨y, fun n => ?_⟩, fun q => Frequently.filter_mono (Eventually.frequently ?_)
    (Ultrafilter.of_le atTop)⟩
  · obtain ⟨m, hm⟩ := (eventually_all.2 fun i : Fin (d n + 1) => hy (Nat.pair n i)).exists
    exact ((x m).2 n).congr fun i hi => by rw [← hm ⟨i, hi⟩, pairIdentity_15 hi]
  · filter_upwards [eventually_all.2 fun j => hy' (q j)] with m hm
    simp only [SubalgebraMatrixCondition_3, hm]

end

theorem pairConditionGt {g : ℕ → ℤ[X]} {d : ℕ → ℕ} (h1 : Computable d)
    (h2 : Computable fun x : ℕ × ℕ => (g x.1).coeff x.2) (hd : ∀ n, (g n).natDegree ≤ d n) :
    ComputableEncodeBoundCondition fun n _ _ v => PairCondition g d n v := by
  have a0 : ComputablePred fun n => g n ≠ 0 :=
    (computablePredGt_3 (r := fun n i => (g n).coeff i = 0) (computablePredIdentity h2 (const 0))
      (l := fun n => List.range (d n + 1)) (by fun_prop)).not.of_eq fun n => not_congr
      ⟨fun h => Polynomial.ext fun i => by
        by_cases hi : i < d n + 1
        · exact h i (List.mem_range.2 hi)
        · exact coeff_eq_zero_of_natDegree_lt (by have := hd n; omega), fun h => by simp [h]⟩
  have a1 := ((ComputableEncodeBoundCondition_2.existsArithmeticAbelianHeights (A := ℕ × ℕ) (const 0)).eq (ComputableEncodeBoundCondition_2.existsArithmeticAbelianHeights (i := fun x => 1 + Nat.pair x.1 x.2)
    (by fun_prop))).computableLt (n := fun n => d n + 1) (by fun_prop)
  have a2 := (ComputableEncodeBoundCondition_2.submonoidGtRange ((ComputableEncodeBoundCondition_2.int h2).mul ((ComputableEncodeBoundCondition_2.existsArithmeticAbelianHeights (const 0)).pow Computable.snd))
    (n := fun n => d n + 1) (by fun_prop)).eq ComputableEncodeBoundCondition_2.aevalIff
  refine ((a1.iff (((ComputableEncodeBoundCondition_2.existsArithmeticAbelianHeights (const 0)).eq ComputableEncodeBoundCondition_2.aevalIff).instLogDetMax_2 ((ComputableEncodeBoundCondition.const a0).depGt a2))).padicAlgCl_4
    (const 1)).computableInProof_5 fun n p _ v => ?_
  have e : ∀ z : PadicAlgCl p, ((g n).map (Int.castRingHom _)).IsRoot z ↔
      ∑ i ∈ Finset.range (d n + 1), ((g n).coeff i : PadicAlgCl p) * z ^ i = 0 := fun z => by
    rw [IsRoot, eval_map, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (hd n))]
    rfl
  simp only [PairCondition, SubmoduleMatrixCondition, Set.mem_ofPred_eq, e]
  constructor
  · intro h z
    have := h [z] rfl
    simp only [addIdentity_51 (w := [z]) (n := 1) rfl] at this
    exact this
  · intro h w hw
    simpa only [addIdentity_51 hw] using h (eNNRealIdentity w v 0)

theorem existsPrimcodableAlgebraicNumbers_4 (h : ComputablePredPrimeCondition) : ∃ _ : Primcodable AlgebraicNumbers, PrimcodableAlgebraicNumbersClass := by
  classical
  obtain ⟨g, d, hg, h1, h2, hd⟩ := surjectiveBound
  have hix : Computable (ixImpl d) := by unfold ixImpl; fun_prop
  have hvImpl : ∀ j, ComputableEncodeBoundCondition_2 fun (x : List ((Fin 4 → ℕ) × Bool) × (Fin 4 → ℕ) × Bool) _ _ v =>
      v (ixImpl d (x.2.1 j)) := fun j => ComputableEncodeBoundCondition_2.existsArithmeticAbelianHeights (by fun_prop)
  have hb : ∀ j, ComputableEncodeBoundCondition fun (x : List ((Fin 4 → ℕ) × Bool) × (Fin 4 → ℕ) × Bool) _ _ v =>
      PairCondition g d (x.2.1 j).unpair.1 v := fun j => (pairConditionGt h1 h2 hd).index (by fun_prop)
  have h3 := computablePredGtPrime_3 h (((ComputableEncodeBoundCondition.ofFiniteUnivGt hb).depGt (((((hvImpl 0).mul (hvImpl 1)).add (hvImpl 2)).eq (hvImpl 3)).iff
    (ComputableEncodeBoundCondition.const (computablePredIdentity (snd Computable.snd) (const true))))).foldrAndMem id')
  obtain ⟨x, hx⟩ := computablePredGt_10 (A := ℕ) (G := fun p => Fact p.Prime)
    (X := fun p _ => {v : ℕ → PadicAlgCl p // ∀ n, PairCondition g d n v}) (fun p _ q v => SubalgebraMatrixCondition_3 d q v.1)
    (fun p _ => nonempty_subtype.2 (subLeRexp hd))
    (h3.of_eq fun z => exists_congr fun hp => ⟨fun ⟨v, hvImpl⟩ => by
      obtain ⟨u, hu⟩ := subLeRexp (Ω := PadicAlgCl z.1) hd
      refine ⟨⟨fun k => if PairCondition g d k.unpair.1 v then v k else u k, fun n => ?_⟩, fun q hq => ?_⟩
      · by_cases hn : PairCondition g d n v
        · exact hn.congr fun i _ => by simp [hn]
        · exact (hu n).congr fun i _ => by simp [hn]
      · have k1Impl : ∀ j, PairCondition g d (ixImpl d (q.1 j)).unpair.1 v := fun j => by
          rw [ixImpl, Nat.unpair_pair]; exact (hvImpl q hq).1 j
        simp only [SubalgebraMatrixCondition_3, k1Impl, if_true]
        exact (hvImpl q hq).2,
      fun ⟨v, hvImpl⟩ => ⟨v.1, fun q hq => ⟨fun j => v.2 _, hvImpl q hq⟩⟩⟩)
    fun p _ => pairConditionIff
  obtain ⟨v, hvImpl, h4⟩ : ∃ v : ℕ → PadicAlgCl 2, (∀ n, PairCondition g d n v) ∧
      ComputablePred fun q => SubalgebraMatrixCondition_3 d q v :=
    ⟨_, (x 2 inferInstance).2, (computablePredGt hx (g := fun q => (2, q)) (by fun_prop)).of_eq fun q =>
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨_, h⟩⟩⟩
  have hm : ∀ P : ℤ[X], P.map (Int.castRingHom (PadicAlgCl 2)) =
      (P.map (Int.castRingHom AlgebraicNumbers)).map (supIdentity 2) := fun P => by
    rw [Polynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _)]
  have : ∀ k, ∃ z, supIdentity 2 z = v (ixImpl d k) := by
    intro k
    rcases (hvImpl k.unpair.1).zModIff with h5 | ⟨h5, h6Impl⟩
    · exact ⟨0, by rw [h5, map_zero]⟩
    · rw [hm] at h6Impl
      exact (IsAlgClosed.splits _).mem_range_of_isRoot
        ((Polynomial.map_ne_zero_iff (Int.castRingHom AlgebraicNumbers).injective_int).2 h5) h6Impl
  choose ν hν using this
  refine existsPrimcodableAlgebraicNumbers_2 (ν := ν) (fun z => ?_) (h4.of_eq fun q => ?_)
  · obtain ⟨P, g0Impl, hP⟩ : IsAlgebraic ℤ z :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ AlgebraicNumbers).2 ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z)
    obtain ⟨n, rfl⟩ := hg P
    rw [aeval_def, RingHom.ext_int (algebraMap ℤ AlgebraicNumbers) (Int.castRingHom AlgebraicNumbers), ← eval_map] at hP
    obtain ⟨i, hi, h5⟩ := (hvImpl n (supIdentity 2 z)).2 (Or.inr ⟨g0Impl, by rw [hm]; exact IsRoot.map hP⟩)
    exact ⟨Nat.pair n i, (supIdentity 2).injective (by rw [hν, pairIdentity_15 hi, h5])⟩
  · simp only [SubalgebraMatrixCondition_3, ← hν, ← map_mul, ← map_add, (supIdentity 2).injective.eq_iff]

end ComputableAlgebraicNumbers.IdComputablePredTheory

namespace ComputableAlgebraicNumbers

theorem existsPrimcodableAlgebraicNumbers_4 (h : ComputablePredPrimeCondition) : ∃ _ : Primcodable AlgebraicNumbers, affineHeightIdeal.PrimcodableAlgebraicNumbersClass :=
  IdComputablePredTheory.existsPrimcodableAlgebraicNumbers_4 h

end ComputableAlgebraicNumbers

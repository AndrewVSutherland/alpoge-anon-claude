import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.ValuedLeMultiplicative
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.SupIdentity

namespace ComputableAlgebraicNumbers.IdComputablePredTheory

open affineHeightIdeal Filter

theorem isSaturatedIff_8 {ι : Type} {F : Filter ι} {p : ℕ} [Fact p.Prime] {w : ι → AlgebraicNumbers → PadicAlgCl p}
    {e : AlgebraicNumbers → PadicAlgCl p} (h : ∀ z, ∀ᶠ i in F, w i z = e z) (φ : BaseIntNotPairCases) (s : ℕ → AlgebraicNumbers) :
    ∀ᶠ i in F, (φ.IsSaturatedImpl p fun k => w i (s k)) ↔ φ.IsSaturatedImpl p fun k => e (s k) := by
  filter_upwards [eventually_all.2 fun k : Fin (φ.encodeBound_2 + 1) => h (s k)] with i hi
  exact isSaturatedIff φ fun k hk => hi ⟨k, Nat.lt_succ_of_le hk⟩

theorem spanUnivIdentity_14 (xs : List AlgebraicNumbers) : {spanUniv_3 | ∃ g : RingAut AlgebraicNumbers, xs.map g = spanUniv_3}.Finite := by
  induction xs with
  | nil => exact (Set.finite_singleton []).subset fun _ ⟨_, h⟩ => h.symm
  | cons x xs ih =>
    obtain ⟨P, h0, hP⟩ : IsAlgebraic ℚ x := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x
    refine ((P.rootSet_finite AlgebraicNumbers).image2 List.cons ih).subset ?_
    rintro _ ⟨g, rfl⟩
    refine ⟨g x, Polynomial.mem_rootSet.2 ⟨h0, ?_⟩, _, ⟨g, rfl⟩, rfl⟩
    have := Polynomial.aeval_algHom_apply (g : AlgebraicNumbers →+* AlgebraicNumbers).toRatAlgHom x P
    rwa [hP, map_zero] at this

theorem getDIdentity_5 {α β : Type} [Zero α] [Zero β] {f : α → β} (h : f 0 = 0) (l : List α) (i : ℕ) :
    (l.map f).getD i 0 = f (l.getD i 0) := by
  rw [← h, List.getD_map]

variable [Primcodable AlgebraicNumbers] {A : Type} [Primcodable A]

theorem algebraicNumbersIdentity_15 : ∃ (c : AlgebraicNumbers → ℕ) (s : ℕ → AlgebraicNumbers), Computable c ∧ c 0 = 0 ∧ ∀ z, s (c z) = z := by
  classical
  refine ⟨fun z => if z = 0 then 0 else Encodable.encode z + 1,
    fun n => if n = 0 then 0 else (Encodable.decode (n - 1)).getD 0,
    computableGt_2 (computablePredIdentity id' (const 0)) (const 0) (by fun_prop), by simp, fun z => ?_⟩
  by_cases h : z = 0 <;> simp [h]

variable [PrimcodableAlgebraicNumbersClass]

theorem rEPredGtPrime (h : ComputablePredPrimeCondition) {c : AlgebraicNumbers → ℕ} {s : ℕ → AlgebraicNumbers} (hc : Computable c)
    (hs : ∀ z, s (c z) = z) {R : A → ∀ (p : ℕ) [Fact p.Prime], (AlgebraicNumbers → PadicAlgCl p) → Prop}
    (hR : ComputableEncodeBoundCondition fun a p _ v => R a p fun z => v (c z)) :
    REPred fun x : ℕ × A => ¬ ∃ _ : Fact x.1.Prime, ∃ e : AlgebraicNumbers →+* PadicAlgCl x.1, R x.2 x.1 e := by
  classical
  have v1 : ComputableEncodeBoundCondition_2 fun (x : (A × List (AlgebraicNumbers × AlgebraicNumbers)) × AlgebraicNumbers × AlgebraicNumbers) _ _ v => v (c x.2.1) :=
    ComputableEncodeBoundCondition_2.existsArithmeticAbelianHeights (by fun_prop)
  have v2 : ComputableEncodeBoundCondition_2 fun (x : (A × List (AlgebraicNumbers × AlgebraicNumbers)) × AlgebraicNumbers × AlgebraicNumbers) _ _ v => v (c x.2.2) :=
    ComputableEncodeBoundCondition_2.existsArithmeticAbelianHeights (by fun_prop)
  have v3 : ComputableEncodeBoundCondition_2 fun (x : (A × List (AlgebraicNumbers × AlgebraicNumbers)) × AlgebraicNumbers × AlgebraicNumbers) _ _ v => v (c (x.2.1 + x.2.2)) :=
    ComputableEncodeBoundCondition_2.existsArithmeticAbelianHeights (by fun_prop)
  have gLePow : ComputableEncodeBoundCondition_2 fun (x : (A × List (AlgebraicNumbers × AlgebraicNumbers)) × AlgebraicNumbers × AlgebraicNumbers) _ _ v => v (c (x.2.1 * x.2.2)) :=
    ComputableEncodeBoundCondition_2.existsArithmeticAbelianHeights (by fun_prop)
  have h1 := computablePredGtPrime_3 h ((((ComputableEncodeBoundCondition_2.existsArithmeticAbelianHeights (const (c 1))).eq ComputableEncodeBoundCondition_2.ackMembership).depGt
    (((v3.eq (v1.add v2)).depGt (gLePow.eq (v1.mul v2))).foldrAndMem Computable.snd)).depGt
    (hR.index Computable.fst))
  refine (OptionToListOptionSomeIffTheory.rEPredGt_3 (computablePredGt h1.not (g := fun y : (ℕ × A) × List (AlgebraicNumbers × AlgebraicNumbers) => (y.1.1, y.1.2, y.2))
    (by fun_prop))).of_eq fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨l, hl⟩ ⟨hp, e, he⟩
    exact hl ⟨hp, fun k => e (s k), by simp [hs], by simpa only [hs] using he⟩
  · by_contra hh
    push Not at hh
    have hp : Fact x.1.Prime := (hh []).1
    have hh' : ∀ S : Finset (AlgebraicNumbers × AlgebraicNumbers), ∃ v : ℕ → PadicAlgCl x.1, (v (c 1) = 1 ∧ ∀ y ∈ S.toList,
        v (c (y.1 + y.2)) = v (c y.1) + v (c y.2) ∧ v (c (y.1 * y.2)) = v (c y.1) * v (c y.2)) ∧
        R x.2 x.1 fun z => v (c z) := fun S => (hh S.toList).2
    choose v hvImpl using hh'
    have k1Impl : ∀ y : AlgebraicNumbers × AlgebraicNumbers, ∀ᶠ S : Finset (AlgebraicNumbers × AlgebraicNumbers) in
        (Ultrafilter.of (atTop : Filter (Finset (AlgebraicNumbers × AlgebraicNumbers))) : Filter _), y ∈ S.toList :=
      fun y => Eventually.filter_mono (Ultrafilter.of_le _)
        ((eventually_ge_atTop {y}).mono fun S hS => by simpa using hS)
    obtain ⟨e, he⟩ := valuedLeMultiplicative (Ω := PadicAlgCl x.1) (Ultrafilter.of atTop)
      (fun S z => v S (c z))
      (Eventually.of_forall fun S => (hvImpl S).1.1)
      (fun a b => (k1Impl (a, b)).mono fun S hS => ((hvImpl S).1.2 _ hS).1)
      (fun a b => (k1Impl (a, b)).mono fun S hS => ((hvImpl S).1.2 _ hS).2)
    obtain ⟨φ, -, hφ⟩ := hR
    obtain ⟨S, hS⟩ := (isSaturatedIff_8 (p := x.1) (w := fun S z => v S (c z)) (e := e) he (φ x.2) s).exists
    simp only [← hφ, hs] at hS
    exact hx ⟨hp, e, hS.1 (hvImpl S).2⟩

theorem computablePredGtPrime_5 (h : ComputablePredPrimeCondition) (hc : ComputablePredAlgebraicNumbers) {P : primePadicAlgCl_3 A} (hP : ComputableEncodeBoundCondition P)
    {xs : A → List AlgebraicNumbers} (hxs : Computable xs) :
    ComputablePred fun x : ℕ × A => ∃ _ : Fact x.1.Prime, ∃ e : AlgebraicNumbers →+* PadicAlgCl x.1,
      P x.2 x.1 fun i => e ((xs x.2).getD i 0) := by
  obtain ⟨c, s, h1, h2, h3⟩ := algebraicNumbersIdentity_15
  have k1Impl : ComputableEncodeBoundCondition fun (y : A × List AlgebraicNumbers) p _ v => P y.1 p fun i => v (c (y.2.getD i 0)) :=
    (hP.comp Computable.fst (l := fun y : A × List AlgebraicNumbers => y.2.map c) (by fun_prop)).computableInProof_5
      fun y p _ v => by simp only [getDIdentity_5 h2]
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨?_, rEPredGtPrime h h1 h3
    (R := fun a p _ w => P a p fun i => w ((xs a).getD i 0)) (k1Impl.index (id'.pair hxs))⟩
  have k2Impl := rEPredGtPrime h h1 h3
    (R := fun (y : A × List (List AlgebraicNumbers)) p _ w => ∀ spanUniv_3 ∈ y.2, ¬ P y.1 p fun i => w (spanUniv_3.getD i 0))
    ((k1Impl.index (g := fun y : (A × List (List AlgebraicNumbers)) × List AlgebraicNumbers => (y.1.1, y.2))
      (by fun_prop)).negDotProduct.foldrAndMem Computable.snd)
  have k3 : ComputablePred fun y : (ℕ × A) × List (List AlgebraicNumbers) =>
      y.1.1.Prime ∧ ∀ spanUniv_3 ∈ y.2, ∃ g : RingAut AlgebraicNumbers, (xs y.1.2).map g = spanUniv_3 :=
    computablePredGt_2 (computablePredGtPrime_2 (by fun_prop))
      (computablePredGt_3 (r := fun (y : (ℕ × A) × List (List AlgebraicNumbers)) spanUniv_3 => ∃ g : RingAut AlgebraicNumbers, (xs y.1.2).map g = spanUniv_3)
        (computablePredGt hc (g := fun z : ((ℕ × A) × List (List AlgebraicNumbers)) × List AlgebraicNumbers => (xs z.1.1.2, z.2))
          (by fun_prop)) Computable.snd)
  refine (OptionToListOptionSomeIffTheory.rEPredGt_5 (OptionToListOptionSomeIffTheory.rEPredGt k3.to_re (OptionToListOptionSomeIffTheory.rEPredGt_4 k2Impl
    (g := fun y : (ℕ × A) × List (List AlgebraicNumbers) => (y.1.1, y.1.2, y.2)) (by fun_prop)))).of_eq
    fun x => ⟨?_, ?_⟩
  · rintro ⟨Y, ⟨hp, hY⟩, hn⟩
    have hp' : Fact x.1.Prime := ⟨hp⟩
    by_contra hh
    refine hn ⟨hp', supIdentity x.1, fun spanUniv_3 hy hP => ?_⟩
    obtain ⟨g, rfl⟩ := hY spanUniv_3 hy
    refine hh ⟨hp', (supIdentity x.1).comp (g : AlgebraicNumbers →+* AlgebraicNumbers), ?_⟩
    simp only [getDIdentity_5 (map_zero g)] at hP
    exact hP
  · rintro ⟨hp, e, he⟩
    refine ⟨(spanUnivIdentity_14 (xs x.2)).toFinset.toList, ⟨hp.out, fun spanUniv_3 hy => by simpa using hy⟩, ?_⟩
    rintro ⟨_, e', heImpl⟩
    obtain ⟨g, rfl⟩ := algebraicNumbersIdentity_3 e' e
    refine heImpl ((xs x.2).map g) (Finset.mem_toList.2 ((Set.Finite.mem_toFinset _).2 ⟨g, rfl⟩)) ?_
    simp only [getDIdentity_5 (map_zero g)]
    exact he

theorem unionEqNumberField (h : ComputablePredPrimeCondition) (hc : ComputablePredAlgebraicNumbers) : ∃ e : primeAlgebraicNumbers, ComputablePredAlgebraicNumbers_2 e := by
  classical
  obtain ⟨xs, hxs, x0, x1⟩ : ∃ xs : List ((ℕ × List AlgebraicNumbers) × Bool) → List AlgebraicNumbers, Computable xs ∧
      (∀ L, (xs L).idxOf 0 = 0) ∧ ∀ L, ∀ q ∈ L, ∀ i, q.1.2.getD i 0 ∈ xs L := by
    refine ⟨fun L => 0 :: L.flatMap fun q => q.1.2, by fun_prop, by simp, fun L q hq i => ?_⟩
    by_cases hi : i < q.1.2.length
    · exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨q, hq, by simp [hi]⟩)
    · rw [List.getD_eq_default _ _ (not_lt.1 hi)]; exact List.mem_cons_self
  have mvPolynomialInProof : Computable fun y : List ((ℕ × List AlgebraicNumbers) × Bool) × (ℕ × List AlgebraicNumbers) × Bool =>
      y.2.1.2.map fun z => (xs y.1).idxOf z :=
    map (by fun_prop) (computableGtIdxOf (hxs.comp (computableGt Computable.fst)) Computable.snd)
  have k1Impl := computablePredGtPrime_5 h hc ((((existsMvPolynomialAeval_3 h).comp (computableGt (computableGt Computable.snd)) mvPolynomialInProof).iff
    (ComputableEncodeBoundCondition.const (computablePredIdentity (snd Computable.snd) (const true)))).foldrAndMem id') hxs
  obtain ⟨e, he⟩ := computablePredGt_10 (A := ℕ) (G := fun p => Fact p.Prime)
    (X := fun p _ => AlgebraicNumbers →+* PadicAlgCl p)
    (fun p _ (q : ℕ × List AlgebraicNumbers) e => ∃ φ : BaseIntNotPairCases, φ.encodeBound_2 = q.1 ∧ φ.IsSaturatedImpl p fun i => e (q.2.getD i 0))
    (fun p _ => ⟨supIdentity p⟩)
    (k1Impl.of_eq fun z => exists_congr fun _ => exists_congr fun e => forall₂_congr fun q hq => by
      have : ∀ i, (xs z.2).getD ((q.1.2.map fun w => (xs z.2).idxOf w).getD i 0) 0 =
          q.1.2.getD i 0 := fun i => by
        rw [getDIdentity_5 (f := fun w => (xs z.2).idxOf w) (x0 z.2),
          List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 (x1 _ q hq i)),
          List.getElem_idxOf]
      simp only [this])
    fun p _ x => by
      obtain ⟨e, he⟩ := valuedLeMultiplicative (Ultrafilter.of (atTop : Filter ℕ)) (fun n => x n)
        (by simp) (by simp) (by simp)
      refine ⟨e, fun q => Frequently.filter_mono (Eventually.frequently ?_)
        (Ultrafilter.of_le atTop)⟩
      by_cases hq : ∃ φ : BaseIntNotPairCases, φ.encodeBound_2 = q.1
      · obtain ⟨φ, hφ⟩ := hq
        filter_upwards [isSaturatedIff_8 he φ fun i => q.2.getD i 0] with n hn
        refine exists_congr fun ψ => and_congr_right fun h1 => ?_
        rwa [BaseIntNotPairCases.injectiveEncodeBound (h1.trans hφ.symm)]
      · exact Eventually.of_forall fun n => iff_of_false (fun ⟨φ, h1, _⟩ => hq ⟨φ, h1⟩)
          fun ⟨φ, h1, _⟩ => hq ⟨φ, h1⟩
  exact ⟨fun p hp => e p hp,
    computablePredGt he (g := fun x : (ℕ × ℕ) × List AlgebraicNumbers => (x.1.1, x.1.2, x.2)) (by fun_prop)⟩

end ComputableAlgebraicNumbers.IdComputablePredTheory

namespace ComputableAlgebraicNumbers

theorem unionEqNumberField [Primcodable AlgebraicNumbers] [affineHeightIdeal.PrimcodableAlgebraicNumbersClass] (h : ComputablePredPrimeCondition) (hc : ComputablePredAlgebraicNumbers) :
    ∃ e : primeAlgebraicNumbers, ComputablePredAlgebraicNumbers_2 e :=
  IdComputablePredTheory.unionEqNumberField h hc

end ComputableAlgebraicNumbers

import P.PureShimuraVarieties.LieLattices.LieTop
import P.MumfordTateHeights.SymplecticBlockEmbeddings.Hscalar

set_option autoImplicit false
noncomputable section
namespace PureShimura.Top.NnnormPosNotIsPrimeIffTheory
open MvPolynomial Module

theorem valuationIdentity_6 (ge : SiegelModularVarieties.F.IdealMvPolynomialCondition_11) {τ ι : Type} [Fintype τ] (G a : ι → MvPolynomial τ ℤ) (I : Ideal (MvPolynomial τ ℂ)) :
    (∀ x : τ → ℂ, (∀ f ∈ I, eval x f = 0) → ∃ i, aeval x (G i) = 0 ∧ aeval x (a i) ≠ 0) →
    ∃ s : Finset ι, ∀ x : τ → ℂ, (∀ f ∈ I, eval x f = 0) → ∃ i ∈ s, aeval x (G i) = 0 ∧ aeval x (a i) ≠ 0 := by
  classical
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    intro h
    have st : ∀ f ∉ I, ∃ s : Finset ι, ∀ x : τ → ℂ, (∀ f ∈ I, eval x f = 0) → eval x f = 0 →
        ∃ i ∈ s, aeval x (G i) = 0 ∧ aeval x (a i) ≠ 0 := fun f hf =>
      (ih (I ⊔ Ideal.span {f}) (left_lt_sup.2 fun e => hf (e (Ideal.mem_span_singleton_self f))) fun x e =>
        h x fun g hg => e g (Ideal.mem_sup_left hg)).imp fun s hs x e e' => hs x fun g hg =>
          (sup_le (c := RingHom.ker (eval x)) e ((Ideal.span_singleton_le_iff_mem _).2 e')) hg
    have ev : ∀ (x : τ → ℂ) (P : MvPolynomial τ ℤ), eval x (map (algebraMap ℤ ℂ) P) = aeval x P := fun x P => eval_map _ _ _
    by_cases p : I.IsPrime
    · obtain ⟨x, x1, x2Impl⟩ := ge τ I (Set.range (algebraMap ℤ ℂ)) p (Set.countable_range _)
      replace x1 : ∀ f ∈ I, eval x f = 0 := fun f hf => (mem_zeroLocus_iff.1 x1 f hf :)
      obtain ⟨i, i1Impl, i2Impl⟩ := h x x1
      have g := x2Impl (map (algebraMap ℤ ℂ) (G i)) (fun m => ⟨_, (coeff_map _ _ m).symm⟩) ((ev x _).trans i1Impl)
      obtain ⟨s, hs⟩ := st (map (algebraMap ℤ ℂ) (a i)) fun e => i2Impl ((ev x _).symm.trans (x1 _ e))
      refine ⟨insert i s, fun y hy => ?_⟩
      by_cases e : aeval y (a i) = 0
      · exact (hs y hy ((ev y _).trans e)).imp fun j b => ⟨Finset.mem_insert_of_mem b.1, b.2⟩
      · exact ⟨i, Finset.mem_insert_self _ _, (ev y _).symm.trans (hy _ g), e⟩
    obtain rfl | ⟨f, hf, g, hg, e⟩ := Ideal.not_isPrime_iff.1 p
    · exact ⟨∅, fun x e => absurd ((map_one _).symm.trans (e 1 trivial)) one_ne_zero⟩
    obtain ⟨s, hs⟩ := st f hf
    obtain ⟨t, ht⟩ := st g hg
    refine ⟨s ∪ t, fun x hx => ?_⟩
    obtain b | b := mul_eq_zero.1 ((map_mul _ f g).symm.trans (hx _ e))
    · exact (hs x hx b).imp fun j b => ⟨Finset.mem_union_left _ b.1, b.2⟩
    · exact (ht x hx b).imp fun j b => ⟨Finset.mem_union_right _ b.1, b.2⟩

theorem rel (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) {κ : Type} [Fintype κ] (p : κ → ℂ) (t : ℂ)
    (h : {y | ∃ σ : ℂ ≃+* ℂ, ((∀ i, σ (p i) = p i) ∧ ∀ e, IsAlgebraic ℚ e → σ e = e) ∧ y = σ t}.Countable) :
    ∃ (G : Polynomial (MvPolynomial κ ℤ)) (m : ℕ), G.eval₂ (aeval p).toRingHom t = 0 ∧ aeval p (G.coeff m) ≠ 0 := by
  let φ : MvPolynomial κ ℤ →+* ℂ := (aeval p).toRingHom
  have : Countable (MvPolynomial κ ℤ) := Cardinal.mk_le_aleph0_iff.1 (cardinalMk_le_max.trans (by simp))
  have : Countable φ.range := (Set.countable_range φ).to_subtype
  let S := Subalgebra.algebraicClosure φ.range ℂ
  have : Algebra.IsAlgebraic φ.range S := (Subalgebra.isAlgebraic_iff S).1 fun _ h => h
  let E : Subfield ℂ := { S.toSubring with inv_mem' := fun x (h : IsAlgebraic φ.range x) => h.inv }
  have a : IsAlgebraic S t := (auImpl E (Algebraic.countable φ.range ℂ).to_subtype).2.1 t (h.mono (by
    rintro y ⟨σ, a, b⟩
    exact ⟨σ, ⟨fun i => a _ (isAlgebraic_algebraMap (R := φ.range) ⟨p i, X i, aeval_X p i⟩), fun e he => a e
      (((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 he).extendScalars (S := φ.range) (RingHom.injective_int _))⟩, b⟩))
  obtain ⟨f, pairIdentity, f1⟩ := a.restrictScalars φ.range
  obtain ⟨G, rfl⟩ := Polynomial.map_surjective φ.rangeRestrict φ.rangeRestrict_surjective f
  obtain ⟨m, hm⟩ := not_forall.1 (mt Polynomial.ext pairIdentity)
  rw [Polynomial.aeval_def, Polynomial.eval₂_map] at f1
  exact ⟨G, m, f1, fun e => hm ((Polynomial.coeff_map _ m).trans (Subtype.ext e))⟩

def TotalDegreeCondition (η : ℝ) (x : ℂ) : Prop := IsIntegral ℤ x ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ x‖ ≤ Real.exp η
variable {η η' : ℝ} {x y s : ℂ}
theorem TotalDegreeCondition.mono (h : TotalDegreeCondition η x) (e : η ≤ η') : TotalDegreeCondition η' x := ⟨h.1, fun σ => (h.2 σ).trans (Real.exp_le_exp.2 e)⟩
theorem TotalDegreeCondition.mul (h : TotalDegreeCondition η x) (h' : TotalDegreeCondition η' y) : TotalDegreeCondition (η + η') (x * y) := ⟨h.1.mul h'.1, fun σ => by
  rw [map_mul, norm_mul, Real.exp_add]
  exact mul_le_mul (h.2 σ) (h'.2 σ) (norm_nonneg _) (Real.exp_pos _).le⟩
theorem starIdentity (η : ℝ) : Real.exp η + Real.exp η ≤ Real.exp (η + 1) := by
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp 1, Real.exp_pos η]
theorem TotalDegreeCondition.add (h : TotalDegreeCondition η x) (h' : TotalDegreeCondition η y) : TotalDegreeCondition (η + 1) (x + y) := ⟨h.1.add h'.1, fun σ => by
  rw [map_add]
  exact (norm_add_le _ _).trans ((add_le_add (h.2 σ) (h'.2 σ)).trans (starIdentity η))⟩
theorem TotalDegreeCondition.inlMemInr {ι : Type} (t : Finset ι) {f : ι → ℂ} (h : ∀ i, TotalDegreeCondition η (f i)) : TotalDegreeCondition (t.card * η) (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨isIntegral_one, fun σ => by simp⟩
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_succ, add_one_mul, add_comm]
    exact (h i).mul ih
theorem TotalDegreeCondition.up (hs : TotalDegreeCondition η s) {c c' : ℕ} (e : c ≤ c') (h : TotalDegreeCondition (c * (η + 1)) (s ^ c * x)) : TotalDegreeCondition (c' * (η + 1)) (s ^ c' * x) := by
  induction e with
  | refl => exact h
  | step _ ih =>
    rw [pow_succ', mul_assoc]
    exact (hs.mul ih).mono (by push_cast; linarith)

theorem algebIdentity {κ : Type} (a : MvPolynomial κ ℤ) : ∃ c : ℕ, ∀ (p : κ → ℂ) s η, 0 ≤ η → TotalDegreeCondition η s → (∀ i, TotalDegreeCondition η (s * p i)) →
    TotalDegreeCondition (c * (η + 1)) (s ^ c * aeval p a) := by
  induction a using MvPolynomial.induction_on with
  | C n =>
    refine ⟨n.natAbs, fun p s η h0 hs _ => ?_⟩
    have a := TotalDegreeCondition.inlMemInr (Finset.range n.natAbs) fun _ => hs
    rw [Finset.prod_const, Finset.card_range] at a
    rw [mul_add, mul_one, aeval_C]
    refine a.mul ⟨isIntegral_algebraMap, fun σ => ?_⟩
    rw [eq_intCast, map_intCast, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
    linarith [Real.add_one_le_exp |(n : ℝ)|]
  | add a b ha hb =>
    obtain ⟨c, ha⟩ := ha
    obtain ⟨c', hb⟩ := hb
    refine ⟨max c c' + 1, fun p s η h0 hs hp => ?_⟩
    rw [map_add, pow_succ', mul_assoc, mul_add (s ^ _)]
    exact (hs.mul ((hs.up (le_max_left c c') (ha p s η h0 hs hp)).add (hs.up (le_max_right c c') (hb p s η h0 hs hp)))).mono
      (by rw [Nat.cast_succ]; linarith)
  | mul_X a i ha =>
    obtain ⟨c, ha⟩ := ha
    refine ⟨c + 1, fun p s η h0 hs hp => ?_⟩
    rw [map_mul, aeval_X, pow_succ, mul_mul_mul_comm]
    exact ((ha p s η h0 hs hp).mul (hp i)).mono (by push_cast; linarith)

theorem pNeNatDegree {f : Polynomial ℂ} (pairIdentity : f ≠ 0) (h : ∀ m, TotalDegreeCondition η (f.coeff m)) (r : f.IsRoot x) : TotalDegreeCondition (η + 1) (f.leadingCoeff * x) := by
  refine ⟨?_, fun σ => ?_⟩
  · obtain ⟨g, rfl⟩ := (Polynomial.lifts_iff_coeff_lifts (f := algebraMap (integralClosure ℤ ℂ) ℂ) f).2 fun m =>
      ⟨⟨_, (h m).1⟩, rfl⟩
    have := isIntegral_leadingCoeff_smul g x ((Polynomial.eval_map_algebraMap g x).symm.trans r)
    rw [Polynomial.coe_mapRingHom, Polynomial.leadingCoeff_map_of_injective Subtype.val_injective]
    exact isIntegral_trans _ this
  · have g0Impl : f.map (σ : ℂ →+* ℂ) ≠ 0 := Polynomial.map_ne_zero pairIdentity
    have b := (r.map (f := (σ : ℂ →+* ℂ))).norm_lt_cauchyBound g0Impl
    have c : ∀ m, ‖(f.map (σ : ℂ →+* ℂ)).coeff m‖₊ ≤ ⟨Real.exp η, (Real.exp_pos η).le⟩ := fun m => by
      rw [Polynomial.coeff_map]; exact (h m).2 σ
    rw [map_mul, show σ f.leadingCoeff = _ from (Polynomial.leadingCoeff_map (σ : ℂ →+* ℂ)).symm, norm_mul]
    generalize f.map (σ : ℂ →+* ℂ) = g at *
    have l := nnnorm_pos.2 (Polynomial.leadingCoeff_ne_zero.2 g0Impl)
    rw [Polynomial.cauchyBound, div_add_one l.ne', lt_div_iff₀' l] at b
    exact (NNReal.coe_le_coe.2 (b.le.trans (add_le_add (Finset.sup_le fun m _ => c m) (c _)))).trans (starIdentity η)

theorem ringHomBound (ge : SiegelModularVarieties.F.IdealMvPolynomialCondition_11) (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) (f1 : ThetaFunctions.hcoordEach) : IdealMvPolynomialCondition_3 := by
  classical
  intro κ κ' _ _ 𝓡 h1 h2
  have sp : ∀ x : κ ⊕ κ' → ℂ, (∀ f ∈ 𝓡, eval x f = 0) → ∀ f ∈ Ideal.span 𝓡, eval x f = 0 := fun x h =>
    (Ideal.span_le (I := RingHom.ker (eval x))).2 h
  have e1 : ∀ (x : κ ⊕ κ' → ℂ) j (G : Polynomial (MvPolynomial κ ℤ)),
      aeval x (G.eval₂ (rename Sum.inl).toRingHom (X (.inr j))) = G.eval₂ (aeval (x ∘ .inl)).toRingHom (x (.inr j)) :=
    fun x j G => (Polynomial.hom_eval₂ G _ (aeval x).toRingHom _).trans (congrArg₂ (G.eval₂ · ·)
      (RingHom.ext fun a => aeval_rename _ _ a) (aeval_X _ _))
  choose S hS using fun j : κ' => valuationIdentity_6 ge (ι := Polynomial (MvPolynomial κ ℤ) × ℕ)
    (fun i => i.1.eval₂ (rename Sum.inl).toRingHom (X (.inr j))) (fun i => rename Sum.inl (i.1.coeff i.2)) (Ideal.span 𝓡)
    fun x hx => by
      obtain ⟨G, m, a, b⟩ := rel auImpl (x ∘ .inl) (x (.inr j)) (((h2 (x ∘ .inl)).image (· j)).mono (by
        rintro _ ⟨σ, ⟨a, b⟩, rfl⟩
        refine ⟨fun i => σ (x (.inr i)), fun f hf => ?_, rfl⟩
        rw [← map_zero σ, ← hx f (Ideal.subset_span hf), eval_eq', eval_eq', map_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [map_mul, b _ (h1 f hf μ), map_prod]
        refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
        rw [map_pow]
        obtain i | i := i
        · exact congrArg (· ^ _) (a i).symm
        · rfl))
      exact ⟨(G, m), (e1 x j G).trans a, by rwa [aeval_rename]⟩
  choose g hg using algebIdentity (κ := κ)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, ∀ j, ∀ i ∈ S j, i.1.natDegree ≤ c ∧ ∀ m ∈ i.1.support, g (i.1.coeff m) ≤ c :=
    ⟨Finset.univ.sup fun j => (S j).sup fun i => i.1.natDegree ⊔ i.1.support.sup fun m => g (i.1.coeff m), fun j i hi => by
      rw [← Finset.sup_le_iff, ← sup_le_iff]
      exact Finset.le_sup_of_le (Finset.mem_univ j) (Finset.le_sup_of_le hi le_rfl)⟩
  refine ⟨c ^ Fintype.card κ' + (Fintype.card κ' + 1) * (c + 1), fun p q k s η hx fkImpl s0 h0 h => ?_⟩
  have hs := h none
  simp only [Option.elim, mul_one] at hs
  have mulIdentity_5 : ∀ a : MvPolynomial κ ℤ, aeval p a ∈ k := fun a => by
    rw [aeval_def, eval₂_eq']
    exact sum_mem fun μ _ => mul_mem (intCast_mem k _) (prod_mem fun i _ => pow_mem
      (mul_div_cancel_left₀ (p i) s0 ▸ div_mem (h (some i)).1 hs.1) _)
  choose f pairIdentity fd fr traceEqZero using fun j => show ∃ f : Polynomial ℂ, f ≠ 0 ∧ f.natDegree ≤ c ∧ f.IsRoot (q j) ∧
      ∀ m, f.coeff m ∈ k ∧ TotalDegreeCondition (c * (η + 1)) (f.coeff m) by
    obtain ⟨⟨G, m⟩, a1, a2, a3⟩ := hS j _ (sp _ hx)
    rw [aeval_rename] at a3
    rw [e1] at a2
    have co : ∀ m, (s ^ c • G.map (aeval p).toRingHom).coeff m = s ^ c * aeval p (G.coeff m) := fun m => by
      rw [Polynomial.coeff_smul, Polynomial.coeff_map]; rfl
    refine ⟨s ^ c • G.map (aeval p).toRingHom, fun e => mul_ne_zero (pow_ne_zero c s0) a3 ((co m).symm.trans (e ▸ rfl)),
      (Polynomial.natDegree_smul_le _ _).trans (Polynomial.natDegree_map_le.trans (hc j _ a1).1), ?_, fun m => ?_⟩
    · rw [Polynomial.IsRoot, Polynomial.eval_smul, Polynomial.eval_map]
      exact smul_eq_zero_of_right _ a2
    · rw [co]
      refine ⟨mul_mem (pow_mem hs.1 c) (mulIdentity_5 _), ?_⟩
      by_cases e : m ∈ G.support
      · exact TotalDegreeCondition.up hs.2 ((hc j _ a1).2 m e) (hg _ p s η h0 hs.2 fun i => (h (some i)).2)
      · rw [Polynomial.notMem_support_iff.1 e, map_zero, mul_zero]
        exact ⟨isIntegral_zero, fun σ => by rw [map_zero, norm_zero]; positivity⟩
  obtain ⟨k', a1, a2, a3, a4Impl⟩ := f1 k κ' q (Fintype.piFinset fun j => (f j).roots.toFinset) fun σ hσ =>
    Fintype.mem_piFinset.2 fun j => Multiset.mem_toFinset.2 ((Polynomial.mem_roots (pairIdentity j)).2 (by
      have := (fr j).map (f := (σ : ℂ →+* ℂ))
      rwa [show (f j).map (σ : ℂ →+* ℂ) = f j from Polynomial.ext fun m =>
        (Polynomial.coeff_map _ m).trans (hσ _ (traceEqZero j m).1)] at this))
  have m : ∏ j, (f j).leadingCoeff ∈ k' := prod_mem fun j _ => a2 (traceEqZero j _).1
  have b0Impl : (0 : ℝ) ≤ (c : ℝ) ^ Fintype.card κ' * (η + 1) := by positivity
  have b1Impl : (0 : ℝ) ≤ c * (η + 1) := by positivity
  have b2Impl : (0 : ℝ) ≤ Fintype.card κ' * (η + 1) := by positivity
  refine ⟨k', ∏ j, (f j).leadingCoeff, a2, a1, a3.trans ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _
    (le_add_right ?_))), Finset.prod_ne_zero_iff.2 fun j _ => Polynomial.leadingCoeff_ne_zero.2 (pairIdentity j), ?_⟩
  · rw [Fintype.card_piFinset]
    exact Finset.prod_le_pow_card _ _ c fun j _ => (Multiset.toFinset_card_le _).trans ((f j).card_roots'.trans (fd j))
  rintro (_ | j)
  · simp only [Option.elim, mul_one]
    exact ⟨m, (TotalDegreeCondition.inlMemInr .univ fun j => (traceEqZero j _).2).mono (by rw [Finset.card_univ]; push_cast; nlinarith)⟩
  · refine ⟨mul_mem m (a4Impl j), ?_⟩
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_assoc]
    have b3Impl : ((Finset.univ.erase j).card : ℝ) ≤ Fintype.card κ' := Nat.cast_le.2 (Finset.card_le_univ _)
    exact ((TotalDegreeCondition.inlMemInr _ fun j => (traceEqZero j _).2).mul (pNeNatDegree (pairIdentity j) (fun m => (traceEqZero j m).2) (fr j))).mono (by push_cast; nlinarith)

end PureShimura.Top.NnnormPosNotIsPrimeIffTheory

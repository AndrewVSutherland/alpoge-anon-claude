import P.TranscendenceValuations.NumberFieldDescent.UncurryAck
import P.TranscendenceValuations.ValuationLemmas.VEqZero
import P.TranscendenceValuations.ValuationLemmas.FderivIdentity

set_option autoImplicit false
namespace SmallPointsDescent.LeOfAddLeLeftIffOfFalseTheory
end SmallPointsDescent.LeOfAddLeLeftIffOfFalseTheory
namespace SmallPointsDescentNumberField.LeOfAddLeLeftIffOfFalseTheory
open SmallPointsDescent SmallPointsDescent.LeOfAddLeLeftIffOfFalseTheory
export SmallPointsDescent.LeOfAddLeLeftIffOfFalseTheory (aevalIdentity_41 aevalIdentity_181 aevalIdentity_137 ev optionEquivLeftEqAeval evalIdentity_93 evalIdentity_42 renameEqAeval natDegreeBound detIdentity_22 valuationLtIsAlgebraic aevalIdentity_97 addBound_2 addBoundIffMul subringMvPolynomial_3 maxLeFinitePlace cardLeLog powIdentity_19 powBoundInProof_411 algebraicClosureInProof_6 sumIffAeval exceptionalInProof_6 famInProof_27 lamGt_7 boundedDegreeGt existsNumberFieldSpecialises finsuppLeN vEqZero)
open MvPolynomial ValuationHeightToolkit FunctionFieldHeights Matrix UniformBoundedness EffectiveElimination EffectiveElimination.C.SumAlgEquivSumAssocTheory Arithmetic.V.EffectiveForm NumberField Sum
open Fintype (card)
noncomputable section
attribute [local irreducible] EffectiveElimination.iteratedTower

theorem up {E E' : Type} [Field E] [Field E'] (j : E →+* E') {a : E} {N : ℕ} (h : IsIntegral ℤ (N * a) ∧ ∀ v : InfinitePlace E, v a ≤ N) :
    IsIntegral ℤ (N * j a) ∧ ∀ v : InfinitePlace E', v (j a) ≤ N := ⟨by simpa using map_isIntegral_int j h.1, fun v => h.2 (v.comap j)⟩
theorem maxIdentity_7 {σ L K E : Type} [Fintype σ] [Nonempty σ] [Field L] [Field K] [Field E] [NumberField E] (p : FinitePlace E) {O : ValuationSubring L}
    {f : K →+* L} {f' : E →+* L} (o : O.comap f' = subringMvPolynomial_3 p) {s : σ → K} {s' : σ → E} {ξ : K} {finiteIndexInProof : E} {e : ℕ} (u : ∀ k, f' (s' k) = f (s k))
    (v : f' finiteIndexInProof = f ξ) (h : valueGroupInProof (O.comap f) s = (O.comap f).valuation ξ ^ e) : ⨆ k, p (s' k) = p finiteIndexInProof ^ e := by
  have l : ∀ a b a' b', f' a' = f a → f' b' = f b → (O.comap f).valuation a ≤ (O.comap f).valuation b → p a' ≤ p b' := fun a b a' b' x y h => by
    rw [aLeCard.finrankLeDegree, ← x, ← y, ← aLeCard.finrankLeDegree, o] at h
    obtain ⟨t, e⟩ := ((subringMvPolynomial_3 p).valuation_le_iff _ _).1 h
    rw [← e, map_mul]
    exact mul_le_of_le_one_left (apply_nonneg _ _) t.2
  replace v : f' (finiteIndexInProof ^ e) = f (ξ ^ e) := by rw [map_pow, map_pow, v]
  rw [← map_pow] at h ⊢
  obtain ⟨k, -, m⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun k => (O.comap f).valuation (s k)
  exact (ciSup_le fun j => l _ _ _ _ (u j) v ((Finset.le_sup (f := fun k => (O.comap f).valuation (s k)) (Finset.mem_univ j)).trans_eq h)).antisymm
    ((l _ _ _ _ v (u k) (h.symm.trans m).le).trans (Finite.le_ciSup (fun k => p (s' k)) k))
theorem infinitePlaceDistinct_4 {L τ κ Λ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] {g : ℕ} {w : κ → L}
    (al : CharZeroFamCondition) (subringInProof_18 : CharZeroFamCondition_2) (sp : SubringCharZeroCondition_3) [Fintype Λ] {ι C : Type} [Finite ι] [Fintype C] {Z : C → Type} [∀ c, Fintype (Z c)]
    (S : τ → κ) (lam : Λ → ℚ) (F : Option ι → MvPolynomial (κ ⊕ Λ) ℤ) (o : ∀ c, Z c) (n m : ∀ c, Z c → MvPolynomial (κ ⊕ Λ) ℤ)
    (h : B.FamImpl g (w ∘ S) w) (g1 : 1 ≤ g) (c1 : card Λ ≤ g) (c2 : card C ≤ g) (c3Impl : ∀ c, card (Z c) ≤ g) (b1Impl : ∀ a, Bounded g (F a))
    (b2Impl : ∀ c l, Bounded g (n c l) ∧ Bounded g (m c l)) (f : ∀ a, ev w (fun l => (lam l : L)) (F a) = 0 ↔ a ≠ none)
    (m0 : ∀ c l, ev w (fun l => (lam l : L)) (m c l) ≠ 0) (v : ∀ c O, Over ℚ O →
      (∀ l, ev w (fun l => (lam l : L)) (n c l) / ev w (fun l => (lam l : L)) (m c l) ∈ O) →
        O.valuation (ev w (fun l => (lam l : L)) (n c (o c)) / ev w (fun l => (lam l : L)) (m c (o c))) = 1) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (mu : Λ → E) (N : ℕ), MatrixSymCondition (T 120 g) mu ∧ 0 < N ∧ N ≤ T 120 g ∧
      (∀ (Ω : Type) [Field Ω] (j : E →+* Ω) (x : κ → Ω), Specialises w x → ∀ a, ev x (j ∘ mu) (F (some a)) = 0) ∧
      ∀ (E' : Type) [Field E'] [NumberField E'] (j : E →+* E') (x : κ → E'),
      Specialises w x → ¬Exceptional (T 120 g) (x ∘ S) → ev x (j ∘ mu) (F none) ≠ 0 ∧ ∀ c, (∀ l, ev x (j ∘ mu) (m c l) ≠ 0) →
        (∀ p : InfinitePlace E', (∀ l, p (ev x (j ∘ mu) (n c l) / ev x (j ∘ mu) (m c l)) ≤ 1) →
          1 ≤ N * p (ev x (j ∘ mu) (n c (o c)) / ev x (j ∘ mu) (m c (o c)))) ∧ ∀ p : FinitePlace E',
            (∀ l, p (ev x (j ∘ mu) (n c l) / ev x (j ∘ mu) (m c l)) ≤ 1) → p N ≤ p (ev x (j ∘ mu) (n c (o c)) / ev x (j ∘ mu) (m c (o c))) := by
  classical
  have a0 : ∀ j k, Le j (T k g) g := fun j k => Le.subInProof_2 (xBound_2 k g)
  choose Q q1Impl q2Impl using fun c => subringInProof_18 ℚ L τ (Z c) (T 8 g) (w ∘ S) _ ⟨h.1, (add_le_add (le_of_add_le_left h.2.1) (c3Impl c)).trans
    (cMFieldProperties 1 0 ((a0 0 0).add (a0 0 0))), fun l => lamGt_7 al h g1 lam (b2Impl c l).1 (b2Impl c l).2 (m0 c l)⟩ {o c}
      fun O a b => ⟨_, Finset.mem_singleton_self _, v c O a b⟩
  have d1 : Le 0 (T 39 g) (T 30 (T 8 g)) := Le.subInProof_2 (sumIffAeval le_rfl)
  generalize T 30 (T 8 g) = d at q1Impl d1
  choose t ht using fun c => aevalIdentity_97 (q1Impl c (o c)) fun l => ev w (fun l => (lam l : L)) (n c l) / ev w (fun l => (lam l : L)) (m c l)
  have d2 : Le 3 (T 39 g) ((d + 1) ^ g) := (d1.add Le.ackBound).pow (a0 _ _)
  have d3 := d1.mul (a0 _ _)
  obtain ⟨r, hr⟩ : ∃ r : MvPolynomial (κ ⊕ Λ) ℤ → MvPolynomial (κ ⊕ Λ ⊕ Σ c, Z c → Fin (d + 1)) ℤ, (∀ P, Bounded g P → Bounded g (r P)) ∧
      ∀ (Ω : Type) [Field Ω] (x : κ → Ω) mu P, ev x mu (r P) = ev x (mu ∘ inl) P :=
    ⟨rename (Sum.map id inl), fun P b => boundedDegreeRename_4 b _, fun _ _ x mu P => aevalIdentity_137 x mu _ _ P⟩
  obtain ⟨K, mvPolynomialInProof, k⟩ : ∃ K : C → MvPolynomial (κ ⊕ Λ ⊕ Σ c, Z c → Fin (d + 1)) ℤ, (∀ c, Bounded (T 46 g) (K c)) ∧
      ∀ (Ω : Type) [Field Ω] (x : κ → Ω) mu c, (∀ l, ev x (mu ∘ inl) (m c l) ≠ 0) → (ev x mu (K c) = 0 ↔
        ev x (mu ∘ inl) (n c (o c)) / ev x (mu ∘ inl) (m c (o c)) * valuationLtIsAlgebraic (fun μ => mu (inr ⟨c, μ⟩))
          (fun l => ev x (mu ∘ inl) (n c l) / ev x (mu ∘ inl) (m c l)) = 1) := by
    have s : g + (1 + g * (d * g + d * g) + (d + 1) ^ g) + 1 ≤ T 46 g :=
      cMFieldProperties 7 39 (((a0 _ _).add ((Le.add Le.ackBound ((a0 _ _).mul (d3.add d3))).add d2.mono)).add Le.ackBound)
    refine ⟨fun c => addBound_2 (o c) (fun μ => X (inr (inr ⟨c, μ⟩))) (fun l => r (n c l)) fun l => r (m c l), fun c => boundedDegree_14 s
      (boundedDegreeGt (υ := κ ⊕ Λ ⊕ Σ c, Z c → Fin (d + 1)) (d := d) (o := o c) (c := fun μ => inr (inr ⟨c, μ⟩))
        (fun l => hr.1 _ (b2Impl c l).1) (fun l => hr.1 _ (b2Impl c l).2) (c3Impl c)),
      fun Ω _ x mu c z => ?_⟩
    have := addBoundIffMul (ev x mu) (d := d) (o := o c) (c := fun μ => X (inr (inr ⟨c, μ⟩))) (n := fun l => r (n c l))
      (m := fun l => r (m c l)) fun l => by rw [hr.2]; exact z l
    simpa only [hr.2, evalIdentity_42] using this
  obtain ⟨E, _, _, mu, ⟨s1, s2, N, s3Impl, s4Impl, cardGt⟩, u⟩ := sp L τ κ (Λ ⊕ Σ c, Z c → Fin (d + 1)) (ι ⊕ C) (T 46 g) w S
    (Sum.elim lam fun i => t i.1 i.2) (fun a => a.elim (r (F none)) (Sum.elim (fun a => r (F (some a))) K)) (famInProof_27 h (xBound_2 _ _)) (by
        rw [Fintype.card_sum, Fintype.card_sigma]
        exact (add_le_add c1 ((Finset.sum_le_card_nsmul _ _ ((d + 1) ^ g) fun c _ => by
          simpa using Nat.pow_le_pow_right d.succ_pos (c3Impl c)).trans (Nat.mul_le_mul_right _ c2))).trans
            (cMFieldProperties 5 39 ((a0 _ _).add ((a0 _ _).mul d2)))) (by
      rintro (_ | a | c)
      exacts [boundedDegree_14 (xBound_2 _ _) (hr.1 _ (b1Impl none)), boundedDegree_14 (xBound_2 _ _) (hr.1 _ (b1Impl (some a))), mvPolynomialInProof c]) (by
      rintro (_ | a | c) <;> simp only [optionEquivLeftEqAeval, Option.elim, elim_inl, elim_inr, hr.2]
      · exact iff_of_false (fun z => (f none).1 z rfl) (· rfl)
      · exact iff_of_true ((f (some a)).2 nofun) nofun
      have := q2Impl c
      rw [Finset.sum_singleton, ← ht] at this
      refine iff_of_true ((k L w _ c ?_).2 ?_) nofun
      exacts [m0 c, this])
  simp only [optionEquivLeftEqAeval, Option.elim, Sum.forall, elim_inl, elim_inr, hr.2] at u
  have l : T 60 (T 46 g) ≤ T 107 g := sumIffAeval le_rfl
  have l' : T 60 (T 46 g) ≤ T 120 g := sumIffAeval le_rfl
  refine ⟨E, _, ‹_›, mu ∘ inl, (d + 1) ^ g * N, ⟨s1.trans l', s2.trans (Nat.cast_le.2 l'), N, s3Impl, s4Impl.trans l', fun i => cardGt _⟩,
    by positivity, cMFieldProperties 1 107 ((Le.subInProof_2 (cMFieldProperties 3 39 d2)).mul (Le.subInProof_2 (s4Impl.trans l))),
    fun Ω _ j x e => (u Ω j x e).1.1, fun E' _ _ j x e z => ⟨fun i => z (exceptionalInProof_6 ((u E' j x e).2 i) l'), fun c i => ?_⟩⟩
  have := (k E' x (j ∘ mu) c i).1 ((u E' j x e).1.2 c)
  exact ⟨fun p b => cardLeLog p (fun μ => (up j (cardGt _)).2 p) b this (Nat.pow_le_pow_right d.succ_pos (c3Impl c)),
    fun p b => maxLeFinitePlace p (fun μ => (up j (cardGt _)).1) b this _⟩
theorem ht (al : CharZeroFamCondition) (subringInProof_18 : CharZeroFamCondition_2) (lo : IsCompactSpanBoundCondition) (sp : SubringCharZeroCondition_3) (morSubalgebraEndGt : IntermediateFieldIsAlgClosed) (algebraMapIdentity_5 : NumberFieldMvPolynomialCondition_31) (ms : NumberFieldInfinitePlaceCondition_22) : AffineHeightInlIdentityCondition := by
  intro L κ Λ ι 𝒜 _ _ _ _ _ _ _ n g e D w S lam F r l p q s c h k e0 bindEqAlgebraMap mulSumProdUnivTwo bp f q0 coeffIffRange
  classical
  simp only [optionEquivLeftEqAeval] at f q0 coeffIffRange
  have g1 : 1 ≤ g := by omega
  have n1 : n + 1 ≤ g := (Fintype.card_fin _).ge.trans (le_of_add_le_left h.2.1)
  obtain ⟨U, Λ', _, _, mu, u, j, c1, c2, c3Impl, ofNatCond, ofNatCond_2⟩ := vEqZero al subringInProof_18 lo (I := Σ a, Fin (r a) ⊕ Fin (l a)) lam (fun i => i.2.elim
    (fun t => ev w (fun l => (lam l : L)) (p i.1 t) / ev w (fun l => (lam l : L)) q) fun k => aeval w (s i.1 k)) c h
    (by simp only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin]; omega) (by
      rintro ⟨a, i | i⟩
      · exact lamGt_7 al h g1 lam ((bp a).1 i) mulSumProdUnivTwo q0
      simpa only [renameEqAeval, map_one, div_one, elim_inr] using lamGt_7 al h g1 lam (boundedDegreeRename_4 ((bp a).2 i) inl) (boundedDegree_14 g.zero_le boundedDegreeMvPolynomial_10) (by simp))
  choose k₀ ofNatCond_2 using fun i : {i : Σ a, Fin (r a) // ev w (fun l => (lam l : L)) (p i.1 i.2) ≠ 0} =>
    ofNatCond_2 ⟨i.1.1, inl i.1.2⟩ e _ (fun k => ⟨_, inr k⟩) e0 (div_ne_zero i.2 q0) (coeffIffRange _ _)
  have wl : T 163 (T 6 (T (50 * T 8 g) (T 8 g))) ≤ W g := (sumIffAeval le_rfl).trans (finsuppLeN g)
  have subgroupNormSq : g ≤ T 6 (T (50 * T 8 g) (T 8 g)) := (xBound_2 8 g).trans ((xBound_2 _ _).trans (xBound_2 _ _))
  generalize T 6 (T (50 * T 8 g) (T 8 g)) = G at c1 c2 wl subgroupNormSq
  have a0 : ∀ j {a}, a ≤ G → Le j (T 0 G) a := fun j _ b => Le.subInProof_2 (b.trans (xBound_2 0 G))
  obtain ⟨ρ, r1, r2⟩ : ∃ ρ : MvPolynomial (κ ⊕ Λ) ℤ → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ, (∀ {P}, Bounded g P → Bounded (T 3 G) (ρ P)) ∧
      ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m P, ev x m (ρ P) = ev x (m ∘ inl) P :=
    ⟨rename (Sum.map id inl), fun b => boundedDegree_14 (subgroupNormSq.trans (xBound_2 _ _)) (boundedDegreeRename_4 b _), fun x m P => aevalIdentity_137 x m _ _ P⟩
  obtain ⟨RelationTransGenCondition, JdImpl, j1Impl, j2Impl⟩ : ∃ RelationTransGenCondition JdImpl : Option U → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ, (∀ β, Bounded (T 3 G) (RelationTransGenCondition β) ∧ Bounded (T 3 G) (JdImpl β)) ∧
      ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m β, ev x m (RelationTransGenCondition β) = ev (x ∘ S) m (of fun a i => pderiv (inl a) (u β i)).det ∧
        ev x m (JdImpl β) = ev (x ∘ S) m (∏ i, u β i) := by
    have t := (Fintype.card_fin _).trans_le (n1.trans subgroupNormSq)
    exact ⟨fun β => rename (Sum.map S id) _, fun β => rename (Sum.map S id) _, fun β => ⟨boundedDegreeRename_4 (boundedDegree_14 (cMFieldProperties 3 0 ((a0 _ t).mul
      ((Le.mul (Le.ackBound (a := 2)) (a0 _ le_rfl)).add (a0 _ t)))) (boundedDegreeCard_4 fun a i => (fromBlocksIdentity _ Unit G G _ 0).2.2.2.2.2.2.2.2.1 (c2 β i) _)) _,
      boundedDegreeRename_4 (boundedDegree_14 (cMFieldProperties 1 0 ((a0 _ t).mul (a0 _ le_rfl))) (boundedDegreeCard_2 (c2 β)).2) _⟩, fun x m β => ⟨aevalIdentity_137 x m _ _ _, aevalIdentity_137 x m _ _ _⟩⟩
  have a3 : ∀ j {a}, a ≤ G → Le j (T 3 G) a := fun j _ b => Le.subInProof_2 (b.trans (xBound_2 3 G))
  have t3Impl : ∀ j, Le j (T 3 G) (T 3 G) := fun j => Le.subInProof_2 le_rfl
  have e3Impl := (a3 0 (show e ≤ G by omega)).mul (t3Impl 0)
  obtain ⟨matrixInProof_26, aevalLeMul, t1, t2, univPiFinset⟩ : ∃ (matrixInProof_26 : ∀ a, Option U → Fin (l a) → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ)
      (aevalLeMul : ∀ a, Option U → Fin (r a) → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ), (∀ a β k, Bounded (T 8 G) (matrixInProof_26 a β k)) ∧
      (∀ a β i, Bounded (T 8 G) (aevalLeMul a β i)) ∧ ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m a β i,
        (ev x m (JdImpl β) ≠ 0 → ev x (m ∘ inl) (p a i) ≠ 0 → ev x m (aevalLeMul a β i) ≠ 0) ∧ ∀ k, ev x m (matrixInProof_26 a β k) / ev x m (aevalLeMul a β i) =
          (ev x m (RelationTransGenCondition β) / ev x m (JdImpl β)) ^ e * aeval x (s a k) / (ev x (m ∘ inl) (p a i) / ev x (m ∘ inl) q) ^ e :=
    ⟨fun a β k => RelationTransGenCondition β ^ e * rename inl (s a k) * ρ q ^ e, fun a β i => JdImpl β ^ e * ρ (p a i) ^ e, fun a β k =>
      boundedDegree_14 (cMFieldProperties 3 3 ((e3Impl.add (a3 _ subgroupNormSq)).add e3Impl.mono)) (boundedDegree_19 (boundedDegree_19 (boundedDegree_20 (j1Impl β).1 e) (boundedDegreeRename_4 ((bp a).2 k) _)) (boundedDegree_20 (r1 mulSumProdUnivTwo) e)),
      fun a β i => boundedDegree_14 (cMFieldProperties 2 3 (e3Impl.add e3Impl)) (boundedDegree_19 (boundedDegree_20 (j1Impl β).2 e) (boundedDegree_20 (r1 ((bp a).1 i)) e)), fun x m a β i => by
        simp only [map_mul, map_pow, r2, renameEqAeval, div_pow]
        exact ⟨fun y z => mul_ne_zero (pow_ne_zero _ y) (pow_ne_zero _ z), fun k => natDegreeBound _ _ _ _ _⟩⟩
  have mvPowerSeriesDegree := fun β => (ofNatCond β).2.trans (congrArg₂ (· / ·) (j2Impl w _ β).1 (j2Impl w _ β).2).symm
  have j0Impl := fun β => div_ne_zero_iff.1 ((mvPowerSeriesDegree β).symm.trans_ne (ofNatCond β).1)
  obtain ⟨dimForAllData, hMvPolynomial_36, y1Impl, y2⟩ : ∃ dimForAllData hMvPolynomial_36 : Fin (n + 1) × Bool → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ,
      (∀ b, Bounded (T 8 G) (dimForAllData b) ∧ Bounded (T 8 G) (hMvPolynomial_36 b)) ∧ ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m b,
        (x (S b.1) ≠ 0 → ev x m (hMvPolynomial_36 b) ≠ 0) ∧ ev x m (dimForAllData b) / ev x m (hMvPolynomial_36 b) = cond b.2 (x (S b.1)) (x (S b.1))⁻¹ := by
    have a := fun i : κ ⊕ Λ ⊕ Λ' => boundedDegree_14 (g1.trans (subgroupNormSq.trans (xBound_2 8 _))) (boundedDegreeMvPolynomial_9 i)
    have b := boundedDegree_14 (T 8 G).zero_le (boundedDegreeMvPolynomial_10 (σ := κ ⊕ Λ ⊕ Λ'))
    refine ⟨fun b => cond b.2 (X (inl (S b.1))) 1, fun b => cond b.2 1 (X (inl (S b.1))), ?_, fun x m => ?_⟩ <;>
      rintro ⟨i, _ | _⟩ <;> simp [a, b, evalIdentity_93]
  have cUImpl : card (Option U) ≤ G := le_of_add_le_left c1
  obtain ⟨subfieldInProof_4, f1, f2⟩ : ∃ subfieldInProof_4 : MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ, Bounded (T 8 G) subfieldInProof_4 ∧ ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m, ev x m subfieldInProof_4 ≠ 0 ↔
      (ev x (m ∘ inl) (F none) ≠ 0 ∧ ev x (m ∘ inl) q ≠ 0) ∧ ∀ β, ev x m (RelationTransGenCondition β) ≠ 0 ∧ ev x m (JdImpl β) ≠ 0 :=
    ⟨_, boundedDegree_14 (cMFieldProperties 3 3 (((t3Impl _).add (t3Impl _)).add ((a3 _ cUImpl).mul ((t3Impl _).add (t3Impl _)))))
      (boundedDegree_19 (boundedDegree_19 (r1 (bindEqAlgebraMap none)) (r1 mulSumProdUnivTwo)) (boundedDegreeCard_2 fun β => boundedDegree_19 (j1Impl β).1 (j1Impl β).2).2), fun x m => by
        simp only [map_mul, map_prod, r2, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff]⟩
  obtain ⟨P0, p1, p2⟩ : ∃ P0 : (Σ a, Fin (r a)) → MvPolynomial (κ ⊕ Λ) ℤ, (∀ i, Bounded g (P0 i) ∧
      ev w (fun l => (lam l : L)) (P0 i) = 0) ∧ ∀ a i, ev w (fun l => (lam l : L)) (p a i) = 0 → P0 ⟨a, i⟩ = p a i := by
    refine ⟨fun i => if ev w (fun l => (lam l : L)) (p i.1 i.2) = 0 then p i.1 i.2 else 0, fun i => ?_, fun a i z => ite_eq_left z⟩
    beta_reduce
    split_ifs with z
    exacts [⟨(bp _).1 _, z⟩, ⟨boundedDegreeMvPolynomial_7, map_zero _⟩]
  have hContinuousAtEqCompContinuousOn : card (Λ ⊕ Λ') ≤ G + G := by rw [Fintype.card_sum]; omega
  obtain ⟨E₀, _, _, m₀, N, ⟨d0, dl, N', n0, n', s1⟩, inlInr_2, submoduleMatrix, s2, s3Impl⟩ := infinitePlaceDistinct_4 al subringInProof_18 sp (g := T 8 G) (ι := ι ⊕ Σ a, Fin (r a))
    (C := {i : Σ a, Fin (r a) // ev w (fun l => (lam l : L)) (p i.1 i.2) ≠ 0} × Option (Fin (n + 1) × Bool))
    (Z := fun c => Option (Option U × Fin (l c.1.1.1))) S (Sum.elim lam mu) (fun a => a.elim subfieldInProof_4 fun a =>
      ρ (a.elim (fun a => F (some a)) P0)) (fun _ => none) (fun c z => z.elim (c.2.elim (matrixInProof_26 _ none (k₀ c.1)) dimForAllData) fun z => matrixInProof_26 _ z.1 z.2)
    (fun c z => z.elim (c.2.elim (aevalLeMul _ none c.1.1.2) hMvPolynomial_36) fun z => aevalLeMul _ z.1 c.1.1.2)
    (famInProof_27 h (subgroupNormSq.trans (xBound_2 _ _))) (g1.trans (subgroupNormSq.trans (xBound_2 _ _))) (hContinuousAtEqCompContinuousOn.trans (cMFieldProperties 1 0 ((a0 _ le_rfl).add (a0 _ le_rfl)))) (by
      rw [Fintype.card_prod, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      refine cMFieldProperties 3 0 ((a0 _ ((Fintype.card_subtype_le _).trans ?_)).mul (((a0 _ (n1.trans subgroupNormSq)).mul Le.ackBound).add Le.ackBound))
      simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_add_distrib] at k ⊢
      omega) (fun c => by
      have := Finset.single_le_sum (f := fun a => r a + l a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c.1.1.1)
      rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
      exact cMFieldProperties 2 0 (((a0 _ cUImpl).mul (a0 _ (by omega))).add Le.ackBound)) (by
      rintro (_ | a | i)
      exacts [f1, boundedDegree_14 (boxInProof le_rfl) (r1 (bindEqAlgebraMap (some a))), boundedDegree_14 (boxInProof le_rfl) (r1 (p1 i).1)]) (by
      rintro ⟨i, _ | b⟩ (_ | z) <;> simp only [Option.elim, t1, t2, y1Impl, and_self]) (by
      rintro (_ | a | i) <;> simp only [Option.elim, elim_inl, elim_inr, r2]
      exacts [iff_of_false ((f2 _ _).2 ⟨⟨fun z => (f none).1 z rfl, q0⟩, j0Impl⟩) (· rfl), iff_of_true ((f (some a)).2 nofun) nofun,
        iff_of_true (p1 i).2 nofun]) (by
      rintro ⟨i, _ | b⟩ (_ | z) <;> simp only [Option.elim]
      exacts [(univPiFinset _ _ _ _ _).1 (j0Impl _).2 i.2, (univPiFinset _ _ _ _ _).1 (j0Impl _).2 i.2, (y2 _ _ b).1 (h.1.ne_zero b.1),
        (univPiFinset _ _ _ _ _).1 (j0Impl _).2 i.2]) (by
      rintro ⟨i, b⟩ O o z
      have := ofNatCond_2 i O o fun β k => by
        have := z (some (β, k))
        simp only [Option.elim, (univPiFinset w _ _ _ _).2, ← mvPowerSeriesDegree] at this
        exact this
      rcases b with _ | ⟨b, _ | _⟩ <;> simp only [Option.elim, (univPiFinset w _ _ _ _).2, ← mvPowerSeriesDegree, (y2 w _ _).2, cond, map_inv₀, this.2, inv_one]
      exact this.1)
  clear ofNatCond ofNatCond_2 mvPowerSeriesDegree j0Impl t1 t2 j1Impl r1
  have τ : E₀ →+* AlgebraicClosureCarrier := (IsAlgClosed.lift : E₀ →ₐ[ℚ] AlgebraicClosureCarrier)
  refine ⟨τ ∘ m₀ ∘ inl, fun x y a => (r2 x (τ ∘ m₀) _).symm.trans (s2 _ τ x y (inl a)), fun K x H Δ addSubmonoidInProof_2 H1 y z hx => ?_⟩
  have H0 := zero_le_one.trans H1
  have D1 : 1 ≤ Δ := (le_add_of_le_of_nonneg (Nat.one_le_cast.2 Module.finrank_pos)
    (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K.F)))).trans addSubmonoidInProof_2
  have D0Impl := zero_le_one.trans D1
  obtain ⟨E, _, _, σ, hMap_297, ξ, rfl, x1, lE⟩ : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (σ : E →+* AlgebraicClosureCarrier) (hMap_297 : E₀ →+* E) (ξ : κ → E),
      τ = σ.comp hMap_297 ∧ (∀ i, σ (ξ i) = algebraMap K.F AlgebraicClosureCarrier (x i)) ∧
        Module.finrank ℚ E + ProjectiveDynamics.logNumberField E ≤ (T 2 (T 120 (T 8 G)) : ℕ) * Δ :=
    let ⟨E, a, b, c⟩ := morSubalgebraEndGt E₀ τ K _ Δ d0 dl addSubmonoidInProof_2
    ⟨E.F, inferInstance, inferInstance, algebraMap E.F AlgebraicClosureCarrier, τ.codRestrict E.F a, fun i => ⟨x i, b (x i).2⟩, rfl, fun _ => rfl, c⟩
  have x2Impl : ∀ [Algebra ℤ K.F] (P : MvPolynomial κ ℤ), σ (aeval ξ P) = algebraMap K.F AlgebraicClosureCarrier (aeval x P) := fun P => by rw [aevalIdentity_41, aevalIdentity_41, _root_.funext x1]
  have valuePos_6 : ∀ {ι : Type} [Fintype ι] (a : ι → K.F) (b : ι → E), (∀ i, σ (b i) = algebraMap K.F AlgebraicClosureCarrier (a i)) → ProjectiveDynamics.varLocalHeight a = ProjectiveDynamics.varLocalHeight b := fun a b h =>
    (EffectiveElimination.C.ImpHidingTheory.affineHeightEqLogHeight_2 _ a).symm.trans ((congrArg affineHeightImpl (_root_.funext h).symm).trans (EffectiveElimination.C.ImpHidingTheory.affineHeightEqLogHeight_2 σ b))
  replace s1 := fun l => up hMap_297 (s1 l)
  replace s2 := s2 E hMap_297
  replace s3Impl := s3Impl E hMap_297
  obtain ⟨m, hm⟩ : ∃ m, hMap_297 ∘ m₀ = m := ⟨_, rfl⟩
  replace s1 : ∀ l, IsIntegral ℤ (N' * m l) ∧ ∀ v : InfinitePlace E, v (m l) ≤ N' := hm ▸ s1
  have zilberPinkConjectureEqToL : ∀ l, (minpoly ℚ (m l)).natDegree ≤ T 120 (T 8 G) := fun l => by
    rw [← hm]
    exact (congrArg Polynomial.natDegree (minpoly.algHom_eq hMap_297.toRatAlgHom hMap_297.injective (m₀ l))).trans_le ((minpoly.natDegree_le _).trans d0)
  rw [hm] at s2 s3Impl
  have powBoundInProof_2 : ∀ P, aeval (Sum.elim (fun i => (x i : AlgebraicClosureCarrier)) (σ.comp hMap_297 ∘ m₀ ∘ inl)) P = σ (ev ξ (m ∘ inl) P) := fun P => ((aevalIdentity_181 σ _ _ P).trans
    (by rw [show σ ∘ ξ = fun i => (x i : AlgebraicClosureCarrier) from _root_.funext x1, ← hm]; rfl)).symm
  have powBoundInProof_8 : ∀ i, ProjectiveDynamics.varLocalHeight ![1, ξ i] ≤ H := fun i => (valuePos_6 _ _ (Fin.forall_fin_two.2 ⟨(map_one σ).trans (map_one _).symm, x1 i⟩)).ge.trans (hx i)
  replace y : Specialises w ξ := fun P v => (map_eq_zero σ).1 ((@x2Impl (_) P).trans ((congrArg _ (y P v)).trans (map_zero _)))
  replace z : ¬Exceptional (W g) (ξ ∘ S) := fun ⟨P, a, b, v⟩ => z ⟨P, a, b, (map_eq_zero (algebraMap K.F AlgebraicClosureCarrier)).1 (by
    rw [← aeval_rename, ← @x2Impl (_), aeval_rename, v, map_zero])⟩
  have l1 : T 120 (T 8 G) ≤ T 129 G := sumIffAeval le_rfl
  obtain ⟨v0, v1⟩ := s3Impl ξ y fun v => z (exceptionalInProof_6 v ((boxInProof l1).trans wl))
  replace v0 := (f2 ξ m).1 v0
  refine ⟨by rw [powBoundInProof_2]; exact (map_ne_zero σ).2 v0.1.1, fun a β hβ => ?_⟩
  rw [_root_.funext fun i => powBoundInProof_2 (p a i), show affineHeightImpl (fun i => σ (ev ξ (m ∘ inl) (p a i))) = ProjectiveDynamics.varLocalHeight fun i =>
    ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q from (EffectiveElimination.C.ImpHidingTheory.affineHeightEqLogHeight_2 σ fun i => ev ξ (m ∘ inl) (p a i)).trans
      ((ProjectiveDynamics.logHeightSmulEqLogHeightLogHeightEq _ (inv_ne_zero v0.1.2)).symm.trans (congrArg _ (_root_.funext fun i => (div_eq_inv_mul _ _).symm))),
    valuePos_6 (fun k => aeval x (s a k)) (fun k => aeval ξ (s a k)) fun k => x2Impl (s a k)]
  have u0 : ∀ β i, ev (ξ ∘ S) m (u β i) ≠ 0 := fun β i => Finset.prod_ne_zero_iff.1
    (((j2Impl ξ m β).2.trans (map_prod _ _ _)).symm.trans_ne (v0.2 β).2) i (Finset.mem_univ i)
  have u1 : ∀ i, ev (ξ ∘ S) m (u none i) = ξ (S i) := fun i => by rw [c3Impl]; exact evalIdentity_93 _ _ _
  replace v1 := fun i (γ : ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q ≠ 0) b => v1 (⟨⟨a, i⟩, fun t => (div_ne_zero_iff.1 γ).1 (by
      rw [← p2 a i t, ← r2]; exact s2 ξ y (inr ⟨a, i⟩))⟩, b) (by
    have := fun β => (univPiFinset ξ m a β i).1 (v0.2 β).2 (div_ne_zero_iff.1 γ).1
    rcases b with _ | b <;> rintro (_ | z)
    exacts [this none, this z.1, (y2 ξ m b).1 ((u1 _).symm.trans_ne (u0 _ _)), this z.1])
  simp only [Option.forall, Prod.forall, Bool.forall_bool, Option.elim, cond, (univPiFinset ξ m a _ _).2, (y2 ξ m _).2, ← u1] at v1
  have ci := fun i γ (P : InfinitePlace E) => powBoundInProof_411 γ P inlInr_2 (j := fun β => ev ξ m (RelationTransGenCondition β) / ev ξ m (JdImpl β))
    (s := fun k => aeval ξ (s a k)) fun t => (v1 i γ).1.1 P ⟨t _ _, t _, fun _ => t _⟩
  by_cases γ : (fun i => ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q) = 0
  · rw [γ, ProjectiveDynamics.valueEqZero_33, mul_zero]
    exact add_nonneg (ProjectiveDynamics.valueNonneg_7 _) (by positivity)
  obtain ⟨k, mvPolynomialInProof⟩ : ∃ k, aeval ξ (s a k) ≠ 0 := by
    obtain ⟨i, γ⟩ := Function.ne_iff.1 γ
    obtain ⟨_, k, t⟩ := ci i γ (Classical.arbitrary _)
    exact ⟨k, fun z => (pow_pos (InfinitePlace.pos_iff.2 γ) e).not_ge (by rwa [z, map_zero, mul_zero, mul_zero] at t)⟩
  have J := fun β => div_ne_zero (v0.2 β).1 (v0.2 β).2
  refine (ms E _ _ β _ _ (fun i => ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q) (fun k => aeval ξ (s a k)) (fun i => ξ i)
    (fun β => ev ξ m (RelationTransGenCondition β) / ev ξ m (JdImpl β)) (fun β i => ev (ξ ∘ S) m (u β i)) e N _ e0 inlInr_2 (Function.ne_iff.2 ⟨k, mvPolynomialInProof⟩)
    (fun β => ⟨J β, u0 β⟩) (fun P i => ?_) (fun P i => ?_) (fun P t => ?_) (algebraMapIdentity_5 E _ _ _ (T 130 G) m (ξ ∘ S) u H _ N'
      (le_trans (b := G + G + (G + G)) (by omega) (cMFieldProperties 2 0 (((a0 _ le_rfl).add (a0 _ le_rfl)).add
        ((a0 _ le_rfl).add (a0 _ le_rfl))))) lE (fun l => boxInProof ((zilberPinkConjectureEqToL l).trans l1)) n0
      (boxInProof (n'.trans l1)) s1 (fun β i => boundedDegree_14 (xBound_2 _ _) (c2 β i)) H0 (fun i => powBoundInProof_8 _) (fun v => z (exceptionalInProof_6 v ((sumIffAeval le_rfl).trans wl))) _ _ (fun _ _ => rfl) fun β =>
        ⟨J β, (congrArg₂ (· / ·) (j2Impl ξ m β).1 (j2Impl ξ m β).2).trans (detIdentity_22 (ev (ξ ∘ S) m) _ _).symm⟩)).trans ?_
  · by_cases γ : ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q = 0
    · exact ⟨none, k, by rw [γ, map_zero, zero_pow e0.ne']; positivity⟩
    exact ci i γ P
  · by_cases γ : ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q = 0
    · have := mul_pos (pow_pos (FinitePlace.pos_iff (w := P).2 (J none)) e) (FinitePlace.pos_iff (w := P).2 mvPolynomialInProof)
      exact ⟨none, k, by rw [γ, map_zero, zero_pow e0.ne', mul_zero]; exact ⟨this.le, fun _ => .inr this⟩⟩
    exact algebraicClosureInProof_6 γ P fun t => ⟨(v1 i γ).1.2 P ⟨t _ _, t _, fun _ => t _⟩, fun b => ⟨fun z => ((v1 i γ).2 b).2.2 P ⟨z, t _, fun _ => t _⟩,
      fun z => ((v1 i γ).2 b).1.2 P ⟨z, t _, fun _ => t _⟩⟩⟩
  · have : Nonempty (Fin (l a)) := ⟨k⟩
    obtain ⟨O, o⟩ := ValuationLemmas.existsHeightOneSpectrumAsIdeal σ (subringMvPolynomial_3 P)
    obtain ⟨η, b⟩ := hβ (O.comap (algebraMap K.F AlgebraicClosureCarrier)) fun i b => ValuationSubring.mem_comap.2 (by
      rw [← x1]; exact (SetLike.ext_iff.1 o (ξ i)).2 (t ⟨i, b⟩))
    exact ⟨_, maxIdentity_7 P o (fun k => x2Impl (s a k)) (x2Impl η) b⟩
  have b1Impl := Finset.sum_le_card_nsmul Finset.univ _ H fun (i : β) _ => powBoundInProof_8 i
  have b2Impl : T 30 (T 130 G) * T 2 (T 120 (T 8 G)) + 3 * N ≤ W g := (cMFieldProperties 2 161 (((Le.subInProof_2 (sumIffAeval le_rfl)).mul (Le.subInProof_2 (sumIffAeval l1))).add
    (Le.mul Le.ackBound (Le.subInProof_2 (boxInProof (submoduleMatrix.trans l1)))))).trans wl
  rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at b1Impl
  rw [max_eq_left (by positivity)]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ e.cast_nonneg) _
  have b3Impl := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 b2Impl) D0Impl
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at b3Impl
  linarith only [b1Impl, b3Impl, le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) N) D1]

end
end SmallPointsDescentNumberField.LeOfAddLeLeftIffOfFalseTheory

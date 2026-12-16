module

public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.PolynomialLeCard
public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.VleftIdentityLeRfl2

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.OrdOrientedTheory
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

section ordInProof_11
variable {Z X' Y' : V → Type} [∀ v, Fintype (Z v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

theorem protectedCondition_3 (h : ProtectedCondition S T) : ProtectedCondition T S :=
  ⟨h.2, h.1⟩

theorem protectedCondition {U : (∀ v, Z v) → ℚ} (h : ProtectedCondition S T) (h' : ProtectedCondition T U) : ProtectedCondition S U :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem protectedCondition_2 {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : ProtectedCondition S T)
    (h' : ProtectedCondition S' T') :
    ProtectedCondition (tensorKroneckerProduct S S') (tensorKroneckerProduct T T') :=
  ⟨h.1.kroneckerMapEqTrace h'.1, h.2.kroneckerMapEqTrace h'.2⟩

theorem sNeZero (h : ProtectedCondition S T) (hT : T ≠ 0) : S ≠ 0 :=
  h.2.finrankBound.lamNeZero hT

theorem injectiveSurjective (e : ∀ v, X v ≃ Y v) (h : ∀ x, S x = T fun v => e v (x v)) {G : Flat}
    {y : V → EuclideanPlane} {c : ℝ}
    (hT : PolynomialVleftCondition G T y c) : PolynomialVleftCondition G S y c :=
  (PolynomialVleftCondition.castSuccEqLast (fun v => (e v).symm) (fun v => (e v).symm.injective) (by simp [h])
    fun x _ v => (e v).symm.surjective _).2 hT

end ordInProof_11

def logCard_7 (Wo : V → Type) [∀ v, Fintype (Wo v)] : ℝ := ∑ v, Real.log (Fintype.card (Wo v))

def OrdLogCardCondition (T : (∀ v, X v) → ℚ) (y : V → EuclideanPlane) (ord : V → ℕ) (h j : ℝ) (𝒢 : Set Flat) : Prop :=
  ∃ (EvalElimCondition Wo : V → Type) (_ : ∀ v, Fintype (EvalElimCondition v)) (_ : ∀ v, Fintype (Wo v))
    (O : (∀ v, EvalElimCondition v × Wo v) → ℚ),
    ProtectedCondition O T ∧ OrdUpdateCondition O ord h ∧ ∀ G ∈ 𝒢, PolynomialVleftCondition G O y (logCard_7 Wo - j)

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → EuclideanPlane} {ord : V → ℕ} {h h' j j' : ℝ}
  {𝒢 : Set Flat}

theorem OrdLogCardCondition.congr (hS : OrdLogCardCondition S y ord h j 𝒢) (e : ProtectedCondition S T) : OrdLogCardCondition T y ord h j 𝒢 := by
  obtain ⟨EvalElimCondition, Wo, _, _, O, hO, ht⟩ := hS
  exact ⟨EvalElimCondition, Wo, _, _, O, protectedCondition hO e, ht⟩

omit [DecidableEq V] in
private theorem logCardIdentity {Wo ordInProof_10 : V → Type} [∀ v, Fintype (Wo v)] [∀ v, Fintype (ordInProof_10 v)]
    (w : ∀ v, Wo v) (w' : ∀ v, ordInProof_10 v) :
    logCard_7 (fun v => Wo v × ordInProof_10 v) = logCard_7 Wo + logCard_7 ordInProof_10 := by
  simp only [logCard_7, Fintype.card_prod, Nat.cast_mul, ← sum_add_distrib]
  exact sum_congr rfl fun v _ =>
    Real.log_mul (Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w v⟩).ne')
    (Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w' v⟩).ne')

theorem OrdLogCardCondition.kroneckerMapEqTrace (hS : OrdLogCardCondition S y ord h j 𝒢) (hT : OrdLogCardCondition T y ord h' j' 𝒢) (hS0 : S ≠ 0)
    (hT0Impl : T ≠ 0) :
    OrdLogCardCondition (tensorKroneckerProduct S T) y ord (h + h') (j + j') 𝒢 := by
  obtain ⟨EvalElimCondition, Wo, _, _, O, hO, hc, ht⟩ := hS
  obtain ⟨ordInProof_9, ordInProof_10, _, _, O', hO', hc', ht'⟩ := hT
  have h0 := sNeZero hO hS0
  have h0Impl := sNeZero hO' hT0Impl
  obtain ⟨x, -⟩ := Function.ne_iff.1 h0
  obtain ⟨x', -⟩ := Function.ne_iff.1 h0Impl
  let e v := Equiv.prodProdProdComm (EvalElimCondition v) (ordInProof_9 v) (Wo v) (ordInProof_10 v)
  refine ⟨fun v => EvalElimCondition v × ordInProof_9 v, fun v => Wo v × ordInProof_10 v, inferInstance, inferInstance, ordInProof_3 O O',
    protectedCondition (ProtectedCondition.of_isomorphic e fun _ => rfl) (protectedCondition_2 hO hO'),
    hc.ordInProof_3 hc', fun G hG => ?_⟩
  convert injectiveSurjective (S := ordInProof_3 O O') e (fun _ => rfl) ((ht G hG).kroneckerMapEqTrace h0 h0Impl (ht' G hG)) using 1
  rw [logCardIdentity (fun v => (x v).2) fun v => (x' v).2]
  ring

def topBound_3 (p : Prop) [Decidable p] (M : Type) : (¬p → M) × (p → M) ≃ M where
  toFun x := if h : p then x.2 h else x.1 h
  invFun a := (fun _ => a, fun _ => a)
  left_inv x := by
    by_cases h : p
    · exact Prod.ext (funext fun h' => absurd h h') (funext fun _ => dite_eq_left h)
    · exact Prod.ext (funext fun _ => dite_eq_right h) (funext fun h' => absurd h' h)
  right_inv a := by simp

theorem topBoundIdentity {p : Prop} [Decidable p] {M : Type} (h : ¬p) (x : (¬p → M) × (p → M)) :
    topBound_3 p M x = x.1 h :=
  dif_neg h

instance instFintypeInProof_2 (p : Prop) (M : Type) [Fintype M] : Fintype (p → M) := Fintype.ofFinite _

theorem subsingletonInProof {p : Prop} (h : ¬p) (M : Type) : Subsingleton (p → M) :=
  ⟨fun _ _ => funext fun hp => (h hp).elim⟩

theorem oneIdentity_149 {p : Prop} (h : ¬p) (M : Type) [Fintype M] : Fintype.card (p → M) = 1 :=
  Fintype.card_eq_one_iff.2 ⟨h.elim, fun _ => funext fun hp => (h hp).elim⟩

omit [DecidableEq V] in
theorem outIdentity_3 (out : V → Prop) [DecidablePred out] :
    logCard_7 (fun v => out v → X v) = ∑ v with out v, Real.log (Fintype.card (X v)) := by
  rw [logCard_7, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with hvImpl
  · haveI := uniqueProp hvImpl
    rw [Fintype.card_congr (Equiv.piUnique fun _ => X v)]
  · rw [oneIdentity_149 hvImpl, Nat.cast_one, Real.log_one]

section unit
variable {M : Type} [Fintype M] [DecidableEq M]

private theorem topBoundGt {U : Finset V} {s : V} (hs : s ∈ U)
    (hordImpl : ∀ v ∈ U, v ≠ s → ord s < ord v) :
    OrdUpdateCondition (fun x : ∀ v, (¬(v = s ∨ v ∉ U) → M) × ((v = s ∨ v ∉ U) → M) =>
      equalityTensor U fun v => topBound_3 _ M (x v))
      ord 0 := by
  refine ⟨fun v x =>
    if v = s ∨ v ∉ U then 1 else if topBound_3 _ M (x v) = topBound_3 _ M (x s) then 1 else 0,
    fun v x => by dsimp only; split_ifs <;> norm_num, fun v x x' h1 h2 => ?_, fun v x => ?_,
    fun x => ?_⟩
  · by_cases hvImpl : v = s ∨ v ∉ U
    · simp [hvImpl]
    · simp only [if_neg hvImpl, topBoundIdentity hvImpl, h1, h2 s (hordImpl v (by tauto) (by tauto))]
  · by_cases hvImpl : v = s ∨ v ∉ U
    · simp only [hvImpl, if_true, sum_const, nsmul_eq_mul, mul_one, card_univ]
      exact Nat.cast_le_one.2
        (Fintype.card_le_one_iff_subsingleton.2 ⟨fun _ _ => funext fun h => absurd trivial h⟩)
    · simp only [hvImpl, if_false, Function.update_self,
        Function.update_of_ne (Ne.symm (not_or.1 hvImpl).1), topBoundIdentity hvImpl, sum_boole,
        Nat.cast_le_one]
      exact card_le_one.2 fun a ha b hb =>
        funext fun _ => (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm
  · dsimp only
    rw [Real.exp_zero, one_mul]
    unfold equalityTensor
    split_ifs with hallImpl
    · rw [Rat.cast_one, abs_one]
      exact (prod_eq_one fun v _ => by
        split_ifs with hvImpl h2 <;> first | rfl | exact absurd (hallImpl v (by tauto) s hs) h2).ge
    · rw [Rat.cast_zero, abs_zero]
      exact prod_nonneg fun v _ => by split_ifs <;> norm_num

theorem ordWlog [Nonempty V] [Nonempty M] (hordImpl : Function.Injective ord) (U : Finset V) :
    OrdLogCardCondition (equalityTensor (A := M) U) y ord 0 0 𝒢 := by
  wlog hU : U.Nonempty generalizing U
  · convert this {Classical.arbitrary V} (by simp) using 1
    ext
    simp [not_nonempty_iff_eq_empty.1 hU, equalityTensor]
  obtain ⟨s, hs, hminImpl⟩ := U.exists_min_image ord hU
  have hc : #({v | v = s ∨ v ∉ U} : Finset V) = 1 + #Uᶜ := by
    rw [show ({v | v = s ∨ v ∉ U} : Finset V) = insert s Uᶜ by ext; simp,
      card_insert_of_notMem (by simpa using hs), add_comm]
  refine ⟨fun v => ¬(v = s ∨ v ∉ U) → M, fun v => (v = s ∨ v ∉ U) → M, inferInstance,
    inferInstance, fun x => equalityTensor U fun v => topBound_3 _ M (x v),
    ProtectedCondition.of_isomorphic (fun v => topBound_3 _ M) fun _ => rfl,
    topBoundGt hs fun v hvImpl hvs => (hminImpl v hvImpl).lt_of_ne fun h => hvs (hordImpl h).symm, fun G _ => ?_⟩
  convert injectiveSurjective (fun v => topBound_3 (v = s ∨ v ∉ U) M) (fun _ => rfl)
    (logCard_6 G hU y) using 1
  rw [outIdentity_3 (X := fun _ => M), sub_zero, sum_const, nsmul_eq_mul, hc, Nat.cast_add,
    Nat.cast_one]

end unit

private theorem integralOrd [Nonempty V] (hordImpl : Function.Injective ord) {m : ℕ}
    {X : Fin m → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} (h0 : ∀ i, T i ≠ 0)
    (hT : ∀ i, OrdLogCardCondition (T i) y ord 0 0 𝒢) : OrdLogCardCondition (integralInProof T) y ord 0 0 𝒢 := by
  induction m with
  | zero =>
    refine OrdLogCardCondition.congr (ordWlog (M := Unit) hordImpl ∅)
      (ProtectedCondition.of_isomorphic (fun v => Equiv.ofUnique _ _) fun _ => ?_)
    simp [equalityTensor, integralInProof]
  | succ m ih =>
    have := (hT 0).kroneckerMapEqTrace (ih (fun i => h0 i.succ) fun i => hT i.succ) (h0 0)
      (integralNeZero fun i => h0 i.succ)
    simp only [add_zero] at this
    exact this.congr (protectedCondition_3 (ProtectedCondition.of_isomorphic (fun v => (Fin.consEquiv fun i => X i v).symm)
      fun _ => Fin.prod_univ_succ _))

theorem ordInProof_6 [Nonempty V] (hordImpl : Function.Injective ord) (z : SInfData V) :
    OrdLogCardCondition z.evalEqSum y ord 0 0 𝒢 :=
  integralOrd hordImpl (fun _ => neIffArbitrary _) fun _ => ordWlog hordImpl _

theorem injectiveNeOrd (t : V) : ∃ ord : V → ℕ, Function.Injective ord ∧ ∀ v ≠ t, ord t < ord v := by
  refine ⟨fun v => if v = t then 0 else (Fintype.equivFin V v : ℕ) + 1, fun a b hab => ?_,
    fun v hvImpl => by simp [hvImpl]⟩
  by_cases ha : a = t <;> by_cases hb : b = t <;> simp_all [Fin.val_inj]

theorem ordInProof_4 (hordImpl : Function.Injective ord) {t : V} (ht : ∀ v ≠ t, ord t < ord v)
    (A : Finset (X t))
    (hA : ∀ x, S x ≠ 0 → x t ∈ A) (intermediateFieldAdjoin_53 : ∀ G ∈ 𝒢, PolynomialVleftCondition G S y (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(S x : ℝ)| ≤ Real.exp h) :
    OrdLogCardCondition S y ord h j 𝒢 := by
  let F : ∀ v, Finset (X v) := Function.update (fun v => univ) t A
  let e v (a : (¬v = t → F v) × (v = t → F v)) : X v := (topBound_3 (v = t) (F v) a).1
  have he v : Function.Injective (e v) := Subtype.val_injective.comp (topBound_3 _ _).injective
  have h0 x (hx : S x ≠ 0) v : x v ∈ Set.range (e v) := by
    have : x v ∈ F v := by rcases eq_or_ne v t with rfl | hvImpl <;> simp [F, *]
    exact ⟨(topBound_3 _ _).symm ⟨x v, this⟩, by simp [e]⟩
  refine ⟨fun v => ¬v = t → F v, fun v => v = t → F v, inferInstance, inferInstance,
    fun z => S fun v => e v (z v), ⟨MaxCondition.sub' e fun _ => rfl, MaxCondition.castSuccEqLast e he (fun _ => rfl) h0⟩,
    ?_,
    fun G hG => ?_⟩
  · haveI := subsingletonInProof (not_not.2 (rfl : t = t)) (F t)
    refine ordInProof_2 hordImpl t ht (fun v hvImpl => subsingletonInProof hvImpl _) fun a =>
      le_trans ?_ (hh (e t a))
    refine (sum_map _ ⟨fun x v => e v (x v), fun x x' hxx => funext fun v => he v (congr_fun hxx v)⟩
      fun x' => |(S x' : ℝ)|).ge.trans
      (sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_) fun _ _ _ => abs_nonneg _)
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hx'
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact congrArg (e t) hx
  · simpa [outIdentity_3 fun v => v = t, filter_eq', F]
      using (PolynomialVleftCondition.castSuccEqLast e he (fun _ => rfl) h0).1 (intermediateFieldAdjoin_53 G hG)

end ArithmeticProofFramework.FlatRealization.OrdOrientedTheory

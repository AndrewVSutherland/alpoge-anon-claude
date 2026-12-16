import P.ArithmeticMiyaokaYau.UniformAlgebraicMaps.RelativeInequalityAt

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open MvPolynomial Module FunctionFieldCurves DynamicalSetting Parshin PlainLogHeightNonnegTheory SearchHeights Encodable V.SchemeSetting
open scoped Classical

namespace ExistsConstProjTheory

theorem iSupNonneg {V : Type} {b b' : ℕ} {R : (V → ℂ) → Prop} (h : SearchProcedureEncodeCondition b R) (le : b ≤ b') : SearchProcedureEncodeCondition b' R :=
  let ⟨E, v, l, h⟩ := h; ⟨E, v, l.trans le, h⟩

theorem primrecBound_3 {V : Type} (q : Prop) (u : V) : primrecInProof_2 (if q then 0 else X u : MvPolynomial V ℤ) ≤ 2 := by
  split_ifs
  · simp [primrecInProof_2]
  · simp [primrecInProof_2, support_X]

theorem leAntisymmISupLeEq_3 {k I ι : Type} [Zero k] [Finite I] [Finite ι] (g : k → ℝ) (h0 : g 0 = 0) (hg : ∀ c, 0 ≤ g c)
    (a : ι → k) (e : I → ι) (h : ∀ i ∉ Set.range e, a i = 0) : ⨆ i, g (a i) = ⨆ i, g (a (e i)) := by
  refine le_antisymm (Real.iSup_le (fun i => ?_) (Real.iSup_nonneg fun _ => hg _))
    (Real.iSup_le (fun i => le_ciSup (Finite.bddAbove_range fun i => g (a i)) (e i)) (Real.iSup_nonneg fun _ => hg _))
  by_cases hi : i ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hi
    exact le_ciSup (Finite.bddAbove_range fun i => g (a (e i))) i
  · rw [h i hi, h0]
    exact Real.iSup_nonneg fun _ => hg _

theorem valGtIdentity_2 {L Ω I ι : Type} [Field L] [Field Ω] [Algebra L Ω] [Finite I] [Finite ι] (τ : Ω) (a : ι → Ω) (e : I → ι)
    (h : ∀ i ∉ Set.range e, a i = 0) : valGt L τ a = valGt L τ fun i => a (e i) :=
  congrArg eNNRealLeBall (funext fun b => congrArg Real.log
    (leAntisymmISupLeEq_3 (fun c => (b.1 c : ℝ)) (by simp) (fun _ => NNReal.coe_nonneg _) a e h))

theorem heightIdentity_21 (hP : PluricanonicalDegree.NumberFieldPlaceCondition) {I ι : Type} [Finite I] [Finite ι] (a : ι → AlgebraicClosureCarrier) (e : I → ι)
    (h : ∀ i ∉ Set.range e, a i = 0) {s : I → AlgebraicClosureCarrier} (hs : ∀ i, a (e i) = s i) (h0 : s ≠ 0) : heightImpl a = heightImpl s := by
  obtain rfl : (fun i => a (e i)) = s := funext hs
  obtain ⟨E, _, _, _, T, hE⟩ := algebraMapEqZero_2 hP ι a
  have h1 := ((hP.sum E T ι a hE).1 fun z => h0 (by rw [z]; rfl)).2
  have h2 := ((hP.sum E T I _ fun i => hE (e i)).1 h0).2
  rw [show (fun v : AbsoluteValue AlgebraicClosureCarrier ℝ => Real.log (⨆ i, v (a i))) = fun v => Real.log (⨆ i, v (a (e i))) from
    funext fun v => congrArg Real.log (leAntisymmISupLeEq_3 v v.map_zero v.nonneg a e h), h2] at h1
  have hd : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  exact (mul_left_cancel₀ hd.ne' h1).symm

theorem valueNeZero_367 {k I : Type} [Zero k] {r : ℕ} (a : ℕ → k) (e : I → Fin r) (h : ∀ i ∉ Set.range e, a i = 0)
    (h0 : ∃ i < r, a i ≠ 0) : (fun i => a (e i)) ≠ 0 := by
  obtain ⟨i, hi, h0⟩ := h0
  intro z
  refine h0 (by_cases (p := ⟨i, hi⟩ ∈ Set.range e) (fun ⟨j, hj⟩ => ?_) (h ⟨i, hi⟩))
  have := congrFun z j
  rwa [hj] at this

variable {I J : Type} {r : ℕ} (equivRefl : I → Fin r) (finiteIndexInProof_19 : J → Fin r)

def ackBound : I ⊕ J → ℕ := Sum.elim (fun i => 2 * equivRefl i) fun j => 2 * finiteIndexInProof_19 j + 1

theorem ackBoundLtMul : ∀ v, ackBound equivRefl finiteIndexInProof_19 v < 2 * r
  | .inl i => by have := (equivRefl i).2; simp only [ackBound, Sum.elim_inl]; omega
  | .inr i => by have := (finiteIndexInProof_19 i).2; simp only [ackBound, Sum.elim_inr]; omega

theorem ackBoundEquivRefl (hI : equivRefl.Injective) (hJImpl : finiteIndexInProof_19.Injective) : (ackBound equivRefl finiteIndexInProof_19).Injective := by
  rintro (i | i) (j | j) h <;> simp only [ackBound, Sum.elim_inl, Sum.elim_inr] at h
  · rw [hI (Fin.ext (by omega) : equivRefl i = equivRefl j)]
  · omega
  · omega
  · rw [hJImpl (Fin.ext (by omega) : finiteIndexInProof_19 i = finiteIndexInProof_19 j)]

theorem mvPolynomialIdentity_6 {k : Type} [Zero k] {x : ℕ → k} (h : ∀ u < 2 * r, u ∉ Set.range (ackBound equivRefl finiteIndexInProof_19) → x u = 0) :
    (∀ i ∉ Set.range equivRefl, x (2 * i) = 0) ∧ ∀ i ∉ Set.range finiteIndexInProof_19, x (2 * i + 1) = 0 := by
  refine ⟨fun i hi => h _ (by omega) ?_, fun i hi => h _ (by omega) ?_⟩ <;> rintro ⟨j | j, hj⟩ <;>
    simp only [ackBound, Sum.elim_inl, Sum.elim_inr] at hj
  · exact hi ⟨j, Fin.ext (by omega)⟩
  · omega
  · omega
  · exact hi ⟨j, Fin.ext (by omega)⟩

theorem encodeBound_2 {G : ℕ → ℕ} (hG : PureMvPolynomialPrimrecEncodeData G) {R : (I ⊕ J → ℂ) → Prop} {c : ℕ} (h : SearchProcedureEncodeCondition c R) : ∃ E : List SearchProcedure,
    encode E ≤ G (G (c + G 2 + (2 * r + 1)) + 2 * r) ∧ ∀ x, Proj E r x ↔ R (x ∘ ackBound equivRefl finiteIndexInProof_19) ∧
      ∀ u < 2 * r, u ∉ Set.range (ackBound equivRefl finiteIndexInProof_19) → x u = 0 := by
  let e : I ⊕ J → Fin (2 * r) := fun v => ⟨_, ackBoundLtMul equivRefl finiteIndexInProof_19 v⟩
  have h1 := hG.all (Fin (2 * r)) (Option (Fin (2 * r))) (fun o y => o.elim (R (y ∘ e)) fun u =>
    aeval y (if u.1 ∈ Set.range (ackBound equivRefl finiteIndexInProof_19) then 0 else X u : MvPolynomial _ ℤ) = 0) (c + G 2 + (2 * r + 1))
    (by simp) fun o => by
      cases o with
      | none => exact iSupNonneg (h.supportEqAlgebraMap e) (by omega)
      | some u => exact iSupNonneg (hG.zero _ _ 2 (by convert primrecBound_3 _ u)) (by omega)
  obtain ⟨E, le, hE⟩ := hG.order _ _ Fin.val _ (iSupNonneg h1 (Nat.le_add_right _ (2 * r))) fun v => by omega
  refine ⟨E, le, fun x => ?_⟩
  have e1 (y : ℕ → ℂ) : (fun i => if i < 2 * r then x i else y i) ∘ (Fin.val : Fin (2 * r) → ℕ) = x ∘ Fin.val :=
    funext fun i => ite_eq_left i.2
  simp only [Proj, ← hE, e1, exists_const, Option.forall, Option.elim]
  refine and_congr Iff.rfl ⟨fun h u hu hr => ?_, fun h u => ?_⟩
  · have := h ⟨u, hu⟩
    rwa [ite_eq_right hr, aeval_X] at this
  · split_ifs with hr
    · exact map_zero _
    · rw [aeval_X]
      exact h u u.2 hr

theorem algebraMapIdentity_9 (I : Type) [Finite I] {r : ℕ} (h : Nat.card I ≤ r) : ∃ e : I → Fin r, e.Injective :=
  ⟨Fin.castLE h ∘ Finite.equivFin I, (Fin.castLE_injective h).comp (Finite.equivFin I).injective⟩

end ExistsConstProjTheory

open ExistsConstProjTheory in
theorem lamCard_2 : LamConditionHeightLeCondition := by
  rintro hP ⟨G, analyticAtId, hG⟩ - - ⟨W, ⟨B, cBImpl, mBImpl, hB⟩, hW⟩ - hS P _ I J _ _ R m infinitePlaceInProof_42 hIicIdentity ⟨c, algebraMapIdentity_3, hc⟩ tm
  have tB := lamInProof.lamInProof_17 cBImpl
  obtain ⟨r, tr, hr⟩ : ∃ r : P → ℕ, lamInProof r ∧ ∀ π, r π = Nat.card (I π) + Nat.card (J π) :=
    ⟨_, infinitePlaceInProof_42.2.add hIicIdentity.2, fun _ => rfl⟩
  replace algebraMapIdentity_3 : lamInProof (α := P) c := algebraMapIdentity_3
  have t2 := (lamInProof.const 2).mul tr
  refine ⟨fun π => (B (G (G (c π + G 2 + (2 * r π + 1)) + 2 * r π) + r π + (m π + 1)) + 2).factorial,
    ((tB.comp (((analyticAtId.comp ((analyticAtId.comp ((algebraMapIdentity_3.add (.const _)).add (t2.add (.const 1)))).add t2)).add tr).add
      (tm.add (.const 1)))).add (.const 2)).instFactorialMax.ofRealIdentity_3, fun π hb σ s hs t ht' hR => ?_⟩
  obtain ⟨R', d, hR'⟩ := hc π
  have d' : SearchProcedureEncodeCondition (c π) (R π) := by
    rcases isEmpty_or_nonempty (I π) with h | h
    · exact absurd (Subsingleton.elim _ _) hs
    have := d.supportEqAlgebraMap (Sum.elim Empty.elim id : Empty ⊕ (I π ⊕ J π) → I π ⊕ J π)
    convert this using 2 with y
    exact hR' (⟨⟩, y) _ ⟨trivial, rfl⟩
  obtain ⟨equivRefl, hI⟩ := algebraMapIdentity_9 (I π) (r := r π) (by rw [hr]; omega)
  obtain ⟨finiteIndexInProof_19, hJImpl⟩ := algebraMapIdentity_9 (J π) (r := r π) (by rw [hr]; omega)
  obtain ⟨E, le, hE⟩ := encodeBound_2 equivRefl finiteIndexInProof_19 hG d'
  let y : ℕ → AlgebraicClosureCarrier := Function.extend (ackBound equivRefl finiteIndexInProof_19) (Sum.elim s t) 0
  have y1Impl (v) : y (ackBound equivRefl finiteIndexInProof_19 v) = Sum.elim s t v := (ackBoundEquivRefl equivRefl finiteIndexInProof_19 hI hJImpl).extend_apply _ _ v
  have y0Impl (u) (h : u ∉ Set.range (ackBound equivRefl finiteIndexInProof_19)) : y u = 0 := Function.extend_apply' _ _ _ h
  obtain ⟨p1, p2⟩ := mvPolynomialIdentity_6 equivRefl finiteIndexInProof_19 fun u _ => y0Impl u
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hs
  obtain ⟨j₀, hMulLeAdd⟩ := Function.ne_iff.1 ht'
  have l1 : y (2 * equivRefl i₀) ≠ 0 := fun h => hi₀ ((y1Impl (.inl i₀)).symm.trans h)
  have l2Impl : y (2 * finiteIndexInProof_19 j₀ + 1) ≠ 0 := fun h => hMulLeAdd ((y1Impl (.inr j₀)).symm.trans h)
  obtain ⟨n, hn⟩ := hW E (r π) (m π + 1) (fun L τ b x pxImpl lx => by
      obtain ⟨hx, inlEqPow⟩ := (hE x).1 pxImpl
      obtain ⟨q1Impl, q2Impl⟩ := mvPolynomialIdentity_6 equivRefl finiteIndexInProof_19 inlEqPow
      rw [valGtIdentity_2 τ _ equivRefl q1Impl, valGtIdentity_2 τ _ finiteIndexInProof_19 q2Impl]
      refine hb L τ b _ (valueNeZero_367 (fun i => x (2 * i)) equivRefl q1Impl lx.1) _ (valueNeZero_367 (fun i => x (2 * i + 1)) finiteIndexInProof_19 q2Impl lx.2) ?_
      convert hx using 1
      funext v
      cases v <;> rfl) (σ ∘ y)
    ((hE _).2 ⟨by rwa [Function.comp_assoc, show y ∘ ackBound equivRefl finiteIndexInProof_19 = _ from funext y1Impl],
      fun u _ h => by rw [Function.comp, y0Impl u h, map_zero]⟩)
    ⟨⟨_, (equivRefl i₀).2, (map_ne_zero σ).2 l1⟩, _, (finiteIndexInProof_19 j₀).2, (map_ne_zero σ).2 l2Impl⟩
  have key := hS σ _ _ _ _ y ⟨⟨_, (equivRefl i₀).2, l1⟩, _, (finiteIndexInProof_19 j₀).2, l2Impl⟩ hn
  rw [heightIdentity_21 hP _ equivRefl p1 (fun i => y1Impl (.inl i)) hs, heightIdentity_21 hP _ finiteIndexInProof_19 p2 (fun i => y1Impl (.inr i)) ht'] at key
  have h1 := (hP.part.1 _ _ (Sum.elim s t) (fun i : Fin (2 * r π) => y i) fun u => by
    by_cases h : u.1 ∈ Set.range (ackBound equivRefl finiteIndexInProof_19)
    · obtain ⟨v, hvImpl⟩ := h
      exact .inr (.inr ⟨v, by rw [← hvImpl, y1Impl]⟩)
    · exact .inl (y0Impl u h)).2
  refine key.trans (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right h1 (by positivity))) ?_)
  exact Nat.cast_le.2 (Nat.factorial_le (Nat.add_le_add_right ((hB _).trans (mBImpl (by rw [subalgebraMatrix_2]; omega))) 2))

end Arithmetic.EffectiveFormImpl

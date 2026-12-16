module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.MvPolynomialMatrixShift

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open Flat (Vleft)
variable {A B C M Q ι ι' P : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype M] [Fintype Q]
  [DecidableEq Q] [Fintype ι] [Fintype ι'] [Fintype P] (F : Flat) {G R : ℝ}

theorem kroneckerMapTraceEnd.recGtLeExp (a : kroneckerMapTraceEnd) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlane) (hR : 0 ≤ R)
    (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) (hG : 0 < G) :
    (a.recGt v₀ c q).ex F G ≤ a.ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨m⟩⟩
  · have hT : (a.recGt v₀ c q).T = 0 := funext fun z => (hM.false (c (z (.inl v₀)))).elim
    rw [kroneckerMapTraceEnd.valueEqZero_147 F G hT]
    exact mul_nonneg (a.valueNonneg_16 F G) (Real.exp_pos _).le
  classical
  have h := a.expBound_16 F {v₀} (Function.update (fun _ _ => m) v₀ c)
    (fun _ _ u hu v hvImpl => by rw [mem_singleton.1 hu, mem_singleton.1 hvImpl])
    (mem_singleton_self v₀) q hG
  rw [Function.update_self] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (a.valueNonneg_16 F G))
  have h1 := vleftBound_2 (Sum.elim (fun v : ({v₀} : Finset a.V) => a.y v) q) (fun _ => a.y v₀)
    hR (by
      rintro (⟨v, hvImpl⟩ | p)
      · simp [mem_singleton.1 hvImpl, hR]
      · simpa [dist_comm] using hq p)
  rw [vleftEqZero] at h1
  have := vleftNonneg fun v : ({v₀} : Finset a.V) => a.y v
  have : 0 ≤ Real.log (Fintype.card M) :=
    Real.log_nonneg (Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨m⟩))
  gcongr
  linarith

def mvPolynomialMatrix.lab (e : mvPolynomialMatrix A) (π : C → A) (c : C → M) (q : Q → EuclideanPlane) : mvPolynomialMatrix C where
  L := e.L ⊕ Q
  X := Sum.rec e.X fun _ => M
  hFinitePlaceIdentity := Sum.rec e.hFinitePlaceIdentity fun _ => inferInstance
  T γ z := aevalIdentity_3 (∀ p, z (.inr p) = c γ) * e.T (π γ) fun l => z (.inl l)
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  finsuppStrictBound := e.finsuppStrictBound

omit [Fintype A] [Fintype C] in
theorem mvPolynomialMatrix.labEqInl (e : mvPolynomialMatrix A) (π : C → A) (c : C → M) (q : Q → EuclideanPlane) (z) :
    (e.lab π c q).supportLeUniv z = e.supportLeUniv fun l => z (.inl l) := by
  simp only [mvPolynomialMatrix.supportLeUniv]
  erw [Fintype.sum_sum_type]
  simp [mvPolynomialMatrix.lab]

theorem kroneckerMapTraceEnd.inlIdentity_6 (a : kroneckerMapTraceEnd) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlane) (z) :
    (a.recGt v₀ c q).supportLeUniv z = a.supportLeUniv fun v => z (.inl v) := by
  simp only [kroneckerMapTraceEnd.supportLeUniv]
  erw [Fintype.sum_sum_type]
  simp [kroneckerMapTraceEnd.recGt]

omit [Fintype A] in
private theorem labGtRecGt (s : ℝ) (t : mvPolynomialMatrix B) (e : mvPolynomialMatrix A) (π : C → A) (c : C → M)
    (q : Q → EuclideanPlane) {q₀ : Q} (h₀ : q q₀ = 0) (k : B → C → ℚ) :
    (integralIdentityIdentity_2 s t (e.lab π c q) k).ZXCondition ((integralIdentityIdentity_2 s t (e.lab π c fun _ : Unit => 0) k).recGt (M := M)
      (.inr (.inr ())) (fun x => x) q) := by
  classical
  refine kroneckerMapTraceEnd.ZXCondition.locComapSubmodule (Sum.elim (Sum.elim Sum.inl
      (Sum.elim (Sum.inr ∘ Sum.inl) fun _ => .inr (.inr q₀))) (Sum.inr ∘ Sum.inr))
    ?_ (fun _ _ => 1) ?_ (fun z => ?_) (fun z _ => ?_)
  · rintro ((l | l | ⟨⟩) | p) <;> simp [integralIdentityIdentity_2, mvPolynomialMatrix.lab, kroneckerMapTraceEnd.recGt, h₀]
  · rintro ((l | l | ⟨⟩) | p) x <;> exact x
  ·
    rw [prod_const_one, one_mul]
    refine Eq.trans ?_ (aevalIdentityIdentity_5 (p := ∀ p, z (.inr (.inr p)) = z (.inr (.inr q₀))) _).symm
    have key : ∀ α, aevalIdentity_3 (∀ p, z (.inr (.inr p)) = c α) =
        aevalIdentity_3 (∀ p, z (.inr (.inr p)) = z (.inr (.inr q₀))) *
          aevalIdentity_3 (∀ _ : Unit, z (.inr (.inr q₀)) = c α) := by
      intro α
      rw [← aevalIdentityIdentity_4]
      congr 1
      exact propext ⟨fun H => ⟨fun p => (H p).trans (H q₀).symm, fun _ => H q₀⟩,
        fun H p => (H.1 p).trans (H.2 ())⟩
    simp only [integralIdentityIdentity_2, mvPolynomialMatrix.lab, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, mul_sum]
    exact sum_congr rfl fun β _ => sum_congr rfl fun α _ => by erw [key α]; ac_rfl
  · erw [kroneckerMapTraceEnd.inlIdentity_6, inlIdentity_5, inlIdentity_5, mvPolynomialMatrix.labEqInl, mvPolynomialMatrix.labEqInl]
    exact le_rfl

omit [Fintype A] in
theorem labBound_2 (s : ℝ) (t : mvPolynomialMatrix B) (e : mvPolynomialMatrix A) (π : C → A) (c : C → M) (q : Q → EuclideanPlane) {q₀ : Q}
    (h₀ : q q₀ = 0) (k : B → C → ℚ) (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (hG : 0 < G) :
    (integralIdentityIdentity_2 s t (e.lab π c q) k).ex F G ≤
      (integralIdentityIdentity_2 s t (e.lab π c fun _ : Unit => 0) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) :=
  ((labGtRecGt s t e π c q h₀ k).sumLeCard F hG).trans
    (kroneckerMapTraceEnd.recGtLeExp F _ _ _ q hR (fun p => by simpa [integralIdentityIdentity_2, mvPolynomialMatrix.lab] using hq p) hG)

omit [Fintype A] in
open Classical in
theorem mvPolynomialMatrix.locGt_15 (a : ι → mvPolynomialMatrix A) (f : P → ι) :
    (detEqFromCols fun p => a (f p)).Loc ((detEqFromCols a).lab (Prod.map f id) Prod.fst (detEqFromCols a).d) := by
  let φ (x' : ∀ l, ((detEqFromCols a).lab (Prod.map f id) Prod.fst (detEqFromCols a).d).X l) :
      ∀ o, (detEqFromCols fun p => a (f p)).X o :=
    Option.rec (motive := fun o => (detEqFromCols fun p => a (f p)).X o) (x' (.inr none)) fun r =>
      if x' (.inr (some ⟨f r.1, r.2⟩)) = r.1 then x' (.inl (some ⟨f r.1, r.2⟩)) else none
  have hφ (p : P) (y : ∀ l, (a (f p)).X l) :
      φ (Sum.rec (supIdentity a (f p) y) fun _ => p) = supIdentity _ p y := by
    refine (iffSupIdentity (a := fun p => a (f p)) (i := p) y).2 ⟨rfl, fun j l hj => ?_, fun l => ?_⟩
    · exact ite_eq_right_iff.2 fun h => (hj h.symm).elim
    · exact (ite_eq_left_iff.2 fun h => (h rfl).elim).trans (supIdentityIdentity_4 y l)
  refine Loc.locInProof_5 (P := fun ω : P × A => ∀ l, (a (f ω.1)).X l)
    (fun ω y => Sum.rec (supIdentity a (f ω.1) y) fun _ => ω.1) (fun ω y => (a (f ω.1)).T ω.2 y)
    (fun ω x' => ?_) (K := fun x x' => aevalIdentity_3 (x = φ x')) ?_ (fun ω x => ?_) fun ω x y _ hK => ?_
  · change aevalIdentity_3 _ * (detEqFromCols a).T (f ω.1, ω.2) _ = _
    erw [supIdentityIdentity_2, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_assoc, ← aevalIdentityIdentity_4]
    congr 2
    exact propext ⟨fun h => funext (Sum.rec (fun l => congrFun h.2 l) h.1),
      by rintro rfl; exact ⟨fun _ => rfl, rfl⟩⟩
  · refine aevalIdentityMemSubmonoid (fun j => (detEqFromCols fun p => a (f p)).d j) (fun j x x' => x j = φ x' j)
      (fun j x₁ x₂ x₁' x₂' h h' => ?_) fun _ _ => funext_iff
    rcases j with _ | ⟨p, l⟩
    · simp only [φ, h none rfl, h' (.inr none) rfl]
    · simp only [φ, h _ rfl, h' (.inr (some ⟨f p, l⟩)) rfl, h' (.inl (some ⟨f p, l⟩)) rfl]
  · rw [supIdentityIdentity_2]
    exact sum_congr rfl fun y _ => by rw [hφ]
  · rw [aevalIdentityIffP, hφ] at hK
    subst hK
    erw [supIdentityIdentity_3, labEqInl]
    exact (supIdentityIdentity_3 (a := a) y).ge

omit [Fintype B] in
theorem mvPolynomialMatrix.labGtLoc (a : ι → mvPolynomialMatrix A) (f : P → ι) (c : P → ℚ) (k : B → ι × A → ℚ) :
    (((detEqFromCols a).lab (Prod.map f id) Prod.fst fun _ : Unit => 0).natDegreeNeEval
      fun β α => c α.1 * k β (Prod.map f id α)).Loc ((detEqFromCols a).natDegreeNeEval k) := by
  classical
  refine Loc.locInProof_10 (fun x l => x (.inl l)) (fun l x₁ x₂ h => h (.inl l) rfl)
    (fun x => c (x (.inr ())) * aevalIdentity_3 (x (.inl none) = f (x (.inr ()))))
    (ProdCoeSortCondition.zModIff (z := 0) fun x₁ x₂ _ _ h _ => by simp only [h (.inl none) rfl, h (.inr ()) rfl])
    (fun β x => ?_) fun β x _ => (labEqInl (detEqFromCols a) (Prod.map f id) Prod.fst (fun _ : Unit => 0) x).le
  change ∑ α : P × A, c α.1 * k β (Prod.map f id α) * (aevalIdentity_3 (∀ u : Unit, x (.inr u) = α.1) *
      (detEqFromCols a).T (Prod.map f id α) fun l => x (.inl l)) =
    c (x (.inr ())) * aevalIdentity_3 (x (.inl none) = f (x (.inr ()))) *
      ∑ ω, k β ω * (detEqFromCols a).T ω fun l => x (.inl l)
  erw [sumIdentity_91, Fintype.sum_prod_type, Fintype.sum_eq_single (show P from x (.inr ()))
    fun p hp => sum_eq_zero fun α _ => by rw [aevalIdentityEqZero_3 fun h => hp (h ()).symm]; ring]
  by_cases h : x (.inl none) = f (x (.inr ()))
  · rw [aevalIdentityEqOne h, mul_one, mul_sum]
    refine sum_congr rfl fun α _ => ?_
    rw [aevalIdentityEqOne fun _ => rfl]
    simp only [h, one_mul, mul_assoc]
    rfl
  · rw [aevalIdentityEqZero_3 h, mul_zero, zero_mul]
    refine sum_eq_zero fun α _ => ?_
    rw [Prod.map_apply, valueEqZero_88 (ω := (f (x (.inr ())), id α)) (z := fun l => x (.inl l)) h]
    ring

theorem mulLeExp_9 (s : ℝ) (t : mvPolynomialMatrix B) (a : ι → mvPolynomialMatrix A) (f : P → ι) (c : P → ℚ)
    (k : B → ι × A → ℚ) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (integralIdentityIdentity_2 s t (mvPolynomialMatrix.detEqFromCols fun p => a (f p)) fun β α => c α.1 * k β (Prod.map f id α)).ex F G ≤
      (integralIdentityIdentity_2 s t (mvPolynomialMatrix.detEqFromCols a) k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card P) / G) := by
  classical
  have hq : ∀ o, ‖(mvPolynomialMatrix.detEqFromCols a).d o‖ ≤ R := by
    rintro (_ | ⟨i, l⟩)
    · simpa [mvPolynomialMatrix.detEqFromCols] using hR
    · exact ha i l
  refine ((shiftUncurryLoc t ((mvPolynomialMatrix.locGt_15 a f).natDegreeNeEval _)).evalDistinct.sumLeCard F hG).trans ?_
  refine (labBound_2 F s t _ _ _ _ (q₀ := none) rfl _ hR hq hG).trans ?_
  gcongr
  exact (shiftUncurryLoc t (mvPolynomialMatrix.labGtLoc a f c k)).evalDistinct.sumLeCard F hG

theorem sumLeExp_2 (s : ℝ) (t : mvPolynomialMatrix B) (a : ι → mvPolynomialMatrix A) (a' : ι' → mvPolynomialMatrix A) (q : ι → ι' → ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').ZXCondition (a i)) (k : B → ι × A → ℚ) (hR : 0 ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (integralIdentityIdentity_2 s t (mvPolynomialMatrix.detEqFromCols a') fun β α => ∑ i, k β (i, α.2) * q i α.1).ex F G ≤
      (integralIdentityIdentity_2 s t (mvPolynomialMatrix.detEqFromCols a) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  classical
  let P := {p : ι × ι' // q p.1 p.2 ≠ 0}
  have ext (Φ : ι × ι' → ℚ) (hΦ : ∀ x, q x.1 x.2 = 0 → Φ x = 0) : ∑ x : P, Φ x.1 = ∑ x, Φ x :=
    (sum_subtype (univ.filter fun x : ι × ι' => q x.1 x.2 ≠ 0) (by simp) Φ).symm.trans
      (sum_filter_of_ne fun x _ hx h0 => hx (hΦ x h0))
  have hc := comapSubmoduleIdentity_10 s t (mvPolynomialMatrix.detEqFromCols a') id (Prod.map (fun p : P => p.1.2) id)
    (k' := fun β α => q α.1.1.1 α.1.1.2 * k β (Prod.map (fun p : P => p.1.1) id α))
    (k := fun β α => ∑ i, k β (i, α.2) * q i α.1) fun g => sum_congr rfl fun β _ => by
      simp only [Fintype.sum_prod_type, Prod.map_apply, id, sum_mul]
      refine (ext (fun x => ∑ a, q x.1 x.2 * k β (x.1, a) * g β (x.2, a))
        fun x h0 => by simp [h0]).trans ?_
      rw [Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun i' _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring
  have differentiableOnEqExp : Real.log (Fintype.card P) ≤ Real.log (Fintype.card (ι × ι')) := by
    rcases (Fintype.card P).eq_zero_or_pos with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast Fintype.card_subtype_le _)
  rw [← hc]
  calc _ ≤ _ := (shiftUncurryLoc _ ((mvPolynomialMatrix.comapSubmoduleGt a' fun p : P => p.1.2).natDegreeNeEval _)).evalDistinct.sumLeCard F hG
    _ ≤ _ := (zXCondition_4 .refl (mvPolynomialMatrix.relationReflTransGen fun p : P => h _ _ p.2) _).sumLeCard F hG
    _ ≤ _ := mulLeExp_9 F s t a (fun p : P => p.1.1) (fun p => q p.1.1 p.1.2) k hR ha hG
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left differentiableOnEqExp (mul_nonneg Real.pi_pos.le hR)) hG.le)) (kroneckerMapTraceEnd.valueNonneg_16 F G _)

end ArithmeticProofFramework.FlatRealization

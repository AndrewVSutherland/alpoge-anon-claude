import P.TranscendenceValuations.ProjectiveEndomorphisms.MemRangeAlgebraMapIffFixedForallFinTwo
set_option autoImplicit false

namespace ProjectiveDynamics.C
open FunctionFieldHeights MvPolynomial
noncomputable section
variable {K : Type} [Field K]

def comp {N e e' : ℕ} (f : EncPrimrecCondition K N e) (g : EncPrimrecCondition K N e') : EncPrimrecCondition K N (e * e') :=
  ⟨fun i => aeval f.F (g.F i), fun i => (g.hom i).aeval _ f.hom, fun x h => f.wEqZero x (congrFun
    (g.wEqZero (fun i => aeval x (f.F i)) fun i => (comp_aeval_apply f.F (aeval x) _).symm.trans (h i)))⟩
theorem mulNeZeroPowNeZero_3 {N e e' : ℕ} {f : EncPrimrecCondition K N e} {g : EncPrimrecCondition K N e'} {X Y Z : Set (MvPolynomialCarrier K N)} (h : f.IdealMvPolynomialBaseDenData X Y)
    (h' : g.IdealMvPolynomialBaseDenData Y Z) : (comp f g).IdealMvPolynomialBaseDenData X Z := fun x hx => by
  obtain ⟨a, a0, a1⟩ := h x hx
  obtain ⟨b, b0Impl, b1Impl⟩ := h' _ a1
  refine ⟨b * a ^ e', mul_ne_zero b0Impl (pow_ne_zero _ a0), ?_⟩
  convert b1Impl using 1
  exact _root_.funext fun i => (mul_assoc _ _ _).trans (congrArg (b * ·) ((congrArg (a ^ e' * ·)
    (comp_aeval_apply f.F (aeval x) (g.F i))).trans (mvPolynomialIdentity_14 (g.hom i) a (f.arithmeticActionImpl x)).symm))

theorem existsFiniteRangeBddAbove [NumberField K] {σ : Type} [Finite σ] (s₀ : σ) {q n : ℕ} (Y : σ → Set (MvPolynomialCarrier K 1)) (d : σ → ℕ)
    (hY : ∀ s, (Y s).Finite ∧ 0 ∉ Y s ∧ GeneralPositionImpl n (Y s))
    (h : ∀ s, ∃ (s' : σ) (m : ℕ) (ψ : EncPrimrecCondition K 1 m), 0 < m ∧ m ≤ q ∧ (m = 1 → d s < d s') ∧ ψ.IdealMvPolynomialBaseDenData (Y s) (Y s')) :
    ∃ H₀ : ℝ, ∀ T, ∃ C : MvPolynomialReflMoveIntegerCases K q n T, ∀ ν ≤ T, SubmoduleCondition H₀ (C.Y ν) := by
  obtain ⟨B, hB⟩ := (Set.finite_range d).bddAbove
  have jumpImpl : ∀ (r : ℕ) s, B < d s + r → ∃ (s' : σ) (m : ℕ) (ψ : EncPrimrecCondition K 1 m), (2 ≤ m ∧ m ≤ q) ∧ ψ.IdealMvPolynomialBaseDenData (Y s) (Y s') := by
    intro r
    induction r with
    | zero => exact fun s e => absurd (hB ⟨s, rfl⟩) e.not_ge
    | succ r ih =>
      intro s e
      obtain ⟨s', m, ψ, a, b, c, p⟩ := h s
      rcases eq_or_ne m 1 with rfl | m1
      · obtain ⟨s'', m', ψ', a', p'⟩ := ih s' (by have := c rfl; omega)
        exact ⟨s'', _, comp ψ ψ', by omega, mulNeZeroPowNeZero_3 p p'⟩
      · exact ⟨s', m, ψ, by omega, p⟩
  choose casesZero m ψ a p using fun s => jumpImpl (B + 1) s (by omega)
  obtain ⟨H, hH⟩ := ((Set.finite_iUnion fun s => (hY s).1).image ht).bddAbove
  let s : ℕ → σ := fun ν => ν.rec s₀ fun _ => casesZero
  exact ⟨H, fun T => ⟨⟨fun ν => m (s ν), fun ν => ψ (s ν), fun ν => Y (s ν), fun ν _ => a _, fun ν _ => p _,
    fun ν _ => (hY _).2.2⟩, fun ν _ x hx => ⟨fun e => (hY _).2.1 (e ▸ hx), hH ⟨x, Set.mem_iUnion.2 ⟨_, hx⟩, rfl⟩⟩⟩⟩

theorem genMembership_3 [Infinite K] {n : ℕ} {Y : Set (MvPolynomialCarrier K 1)} (V : Finset K) (hn : n < V.card) (h : ∀ c ∈ V, ![c, 1] ∈ Y) :
    GeneralPositionImpl n Y := by
  rintro ⟨G, m, g0Impl, g1, g2, continuousLinearMapInProof⟩
  have ev : ∀ c : K, (aeval ![Polynomial.X, 1] G : Polynomial K).eval c = aeval ![c, 1] G := fun c => by
    rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply]
    exact congrArg (aeval · G) (_root_.funext (Fin.forall_fin_two.2 (by simp)))
  have h1 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ V
    (fun c hc => (ev c).trans (by_contra (continuousLinearMapInProof _ (h c hc))))
    ((aeval_natDegree_le (n := 1) G (g1.totalDegree_le.trans g2) _ (Fin.forall_fin_two.2 (by simp))).trans_lt (by omega))
  refine mul_ne_zero g0Impl (X_ne_zero 1) (MvPolynomial.funext fun y => ?_)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_right]
  intro n
  have h2 := ev ((y 1)⁻¹ * y 0)
  rw [h1, Polynomial.eval_zero, ← show (y 1)⁻¹ • y = ![(y 1)⁻¹ * y 0, 1] from
    _root_.funext (Fin.forall_fin_two.2 ⟨rfl, inv_mul_cancel₀ n⟩), mvPolynomialIdentity_14 g1] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ (inv_ne_zero n))

theorem isReducedCompleteOrthogonal {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (G : addSubmonoidInProof k 2) : SubfieldWittVectorCondition G →
    ∃ (r : ℕ) (C : Fin r → Pt k 2), ∑ i, (C i).e ≤ G.totalDegree ∧ G ∣ ∏ i, (C i).H := by
  induction G using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h => absurd rfl h.1
  | h₂ x hx => exact fun _ => ⟨0, Fin.elim0, Nat.zero_le _, hx.dvd⟩
  | h₃ a p ha hp ih =>
    intro h
    obtain ⟨r, C, h1, h2⟩ := ih (h.actionInProof (dvd_mul_left _ _))
    obtain ⟨P, h3⟩ := polynomialEqEval (h.actionInProof (dvd_mul_right _ _)) hp
    refine ⟨r + 1, Fin.cons P C, ?_, ?_⟩
    · rw [Fin.sum_univ_succ, totalDegree_mul_of_isDomain hp.ne_zero ha]
      exact add_le_add (totalDegree_le_of_dvd_of_isDomain h3.dvd hp.ne_zero) h1
    · rw [Fin.prod_univ_succ]
      exact mul_dvd_mul h3.symm.dvd h2

abbrev valuationSubringInProof (K : Type) [Field K] : Type := Projectivization K (Fin 3 → K)
theorem injectiveInProof_26 (p q : valuationSubringInProof K) (c : subfieldInProof K) (h : up p.rep = c • up q.rep) : p = q := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 q.rep_nonzero
  rw [← p.mk_rep, ← q.mk_rep, Projectivization.mk_eq_mk_iff']
  refine ⟨p.rep i / q.rep i, _root_.funext fun j => (algebraMap K (subfieldInProof K)).injective ?_⟩
  have a : algebraMap K (subfieldInProof K) (p.rep i) = c * algebraMap K _ (q.rep i) := congrFun h i
  rw [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, a, mul_div_cancel_right₀ _ ((map_ne_zero _).2 hi)]
  exact (congrFun h j).symm
theorem evalEqAlgebraMap_4 (x : Fin 3 → K) (A : MvPolynomial (Fin 3) K) :
    eval (up x) (map (algebraMap K (subfieldInProof K)) A) = algebraMap K _ (eval x A) := (MvPolynomial.map_eval _ x A).symm

section
variable {δ : ℕ} (f : MvPolynomialIsHomogeneousAlgebraic K δ)
theorem arithmeticActionNeZero {x : Fin 3 → K} (h : x ≠ 0) : f.arithmeticActionImpl x ≠ 0 := fun e => h (_root_.funext fun i => (map_eq_zero _).1 (congrFun
  (f.wEqZero (up x) fun j => by rw [aeval_def, ← eval_map, evalEqAlgebraMap_4, show eval x (f.F j) = 0 from congrFun e j, map_zero]) i))
def valuationBound_13 (p : valuationSubringInProof K) : valuationSubringInProof K := .mk K _ (arithmeticActionNeZero f p.rep_nonzero)
theorem isHomogeneousEqMatrix (p : valuationSubringInProof K) (n : ℕ) : ∃ c : K, c ≠ 0 ∧ ((valuationBound_13 f)^[n] p).rep = c • f.arithmeticActionImpl^[n] p.rep := by
  induction n with
  | zero => exact ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  | succ n ih =>
    obtain ⟨c, c0, e⟩ := ih
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K _ (arithmeticActionNeZero f ((valuationBound_13 f)^[n] p).rep_nonzero)
    refine ⟨a * c ^ δ, mul_ne_zero a.ne_zero (pow_ne_zero _ c0), ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mul_smul]
    refine ha.symm.trans (congrArg (fun u : Fin 3 → K => (a : K) • u) ?_)
    rw [e]
    exact _root_.funext fun i => mvPolynomialIdentity_14 (f.hom i) c _
theorem mapsToMemRep (S : Finset (valuationSubringInProof K)) (h : ∀ p ∈ S, f.PderivGtCondition p.rep) : ∃ Z : Set (valuationSubringInProof K), Z.Finite ∧ (∀ p ∈ S, p ∈ Z) ∧
    Set.MapsTo (valuationBound_13 f) Z Z ∧ Set.InjOn (valuationBound_13 f) Z ∧ ∀ p ∈ Z, f.submoduleInProof_22 p.rep := by
  have h1 : ∀ p ∈ S, ∃ n > 0, Function.IsPeriodicPt (valuationBound_13 f) n p := fun p hp => by
    obtain ⟨n, c, n0, e⟩ := h p hp
    obtain ⟨a, -, e'⟩ := isHomogeneousEqMatrix f p n
    refine ⟨n, n0, ?_⟩
    change (valuationBound_13 f)^[n] p = p
    rw [← ((valuationBound_13 f)^[n] p).mk_rep]
    exact ((Projectivization.mk_eq_mk_iff' K _ _ _ p.rep_nonzero).2 ⟨a * c, by rw [e', e, mul_smul]⟩).trans p.mk_rep
  have h2 : (⋃ p ∈ S, Set.range fun n => (valuationBound_13 f)^[n] p) ⊆ Function.periodicPts (valuationBound_13 f) := by
    simp only [Set.iUnion_subset_iff, Set.range_subset_iff]
    exact fun p hp m => (h1 p hp).imp fun n e => ⟨e.1, e.2.apply_iterate m⟩
  refine ⟨⋃ p ∈ S, Set.range fun n => (valuationBound_13 f)^[n] p, S.finite_toSet.biUnion fun p hp => ?_,
    fun p hp => Set.mem_biUnion hp ⟨0, rfl⟩, fun q hq => ?_,
    (Function.bijOn_periodicPts (valuationBound_13 f)).injOn.mono h2, fun p hp => ?_⟩
  · obtain ⟨n, n0, e⟩ := h1 p hp
    exact ((Set.finite_lt_nat n).image fun m => (valuationBound_13 f)^[m] p).subset
      (Set.range_subset_iff.2 fun m => ⟨_, Nat.mod_lt m n0, e.iterate_mod_apply m⟩)
  · obtain ⟨p, hp, m, rfl⟩ := Set.mem_iUnion₂.1 hq
    exact Set.mem_biUnion hp ⟨m + 1, Function.iterate_succ_apply' _ _ _⟩
  · obtain ⟨n, n0, e⟩ := h2 hp
    obtain ⟨a, a0, e'⟩ := isHomogeneousEqMatrix f p n
    rw [e.eq] at e'
    exact ⟨0, n, a⁻¹, n0, (eq_inv_smul_iff₀ a0).2 e'.symm⟩
def grpOver (h : 0 < δ) : FunctionFieldHeights.EncPrimrecCondition (subfieldInProof K) 2 :=
  ⟨fun i => map (algebraMap K _) (f.F i), δ, h, fun i => (f.hom i).map _, fun y e => f.wEqZero y fun i => by
    rw [aeval_def, ← eval_map]; exact e i⟩
theorem aNeValuationBound (h : 0 < δ) (p : valuationSubringInProof K) : ∃ a : subfieldInProof K, a ≠ 0 ∧ up (valuationBound_13 f p).rep = a • (grpOver f h).eNNRealIdentity (up p.rep) := by
  obtain ⟨a, a0, e⟩ := isHomogeneousEqMatrix f p 1
  refine ⟨algebraMap K _ a, (map_ne_zero _).2 a0, _root_.funext fun i => ?_⟩
  exact (congrArg (algebraMap K (subfieldInProof K)) (congrFun e i)).trans ((map_mul _ _ _).trans
    (congrArg (_ * ·) (evalEqAlgebraMap_4 p.rep (f.F i)).symm))
end

def ReducesToAtInvariantPlace (P : Pt (subfieldInProof K) 2) (v : PlaceImpl (subfieldInProof K) P.Φ) (p : valuationSubringInProof K) : Prop := submoduleMatrix_2 P v ∧ v.AlgebraMapCondition_3 P.y (up p.rep)
theorem ReducesToAtInvariantPlace.eq {P : Pt (subfieldInProof K) 2} {v : PlaceImpl (subfieldInProof K) P.Φ} {p q : valuationSubringInProof K} (h : ReducesToAtInvariantPlace P v p) (h' : ReducesToAtInvariantPlace P v q) : p = q :=
  (h'.2.isomorphicImpl h.2).elim (injectiveInProof_26 p q)

theorem notNotSubgroup : NumberFieldProjectivizationCondition_5 := by
  intro δ hδ
  refine ⟨δ ^ 2, δ + 7, fun K _ _ f D n S hG hS hc => ?_⟩
  classical
  have δ0 : 0 < δ := by omega
  obtain ⟨Z, z1Impl, z2Impl, powMemAddSubmonoid, finCasesExacts, connInProof⟩ := mapsToMemRep f S hS
  obtain ⟨G, m, g0Impl, g1, g2, continuousLinearMapInProof⟩ := not_not.1 hG
  obtain ⟨subgroupInProof_2, decayLog⟩ := SubfieldWittVectorCondition.totalDegreeEqM (g1.map (algebraMap K (subfieldInProof K)))
    ((map_ne_zero_iff _ (map_injective _ (algebraMap K (subfieldInProof K)).injective)).2 g0Impl)
  have liftExistsNatGe : ∀ p ∈ Z, eval (up p.rep) (map (algebraMap K (subfieldInProof K)) G) = 0 := fun p hp => by
    rw [evalEqAlgebraMap_4, show eval p.rep G = 0 from by_contra (continuousLinearMapInProof _ ⟨p.rep_nonzero, connInProof p hp⟩), map_zero]
  obtain ⟨r, C, c1, c2⟩ := isReducedCompleteOrthogonal _ subgroupInProof_2
  generalize map (algebraMap K (subfieldInProof K)) G = G at subgroupInProof_2 decayLog liftExistsNatGe c1 c2
  have eD : ∀ i, (C i).e ≤ D := fun i =>
    (Finset.single_le_sum (f := fun i => (C i).e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (by omega)
  have matrixZModEqProd : r ≤ D := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun i => (C i).e) 1 fun i _ => (C i).valuePos
    rw [Finset.card_fin, smul_eq_mul, mul_one] at this
    omega
  obtain ⟨N, n1, n2Impl, toNNRealSubmodule⟩ : ∃ N, δ * D * D ≤ N ∧ (2 * D + 3) * D * (n + 1) < N ∧ D * (N + (D ^ 2 + 1)) < S.card := by
    obtain ⟨w, hw⟩ : ∃ w, w = D + n + 1 := ⟨_, rfl⟩
    rw [← hw] at hc
    have a1 : D ≤ w := by omega
    have a2 : 0 < w ^ 3 := pow_pos (by omega) 3
    have a3 : D * D ≤ w ^ 3 := (Nat.mul_le_mul a1 a1).trans (sq w ▸ Nat.pow_le_pow_right (by omega) (by omega))
    have a4Impl : (2 * D + 3) * D * (n + 1) ≤ 3 * w * w * w :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) a1) (by omega)
    refine ⟨(δ + 4) * w ^ 3, by nlinarith, by nlinarith, lt_of_le_of_lt ?_ hc⟩
    calc _ ≤ w * ((δ + 7) * w ^ 3) := Nat.mul_le_mul a1 (by nlinarith)
      _ = (δ + 7) * w ^ 4 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨TwoFamGenSymData, differentiableAtInProof_33⟩ : ∃ TwoFamGenSymData : (Σ i, PlaceImpl (subfieldInProof K) (C i).Φ × valuationSubringInProof K) → Prop, ∀ s, TwoFamGenSymData s ↔ s.2.2 ∈ Z ∧ ReducesToAtInvariantPlace (C s.1) s.2.1 s.2.2 ∧
    ∃ t : Finset (valuationSubringInProof K), N < t.card ∧ ∀ p ∈ t, p ∈ Z ∧ ∃ v, ReducesToAtInvariantPlace (C s.1) v p := ⟨_, fun _ => Iff.rfl⟩
  have differentiableOnGtEval : ∀ s, TwoFamGenSymData s → logDet (C s.1) := fun s h => by
    obtain ⟨-, -, t, a, b⟩ := (differentiableAtInProof_33 s).1 h
    exact logDet_4 t (fun p => p.rep) (lt_of_le_of_lt ((Nat.mul_le_mul ((eD _).trans (Nat.le_mul_of_pos_left D δ0))
      (eD _)).trans n1) a) injectiveInProof_26 fun p hp => (b p hp).2.imp fun _ e => e.2
  have co : ∀ s, ∃ x, TwoFamGenSymData s → LstSubgroupCondition (C s.1) s.2.1 x ∧
      GeneralPositionImpl n {y | ∃ c, y = ![c, 1] ∧ ∃ p ∈ Z, p ≠ s.2.2 ∧ ∃ v, ReducesToAtInvariantPlace (C s.1) v p ∧ Val (C s.1) x v c} := fun s => by
    by_cases h : TwoFamGenSymData s
    swap
    · exact ⟨0, fun a => absurd a h⟩
    refine Exists.imp (fun _ a _ => a) ?_
    obtain ⟨-, h1, t, a, b⟩ := (differentiableAtInProof_33 s).1 h
    choose v hvImpl using fun p : t.erase s.2.2 => (b p (Finset.mem_of_mem_erase p.2)).2
    have k1Impl : ∀ w ∈ Finset.univ.image v, ∃ p ∈ Z, p ≠ s.2.2 ∧ ReducesToAtInvariantPlace (C s.1) w p := fun w hw => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hw
      exact ⟨p, (b p (Finset.mem_of_mem_erase p.2)).1, Finset.ne_of_mem_erase p.2, hvImpl p⟩
    have k2Impl : (2 * (C s.1).e + 3) * (C s.1).e * (n + 1) < (Finset.univ.image v).card := by
      rw [Finset.card_image_of_injective (f := v) _ fun p q e => Subtype.ext ((hvImpl p).eq (e ▸ hvImpl q)), Finset.card_univ,
        Fintype.card_coe]
      have := Finset.pred_card_le_card_erase (s := t) (a := s.2.2)
      have := Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (eD s.1)) 3) (eD s.1))
      omega
    generalize Finset.univ.image v = T at k1Impl k2Impl
    have k3 : s.2.1 ∉ T := fun e => let ⟨_, _, a, b⟩ := k1Impl _ e; a (b.eq h1)
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt k2Impl)
    obtain ⟨x₀, l1, l2Impl⟩ := valuationEqOne_2 (C s.1) (ne_of_mem_of_not_mem hw k3)
    obtain ⟨x, expLeNorm, logLeMul⟩ := existsCommuteStab h1.1 l1 l2Impl T k3 (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) k2Impl)
      fun w hw => let ⟨_, _, _, b⟩ := k1Impl w hw; b.1
    obtain ⟨V, addBound_3, addLePow_2⟩ := expLeNorm.1.lNeCard logLeMul T k3 k2Impl
    have powerSeriesCardLe : ∀ c ∈ V, ∃ a, algebraMap K _ a = c ∧ ∃ p ∈ Z, p ≠ s.2.2 ∧ ∃ v, ReducesToAtInvariantPlace (C s.1) v p ∧ Val (C s.1) x v a :=
      fun c hc => by
        obtain ⟨w, hw, e⟩ := addLePow_2 c hc
        obtain ⟨p, p1, p2, p3Impl⟩ := k1Impl w hw
        obtain ⟨a, rfl⟩ := expLeNorm.val (differentiableOnGtEval s h) p3Impl.1 e
        exact ⟨a, rfl, p, p1, p2, w, p3Impl, e⟩
    choose! a a1 a2 using powerSeriesCardLe
    refine ⟨x, expLeNorm, genMembership_3 (V.image a) ?_ fun c hc => ?_⟩
    · rw [Finset.card_image_of_injOn (f := a) (s := V) fun c hc c' hc' e => by rw [← a1 c hc, e, a1 c' hc']]
      omega
    · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hc
      exact ⟨_, rfl, a2 c' hc'⟩
  choose x hx using co
  have casesZero : ∀ s, TwoFamGenSymData s → ∃ (i : Fin r) (o : Over (grpOver f δ0) (C s.1) (C i)),
      (∀ v p, ReducesToAtInvariantPlace (C s.1) v p → ReducesToAtInvariantPlace (C i) (finrankBound o.φ v) (valuationBound_13 f p)) ∧ TwoFamGenSymData ⟨i, finrankBound o.φ s.2.1, valuationBound_13 f s.2.2⟩ := fun s h => by
    obtain ⟨h0, h1, t, a, b⟩ := (differentiableAtInProof_33 s).1 h
    have mvPolynomialInProof := (grpOver f δ0).pullIsHomogeneous subgroupInProof_2.2
    have k1Impl := (((C s.1).mvPolynomialIffPowerSeries mvPolynomialInProof).1 (aevalEqZero_43 (C s.1) mvPolynomialInProof t (fun p => up p.rep) (lt_of_le_of_lt
      ((Nat.mul_le_mul (Nat.mul_le_mul_left δ (decayLog.le.trans g2)) (eD _)).trans n1) a) injectiveInProof_26 fun p hp => ⟨by
        obtain ⟨c, c0, e⟩ := aNeValuationBound f δ0 p
        have k2Impl : aeval (up (valuationBound_13 f p).rep) G = 0 := liftExistsNatGe _ (powMemAddSubmonoid (b p hp).1)
        rw [e, mvPolynomialIdentity_14 subgroupInProof_2.2, mul_eq_zero_iff_left (pow_ne_zero _ c0)] at k2Impl
        exact ((grpOver f δ0).aevalIdentity_22 _ G).trans k2Impl,
      (b p hp).2.imp fun _ e => e.2⟩)).trans (map_dvd (grpOver f δ0).pull c2)
    rw [map_prod] at k1Impl
    obtain ⟨i, -, k2Impl⟩ := (C s.1).primeInProof_5.exists_mem_finset_dvd k1Impl
    obtain ⟨o⟩ := overInProof_4 _ k2Impl
    have k3 : ∀ v p, ReducesToAtInvariantPlace (C s.1) v p → ReducesToAtInvariantPlace (C i) (finrankBound o.φ v) (valuationBound_13 f p) := fun v p e => by
      obtain ⟨c, c0, e'⟩ := aNeValuationBound f δ0 p
      obtain ⟨k4, u, k5⟩ := o.valuationLtOne_4 e.2
      refine ⟨e.1.finrankBound (fun _ => ⟨_, rfl⟩) o (differentiableOnGtEval s h), ?_⟩
      rw [e']
      refine ⟨smul_ne_zero c0 k4, c • u, fun j => ?_⟩
      convert (k5 j).smul c using 1
      rw [smul_sub, smul_mul_assoc, Pi.smul_apply, smul_eq_mul, map_mul, ← Algebra.smul_def]
    refine ⟨i, o, k3, (differentiableAtInProof_33 _).2 ⟨powMemAddSubmonoid h0, k3 _ _ h1, t.image (valuationBound_13 f), ?_, fun q hq => ?_⟩⟩
    · rwa [Finset.card_image_of_injOn (finCasesExacts.mono fun p hp => (b p hp).1)]
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨powMemAddSubmonoid (b p hp).1, (b p hp).2.elim fun v e => ⟨_, k3 v p e⟩⟩
  have ne : ∃ s, TwoFamGenSymData s := by
    have k1Impl : ∀ p : S, ∃ i, ∃ v : PlaceImpl (subfieldInProof K) (C i).Φ, v.AlgebraMapCondition_3 (C i).y (up p.1.rep) := fun p => by
      have k2Impl := map_dvd (eval (up p.1.rep)) c2
      rw [liftExistsNatGe _ (z2Impl _ p.2), zero_dvd_iff, map_prod, Finset.prod_eq_zero_iff] at k2Impl
      exact k2Impl.imp fun i e => (C i).valuationEqIdeal
        (fun e => p.1.rep_nonzero (_root_.funext fun j => (map_eq_zero _).1 (congrFun e j))) e.2
    choose c v hvImpl using k1Impl
    obtain ⟨i, k2Impl⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c (n := N + (D ^ 2 + 1)) (by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ matrixZModEqProd) toNNRealSubmodule)
    have k3 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (c · = i)) fun p => ∃ w, ReducesToAtInvariantPlace (C i) w p.1
    have k4 := cardLePow_31 (C i) ((Finset.univ.filter (c · = i)).filter fun p => ¬ ∃ w, ReducesToAtInvariantPlace (C i) w p.1)
      (fun p => up p.1.rep) (fun p q a e => Subtype.ext (injectiveInProof_26 _ _ a e)) fun p hp => by
        obtain ⟨a, b⟩ := Finset.mem_filter.1 hp
        obtain rfl := (Finset.mem_filter.1 a).2
        by_contra e
        exact b ⟨v p, submoduleMatrix_37 (hvImpl p) fun w hw => by_contra fun n => e ⟨w, v p, n, hw, hvImpl p⟩, hvImpl p⟩
    have k5 := Nat.pow_le_pow_left (eD i) 2
    obtain ⟨p, hp⟩ := Finset.card_pos.1
      (show 0 < ((Finset.univ.filter (c · = i)).filter fun p => ∃ w, ReducesToAtInvariantPlace (C i) w p.1).card by omega)
    obtain ⟨w, hw⟩ := (Finset.mem_filter.1 hp).2
    refine ⟨⟨i, w, p⟩, (differentiableAtInProof_33 _).2 ⟨z2Impl _ p.2, hw, ((Finset.univ.filter (c · = i)).filter
      fun p => ∃ w, ReducesToAtInvariantPlace (C i) w p.1).image Subtype.val, ?_, fun q hq => ?_⟩⟩
    · rw [Finset.card_image_of_injective _ Subtype.val_injective]
      omega
    · obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
      exact ⟨z2Impl _ q'.2, (Finset.mem_filter.1 hq').2⟩
  obtain ⟨μ, ⟨s₀, hs₀⟩, hμ⟩ := Int.exists_greatest_of_bdd (P := fun μ => ∃ s, TwoFamGenSymData s ∧ s.2.1.valuationIdentity (x s) = μ)
    ⟨0, fun _ ⟨s, a, b⟩ => b ▸ (hx s a).1.1.neg.le⟩ (ne.elim fun s a => ⟨_, s, a, rfl⟩)
  have fin : ∀ i, (⋃ p ∈ Z, {v : PlaceImpl (subfieldInProof K) (C i).Φ | v.AlgebraMapCondition_3 (C i).y (up p.rep)}).Finite :=
    fun i => z1Impl.biUnion fun p _ => placeInProof_7 _ _
  have : Finite {s // TwoFamGenSymData s ∧ s.2.1.valuationIdentity (x s) = μ} := (Set.finite_iUnion fun i => ((fin i).prod z1Impl).image
    (Sigma.mk (β := fun i => PlaceImpl (subfieldInProof K) (C i).Φ × valuationSubringInProof K) i)).subset fun s h =>
      let ⟨a, b, _⟩ := (differentiableAtInProof_33 s).1 h.1
      Set.mem_iUnion.2 ⟨s.1, s.2, ⟨Set.mem_biUnion a b.2, a⟩, rfl⟩
  refine existsFiniteRangeBddAbove (σ := {s // TwoFamGenSymData s ∧ s.2.1.valuationIdentity (x s) = μ}) ⟨s₀, hs₀⟩ _ (fun s => (C s.1.1).e)
    (fun s => ⟨?_, ?_, (hx s.1 s.2.1).2⟩) fun s => ?_
  · refine (((fin s.1.1).biUnion fun v _ => Set.Subsingleton.finite (s := {c | Val (C s.1.1) (x s.1) v c})
      fun c a c' b => (algebraMap K (subfieldInProof K)).injective (isLocalRingIffValuation_2 a b)).image fun c => ![c, 1]).subset ?_
    rintro _ ⟨c, rfl, p, a, -, v, b, e⟩
    exact ⟨c, Set.mem_biUnion (Set.mem_biUnion a b.2) e, rfl⟩
  · rintro ⟨c, e, -⟩
    exact zero_ne_one (congrFun e 1)
  obtain ⟨s, h, e⟩ := s
  obtain ⟨i, o, k1Impl, k2Impl⟩ := casesZero s h
  have k3 := (hμ _ ⟨_, k2Impl, rfl⟩).trans e.ge
  obtain ⟨l, ψ, analyticAtInProof, l1, l2Impl, -, expLeNorm⟩ := maxLeRange (fun _ => ⟨_, rfl⟩) o (differentiableOnGtEval s h) (differentiableOnGtEval _ k2Impl) (hx s h).1 (hx _ k2Impl).1 k3
  refine ⟨⟨_, k2Impl, (k3.antisymm (polynomialIdentity_2 o.φ (hx s h).1.1 (hx _ k2Impl).1.1).1).trans e⟩, l, ψ, analyticAtInProof, l1.trans o.finrankBound_2,
    fun a => ?_, ?_⟩
  · have k4 : finrankLeMinpoly o.φ * (C i).e = δ * (C s.1).e := o.rankBound_3
    have k5 := (C s.1).valuePos
    rw [l2Impl a, one_mul] at k4
    change (C s.1).e < (C i).e
    nlinarith
  · rintro _ ⟨c, rfl, p, a, b, v, u, w⟩
    have k4 : valuationBound_13 f p ≠ valuationBound_13 f s.2.2 := fun e => b (finCasesExacts a ((differentiableAtInProof_33 s).1 h).1 e)
    obtain ⟨c', k5⟩ := (finrankBound o.φ v).bNeMvPolynomial ((hx _ k2Impl).1.1.reg _ fun e =>
      k4 ((k1Impl v p u).eq (e ▸ ((differentiableAtInProof_33 _).1 k2Impl).2.1)))
    obtain ⟨c', rfl⟩ := (hx _ k2Impl).1.val (differentiableOnGtEval _ k2Impl) (k1Impl v p u).1 k5
    obtain ⟨t, t0, t1⟩ := expLeNorm v c c' w k5
    exact ⟨t, t0, c', t1, _, powMemAddSubmonoid a, k4, _, k1Impl v p u, k5⟩

end
end ProjectiveDynamics.C

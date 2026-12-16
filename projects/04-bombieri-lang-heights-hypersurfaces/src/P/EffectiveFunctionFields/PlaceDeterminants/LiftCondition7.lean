module
public import P.EffectiveFunctionFields.PlaceDeterminants.BoundConditionCondition
public import P.EffectiveFunctionFields.PlaceDeterminants.SubmoduleDerivation

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants
open Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition MvPolynomial

private theorem sumIdentity_9 {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] (c : ι → K)
    (d : ι → Derivation ℚ K K) (x : K) : (∑ i, c i • d i) x = ∑ i, c i * d i x := by
  simp

private theorem dEqZero_12 (hexpImpl : CharZeroIntermediateFieldCondition_6) (Y : EtaleCoordinates) (d : Derivation ℚ Y.K Y.K)
    (hκ : ∀ x ∈ Y.κ, d x = 0) (hT : ∀ i, d (Y.T i) = 0) : d = 0 := by
  rw [hexpImpl Y.K Y.κ Y.s Y.T Y.D Y.basis ⟨Y.vertical, Y.dual⟩ d hκ]
  simp [hT]

private theorem algOfSize_41 {τ K : Type} [CommRing K] {y : τ → K} {g : ℕ} {x : K}
    (h : AlgOfSize g y x) : AlgOfSize (g + 1) y x := by
  obtain ⟨H, hH, ⟨hdegImpl, hsum⟩, hx⟩ := h
  exact ⟨H, hH, ⟨hdegImpl.trans (Nat.le_succ g),
    hsum.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ g))⟩, hx⟩

private theorem algOfSize_2 {τ K : Type} [CommRing K] (y : τ → K) (g : ℕ) :
    AlgOfSize (g + 1) y (0 : K) := by
  refine ⟨X none, X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [totalDegree_X]
    omega
  · simp [support_X, Nat.one_le_two_pow]

open Classical in
private theorem algOfSize_5 {τ K : Type} [CommRing K] (y : τ → K) (g : ℕ) :
    AlgOfSize (g + 1) y (1 : K) := by
  have hNeInProof : (Finsupp.single (none : Option τ) 1) ≠ 0 := by simp
  have hsupp : (X none - 1 : MvPolynomial (Option τ) ℤ).support ⊆
      ({Finsupp.single none 1, 0} : Finset (Option τ →₀ ℕ)) := by
    intro m hm
    rw [mem_support_iff] at hm
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    apply hm
    rw [coeff_sub, coeff_X, coeff_one, ite_eq_right (Ne.symm hnot.1), ite_eq_right (Ne.symm hnot.2), sub_zero]
  refine ⟨X none - 1, fun h => ?_, ⟨?_, ?_⟩, by simp⟩
  · have h0 := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
    simp at h0
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    omega
  · refine (Finset.sum_le_sum_of_subset hsupp).trans ?_
    have h2 : 1 + 1 ≤ 2 ^ (g + 1) :=
      (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ 1 ≤ 2 ^ (g + 1))
    rw [Finset.sum_pair hNeInProof]
    simpa [coeff_sub, coeff_X, coeff_one, hNeInProof, hNeInProof.symm] using h2

private theorem mulEqOne_29 {K : Type} [Field K] {r s : ℕ} (M : Matrix (Fin r) (Fin s) K)
    (hM : LinearIndependent K M) : ∃ N : Matrix (Fin s) (Fin r) K, M * N = 1 := by
  have hrank : M.rank = r := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact (finrank_span_eq_card hM).trans (Fintype.card_fin r)
  have htop : LinearMap.range M.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hrank
  have hx : ∀ a : Fin r, ∃ x : Fin s → K, Matrix.mulVec M x = Pi.single a 1 := by
    intro a
    obtain ⟨x, hx⟩ : Pi.single a 1 ∈ LinearMap.range M.mulVecLin := htop ▸ Submodule.mem_top
    exact ⟨x, by simpa using hx⟩
  choose x hx using hx
  refine ⟨Matrix.of fun i a => x a i, ?_⟩
  ext b a
  have hb := congrFun (hx a) b
  simp only [Matrix.mulVec, dotProduct] at hb
  simp only [Matrix.mul_apply, Matrix.of_apply, hb, Matrix.one_apply, Pi.single_apply]

private theorem wEqZero_3 {K L : Type} [Field K] [Field L] (j : K →+* L) {r s : ℕ}
    (M : Matrix (Fin r) (Fin s) K) (hM : LinearIndependent K M) (α : Fin r → L)
    (h : ∀ i, ∑ a, α a * j (M a i) = 0) : α = 0 := by
  obtain ⟨N, hN⟩ := mulEqOne_29 M hM
  have h1 : M.map j * N.map j = 1 := by
    rw [← Matrix.map_mul, hN, Matrix.map_one _ (map_zero j) (map_one j)]
  have h0 : Matrix.vecMul α (M.map j) = 0 := by
    ext i
    simpa [Matrix.vecMul, dotProduct] using h i
  calc α = Matrix.vecMul α (M.map j * N.map j) := by rw [h1, Matrix.vecMul_one]
    _ = 0 := by rw [← Matrix.vecMul_vecMul, h0, Matrix.zero_vecMul]

private theorem linearIndependentGt_3 (hexpImpl : CharZeroIntermediateFieldCondition_6) (X : EtaleCoordinates) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (hvImpl : LinearIndependent X.K v) :
    LinearIndependent X.K (fun a i => v a (X.T i)) := by
  rw [Fintype.linearIndependent_iff] at hvImpl ⊢
  intro β hβ
  apply hvImpl β
  apply dEqZero_12 hexpImpl X
  · intro x hx
    simp [hκ _ x hx]
  · intro i
    have hi := congrFun hβ i
    simpa using hi

private theorem sumIdentity_527 {X X' : EtaleCoordinates} (ε : EtaleCoordinates.EtaleCoordinatesCoordConstPrimesData X X') {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (u : Derivation ℚ X'.K X'.K)
    (hu : ∀ x ∈ X'.κ, u x = 0) (c : Fin r → X'.K)
    (hT : ∀ i, u (ε.j (X.T i)) = ∑ a, c a * ε.j (v a (X.T i))) (x : X.K) :
    u (ε.j x) = ∑ a, c a * ε.j (v a x) := by
  let d : X.K →+ X'.K :=
    { toFun := fun x => u (ε.j x) - ∑ a, c a * ε.j (v a x)
      map_zero' := by simp
      map_add' := fun x y => by
        simp only [map_add, mul_add, Finset.sum_add_distrib]
        ring }
  have hδ : ∀ x y, ∑ a, c a * ε.j (v a (x * y)) =
      ε.j x * ∑ a, c a * ε.j (v a y) + ε.j y * ∑ a, c a * ε.j (v a x) := by
    intro x y
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    ring
  have hd : ∀ x y, d (x * y) = ε.j x * d y + ε.j y * d x := by
    intro x y
    show u (ε.j (x * y)) - ∑ a, c a * ε.j (v a (x * y)) =
      ε.j x * (u (ε.j y) - ∑ a, c a * ε.j (v a y)) + ε.j y * (u (ε.j x) - ∑ a, c a * ε.j (v a x))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hδ]
    ring
  have hAlgebraMapEqBy_4 : ∀ x ∈ X.κ, d x = 0 := by
    intro x hx
    show u (ε.j x) - ∑ a, c a * ε.j (v a x) = 0
    simp [hu _ (ε.const x hx), hκ _ x hx]
  have hdT : ∀ i, d (X.T i) = 0 := by
    intro i
    show u (ε.j (X.T i)) - ∑ a, c a * ε.j (v a (X.T i)) = 0
    rw [hT, sub_self]
  exact sub_eq_zero.mp (Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.EtaleCoordinatesDerivationCondition_4.valueEqZero_411 ε.j X.κ X.T X.basis hd hAlgebraMapEqBy_4 hdT x)

private abbrev ArithmeticCarrier_10 {X X' : EtaleCoordinates} (ε : EtaleCoordinates.EtaleCoordinatesCoordConstPrimesData X X') : Type :=
  {k : Fin X'.s // ∀ i, ε.e i ≠ k}

private def lift {X X' : EtaleCoordinates} (ε : EtaleCoordinates.EtaleCoordinatesCoordConstPrimesData X X') {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) :
    Fin r ⊕ ArithmeticCarrier_10 ε → Derivation ℚ X'.K X'.K
  | .inl a => ∑ i : Fin X.s, ε.j (v a (X.T i)) • X'.D (ε.e i)
  | .inr k => X'.D k.1

section Lift
variable {X X' : EtaleCoordinates} (ε : EtaleCoordinates.EtaleCoordinatesCoordConstPrimesData X X') {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K)

private theorem liftEqZero_2 (b : Fin r ⊕ ArithmeticCarrier_10 ε) (y : X'.K) (hy : y ∈ X'.κ) : lift ε v b y = 0 := by
  rcases b with a | k
  · simp only [lift]
    rw [sumIdentity_9]
    simp [X'.vertical _ y hy]
  · exact X'.vertical _ y hy

private theorem liftIdentity_34 (a : Fin r) (i : Fin X.s) :
    lift ε v (.inl a) (X'.T (ε.e i)) = ε.j (v a (X.T i)) := by
  simp only [lift]
  rw [sumIdentity_9]
  simp [X'.dual, ε.e.injective.eq_iff]

private theorem liftEqZero_7 (a : Fin r) (k : ArithmeticCarrier_10 ε) : lift ε v (.inl a) (X'.T k.1) = 0 := by
  simp only [lift]
  rw [sumIdentity_9]
  exact Finset.sum_eq_zero fun i _ => by rw [X'.dual, ite_eq_right (k.2 i), mul_zero]

private theorem liftIdentity_43 (k : ArithmeticCarrier_10 ε) (l : Fin X'.s) :
    lift ε v (.inr k) (X'.T l) = if k.1 = l then 1 else 0 :=
  X'.dual _ _

private theorem liftEqZero_5 (k : ArithmeticCarrier_10 ε) (i : Fin X.s) : lift ε v (.inr k) (X'.T (ε.e i)) = 0 := by
  rw [liftIdentity_43, ite_eq_right (Ne.symm (k.2 i))]

private theorem liftIdentity_33 (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (a : Fin r) (x : X.K) :
    lift ε v (.inl a) (ε.j x) = ε.j (v a x) := by
  have h := sumIdentity_527 ε v hκ (lift ε v (.inl a)) (liftEqZero_2 ε v _) (fun a' => if a' = a then 1 else 0)
    (fun i => by
      rw [← ε.coord, liftIdentity_34]
      simp) x
  simpa using h

private theorem liftEqZero_9 (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (k : ArithmeticCarrier_10 ε) (x : X.K) :
    lift ε v (.inr k) (ε.j x) = 0 := by
  have h := sumIdentity_527 ε v hκ (lift ε v (.inr k)) (liftEqZero_2 ε v _) 0
    (fun i => by
      rw [← ε.coord, liftEqZero_5]
      simp) x
  simpa using h

private theorem linearIndependentLift (hexpImpl : CharZeroIntermediateFieldCondition_6) (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0)
    (hvImpl : LinearIndependent X.K v) : LinearIndependent X'.K (lift ε v) := by
  rw [Fintype.linearIndependent_iff]
  intro β hβ
  have hvalImpl : ∀ l, ∑ a, β (.inl a) * lift ε v (.inl a) (X'.T l) +
      ∑ k : ArithmeticCarrier_10 ε, β (.inr k) * lift ε v (.inr k) (X'.T l) = 0 := by
    intro l
    have h := congrArg (fun d : Derivation ℚ X'.K X'.K => d (X'.T l)) hβ
    simp only [Fintype.sum_sum_type] at h
    simpa using h
  have hnew : ∀ k : ArithmeticCarrier_10 ε, β (.inr k) = 0 := by
    intro k
    have h := hvalImpl k.1
    simp only [liftEqZero_7, mul_zero, Finset.sum_const_zero, zero_add, liftIdentity_43] at h
    rwa [Finset.sum_eq_single k (fun k' _ hk' => by
      rw [ite_eq_right (fun h' => hk' (Subtype.ext h')), mul_zero]) (by simp), ite_eq_left rfl, mul_one] at h
  have elimPos : (fun a => β (.inl a)) = 0 := by
    refine wEqZero_3 ε.j _ (linearIndependentGt_3 hexpImpl X v hκ hvImpl) _ fun i => ?_
    have h := hvalImpl (ε.e i)
    simpa only [liftIdentity_34, liftEqZero_5, mul_zero, Finset.sum_const_zero, add_zero] using h
  rintro (a | k)
  · exact congrFun elimPos a
  · exact hnew k

private theorem elimEqU (hexpImpl : CharZeroIntermediateFieldCondition_6) (u : Derivation ℚ X'.K X'.K)
    (hu : ∀ x ∈ X'.κ, u x = 0) (c : Fin r → X'.K)
    (hc : ∀ x, u (ε.j x) = ∑ a, c a * ε.j (v a x)) :
    ∑ b : Fin r ⊕ ArithmeticCarrier_10 ε, Sum.elim c (fun k : ArithmeticCarrier_10 ε => u (X'.T k.1)) b • lift ε v b = u := by
  rw [← sub_eq_zero]
  apply dEqZero_12 hexpImpl X'
  · intro y hy
    rw [Derivation.sub_apply, sumIdentity_9]
    simp [liftEqZero_2 ε v _ y hy, hu y hy]
  · intro l
    rw [Derivation.sub_apply, sumIdentity_9, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases hl : ∃ i, ε.e i = l
    · obtain ⟨i, rfl⟩ := hl
      simp only [liftIdentity_34, liftEqZero_5, mul_zero, Finset.sum_const_zero, add_zero]
      rw [ε.coord, hc, sub_self]
    · simp only [not_exists] at hl
      let k : ArithmeticCarrier_10 ε := ⟨l, hl⟩
      have h0 : ∀ a, lift ε v (.inl a) (X'.T l) = 0 := fun a => liftEqZero_7 ε v a k
      simp only [h0, mul_zero, Finset.sum_const_zero, zero_add, liftIdentity_43]
      rw [Finset.sum_eq_single k (fun k' _ hk' => by
        rw [ite_eq_right (fun h' => hk' (Subtype.ext h')), mul_zero]) (by simp), ite_eq_left rfl, mul_one]
      exact sub_self _

private theorem liftInProof_33 (hexpImpl : CharZeroIntermediateFieldCondition_6) (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) {r' : ℕ}
    (σ : Fin r' ≃ Fin r ⊕ ArithmeticCarrier_10 ε) : SubmoduleSpanCondition_24 ε v (lift ε v ∘ σ) := by
  intro u
  rw [σ.surjective.range_comp, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨β, rfl⟩
    refine ⟨fun y hy => ?_, fun a => β (.inl a), fun x => ?_⟩
    · rw [sumIdentity_9]
      simp [liftEqZero_2 ε v _ y hy]
    · rw [sumIdentity_9, Fintype.sum_sum_type]
      simp [liftIdentity_33 ε v hκ, liftEqZero_9 ε v hκ]
  · rintro ⟨hu, c, hc⟩
    exact ⟨_, elimEqU ε v hexpImpl u hu c hc⟩

private theorem sumIdentity_719 (hvImpl : ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span X.K (Set.range v))
    (u h : Derivation ℚ X'.K X'.K)
    (hu' : (∀ x ∈ X'.κ, u x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, u (ε.j x) = ∑ a, c a * ε.j (v a x))
    (hh' : (∀ x ∈ X'.κ, h x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, h (ε.j x) = ∑ a, c a * ε.j (v a x)) :
    (∀ x ∈ X'.κ, ⁅u, h⁆ x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, ⁅u, h⁆ (ε.j x) = ∑ a, c a * ε.j (v a x) := by
  obtain ⟨hu, isUnitComap, hcu⟩ := hu'
  obtain ⟨hh, ch, hch⟩ := hh'
  have hK : ∀ a b, ∃ k : Fin r → X.K, ∀ x, ⁅v a, v b⁆ x = ∑ e, k e * v e x := by
    intro a b
    obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).mp (hvImpl a b)
    refine ⟨k, fun x => ?_⟩
    rw [← hk]
    simp
  choose K hK using hK
  refine ⟨fun x hx => by simp [Derivation.commutator_apply, hu x hx, hh x hx],
    fun e => u (ch e) - h (isUnitComap e) + ∑ a, ∑ b, ch a * isUnitComap b * ε.j (K b a e), fun x => ?_⟩
  have hQ : ∀ a b, ε.j (v b (v a x)) - ε.j (v a (v b x)) = ∑ e, ε.j (K b a e) * ε.j (v e x) := by
    intro a b
    rw [← map_sub, ← Derivation.commutator_apply, hK b a x, map_sum]
    simp only [map_mul]
  have hU : u (h (ε.j x)) = ∑ a, ch a * ∑ b, isUnitComap b * ε.j (v b (v a x)) + ∑ a, ε.j (v a x) * u (ch a) := by
    rw [hch x, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hcu]
  have hH : h (u (ε.j x)) = ∑ a, isUnitComap a * ∑ b, ch b * ε.j (v b (v a x)) + ∑ a, ε.j (v a x) * h (isUnitComap a) := by
    rw [hcu x, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hch]
  have hOneBound_24 : ∑ e, (u (ch e) - h (isUnitComap e)) * ε.j (v e x) =
      ∑ a, ε.j (v a x) * u (ch a) - ∑ a, ε.j (v a x) * h (isUnitComap a) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hOneBound_31 : ∑ e, (∑ a, ∑ b, ch a * isUnitComap b * ε.j (K b a e)) * ε.j (v e x) =
      ∑ a, ∑ b, ch a * isUnitComap b * (ε.j (v b (v a x)) - ε.j (v a (v b x))) := by
    simp_rw [hQ, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by ring
  have hsplit : ∑ a, ∑ b, ch a * isUnitComap b * (ε.j (v b (v a x)) - ε.j (v a (v b x))) =
      ∑ a, ch a * ∑ b, isUnitComap b * ε.j (v b (v a x)) - ∑ a, isUnitComap a * ∑ b, ch b * ε.j (v b (v a x)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [Derivation.commutator_apply, hU, hH]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [hOneBound_24, hOneBound_31, hsplit]
  ring

end Lift

theorem liftCondition_167 : LiftCondition_16 := by
  intro hexpImpl _ X X' ε r g v hvImpl
  let σ := (Fintype.equivFin (Fin r ⊕ ArithmeticCarrier_10 ε)).symm
  have hP := liftInProof_33 ε v hexpImpl hvImpl.1 σ
  refine ⟨_, lift ε v ∘ σ, ⟨fun b y hy => liftEqZero_2 ε v _ y hy,
    (linearIndependentLift ε v hexpImpl hvImpl.1 hvImpl.2.1).comp σ σ.injective, fun b l => ?_⟩, hP, fun c => ?_,
    fun hinv u hu h hh => ?_⟩
  · change AlgOfSize (g + 1) X'.y (lift ε v (σ b) (X'.T l))
    generalize σ b = c
    rcases c with a | k
    · by_cases hl : ∃ i, ε.e i = l
      · obtain ⟨i, rfl⟩ := hl
        rw [liftIdentity_34]
        exact algOfSize_41 (ε.size g _ (hvImpl.2.2 a i))
      · simp only [not_exists] at hl
        rw [liftEqZero_7 ε v a ⟨l, hl⟩]
        exact algOfSize_2 _ g
    · rw [liftIdentity_43]
      split_ifs
      · exact algOfSize_5 _ g
      · exact algOfSize_2 _ g
  · refine ⟨∑ a, c a • lift ε v (.inl a), (hP _).mpr ⟨fun y hy => ?_, c, fun x => ?_⟩, fun x => ?_⟩ <;>
      rw [sumIdentity_9]
    · simp [liftEqZero_2 ε v _ y hy]
    · simp [liftIdentity_33 ε v hvImpl.1]
    · simp [liftIdentity_33 ε v hvImpl.1]
  · exact (hP _).mpr (sumIdentity_719 ε v hinv.2 u h ((hP u).mp hu) ((hP h).mp hh))

end Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants

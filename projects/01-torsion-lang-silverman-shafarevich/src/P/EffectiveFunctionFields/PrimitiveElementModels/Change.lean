module
public import P.EffectiveFunctionFields.PrimitiveElementModels.Shift
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.ValuationConditionCharZeroCondition

open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_3

section PairFilterLogUpdateCommData
variable {σ τ : Type}

theorem boundedDegree {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) : Bounded g' P :=
  (boundedDegree_2 σ σ g g' P P).1 h hP

theorem boundedDegreeMvPolynomial_3 (g : ℕ) : Bounded g (0 : MvPolynomial σ ℤ) := (boundedDegree_2 σ σ g g 0 0).2.1

theorem boundedDegreeMvPolynomial (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) := (boundedDegree_2 σ σ 0 0 0 0).2.2.1 i

theorem boundedDegreeMvPolynomial_4 {g : ℕ} (m : ℤ) (h : m.natAbs ≤ 2 ^ g) : Bounded g (C m : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ g g 0 0).2.2.2.1 m h

theorem boundedDegree_5 {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) : Bounded g (-P) :=
  (boundedDegree_2 σ σ g g P P).2.2.2.2.1 h

theorem boundedDegree_6 {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g Q) :
    Bounded (g + 1) (P + Q) :=
  (boundedDegree_2 σ σ g g P Q).2.2.2.2.2.1 hP hQ

theorem boundedDegree_3 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g' Q) :
    Bounded (g + g') (P * Q) :=
  (boundedDegree_2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem boundedDegreeRename {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (f : σ → τ) : Bounded g (rename f P) :=
  (boundedDegree_2 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem aevalLeSupportCoeff {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, Bounded g' (f i)) : Bounded (g + g * g') (aeval f P) :=
  (boundedDegree_2 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

theorem boundedDegree_7 {g g' : ℕ} {p : Polynomial (MvPolynomial σ ℤ)} (hp : NatDegreeBoundedDegreeCondition g p) (h : g ≤ g') :
    NatDegreeBoundedDegreeCondition g' p :=
  ⟨hp.1.trans h, fun k => boundedDegree h (hp.2 k)⟩

theorem polynomialInProof_9 {g : ℕ} {a : MvPolynomial σ ℤ} (h : Bounded g a) : NatDegreeBoundedDegreeCondition g (Polynomial.C a) := by
  refine ⟨by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  · exact h
  · exact boundedDegreeMvPolynomial_3 g

theorem polynomialMvPolynomial_37 {g : ℕ} (hg : 1 ≤ g) (i : σ) :
    NatDegreeBoundedDegreeCondition g (Polynomial.X - Polynomial.C (X i : MvPolynomial σ ℤ)) := by
  refine ⟨by rw [Polynomial.natDegree_X_sub_C]; exact hg, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa using boundedDegree hg (boundedDegree_5 (boundedDegreeMvPolynomial (σ := σ) i))
  · simpa using boundedDegreeMvPolynomial_4 (σ := σ) (g := g) 1 (by simp [Nat.one_le_two_pow])
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, if_neg (by omega), if_neg (by omega),
      sub_zero]
    exact boundedDegreeMvPolynomial_3 g

theorem sLePow (s : ℕ) : s ≤ 2 ^ s := by
  induction s with
  | zero => simp
  | succ k ih =>
    have : 0 < 2 ^ k := by positivity
    rw [pow_succ]
    omega

end PairFilterLogUpdateCommData

variable {n : ℕ}

theorem boundedDegreeMvPolynomial_44 {g : ℕ} (hg : 1 ≤ g) (c : Fin (n + 2) → ℤ) (hc : ∀ i, (c i).natAbs ≤ 2 ^ g)
    {P : MvPolynomial (Fin (n + 2)) ℤ} (hP : Bounded g P) : Bounded (g + g * (2 * g + 1)) (shift ℤ c P) := by
  refine aevalLeSupportCoeff hP _ fun i => ?_
  have h1 : Bounded (g + g) (X i : MvPolynomial (Fin (n + 2)) ℤ) := boundedDegree (by omega) (boundedDegreeMvPolynomial i)
  have h2 : Bounded (g + g) (C ((c i : ℤ) : ℤ) * X 0 : MvPolynomial (Fin (n + 2)) ℤ) :=
    boundedDegree_3 (boundedDegreeMvPolynomial_4 _ (by simpa using hc i)) (boundedDegree hg (boundedDegreeMvPolynomial 0))
  have h3 := boundedDegree_6 h1 h2
  rwa [← two_mul] at h3

theorem shiftToRingHom {g : ℕ} (hg : 1 ≤ g) (c : Fin (n + 2) → ℤ) (hc : ∀ i, (c i).natAbs ≤ 2 ^ g)
    {p : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)} (hp : NatDegreeBoundedDegreeCondition g p) :
    NatDegreeBoundedDegreeCondition (g + g * (2 * g + 1)) (p.map (shift ℤ c).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans (hp.1.trans (Nat.le_add_right _ _)), fun k => by
    rw [Polynomial.coeff_map]
    exact boundedDegreeMvPolynomial_44 hg c hc (hp.2 k)⟩

theorem shiftIff (c : Fin (n + 2) → ℤ) (hc : c 0 = 0) {F P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)} :
    F.map (shift ℤ c).toRingHom ∣ P ↔ F ∣ P.map (shift ℤ (-c)).toRingHom := by
  have h1 : ∀ Q, shift ℤ c (shift ℤ (-c) Q) = Q := fun Q => by
    rw [← AlgHom.comp_apply, shiftEqAlgHom c hc, AlgHom.id_apply]
  have h2 : ∀ Q, shift ℤ (-c) (shift ℤ c Q) = Q := fun Q => by
    rw [← AlgHom.comp_apply, shiftEqAlgHom_2 c hc, AlgHom.id_apply]
  have e1 : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
      (P.map (shift ℤ (-c)).toRingHom).map (shift ℤ c).toRingHom = P := fun P => by
    ext k : 1
    simp [Polynomial.coeff_map, h1]
  have e2 : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
      (P.map (shift ℤ c).toRingHom).map (shift ℤ (-c)).toRingHom = P := fun P => by
    ext k : 1
    simp [Polynomial.coeff_map, h2]
  constructor
  · intro h
    have := Polynomial.map_dvd (shift ℤ (-c)).toRingHom h
    rwa [e2] at this
  · intro h
    have := Polynomial.map_dvd (shift ℤ c).toRingHom h
    rwa [e1] at this

theorem evalEqShift {S : Type} [CommRing S] (c : Fin (n + 2) → ℤ) (t : Fin (n + 2) → S)
    (P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (y : S) :
    P.eval₂ (aeval (move c t)).toRingHom y = (P.map (shift ℤ (-c)).toRingHom).eval₂ (aeval t).toRingHom y := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun Q => by simp [aevalIdentity_347]

section Field
variable {L : Type} [Field L] [CharZero L]

theorem mvPolynomialNeZero {t : Fin (n + 2) → L} (h : AlgebraicIndependent ℚ t) {P : MvPolynomial (Fin (n + 2)) ℤ}
    (hP : P ≠ 0) : aeval t P ≠ 0 := by
  intro h0
  apply hP
  have h1 : aeval t (map (algebraMap ℤ ℚ) P) = aeval t (0 : MvPolynomial (Fin (n + 2)) ℚ) := by
    rw [aeval_map_algebraMap, h0, map_zero]
  have hinj : Function.Injective (algebraMap ℤ ℚ) := by
    rw [algebraMap_int_eq]
    exact Int.cast_injective
  exact MvPolynomial.map_injective (f := algebraMap ℤ ℚ) hinj ((h h1).trans (map_zero _).symm)

theorem algebraicIndependentMove (c : Fin (n + 2) → ℤ) (hc : c 0 = 0) {t : Fin (n + 2) → L} (h : AlgebraicIndependent ℚ t) :
    AlgebraicIndependent ℚ (move c t) := by
  rw [algebraicIndependent_iff_injective_aeval] at h ⊢
  have e : (aeval (move c t) : MvPolynomial (Fin (n + 2)) ℚ →ₐ[ℚ] L) = (aeval t).comp (shift ℚ (-c)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [aevalIdentity_347]
  rw [e]
  exact h.comp (injectiveShift (R := ℚ) (-c) (by simp [hc]))

end Field

section Change
variable {ι α β γ K L : Type} [Fintype α] [Fintype β] [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} {T : L}

def arithmeticAbelianHeights_259 (c : Fin (n + 2) → ℤ) (ℓ : Fin (n + 2) → β × α × α → ℤ) : Fin (n + 2) → β × α × α → ℤ :=
  fun j q => ℓ j q - c j * ℓ 0 q

theorem formsEqMove (c : Fin (n + 2) → ℤ) (ℓ : Fin (n + 2) → β × α × α → ℤ) {S : Type} [CommRing S]
    (x : Option ι → S) : formsImpl (arithmeticAbelianHeights_259 c ℓ) ρ θ u x = move c (formsImpl ℓ ρ θ u x) := by
  funext j
  simp only [formsImpl, arithmeticAbelianHeights_259, move]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  funext q
  ring

def polynomialMvPolynomial_76 (M : ModelInProof s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) :
    Fin (M.N + (n + 2)) → Polynomial (MvPolynomial (Fin (n + 2)) ℤ) :=
  Fin.addCases (fun k => (M.rangeEqTop k).map (shift ℤ c).toRingHom) fun j => Polynomial.C (shift ℤ c M.Δ * X j)

def polynomialMvPolynomial_63 (M : ModelInProof s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) :
    Fin (M.N + (n + 2)) → Polynomial (MvPolynomial (Fin (n + 2)) ℤ) :=
  Fin.addCases (fun k => (M.eqn k).map (shift ℤ c).toRingHom) fun j => Polynomial.X - Polynomial.C (X j)

def natDegreeNeEval (M : ModelInProof s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) (j : Fin (n + 2)) : MvPolynomial (Fin M.N) ℤ :=
  X (M.base j) - C (c j) * X (M.base 0)

def mvPolynomialInProof_840 (M : ModelInProof s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) (i : ℕ) : MvPolynomial (Fin (M.N + (n + 2))) ℤ :=
  if h : i < n + 2 then X (Fin.natAdd M.N ⟨i, h⟩) - rename (Fin.castAdd (n + 2)) (natDegreeNeEval M c ⟨i, h⟩)
  else rename (Fin.castAdd (n + 2)) (M.rel (i - (n + 2)))

theorem valueEqForms (M : ModelInProof s ρ w θ u v T n) (j : Fin (n + 2)) :
    M.valueImpl (M.base j) = formsImpl M.ℓ ρ θ u (encodeBound T w) j := by
  have hΔ := mvPolynomialNeZero M.indep M.ne_zero.2.2.1
  rw [ModelInProof.valueImpl, M.hBaseIdentity.1 j, mul_div_cancel_left₀ _ hΔ]

theorem evalEqValue_3 (M : ModelInProof s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) (hc : c 0 = 0) :
    (fun k => (polynomialMvPolynomial_76 M c k).eval₂ (aeval (formsImpl (arithmeticAbelianHeights_259 c M.ℓ) ρ θ u (encodeBound T w))).toRingHom M.y /
      aeval (formsImpl (arithmeticAbelianHeights_259 c M.ℓ) ρ θ u (encodeBound T w)) (shift ℤ c M.Δ)) =
      castSuccEqLast M.valueImpl fun j => map (Int.castRingHom ℚ) (natDegreeNeEval M c j) := by
  have hΔ := mvPolynomialNeZero M.indep M.ne_zero.2.2.1
  funext k
  rw [formsEqMove, aevalIdentity_268 c hc]
  induction k using Fin.addCases with
  | left k =>
    rw [castAddIdentity_4]
    simp only [polynomialMvPolynomial_76, Fin.addCases_left]
    rw [shiftEqEval c hc]
    rfl
  | right j =>
    rw [natAddEqAeval, ← algebraMap_int_eq, aeval_map_algebraMap]
    simp only [polynomialMvPolynomial_76, Fin.addCases_right, Polynomial.eval₂_C]
    simp [natDegreeNeEval, move, aevalIdentity_268 c hc, valueEqForms, hΔ]

def change (M : ModelInProof s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) (hc : c 0 = 0) (hcs : ∀ j, (c j).natAbs ≤ s)
    (s' : ℕ) (hs' : s + s * (2 * s + 1) + 4 ≤ s') : ModelInProof s' ρ w θ u v T n where
  wt := M.wt
  F := M.F.map (shift ℤ c).toRingHom
  Δ := shift ℤ c M.Δ
  num o := (M.num o).map (shift ℤ c).toRingHom
  ℓ := arithmeticAbelianHeights_259 c M.ℓ
  lead := M.lead
  N := M.N + (n + 2)
  rangeEqTop := polynomialMvPolynomial_76 M c
  eqn := polynomialMvPolynomial_63 M c
  base j := Fin.natAdd M.N j
  product q := Fin.castAdd (n + 2) (M.product q)
  rel := mvPolynomialInProof_840 M c
  off := M.off
  y := M.y
  size := by
    obtain ⟨hs1, hF, hΔ, hnum, hℓ, hoff, hN, hgeImpl, hrel, hrel0⟩ := M.size
    have hs0 : 1 ≤ s := by have := M.ne_zero.1; omega
    have hss : s ≤ s * (2 * s + 1) := Nat.le_mul_of_pos_right s (by omega)
    have hsq : s * s ≤ s * (2 * s + 1) := Nat.mul_le_mul_left s (by omega)
    have h2 : ∀ j, (c j).natAbs ≤ 2 ^ s := fun j => (hcs j).trans (sLePow s)
    have hB : s + s * (2 * s + 1) ≤ s' := by omega
    have hValueNeZero_15 := boundedDegreeMvPolynomial_44 hs0 c h2 hΔ
    have hlinImpl : ∀ j, Bounded (s + 2) (natDegreeNeEval M c j) := fun j => by
      rw [natDegreeNeEval, sub_eq_add_neg]
      exact boundedDegree_6 (boundedDegree (by omega) (boundedDegreeMvPolynomial _))
        (boundedDegree_5 (boundedDegree_3 (boundedDegreeMvPolynomial_4 _ (h2 j)) (boundedDegreeMvPolynomial _)))
    refine ⟨by omega, boundedDegree_7 (shiftToRingHom hs0 c h2 hF) hB, boundedDegree hB hValueNeZero_15,
      fun o => boundedDegree_7 (shiftToRingHom hs0 c h2 (hnum o)) hB, fun j q => ?_,
      boundedDegree (by omega) hoff, by omega, fun k => ?_, fun i => ?_, fun i hi => ?_⟩
    · simp only [arithmeticAbelianHeights_259]
      refine (Int.natAbs_sub_le _ _).trans ?_
      rw [Int.natAbs_mul]
      have := Nat.mul_le_mul (hcs j) (hℓ 0 q)
      have := hℓ j q
      omega
    · induction k using Fin.addCases with
      | left k =>
        simp only [polynomialMvPolynomial_76, polynomialMvPolynomial_63, Fin.addCases_left]
        exact ⟨boundedDegree_7 (shiftToRingHom hs0 c h2 (hgeImpl k).1) hB,
          boundedDegree_7 (shiftToRingHom hs0 c h2 (hgeImpl k).2) hB⟩
      | right j =>
        simp only [polynomialMvPolynomial_76, polynomialMvPolynomial_63, Fin.addCases_right]
        exact ⟨polynomialInProof_9 (boundedDegree (by omega) (boundedDegree_3 hValueNeZero_15 (boundedDegreeMvPolynomial j))),
          polynomialMvPolynomial_37 (by omega) j⟩
    · simp only [mvPolynomialInProof_840]
      split_ifs with h
      · rw [sub_eq_add_neg]
        exact boundedDegree (by omega) (boundedDegree_6 (boundedDegree (by omega) (boundedDegreeMvPolynomial _))
          (boundedDegree_5 (boundedDegreeRename (hlinImpl _) _)))
      · exact boundedDegree (by omega) (boundedDegreeRename (hrel _) _)
    · simp only [mvPolynomialInProof_840]
      rw [dif_neg (by omega), hrel0 _ (by omega), map_zero]
  ne_zero := ⟨M.ne_zero.1, M.ne_zero.2.1,
    fun h => M.ne_zero.2.2.1 (injectiveShift c hc (h.trans (map_zero _).symm)), M.ne_zero.2.2.2⟩
  monic := by
    refine ⟨M.monic.1.map _, fun k => ?_⟩
    induction k using Fin.addCases with
    | left k => simp only [polynomialMvPolynomial_63, Fin.addCases_left]; exact (M.monic.2 k).map _
    | right j => simp only [polynomialMvPolynomial_63, Fin.addCases_right]; exact Polynomial.monic_X_sub_C _
  homogeneous := by
    have hd : (shift ℤ c M.Δ).totalDegree = M.Δ.totalDegree := (shiftIsHomogeneous c M.homogeneous.1).totalDegree
      fun h => M.ne_zero.2.2.1 (injectiveShift c hc (h.trans (map_zero _).symm))
    have hinj : Function.Injective (shift ℤ c).toRingHom := injectiveShift c hc
    refine ⟨by rw [hd]; exact shiftIsHomogeneous c M.homogeneous.1, fun i hi => ?_, fun o i => ?_⟩
    · rw [Polynomial.natDegree_map_eq_of_injective hinj] at hi ⊢
      rw [Polynomial.coeff_map]
      exact shiftIsHomogeneous c (M.homogeneous.2.1 i hi)
    · rw [Polynomial.coeff_map, hd]
      rcases M.homogeneous.2.2 o i with h | ⟨d, hd1Impl, hd2Impl⟩
      · left
        rw [h, map_zero]
      · exact Or.inr ⟨d, hd1Impl, shiftIsHomogeneous c hd2Impl⟩
  separable := by
    have := Ideal.mem_map_of_mem (Polynomial.mapRingHom (shift ℤ c).toRingHom) M.separable
    rw [Ideal.map_span, Set.image_pair] at this
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_C] at this
    rwa [← Polynomial.derivative_map] at this
  indep := by
    rw [formsEqMove]
    exact algebraicIndependentMove c hc M.indep
  minimal := fun P => by
    rw [formsEqMove, evalEqShift, M.minimal, shiftIff c hc]
  ackBoundEqSum := fun o => by
    rw [formsEqMove, shiftEqEval c hc, aevalIdentity_268 c hc]
    exact M.ackBoundEqSum o
  unit := by
    obtain ⟨i, j, a, k, h⟩ := M.unit
    refine ⟨i, j, a.map (shift ℤ c).toRingHom, k, ?_⟩
    rw [formsEqMove, shiftEqEval c hc, aevalIdentity_268 c hc]
    exact h
  hBaseIdentity := by
    refine ⟨fun j => ?_, fun q => ?_⟩
    · simp only [polynomialMvPolynomial_76, Fin.addCases_right, Polynomial.eval₂_C]
      rw [formsEqMove]
      simp [aevalIdentity_268 c hc]
    · simp only [polynomialMvPolynomial_76, Fin.addCases_left]
      rw [formsEqMove, shiftEqEval c hc, aevalIdentity_268 c hc]
      exact M.hBaseIdentity.2 q
  hEqnMembership := by
    have hΔ := mvPolynomialNeZero M.indep M.ne_zero.2.2.1
    intro k
    rw [formsEqMove]
    induction k using Fin.addCases with
    | left k =>
      simp only [polynomialMvPolynomial_63, polynomialMvPolynomial_76, Fin.addCases_left]
      rw [shiftEqEval c hc, shiftEqEval c hc, aevalIdentity_268 c hc]
      exact M.hEqnMembership k
    | right j =>
      simp only [polynomialMvPolynomial_63, polynomialMvPolynomial_76, Fin.addCases_right]
      simp [aevalIdentity_268 c hc, hΔ]
  relations := by
    rw [evalEqValue_3 M c hc]
    refine idealSpan_27 _ _ (fun i => map (Int.castRingHom ℚ) (M.rel i)) M.relations _ (fun j => ?_) (fun i => ?_)
    · simp [mvPolynomialInProof_840, j.isLt, map_rename]
    · have : ¬ (n + 2 + i < n + 2) := by omega
      simp [mvPolynomialInProof_840, this, map_rename]
  closed := by
    rw [evalEqValue_3 M c hc]
    show IsIntegrallyClosed (Algebra.adjoin ℚ (Set.range (castSuccEqLast M.valueImpl _)))
    rw [adjoinIdentity_19]
    exact M.closed
  gEqInl := by
    intro L' _ x hs hoff
    obtain ⟨t, y, h1, h2, h3⟩ := M.gEqInl L' x hs hoff
    refine ⟨move c t, y, ?_, ?_, fun o => ?_⟩
    · rw [aevalIdentity_268 c hc]
      exact h1
    · rw [shiftEqEval c hc]
      exact h2
    · rw [shiftEqEval c hc, aevalIdentity_268 c hc]
      exact h3 o

end Change

end Arithmetic.AbelianHeights.ThetaNullHeight.ValuationConditionCharZeroCondition

namespace Arithmetic.AbelianHeights.ThetaNullHeight

open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.AbelianHeights.ThetaNullHeight.ValuationConditionCharZeroCondition

public theorem homogeneousNeZero : LiftCondition_3.ValuationConditionCharZeroCondition := by
  intro G hG s ρ n ι α β γ K L _ _ _ _ _ _ w θ u v X M
  obtain ⟨b, hb, hb0Impl⟩ := evalNeZero_27 M.homogeneous.1 M.ne_zero.2.2.1
  have hdegImpl : M.Δ.totalDegree ≤ s := M.size.2.2.1.1
  set c : Fin (n + 2) → ℤ := Fin.cons 0 fun i => (b i : ℤ)
  have hc : c 0 = 0 := rfl
  have hcs : ∀ j, (c j).natAbs ≤ s := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [c]
    · simp only [c, Fin.cons_succ, Int.natAbs_natCast]
      exact (hb i).trans hdegImpl
  have hs0 : 1 ≤ s := by have := M.size.1; have := M.ne_zero.1; omega
  have h4 : s + s * (2 * s + 1) + 4 ≤ (s + 2) ^ 3 := by nlinarith [Nat.zero_le (s * s * s)]
  have hs' : s + s * (2 * s + 1) + 4 ≤ G^[99 ^ 2] s := by
    have h1 : (s + 2) ^ 3 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (s + 2) ^ (s + 2) ≤ G s := hG.2 s
    have h3 : G^[1] s ≤ G^[99 ^ 2] s := hG.powLeSize (by norm_num) le_rfl
    simp only [Function.iterate_one] at h3
    exact h4.trans (h1.trans (h2.trans h3))
  refine ⟨change M c hc hcs _ hs', ?_⟩
  show (shift ℤ c M.Δ).coeff (Finsupp.single 0 (shift ℤ c M.Δ).totalDegree) ≠ 0
  rw [(shiftIsHomogeneous c M.homogeneous.1).totalDegree
      fun h => M.ne_zero.2.2.1 (injectiveShift c hc (h.trans (map_zero _).symm)),
    mvPolynomialEqCoeff_2 M.homogeneous.1]
  exact hb0Impl

end Arithmetic.AbelianHeights.ThetaNullHeight

import P.TranscendenceValuations.CurveOrbitPoints.PullIsRelPrime
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveDynamics.CurveOrbitUltraproduct.submonoidCondition
open MvPolynomial Filter FunctionFieldHeights
noncomputable section
variable {L τ τ' : Type} [Field L]

abbrev filterInProof_11 : Filter ℕ := hyperfilter ℕ
abbrev submoduleInProof_103 (L : Type) : Type := Germ filterInProof_11 L
def π : (ℕ → L) →+* submoduleInProof_103 L := Germ.coeRingHom filterInProof_11
abbrev ev (L : Type) [Field L] (n : ℕ) : (ℕ → L) →+* L := Pi.evalRingHom (fun _ => L) n
theorem filterIff_12 {a b : ℕ → L} : π a = π b ↔ ∀ᶠ n in filterInProof_11, a n = b n := Germ.coe_eq
theorem filterIff_13 {a : ℕ → L} : π a = 0 ↔ ∀ᶠ n in filterInProof_11, a n = 0 := by rw [← map_zero π, filterIff_12]; rfl
theorem filterIff_10 {a : ℕ → L} : π a ≠ 0 ↔ ∀ᶠ n in filterInProof_11, a n ≠ 0 := filterIff_13.not.trans Ultrafilter.eventually_not.symm
theorem iffFilter_2 (a : ℕ → L) : ∀ᶠ n in filterInProof_11, a n = 0 ↔ π a = 0 := by
  by_cases h : π a = 0
  · exact (filterIff_13.1 h).mono fun _ e => iff_of_true e h
  · exact (filterIff_10.1 h).mono fun _ e => iff_of_false e h
theorem surjectiveInProof_20 : Function.Surjective (π (L := L)) := Quot.mk_surjective
theorem existsSurjectiveFilter (z : τ → submoduleInProof_103 L) : ∃ y : ℕ → τ → L, z = fun i => π fun n => y n i := by
  choose y hy using fun i => surjectiveInProof_20 (z i)
  exact ⟨fun n i => y i n, funext fun i => (hy i).symm⟩
theorem inlIdentityIffIntermediateField [Finite τ] {y : ℕ → τ → L} : (fun i => π fun n => y n i) = 0 ↔ ∀ᶠ n in filterInProof_11, y n = 0 := by
  simp only [funext_iff, Pi.zero_apply, filterIff_13, eventually_all]
theorem subringGt_8 {X : Type} {Φ : ℕ → X → Prop} (h : ∀ x : ℕ → X, ∀ᶠ n in filterInProof_11, Φ n (x n)) : ∀ᶠ n in filterInProof_11, ∀ x, Φ n x := by
  by_contra c
  replace c := (Ultrafilter.eventually_not.2 c).mono fun _ => not_forall.1
  obtain ⟨_, x₀, -⟩ := c.exists
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨x, hx⟩ := c.choice
  obtain ⟨_, a, b⟩ := (hx.and (h x)).exists
  exact a b
theorem constEqC {m : ℕ → ℕ} {b : ℕ} (h : ∀ᶠ n in filterInProof_11, m n ≤ b) : ∃ k ≤ b, ∀ᶠ n in filterInProof_11, m n = k :=
  (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic b)).1 (h.mono fun n e => ⟨m n, e, rfl⟩)
theorem nontrivialTensorProduct [IsAlgClosed L] : IsAlgClosed (submoduleInProof_103 L) := .of_exists_root _ fun p hm hi => by
  obtain ⟨P, rfl, h1, h2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (Polynomial.mem_lifts_of_surjective surjectiveInProof_20 p) hm
  choose x hx using fun i => IsAlgClosed.exists_root (P.map (ev L i))
    (Polynomial.natDegree_pos_iff_degree_pos.1 (by rw [h2.natDegree_map, h1]; exact hi.natDegree_pos)).ne'
  refine ⟨π x, ?_⟩
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, show P.eval x = 0 from funext fun i =>
    (Polynomial.eval₂_at_apply (ev L i) x).symm.trans ((Polynomial.eval_map _ _).symm.trans (hx i)), map_zero]

def subfieldInProof_3 (A : ℕ → MvPolynomial τ L) (B : MvPolynomial τ (submoduleInProof_103 L)) : Prop :=
  ∃ P : MvPolynomial τ (ℕ → L), map π P = B ∧ ∀ᶠ n in filterInProof_11, map (ev L n) P = A n
theorem existsLimSig [Finite τ] {A : ℕ → MvPolynomial τ L} {b : ℕ} (h : ∀ᶠ n in filterInProof_11, (A n).totalDegree ≤ b) : ∃ B, subfieldInProof_3 A B := by
  classical
  refine ⟨_, ∑ α ∈ (Finsupp.finite_of_degree_le (σ := τ) b).toFinset, monomial α fun n => (A n).coeff α, rfl,
    h.mono fun n e => MvPolynomial.ext _ _ fun α => ?_⟩
  simp only [coeff_map, coeff_sum, coeff_monomial, Finset.sum_ite_eq', Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  split_ifs with c
  · rfl
  · exact (coeff_eq_zero_of_totalDegree_lt (e.trans_lt (not_le.1 c))).symm
theorem evalEqGerm (B : MvPolynomial τ (submoduleInProof_103 L)) : ∃ A, subfieldInProof_3 A B := by
  obtain ⟨P, rfl⟩ := map_surjective π surjectiveInProof_20 B
  exact ⟨_, P, rfl, .of_forall fun _ => rfl⟩
theorem valuationIffCoeff {K : Type} [Field K] {P : MvPolynomial τ K} : IsUnit P ↔ P ≠ 0 ∧ P.totalDegree = 0 :=
  ⟨fun h => ⟨h.ne_zero, (isUnit_iff_totalDegree_of_isReduced.1 h).2⟩, fun h => isUnit_iff_totalDegree_of_isReduced.2
    ⟨Ne.isUnit fun e => h.1 (by rw [totalDegree_eq_zero_iff_eq_C.1 h.2, e, map_zero]), h.2⟩⟩
namespace subfieldInProof_3
variable {A A' : ℕ → MvPolynomial τ L} {B B' : MvPolynomial τ (submoduleInProof_103 L)}
theorem congr (h : subfieldInProof_3 A B) (e : ∀ᶠ n in filterInProof_11, A n = A' n) : subfieldInProof_3 A' B :=
  h.imp fun _ p => ⟨p.1, (p.2.and e).mono fun _ a => a.1.trans a.2⟩
theorem coeff (h : subfieldInProof_3 A B) (α) : B.coeff α = π fun n => (A n).coeff α := by
  obtain ⟨P, rfl, e⟩ := h
  rw [coeff_map, filterIff_12]
  exact e.mono fun n e => by rw [← e, coeff_map]; rfl
theorem supportIdentity_2 (h : subfieldInProof_3 A B) : ∀ᶠ n in filterInProof_11, (A n).support = B.support := by
  obtain ⟨P, rfl, e⟩ := h
  filter_upwards [e, (eventually_all_finset P.support).2 fun α _ => iffFilter_2 (P.coeff α)] with n e u
  ext α
  rw [← e, mem_support_iff, mem_support_iff, coeff_map, coeff_map]
  by_cases c : P.coeff α = 0
  · rw [c, map_zero, map_zero]; exact iff_of_false (fun e => e rfl) fun e => e rfl
  · exact (u α (mem_support_iff.2 c)).not
theorem iff (h : subfieldInProof_3 A B) (p : Finset (τ →₀ ℕ) → Prop) : p B.support ↔ ∀ᶠ n in filterInProof_11, p (A n).support :=
  ⟨fun a => h.supportIdentity_2.mono fun _ e => e ▸ a, fun a => let ⟨_, u, v⟩ := (a.and h.supportIdentity_2).exists; v ▸ u⟩
theorem aevalIff (h : subfieldInProof_3 A B) : B = 0 ↔ ∀ᶠ n in filterInProof_11, A n = 0 := by simpa only [support_eq_empty] using h.iff (· = ∅)
theorem isWeightedHomogeneousIffFilter (h : subfieldInProof_3 A B) {M : Type} [AddCommMonoid M] (w : τ → M) (e : M) :
    B.IsWeightedHomogeneous w e ↔ ∀ᶠ n in filterInProof_11, (A n).IsWeightedHomogeneous w e := by
  simpa only [mem_support_iff, IsWeightedHomogeneous] using h.iff fun s => ∀ ⦃d⦄, d ∈ s → Finsupp.weight w d = e
theorem hom (h : subfieldInProof_3 A B) (e : ℕ) : B.IsHomogeneous e ↔ ∀ᶠ n in filterInProof_11, (A n).IsHomogeneous e := h.isWeightedHomogeneousIffFilter 1 e
theorem asIdealEqP (h : subfieldInProof_3 A B) : ∀ᶠ n in filterInProof_11, (A n).totalDegree = B.totalDegree :=
  h.supportIdentity_2.mono fun _ e => by rw [totalDegree, totalDegree, e]
theorem mvPolynomialIdentity (h : subfieldInProof_3 A B) : IsUnit B ↔ ∀ᶠ n in filterInProof_11, IsUnit (A n) := by
  simpa only [valuationIffCoeff, totalDegree, ne_eq, support_eq_empty] using
    h.iff fun s => s ≠ ∅ ∧ (s.sup fun d => d.sum fun _ e => e) = 0
theorem mul (h : subfieldInProof_3 A B) (h' : subfieldInProof_3 A' B') : subfieldInProof_3 (fun n => A n * A' n) (B * B') := by
  obtain ⟨P, rfl, e⟩ := h
  obtain ⟨P', rfl, e'⟩ := h'
  exact ⟨P * P', map_mul _ _ _, (e.and e').mono fun n a => by rw [map_mul, a.1, a.2]⟩
theorem intermediateFieldGt (h : subfieldInProof_3 A B) (h' : subfieldInProof_3 A' B') : subfieldInProof_3 (fun n => A n - A' n) (B - B') := by
  obtain ⟨P, rfl, e⟩ := h
  obtain ⟨P', rfl, e'⟩ := h'
  exact ⟨P - P', map_sub _ _ _, (e.and e').mono fun n a => by rw [map_sub, a.1, a.2]⟩
theorem eq (h : subfieldInProof_3 A B) (h' : subfieldInProof_3 A' B') : B = B' ↔ ∀ᶠ n in filterInProof_11, A n = A' n := by
  simpa only [sub_eq_zero] using (h.intermediateFieldGt h').aevalIff
theorem C (c : ℕ → L) : subfieldInProof_3 (fun n => (C (c n) : MvPolynomial τ L)) (C (π c)) :=
  ⟨MvPolynomial.C c, map_C _ _, .of_forall fun _ => map_C _ _⟩
theorem const (G : MvPolynomial τ L) : subfieldInProof_3 (fun _ => G) (map (π.comp (Pi.constRingHom ℕ L)) G) :=
  ⟨map (Pi.constRingHom ℕ L) G, map_map _ _ _, .of_forall fun _ => (map_map _ _ _).trans (map_id G)⟩
theorem accCard [Finite τ] {g : ℕ → τ → MvPolynomial τ' L} {g' : τ → MvPolynomial τ' (submoduleInProof_103 L)} (hg : ∀ i, subfieldInProof_3 (fun n => g n i) (g' i))
    (h : subfieldInProof_3 A B) : subfieldInProof_3 (fun n => bind₁ (g n) (A n)) (bind₁ g' B) := by
  obtain ⟨P, rfl, e⟩ := h
  choose Q q1Impl q2Impl using hg
  exact ⟨bind₁ Q P, by rw [map_bind₁, funext q1Impl], (e.and (eventually_all.2 q2Impl)).mono fun n a => by
    rw [map_bind₁, funext a.2, a.1]⟩
theorem eval (h : subfieldInProof_3 A B) (y : ℕ → τ → L) : eval (fun i => π fun n => y n i) B = π fun n => eval (y n) (A n) := by
  obtain ⟨P, rfl, e⟩ := h
  rw [show (fun i => π fun n => y n i) = π ∘ fun i n => y n i from rfl, ← map_eval, filterIff_12]
  refine e.mono fun n e => ?_
  rw [← e, show y n = ev L n ∘ fun i n => y n i from rfl, ← map_eval, Pi.evalRingHom_apply]
theorem mulIdentity_10 (h : subfieldInProof_3 A B) (h' : subfieldInProof_3 A' B') (d : B ∣ B') : ∀ᶠ n in filterInProof_11, A n ∣ A' n := by
  obtain ⟨c, rfl⟩ := d
  obtain ⟨c', hc⟩ := evalEqGerm c
  exact ((h'.eq (h.mul hc)).1 rfl).mono fun n e => ⟨_, e⟩
theorem isPrimeIffEval [Finite τ] (h : subfieldInProof_3 A B) (p : ∀ᶠ n in filterInProof_11, Prime (A n)) : Prime B := by
  refine Irreducible.prime ⟨fun u => ?_, fun a b e => ?_⟩
  · obtain ⟨_, x, y⟩ := (p.and (h.mvPolynomialIdentity.1 u)).exists
    exact x.not_unit y
  · obtain ⟨a', ha⟩ := evalEqGerm a
    obtain ⟨b', hb⟩ := evalEqGerm b
    rw [ha.mvPolynomialIdentity, hb.mvPolynomialIdentity, ← Ultrafilter.eventually_or]
    exact (p.and ((h.eq (ha.mul hb)).1 e)).mono fun n x => x.1.irreducible.isUnit_or_isUnit x.2
end subfieldInProof_3
theorem tEqZero_6 [Finite τ] [Finite τ'] {g : ℕ → τ → MvPolynomial τ' L} {g' : τ → MvPolynomial τ' (submoduleInProof_103 L)}
    (hg : ∀ i, subfieldInProof_3 (fun n => g n i) (g' i)) :
    (∀ t, (∀ i, eval t (g' i) = 0) → t = 0) ↔ ∀ᶠ n in filterInProof_11, ∀ t, (∀ i, eval t (g n i) = 0) → t = 0 := by
  have k : ∀ y : ℕ → τ' → L, (∀ i, eval (fun i => π fun n => y n i) (g' i) = 0) ↔ ∀ᶠ n in filterInProof_11, ∀ i, eval (y n) (g n i) = 0 :=
    fun y => by simp only [fun i => (hg i).eval y, filterIff_13, eventually_all]
  refine ⟨fun h => subringGt_8 fun y => Ultrafilter.eventually_imp.2 fun a => inlIdentityIffIntermediateField.1 (h _ ((k y).2 a)), fun h t a => ?_⟩
  obtain ⟨y, rfl⟩ := existsSurjectiveFilter t
  exact inlIdentityIffIntermediateField.2 ((h.and ((k y).1 a)).mono fun n e => e.1 _ e.2)
theorem repEqCoeff {m : ℕ} {ι : ℕ → Fin 3 → addSubmonoidInProof L 1} {q : ℕ → addSubmonoidInProof L 2} (h : ∀ᶠ n in filterInProof_11, PrImpl m (ι n) (q n)) :
    ∃ ι' q', PrImpl m ι' q' ∧ (∀ i, subfieldInProof_3 (fun n => ι n i) (ι' i)) ∧ subfieldInProof_3 q q' := by
  choose ι' a using fun i => existsLimSig (h.mono fun n e => (e.hom.1 i).totalDegree_le)
  obtain ⟨q', b⟩ := existsLimSig (h.mono fun n e => e.hom.2.totalDegree_le)
  exact ⟨ι', q', ⟨⟨fun i => ((a i).hom m).2 (h.mono fun n e => e.hom.1 i), (b.hom m).2 (h.mono fun n e => e.hom.2)⟩,
    (tEqZero_6 a).2 (h.mono fun n e => e.nz), b.isPrimeIffEval (h.mono fun n e => e.prime),
    (subfieldInProof_3.accCard a b).aevalIff.2 (h.mono fun n e => e.on)⟩, a, b⟩
theorem associatesDivisibility {R I : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] {q : I → R} (p : ∀ n, Prime (q n))
    (ne : ∀ i j, q i ∣ q j → i = j) {G : R} (h : G ≠ 0) : {n | q n ∣ G}.Finite := by
  classical
  refine ((UniqueFactorizationMonoid.factors G).toFinset.finite_toSet.biUnion (t := fun r => {n | Associated (q n) r})
    fun r _ => Set.Subsingleton.finite fun i a j b => ne i j (a.trans b.symm).dvd).subset fun n d => ?_
  obtain ⟨r, a, b⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd h (p n).irreducible d
  exact Set.mem_biUnion (Finset.mem_coe.2 (Multiset.mem_toFinset.2 a)) b
theorem bindIsHomogeneous_3 {K M : Type} [CommRing K] [AddCommMonoid M] {w : τ → M} {e : M} {R : MvPolynomial τ K}
    (h : R.IsWeightedHomogeneous w e) (l : M →+ ℕ) {g : τ → MvPolynomial τ' K} (hg : ∀ i, (g i).IsHomogeneous (l (w i))) :
    (bind₁ g R).IsHomogeneous (l e) := by
  rw [R.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [bind₁_monomial, ← h (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum, map_sum]
  refine (IsHomogeneous.prod _ _ _ fun i _ => ?_).C_mul _
  rw [map_nsmul, smul_eq_mul, mul_comm]
  exact (hg i).pow _
theorem evalIdentity_8 {K : Type} [CommRing K] (y : τ' → K) (g : τ → MvPolynomial τ' K) (R : MvPolynomial τ K) :
    eval y (bind₁ g R) = eval (fun i => eval y (g i)) R := aeval_bind₁ y g R

end
end ProjectiveDynamics.CurveOrbitUltraproduct.submonoidCondition

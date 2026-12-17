import P.TranscendenceValuations.ProjectiveEndomorphisms.ForallFinTwoSmulNeZeroIff
import P.TranscendenceValuations.ProjectiveEndomorphisms.BindFlat
set_option autoImplicit false

namespace ProjectiveDynamics.C
open FunctionFieldHeights MvPolynomial ProjectiveLineDynamics
noncomputable section

theorem powIdentity_381 {R V : Type} [Field R] [MulAction R V] {F : V → V} {d : ℕ} (h : ∀ (c : R) x, F (c • x) = c ^ d • F x)
    (n : ℕ) (c : R) (x : V) : F^[n] (c • x) = c ^ d ^ n • F^[n] x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h, pow_succ, pow_mul]

section
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {P P' : Pt k 2}
theorem iEqJ_21 (G : addSubmonoidInProof k 2) : SubfieldWittVectorCondition G → ∃ (r : ℕ) (C : Fin r → Pt k 2), ∑ i, (C i).e ≤ G.totalDegree ∧
    (∀ i, (C i).H ∣ G) ∧ (∀ Q, Prime Q → Q ∣ G → ∃ i, Q ∣ (C i).H) ∧ ∀ i j, (C i).H ∣ (C j).H → i = j := by
  induction G using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h => absurd rfl h.1
  | h₂ x hx => exact fun _ => ⟨0, Fin.elim0, Nat.zero_le _, (·.elim0),
      fun Q a b => absurd (isUnit_of_dvd_unit b hx) a.not_isUnit, (·.elim0)⟩
  | h₃ a p ha hp ih =>
    intro h
    obtain ⟨r, C, h1, h2, h3, h4⟩ := ih (h.actionInProof (dvd_mul_left _ _))
    rw [totalDegree_mul_of_isDomain hp.ne_zero ha]
    by_cases e : p ∣ a
    · exact ⟨r, C, by omega, fun i => (h2 i).mul_left p,
        fun Q s t => h3 Q s ((s.dvd_or_dvd t).elim (·.trans e) id), h4⟩
    obtain ⟨P, h5⟩ := polynomialEqEval (h.actionInProof (dvd_mul_right _ _)) hp
    have n : ∀ i, ¬ P.H ∣ (C i).H := fun i s => e ((h5.symm.dvd.trans s).trans (h2 i))
    refine ⟨r + 1, Fin.cons P C, ?_, Fin.cases (h5.dvd.mul_right a) fun i => (h2 i).mul_left p, fun Q s t =>
      (s.dvd_or_dvd t).elim (fun u => ⟨0, u.trans h5.symm.dvd⟩) fun u => (h3 Q s u).elim fun i v => ⟨i.succ, v⟩,
      Fin.cases (Fin.cases (fun _ => rfl) fun j s => absurd s (n j)) fun i => Fin.cases
        (fun s => absurd (((C i).primeInProof_5.associated_of_dvd P.primeInProof_5 s).symm.dvd) (n i))
        fun j s => congrArg _ (h4 i j s)⟩
    rw [Fin.sum_univ_succ]
    exact add_le_add (totalDegree_le_of_dvd_of_isDomain h5.dvd hp.ne_zero) h1
theorem aevalEqZero_132 {A : addSubmonoidInProof k 2} {r : ℕ} (hA : A.IsHomogeneous r) (S : Finset (PlaceImpl k P.Φ)) (h : r * P.e < S.card)
    (hS : ∀ v ∈ S, ∃ x, v.AlgebraMapCondition_3 P.y x ∧ eval x A = 0) : aeval P.y A = 0 := by_contra fun n => h.not_ge (by
  have := cardLeMul_3 hA n S fun v hvImpl => (hS v hvImpl).elim fun x s => (s.1.aevalIff_9 hA).2 s.2
  rw [← P.fderivEqElim] at this
  exact_mod_cast this)
theorem aevalNeZero_71 {ι : Type} (t : Finset ι) (C : ι → Pt k 2) (h : ∀ i ∈ t, ∀ j ∈ t, (C i).H ∣ (C j).H → i = j)
    {G : addSubmonoidInProof k 2} (hG : SubfieldWittVectorCondition G) (lt : G.totalDegree < t.card) : ∃ i ∈ t, aeval (C i).y G ≠ 0 := by
  by_contra n
  have h1 := totalDegree_le_of_dvd_of_isDomain (Finset.prod_dvd_of_isRelPrime (t := t) (s := fun i => (C i).H)
    (fun i a j b e => (C i).primeInProof_5.irreducible.isRelPrime_iff_not_dvd.2 fun s => e (h i a j b s))
    fun i a => ((C i).mvPolynomialIffPowerSeries hG.2).1 (by_contra fun s => n ⟨i, a, s⟩)) hG.1
  rw [(IsHomogeneous.prod t _ (fun i => (C i).e) fun i _ => (C i).idealMembershipPrime.2).totalDegree
    (Finset.prod_ne_zero_iff.2 fun i _ => (C i).idealMembershipPrime.1)] at h1
  have h2 := Finset.card_nsmul_le_sum t (fun i => (C i).e) 1 fun i _ => (C i).valuePos
  rw [smul_eq_mul] at h2
  omega
theorem aevalIdentity_8 {g : FunctionFieldHeights.EncPrimrecCondition k 2} (o : Over g P' P) (n' : ¬ subringInProof_45 P') (n : ¬ subringInProof_45 P) {U : Finset (PlaceImpl k P.Φ)} (hU : U.card = 3)
    {G : addSubmonoidInProof k 2} {r : ℕ} (hG : G.IsHomogeneous r) (h0 : aeval P'.y G ≠ 0)
    (h : ∀ v, finrankBound o.φ v ∈ U → v.AevalNormCondition P'.y G 1) : finrankLeMinpoly o.φ ≤ r * P'.e := by
  classical
  have h1 := comapDistinctLeAevalIdentity o.φ (U.biUnion (detLogIff o.φ))
  have h2 := cardLeMul_3 hG h0 (U.biUnion (detLogIff o.φ)) fun v hvImpl => h v (by simpa using hvImpl)
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, Finset.sum_biUnion fun a _ b _ e => Finset.disjoint_left.2 fun v s t =>
    e ((pairIff.1 s).symm.trans (pairIff.1 t)), addEqOne n, addEqOne n'] at h1
  simp only [iocEqRange_3, Finset.sum_const, hU, smul_eq_mul, nsmul_one] at h1
  rw [← P'.fderivEqElim, ← Nat.cast_mul] at h2
  omega
theorem subringInProof_377 {g : FunctionFieldHeights.EncPrimrecCondition k 2} (o : Over g P' P) (n : subringInProof_45 P) : subringInProof_45 P' := fun O a r e => by
  obtain ⟨z, hz⟩ := existsLst P (finrankBound o.φ O)
  have := (polynomialIdentity_2 o.φ ⟨r, by omega, fun _ _ _ => by omega⟩ hz).1
  have := hz.neg
  exact n _ z hz.reg (by omega)
variable (g : FunctionFieldHeights.EncPrimrecCondition k 2) (b : ℕ)
def matrixInProof_7 (x : Fin 3 → k) : Prop := ∃ G : addSubmonoidInProof k 2, SubfieldWittVectorCondition G ∧ G.totalDegree ≤ b ∧
  ∀ y, y ≠ 0 → (∃ (m n : ℕ) (c : k), g.eNNRealIdentity^[m] y = c • g.eNNRealIdentity^[n] x) → eval y G = 0
def placeInProof_3 (P : Pt k 2) : Set (PlaceImpl k P.Φ) := {v | ∃ x, v.AlgebraMapCondition_3 P.y x ∧ matrixInProof_7 g b x}
variable {g b}
omit [IsAlgClosed k] [CharZero k] in
theorem matrixIff_39 {a : k} (a0 : a ≠ 0) (r : ℕ) (x : Fin 3 → k) : matrixInProof_7 g b (a • g.eNNRealIdentity^[r] x) ↔ matrixInProof_7 g b x := by
  refine exists_congr fun G => and_congr_right' (and_congr_right' (forall₂_congr fun y _ => imp_congr_left
    ⟨fun ⟨m, n, c, e⟩ => ⟨m, n + r, _, by rw [e, powIdentity_381 g.powIdentity_11, smul_smul, Function.iterate_add_apply]⟩,
      fun ⟨m, n, c, e⟩ => ⟨r + m, n, c ^ g.d ^ r * (a ^ g.d ^ n)⁻¹, ?_⟩⟩))
  rw [Function.iterate_add_apply, e, powIdentity_381 g.powIdentity_11, powIdentity_381 g.powIdentity_11, mul_smul,
    inv_smul_smul₀ (pow_ne_zero _ a0), ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm r]
theorem placeIffFinrankBound {g' : FunctionFieldHeights.EncPrimrecCondition k 2} {r : ℕ} (h : ∀ x : Fin 3 → k, g'.eNNRealIdentity x = g.eNNRealIdentity^[r] x) (o : Over g' P' P)
    (v : PlaceImpl k P'.Φ) : v ∈ placeInProof_3 g b P' ↔ finrankBound o.φ v ∈ placeInProof_3 g b P := by
  refine ⟨fun ⟨x, s, t⟩ => ⟨_, o.valuationLtOne_4 s, by rw [h, ← one_smul k (_^[r] x)]; exact (matrixIff_39 one_ne_zero r x).2 t⟩,
    fun ⟨x', s, t⟩ => ?_⟩
  obtain ⟨x, hx⟩ := v.aevalEqMvPolynomial P'.valueNeZero_94
  obtain ⟨c, rfl⟩ := (o.valuationLtOne_4 hx).isomorphicImpl s
  exact ⟨x, hx, (matrixIff_39 (left_ne_zero_of_smul s.1) r x).1 (h x ▸ t)⟩
end

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} (f : MvPolynomialIsHomogeneousAlgebraic K δ) (δ0 : 0 < δ)
omit [NumberField K] in
theorem preIdentity {a : K} (a0 : a ≠ 0) {p : Fin 3 → K} (h : f.submoduleInProof_22 p) : f.submoduleInProof_22 (a • p) := by
  obtain ⟨m, n, c, lt, e⟩ := h
  have s := powIdentity_381 (F := f.arithmeticActionImpl) fun (c : K) x => _root_.funext fun i => mvPolynomialIdentity_14 (f.hom i) c x
  exact ⟨m, n, c * a ^ δ ^ n * (a ^ δ ^ m)⁻¹, lt, by
    rw [s, s, e, mul_smul, inv_smul_smul₀ (pow_ne_zero _ a0), smul_smul, mul_comm]⟩
omit [NumberField K] in
theorem mapsToMemSubmodule (S : Finset (valuationSubringInProof K)) (h : ∀ p ∈ S, f.submoduleInProof_22 p.rep) : ∃ Z : Set (valuationSubringInProof K), Z.Finite ∧ (∀ p ∈ S, p ∈ Z) ∧
    Set.MapsTo (valuationBound_13 f) Z Z ∧ ∀ p ∈ Z, f.submoduleInProof_22 p.rep := by
  have h1 : (⋃ p ∈ S, Set.range fun n => (valuationBound_13 f)^[n] p).Finite := S.finite_toSet.biUnion fun p hp => by
    obtain ⟨m, n, c, lt, e⟩ := h p hp
    obtain ⟨a, a0, e1⟩ := isHomogeneousEqMatrix f p m
    obtain ⟨a', -, e2⟩ := isHomogeneousEqMatrix f p n
    have e3Impl : (valuationBound_13 f)^[n] p = (valuationBound_13 f)^[m] p := by
      rw [← ((valuationBound_13 f)^[n] p).mk_rep, ← ((valuationBound_13 f)^[m] p).mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨a' * c * a⁻¹, by rw [e1, e2, e, mul_smul, inv_smul_smul₀ a0, mul_smul]⟩
    refine ((Set.finite_lt_nat n).image fun j => (valuationBound_13 f)^[j] p).subset (Set.range_subset_iff.2 fun j => ?_)
    induction j using Nat.strong_induction_on with
    | h j ih =>
      rcases lt_or_ge j n with s | s
      · exact ⟨j, s, rfl⟩
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' s
        rw [Function.iterate_add_apply, e3Impl, ← Function.iterate_add_apply]
        exact ih _ (by omega)
  have h2 : Set.MapsTo (valuationBound_13 f) (⋃ p ∈ S, Set.range fun n => (valuationBound_13 f)^[n] p) (⋃ p ∈ S, Set.range fun n => (valuationBound_13 f)^[n] p) := by
    intro q hq
    obtain ⟨p, hp, m, rfl⟩ := Set.mem_iUnion₂.1 hq
    exact Set.mem_biUnion hp ⟨m + 1, Function.iterate_succ_apply' _ _ _⟩
  refine ⟨_, h1, fun p hp => Set.mem_biUnion hp ⟨0, rfl⟩, h2, fun p hp => ?_⟩
  obtain ⟨m, n, lt, e⟩ := h1.exists_lt_map_eq_of_forall_mem fun n => h2.iterate n hp
  obtain ⟨a, -, e1⟩ := isHomogeneousEqMatrix f p m
  obtain ⟨a', a0, e2⟩ := isHomogeneousEqMatrix f p n
  exact ⟨m, n, a'⁻¹ * a, lt, by rw [mul_smul, ← e1, e, e2, inv_smul_smul₀ a0]⟩

structure FamImpl (D : ℕ) where
  r : ℕ
  C : Fin r → Pt (subfieldInProof K) 2
  X : ∀ i, Finset (PlaceImpl (subfieldInProof K) (C i).Φ)
  le : ∀ i, (C i).e ≤ D
  ne : ∀ i j, (C i).H ∣ (C j).H → i = j
  pre : ∀ i, ∀ v ∈ X i, submoduleMatrix_2 (C i) v ∧ ∃ p, f.submoduleInProof_22 p ∧ v.AlgebraMapCondition_3 (C i).y (up p)
  differentiableOnGtEval : ∀ i, δ * D * D < (X i).card → logDet (C i)
  casesZero : Fin r → Fin r
  pMemIdeal : ∀ i, δ * D * D < (X i).card → ∃ o : Over (grpOver f δ0) (C i) (C (casesZero i)), ∀ v ∈ X i, finrankBound o.φ v ∈ X (casesZero i)

theorem matrixPos {D M : ℕ} (S : Finset (valuationSubringInProof K)) (hG : ¬ GeneralPositionImpl D {x : MvPolynomialCarrier K 2 | x ≠ 0 ∧ f.submoduleInProof_22 x})
    (hS : ∀ p ∈ S, f.submoduleInProof_22 p.rep) (hc : D * (M + (D ^ 2 + 1)) < S.card) : ∃ F : FamImpl f δ0 D, ∃ i, M < (F.X i).card := by
  classical
  obtain ⟨Z, z1Impl, z2Impl, powMemAddSubmonoid, connInProof⟩ := mapsToMemSubmodule f S hS
  obtain ⟨G, m, g0Impl, g1, g2, continuousLinearMapInProof⟩ := not_not.1 hG
  obtain ⟨subgroupInProof_2, decayLog⟩ := SubfieldWittVectorCondition.totalDegreeEqM (g1.map (algebraMap K (subfieldInProof K)))
    ((map_ne_zero_iff _ (map_injective _ (algebraMap K (subfieldInProof K)).injective)).2 g0Impl)
  have liftExistsNatGe : ∀ p ∈ Z, aeval (up p.rep) (map (algebraMap K (subfieldInProof K)) G) = 0 := fun p hp => (evalEqAlgebraMap_4 _ _).trans (by
    rw [show eval p.rep G = 0 from by_contra (continuousLinearMapInProof _ ⟨p.rep_nonzero, connInProof p hp⟩), map_zero])
  obtain ⟨r, C, c1, -, c2, c3Impl⟩ := iEqJ_21 _ subgroupInProof_2
  generalize map (algebraMap K (subfieldInProof K)) G = G at subgroupInProof_2 decayLog liftExistsNatGe c1 c2
  have ofNatCond : ∀ {L : Type} [Field L] [Algebra (subfieldInProof K) L] (y : Fin 3 → L), aeval y G = 0 → ∃ i, aeval y (C i).H = 0 :=
    fun y e => by
      obtain ⟨Q, a, b, c⟩ := primeEqZero y G subgroupInProof_2.1 e
      exact (c2 Q a b).imp fun i ⟨R, s⟩ => by rw [s, map_mul, c, zero_mul]
  have eD : ∀ i, (C i).e ≤ D := fun i =>
    (Finset.single_le_sum (f := fun i => (C i).e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (by omega)
  have matrixZModEqProd : r ≤ D := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun i => (C i).e) 1 fun i _ => (C i).valuePos
    rw [Finset.card_fin, smul_eq_mul, mul_one] at this
    omega
  obtain ⟨X, hX⟩ : ∃ X : ∀ i, Finset (PlaceImpl (subfieldInProof K) (C i).Φ), ∀ i v, v ∈ X i ↔ ∃ p ∈ Z, ReducesToAtInvariantPlace (C i) v p :=
    ⟨fun i => ((z1Impl.biUnion fun p _ => placeInProof_7 (C i) (up p.rep)).subset (t := {v | ∃ p ∈ Z, ReducesToAtInvariantPlace (C i) v p})
      fun v ⟨p, a, b⟩ => Set.mem_biUnion a b.2).toFinset, fun i v => Set.Finite.mem_toFinset _⟩
  have differentiableOnGtEval : ∀ i, δ * D * D < (X i).card → logDet (C i) := fun i h σ => by
    obtain ⟨τ, a, b⟩ := hom (C i) ((algebraMap _ (C i).Φ).comp (σ : subfieldInProof K →+* subfieldInProof K)) (C i).y (by
      rw [← eval₂_map]
      refine aevalEqZero_132 ((C i).idealMembershipPrime.2.map _) (X i) (lt_of_le_of_lt (Nat.mul_le_mul
        ((eD i).trans (Nat.le_mul_of_pos_left D δ0)) (eD i)) h) fun v hvImpl => ?_
      obtain ⟨p, -, -, hvImpl⟩ := (hX i v).1 hvImpl
      have h1 := (hvImpl.aevalIff_9 (C i).idealMembershipPrime.2).1 ((PlaceImpl.aevalIff_9 (C i).idealMembershipPrime.2).2 (by
        rw [((C i).mvPolynomialIffPowerSeries (C i).idealMembershipPrime.2).2 dvd_rfl]; exact v.genInProof_2 _))
      have h2 := MvPolynomial.map_eval (σ : subfieldInProof K →+* subfieldInProof K) (up p.rep) (C i).H
      rw [h1, map_zero, show (σ : subfieldInProof K →+* subfieldInProof K) ∘ up p.rep = up p.rep from _root_.funext fun i => σ.commutes _] at h2
      exact ⟨_, hvImpl, h2.symm⟩) fun c x => yNotMemAlgebraMap (C i) c fun j => σ (x j)
    exact ⟨τ, a, fun j => by rw [b, (C i).one, inv_one, one_mul]⟩
  have casesZero : ∀ i, ∃ j, δ * D * D < (X i).card → ∃ o : Over (grpOver f δ0) (C i) (C j), ∀ v ∈ X i, finrankBound o.φ v ∈ X j := by
    intro i
    by_cases h : δ * D * D < (X i).card
    swap
    · exact ⟨i, fun a => absurd a h⟩
    obtain ⟨j, k2Impl⟩ := ofNatCond _ (((grpOver f δ0).aevalIdentity_22 _ G).symm.trans (aevalEqZero_132 ((grpOver f δ0).pullIsHomogeneous subgroupInProof_2.2) (X i)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left δ (decayLog.le.trans g2)) (eD i)) h) fun v hvImpl => by
        obtain ⟨p, a, -, hvImpl⟩ := (hX i v).1 hvImpl
        obtain ⟨c, c0, e⟩ := aNeValuationBound f δ0 p
        have k2Impl := liftExistsNatGe _ (powMemAddSubmonoid a)
        rw [e, mvPolynomialIdentity_14 subgroupInProof_2.2, mul_eq_zero_iff_left (pow_ne_zero _ c0)] at k2Impl
        exact ⟨_, hvImpl, ((grpOver f δ0).aevalIdentity_22 _ G).trans k2Impl⟩))
    obtain ⟨o⟩ := overInProof_4 _ (((C i).mvPolynomialIffPowerSeries ((grpOver f δ0).pullIsHomogeneous (C j).idealMembershipPrime.2)).1
      (((grpOver f δ0).aevalIdentity_22 _ _).trans k2Impl))
    refine ⟨j, fun _ => ⟨o, fun v hvImpl => ?_⟩⟩
    obtain ⟨p, a, b, s⟩ := (hX i v).1 hvImpl
    obtain ⟨c, c0, e⟩ := aNeValuationBound f δ0 p
    exact (hX j _).2 ⟨_, powMemAddSubmonoid a, b.finrankBound (fun _ => ⟨_, rfl⟩) o (differentiableOnGtEval i h), e ▸ smulNeZeroElim (o.valuationLtOne_4 s) c0⟩
  choose casesZero pMemIdeal using casesZero
  refine ⟨⟨r, C, X, eD, c3Impl, fun i v hvImpl => let ⟨p, a, b⟩ := (hX i v).1 hvImpl; ⟨b.1, _, connInProof p a, b.2⟩, differentiableOnGtEval, casesZero, pMemIdeal⟩, ?_⟩
  choose c v hvImpl using fun p : S => (ofNatCond _ (liftExistsNatGe _ (z2Impl _ p.2))).imp fun i e => (C i).valuationEqIdeal
    (fun e => p.1.rep_nonzero (_root_.funext fun j => (map_eq_zero _).1 (congrFun e j))) e
  obtain ⟨i, k2Impl⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c (n := M + (D ^ 2 + 1)) (by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ matrixZModEqProd) hc)
  have k3 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (c · = i)) fun p => ∃ w, ReducesToAtInvariantPlace (C i) w p.1
  have k4 := cardLePow_31 (C i) ((Finset.univ.filter (c · = i)).filter fun p => ¬ ∃ w, ReducesToAtInvariantPlace (C i) w p.1)
    (fun p => up p.1.rep) (fun p q a e => Subtype.ext (injectiveInProof_26 _ _ a e)) fun p hp => by
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hp
      obtain rfl := (Finset.mem_filter.1 a).2
      by_contra e
      exact b ⟨v p, submoduleMatrix_37 (hvImpl p) fun w hw => by_contra fun n => e ⟨w, v p, n, hw, hvImpl p⟩, hvImpl p⟩
  have k5 := Nat.pow_le_pow_left (eD i) 2
  have k6 := Finset.card_le_card_of_forall_subsingleton (fun (p : S) w => ReducesToAtInvariantPlace (C i) w p.1)
    (s := (Finset.univ.filter (c · = i)).filter fun p => ∃ w, ReducesToAtInvariantPlace (C i) w p.1) (t := X i)
    (fun p hp => (Finset.mem_filter.1 hp).2.imp fun w s => ⟨(hX i w).2 ⟨_, z2Impl _ p.2, s⟩, s⟩)
    fun w _ p a q b => Subtype.ext (a.2.eq b.2)
  exact ⟨i, show M < (X i).card by omega⟩

theorem existsGeneralPositionAdjoin {P : Pt (subfieldInProof K) 2} (d : logDet P) {S : Finset (PlaceImpl (subfieldInProof K) P.Φ)} (hS : ∀ v ∈ S, submoduleMatrix_2 P v) {O} (hO : O ∈ S)
    {D n : ℕ} (le : P.e ≤ D) (h : (2 * D + 3) * D * (n + 1) + 1 < S.card) :
    ∃ x, LstSubgroupCondition P O x ∧ GeneralPositionImpl n (adjoinMembership_2 x (S : Set (PlaceImpl (subfieldInProof K) P.Φ))) := by
  classical
  have k2Impl : (2 * P.e + 3) * P.e * (n + 1) < (S.erase O).card := by
    have := Finset.pred_card_le_card_erase (s := S) (a := O)
    have := Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 le) 3) le)
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt k2Impl)
  obtain ⟨x₀, l1, l2Impl⟩ := valuationEqOne_2 P (Finset.ne_of_mem_erase hw)
  obtain ⟨x, expLeNorm, logLeMul⟩ := existsCommuteStab (hS O hO) l1 l2Impl _ (Finset.notMem_erase _ _)
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) k2Impl) fun w hw => hS w (Finset.mem_of_mem_erase hw)
  obtain ⟨V, addBound_3, addLePow_2⟩ := expLeNorm.1.lNeCard logLeMul _ (Finset.notMem_erase _ _) k2Impl
  have powerSeriesCardLe : ∀ c ∈ V, ∃ a, algebraMap K _ a = c ∧ ![a, 1] ∈ adjoinMembership_2 x (S : Set (PlaceImpl (subfieldInProof K) P.Φ)) := fun c hc => by
    obtain ⟨w, hw, e⟩ := addLePow_2 c hc
    obtain ⟨a, rfl⟩ := expLeNorm.val d (hS w (Finset.mem_of_mem_erase hw)) e
    refine ⟨a, rfl, some a, ⟨w, Finset.mem_of_mem_erase hw, ?_⟩, rfl⟩
    convert oneNeZeroForallFinTwo e
    exact _root_.funext (Fin.forall_fin_two.2 ⟨rfl, map_one _⟩)
  choose! a a1 a2 using powerSeriesCardLe
  refine ⟨x, expLeNorm, genMembership_3 (V.image a) ?_ fun c hc => ?_⟩
  · rw [Finset.card_image_of_injOn (f := a) (s := V) fun c hc c' hc' e => by rw [← a1 c hc, e, a1 c' hc']]
    omega
  · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hc
    exact a2 c' hc'

end
end ProjectiveDynamics.C

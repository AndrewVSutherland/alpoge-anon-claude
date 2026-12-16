import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.TwoMapMatrix
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups.Decompositions
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R] {Λ : LtImpl l} {A : Subring R} {Ψ toAffinePoint_50 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : FlipCondition n R}

variable (H A) in
def submoduleInProof_6 (Q : Fin n → R → Prop) (N : ℕ) (g : FlipCondition n R) : Prop := ∃ s : List (Fin n × R), s.length ≤ N ∧ (∀ p ∈ s, Q p.1 p.2) ∧
  ∃ t ∈ T H A, g = (s.map fun p => x H p.1 p.2).prod * t
variable {Q Q' : Fin n → R → Prop} {N N' : ℕ} {s : List (Fin n)}
theorem submoduleInProof_6.mono (h : submoduleInProof_6 H A Q N g) (e : N ≤ N') (k : ∀ i a, Q i a → Q' i a) : submoduleInProof_6 H A Q' N' g :=
  let ⟨s, a, b, c⟩ := h; ⟨s, a.trans e, fun p q => k _ _ (b p q), c⟩
theorem submoduleInProof_6.tor (h : g ∈ T H A) : submoduleInProof_6 H A Q 0 g := ⟨[], le_rfl, by simp, g, h, by simp⟩
theorem submoduleInProof_6.F {a : MatrixMvPolynomialCondition n R} (h : ∀ i ∈ s, Q i (a i)) : submoduleInProof_6 H A Q s.length (F H s a) :=
  ⟨s.map fun i => (i, a i), by simp, by simpa using h, 1, one_mem _, by rw [List.map_map, mul_one]; rfl⟩
theorem logBoundEqProd (u : Fin l → Rˣ) (s : List (Fin n × R)) : logBound_4 H u * (s.map fun p => x H p.1 p.2).prod =
    ((s.map fun p => (p.1, (subMemSubmodule u (H.wt p.1)).1 * p.2)).map fun p => x H p.1 p.2).prod * logBound_4 H u := by
  induction s with
  | nil => simp
  | cons p s ih => simp only [List.map_cons, List.prod_cons]; rw [← mul_assoc, logBoundIdentity_5, mul_assoc, ih, mul_assoc]
theorem submoduleInProof_6.mul (k : ∀ i a, ∀ r ∈ A, Q i a → Q i (r * a)) (h : submoduleInProof_6 H A Q N g) (h' : submoduleInProof_6 H A Q N' g') : submoduleInProof_6 H A Q (N + N') (g * g') := by
  obtain ⟨s, a, b, t, c, rfl⟩ := h
  obtain ⟨s', a', b', t', c', rfl⟩ := h'
  obtain ⟨u, d, rfl⟩ := coeffIff.1 c
  refine ⟨s ++ s'.map fun p => (p.1, (subMemSubmodule u (H.wt p.1)).1 * p.2), by simpa using add_le_add a a', fun p q => ?_, _, mul_mem c c', ?_⟩
  · rcases List.mem_append.1 q with q | q
    · exact b p q
    · obtain ⟨p, r, rfl⟩ := List.mem_map.1 q
      exact k _ _ _ (sMembership_2 d _).1 (b' p r)
  · rw [List.map_append, List.prod_append, mul_assoc, ← mul_assoc (logBound_4 H u), logBoundEqProd, mul_assoc, mul_assoc]
variable (H A) in
def LatticeSubmoduleCondition (S : Set (Fin n)) (i : Fin n) (a : R) : Prop := H.wt i ≠ 0 ∧ i ∈ S ∧ a ∈ A
theorem matrixEqZero_15 {S} (i) (a : R) : ∀ r ∈ A, LatticeSubmoduleCondition H A S i a → LatticeSubmoduleCondition H A S i (r * a) := fun _ p q => ⟨q.1, q.2.1, mul_mem p q.2.2⟩
theorem submoduleInProof_6.G (h : submoduleInProof_6 H A (LatticeSubmoduleCondition H A {i | H.wt i ∈ Λ}) N g) : g ∈ G H Λ A := by
  obtain ⟨s, -, b, t, c, rfl⟩ := h
  refine mul_mem (list_prod_mem fun _ q => ?_) (gMembership c)
  obtain ⟨p, r, rfl⟩ := List.mem_map.1 q
  exact leSupRightMvPolynomialMem (b p r).1 (b p r).2.1 (b p r).2.2
theorem mvPolynomialEqRange (Ψ : Set (Fin l → ℤ)) : ∃ s : List (Fin n), s.Nodup ∧ s.length ≤ n ∧ ∀ i, i ∈ s ↔ H.wt i ∈ Ψ := by
  classical
  exact ⟨(Finset.univ.filter fun i => H.wt i ∈ Ψ).toList, Finset.nodup_toList _,
    (Finset.nodup_toList _).length_le_card.trans_eq (Fintype.card_fin n), by simp⟩
theorem existsTwoCenterInvariant (γ' : TwoFamGenSymData H A) (nd : s.Nodup) (hs : ∀ i, i ∈ s ↔ H.wt i ∈ mvPolynomialInProof_3 Λ ν 0) (h : g ∈ mvPolynomialInProof_6 H Λ A ν) :
    ∃ a : MatrixMvPolynomialCondition n R, (∀ i, a i ∈ A) ∧ (∀ i, i ∉ s → a i = 0) ∧ g = F H s a := by
  obtain ⟨g, h0, rfl⟩ := (subringIdentity_8 A γ'.two _).ge h
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ'.centerInvariant (addMemMvPolynomialMem Λ) nd hs ((mvPolynomialIffSubmodule γ').1 h0)
  refine ⟨fun i => a i, fun i => (a i).2, fun i b => congrArg Subtype.val (a1 i b), ?_⟩
  show A.subtype.mapMatrix (F H s a) = _
  rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => mapMatrixIdentity_3 _ γ'.two i _)
theorem submoduleInProof_6.mvPolynomialInProof_6 (γ' : TwoFamGenSymData H A) (h : g ∈ mvPolynomialInProof_6 H Λ A ν) (k : ∀ i, H.wt i ∈ mvPolynomialInProof_3 Λ ν 0 → ∀ a ∈ A, Q i a) : submoduleInProof_6 H A Q n g := by
  obtain ⟨s, nd, e, hs⟩ := mvPolynomialEqRange (H := H) (mvPolynomialInProof_3 Λ ν 0)
  obtain ⟨a, a1, -, rfl⟩ := existsTwoCenterInvariant γ' nd hs h
  exact (submoduleInProof_6.F fun i b => k i ((hs i).1 b) _ (a1 i)).mono e fun _ _ => id
theorem subringEqSubmodule_2 {ω : subalgebraEnd_2 l} (h : ω ∈ tailIdentity_2 H Λ) : ∃ N, ∀ (R : Type) [CommRing R] (A : Subring R), StdIsUnitSepKaData H A →
    ∃ (g : FlipCondition n R) (w : diagonalFMembershipDiagonal l), ProjectiveVarietiesCondition H w g ∧ (∀ v, w v = ω v) ∧ submoduleInProof_6 H A (LatticeSubmoduleCondition H A {i | H.wt i ∈ Λ}) N g := by
  unfold tailIdentity_2 at h
  induction h using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨i, j, m, ν, c, h, rfl⟩ := h
    refine ⟨3, fun R _ A γ => ?_⟩
    have hi : H.wt i ≠ 0 := valueNeZero_39 (by rw [c.two]; omega)
    obtain ⟨m', _, c', u⟩ := γ.arithmeticActionIdentity_3 i j hi c.topInProof
    obtain ⟨b, p, q⟩ := γ.existsTwo c (by rwa [c.mEqMul, ← c'.mEqMul])
    refine ⟨_, _, q, fun _ => rfl, [(i, 1), (j, b), (i, 1)], le_rfl, ?_, 1, one_mem _, by simp [mul_assoc]⟩
    have r : LatticeSubmoduleCondition H A {i | H.wt i ∈ Λ} i 1 := ⟨hi, h, one_mem _⟩
    have r' : LatticeSubmoduleCondition H A {i | H.wt i ∈ Λ} j b := ⟨valueNeZero_30 c.topInProof hi, topMemRangeBound_2 c.topInProof h, p⟩
    simp [r, r']
  | one => exact ⟨0, fun R _ A _ => ⟨1, _, reflInProof (one_mem (T H A)), fun _ => rfl, .tor (one_mem _)⟩⟩
  | mul _ _ _ _ a b =>
    obtain ⟨N, a⟩ := a
    obtain ⟨N', b⟩ := b
    refine ⟨N + N', fun R _ A γ => ?_⟩
    obtain ⟨g, w, a1, a2, a3⟩ := a R A γ
    obtain ⟨g', w', b1Impl, b2Impl, b3Impl⟩ := b R A γ
    exact ⟨_, _, a1.mul b1Impl, fun v => by rw [AddEquiv.trans_apply, a2, b2Impl]; rfl, a3.mul matrixEqZero_15 b3Impl⟩
variable (H) in
theorem uniformMordellCountSharpEqRoot : ∃ N, ∀ (Λ : LtImpl l) (R : Type) [CommRing R] [Nontrivial R] (A : Subring R), StdIsUnitSepKaData H A → ∀ g ∈ rangeFilter H Λ A,
    submoduleInProof_6 H A (LatticeSubmoduleCondition H A {i | H.wt i ∈ Λ}) N g := by
  let P : Set (Fin n) × (Fin n → Fin n) → ℕ → Prop := fun p N => ∀ (R : Type) [CommRing R] (A : Subring R), StdIsUnitSepKaData H A →
    ∃ (g : FlipCondition n R) (w : diagonalFMembershipDiagonal l), ProjectiveVarietiesCondition H w g ∧ (∀ j, H.wt (p.2 j) = w (H.wt j)) ∧ submoduleInProof_6 H A (LatticeSubmoduleCondition H A p.1) N g
  have : ∀ p, ∃ N, (∃ N, P p N) → P p N := fun p => (em (∃ N, P p N)).elim (fun ⟨N, h⟩ => ⟨N, fun _ => h⟩) fun h => ⟨0, fun z => (h z).elim⟩
  choose M hM using this
  obtain ⟨N, hN⟩ := Finite.exists_le M
  refine ⟨N, fun Λ R _ _ A γ' g ⟨a, w, b, ω, c, d⟩ => ?_⟩
  have γ := γ'.map A.subtype
  choose f hf using b.ex γ.toTwoFamGenSymData a
  obtain ⟨submoduleMatrix, h1⟩ := subringEqSubmodule_2 c
  obtain ⟨g0Impl, finsuppStrictBound, p, q, r⟩ := hM ({i | H.wt i ∈ Λ}, f) ⟨submoduleMatrix, fun R _ A γ => let ⟨g, w, p, q, r⟩ := h1 R A γ
    ⟨g, w, p, fun j => by rw [q, ← d]; exact (hf j).1, r⟩⟩ R A γ'
  obtain ⟨t, t1, rfl⟩ := γ.adjoinRootMaximalIdeal γ'.two a r.G (fun s t z => b s t (by rwa [← (hf t).1, q])) p
  exact (r.mul matrixEqZero_15 (.tor t1)).mono (hN _) fun _ _ => id
theorem mulEqPow_21 (ν) (ϖ : Rˣ) (s : List (Fin n)) (a : MatrixMvPolynomialCondition n R) :
    H.finrankEqSubmodule ν ϖ * F H s a = F H s (fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a i) * H.finrankEqSubmodule ν ϖ := by
  induction s with
  | nil => simp [F]
  | cons i s ih => simp only [F, List.map_cons, List.prod_cons] at ih ⊢; rw [← mul_assoc, mulEqPow_4, mul_assoc, ih, mul_assoc]
theorem aMembership_20 (γ : TwoFamGenSymData H R) (γ' : TwoFamGenSymData H A) (nd : s.Nodup) (hs : ∀ i, i ∈ s ↔ H.wt i ∈ mvPolynomialInProof_3 Λ ν 0) {a : MatrixMvPolynomialCondition n R} (h : ∀ i, i ∉ s → a i = 0)
    (e : ∀ i j, F H s a i j ∈ A) (i) : a i ∈ A := by
  have p := (γ.submonoidEqOne (addMemMvPolynomialMem Λ) (fun i => (hs i).1) a).1
  obtain ⟨b, b1Impl, b2Impl⟩ := existsTwoCenterInvariant γ' nd hs (gMemMvPolynomial_4 γ γ' ((mvPolynomialIffSubmodule γ).2 p) e)
  rw [(γ.centerInvariant (addMemMvPolynomialMem Λ) nd hs p).unique ⟨h, rfl⟩ b2Impl]
  exact b1Impl i

theorem factorialBoundHaveI (factorialBound : NumberFieldFinrankCondition_2) : ForAllDataValuationSubringCondition_4 := fun n l H σ => by
  obtain ⟨c, hc⟩ := existsIsLocalRingIsUnit factorialBound σ
  obtain ⟨N, hN⟩ := uniformMordellCountSharpEqRoot H
  refine ⟨c + N + 5 * n + 1, by omega, fun Λ K _ O ϖ hϖ ok ν k hk h => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.mvPolynomialIdentity
  have γ := (γ'.map O.toSubring.subtype).toTwoFamGenSymData
  have W : ∀ {Λ g}, g ∈ G H Λ O.toSubring → submoduleInProof_6 H O.toSubring (LatticeSubmoduleCondition H O.toSubring {i | H.wt i ∈ Λ}) (n + N + (n + 0 + n)) g := fun {Λ g} hg => by
    obtain ⟨u, a1, s, a2, v, a3, t, a4Impl, v', ackBound_2, rfl⟩ := γ'.rangeFilterEqMul_2 (b Λ) (baseElim σ) (baseElim σ) hg
    have p : ∀ {ν g}, g ∈ mvPolynomialInProof_6 H Λ O.toSubring ν → submoduleInProof_6 H O.toSubring (LatticeSubmoduleCondition H O.toSubring {i | H.wt i ∈ Λ}) n g := fun h =>
      .mvPolynomialInProof_6 γ'.toTwoFamGenSymData h fun i p a q => ⟨vNeZero p, p.1, q⟩
    exact ((p a1).mul matrixEqZero_15 (hN Λ K _ γ' s a2)).mul matrixEqZero_15 (((p a3).mul matrixEqZero_15 (.tor a4Impl)).mul matrixEqZero_15 (p ackBound_2))
  let Q : Fin n → K → Prop := fun i a => H.wt i ≠ 0 ∧ H.wt i ∈ Λ ∧ a ∈ O.toSubring ∧ (ϖ ^ (-(H.wt i ⬝ᵥ ν))).1 * a ∈ O.toSubring
  show submoduleInProof_6 H O.toSubring Q _ k
  by_cases z : ϖ⁻¹.1 ∈ O.toSubring
  · exact (W hk).mono (by omega) fun i a q => ⟨q.1, q.2.1, q.2.2,
      mul_mem (zpow_mem (show ϖ ∈ O.toSubring.toSubmonoid.units from ⟨hϖ, z⟩) _).1 q.2.2⟩
  have idealSpan_2 : ∀ i a, ∀ r ∈ O.toSubring, Q i a → Q i (r * a) := fun i a r p q =>
    ⟨q.1, q.2.1, mul_mem p q.2.2.1, by rw [mul_left_comm]; exact mul_mem p q.2.2.2⟩
  obtain ⟨u, a1, m, a2, u', a3, rfl⟩ := γ'.evalIffAeval (ν := -ν) (b Λ) hk fun s t f r r1 r2 => by
    have := mul_mem (aMembership_3 γ'.two h s t) r1
    rw [SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, mul_diagonal, diagonal_mul, mul_right_comm, mul_assoc _ _ r, r2, mul_one, ← Units.val_mul, ← _root_.zpow_add,
      iffSubmoduleIffIntermediateField hϖ z] at this
    rw [sub_dotProduct, dotProduct_neg (H.wt t)] at f
    omega
  have pi := powIdentity_13 (H := H) ν ϖ
  have zzImpl : ∀ v ∈ evalGt Λ (-ν), v ⬝ᵥ ν = 0 := fun v p => neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans (subalgebraIff.1 p).2)
  have lo : ∀ {i}, H.wt i ∈ mvPolynomialInProof_3 Λ (-ν) 0 → H.wt i ⬝ᵥ ν ≤ 0 := fun p => by have := p.2; rw [dotProduct_neg] at this; omega
  have h1 : unpairPair H Λ O.toSubring (m * (u' * H.finrankEqSubmodule ν ϖ)) (H.finrankEqSubmodule ν ϖ) :=
    ((submoduleZMod_26 hϖ a3 fun i _ p => ⟨p.1, lo p⟩).mul m).trans ⟨m, biSupMonoComapLe inf_le_left a2, mulIdentity_231 a2 zzImpl ϖ⟩
  obtain ⟨k3, k4, k5⟩ := ((h1.symm γ).mul (H.finrankEqSubmodule (-ν) ϖ * u)).trans (c := 1) ⟨_, h, by simp only [mul_assoc, one_mul]⟩
  obtain ⟨s, nd, e, hs⟩ := mvPolynomialEqRange (H := H) (mvPolynomialInProof_3 Λ (- -ν) 0)
  obtain ⟨a, p1, p2, rfl⟩ := existsTwoCenterInvariant γ'.toTwoFamGenSymData nd hs a1
  rw [mulEqPow_21, mul_assoc, mul_eq_one_comm.1 pi, mul_one, one_mul] at k5
  have p3Impl := aMembership_20 γ γ'.toTwoFamGenSymData nd hs (fun i q => by rw [p2 i q, mul_zero]) (k5 ▸ aMembership_3 γ'.two k4)
  refine ((((submoduleInProof_6.F fun i q => ⟨vNeZero ((hs i).1 q), ((hs i).1 q).1, p1 i, dotProduct_neg (H.wt i) ν ▸ p3Impl i⟩).mono e fun _ _ => id).mul idealSpan_2
    ((W a2).mono le_rfl fun i a q => ⟨q.1, (subalgebraIff.1 q.2.1).1, q.2.2, mul_mem (powMemA hϖ (by rw [zzImpl _ q.2.1]; omega)) q.2.2⟩)).mul idealSpan_2
    (.mvPolynomialInProof_6 γ'.toTwoFamGenSymData a3 fun i p a q => ⟨vNeZero p, p.1, q, mul_mem (powMemA hϖ (neg_nonneg.2 (lo p))) q⟩)).mono (by omega) fun _ _ => id

end PureShimura.ChevalleyGroups.Decompositions

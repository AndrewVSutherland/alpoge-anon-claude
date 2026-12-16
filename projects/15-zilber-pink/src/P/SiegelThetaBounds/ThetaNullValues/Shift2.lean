import P.SiegelThetaBounds.ThetaNullValues.ExistsCharZeroSubmodule

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.K
open Matrix Complex SiegelModularVarieties
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 mvPolynomialPolynomial_3 relIndexIdentity matrixInProof_49 CardSubalgebraCondition)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof HsImpl submoduleInProof_10 Bd PbImpl powBoundInProof)
open SiegelModularVarieties.GaloisOrbitLemmas.I (submoduleMemCard)
open MvPolynomial (aeval)
variable {g r M m : ℕ}

theorem submoduleEqCond {F : Type} [Field F] {I : submoduleSubmoduleZMod g r M m} {C X D : ℕ} {ξ : Fin m → F} {t : ExpCondition_3 g r M} (h : Is I C X ξ t)
    {Q : MvPolynomial (Fin m) ℤ} (sQ : submoduleInProof_10 Q X (2 ^ X)) (hD : 2 * (X * X) + 2 * X + 1 + Fintype.card (elimAddCases g r M) ≤ D)
    (b : Bool) : ∃ U, ExpConditionInlCondition U ∧ ∀ c ∈ U, ∃ f, submoduleInProof_10 f D (2 ^ D) ∧
      ξ (cond b I.u' I.u c) * aeval ξ f = cond t.isLeft 1 (ξ I.z * aeval ξ Q) ^ X := by
  classical
  have x := submoduleInProof_10.X (σ := Fin m)
  rcases t with ⟨U, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, -⟩ := h
    refine ⟨U, h1, fun c hc => ⟨_, ((x (cond b I.χ' I.χ)).mul (submoduleMemCard (U.erase c) (cond b I.u' I.u))).mono
      (by have := Finset.card_le_univ (U.erase c); omega) (by simpa using powBoundInProof D), ?_⟩⟩
    simp only [map_mul, map_prod, MvPolynomial.aeval_X]
    rw [mul_left_comm, Finset.mul_prod_erase U (fun c => ξ (cond b I.u' I.u c)) hc]
    cases b
    exacts [h2.trans (one_pow X).symm, h3.trans (one_pow X).symm]
  · obtain ⟨-, h2, h3, -, h5, -, h7, ⟨U, h8Impl, h9Impl⟩, -⟩ := h
    refine ⟨U, h8Impl, fun c hc => ?_⟩
    obtain ⟨e1, e2⟩ := h7 c (Finset.disjoint_left.1 h9Impl hc)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (h3 c)
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero h2.ne'
    have := h3 (none, c₁)
    refine ⟨_, (((((x (I.u c)).pow s).mul (x (I.ρ' c))).mul ((x I.z).pow k)).mul (sQ.pow X)).mono (by omega)
      (by simpa using ((Bd.evalEqSuccAbove X).pow (le_refl X)).le (b := D) (by omega)), ?_⟩
    have e3Impl : ξ (cond b I.u' I.u c) = ξ (I.u c) := by cases b; exacts [rfl, h5 c]
    simp only [map_mul, map_pow, MvPolynomial.aeval_X, e3Impl, Sum.isLeft_inr, cond_false, mul_pow]
    rw [hs, pow_succ] at e1
    have e4 : ξ I.z ^ X = ξ I.z ^ a c * ξ I.z ^ k := by rw [← pow_add, ← hk]
    rw [e4]
    linear_combination ξ (I.ρ' c) * ξ I.z ^ k * aeval ξ Q ^ X * e1 + ξ I.z ^ a c * ξ I.z ^ k * aeval ξ Q ^ X * e2

theorem inrLeMul_6 {L : ℕ} {a : LtImpl (g + r)} (h : submoduleInProof_39 L a) (j : Fin r) : |a (.inr (Fin.natAdd g j))| ≤ 4 * L := by
  obtain ⟨b, ⟨o, μ, h1, h2⟩, h3⟩ := h
  have : b (.inr (Fin.natAdd g j)) = μ ∨ b (.inr (Fin.natAdd g j)) = 0 := by
    have h := h2 j
    have : inlIdentity o j = 1 ∨ inlIdentity o j = 0 := by
      cases o with
      | none => exact .inr rfl
      | some p => exact ite_eq_or_eq _ _ _
    rcases this with e | e <;> rw [e] at h
    exacts [.inl (by exact_mod_cast h.trans (mul_one _)), .inr (by exact_mod_cast h.trans (mul_zero _))]
  rw [h3, abs_mul]
  rcases this with e | e <;> rw [e]
  · exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  · simp
theorem inrLeMul_2 {L : ℕ} {a : LtImpl (g + r)} (h : submoduleInProof_39 L a) : ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * r := by
  simpa [mul_comm] using Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => inrLeMul_6 h j
theorem submoduleInProof_486 {L : ℕ} {a : LtImpl (g + r)} (h : submoduleInProof_39 L a) (q : ℕ) : submoduleInProof_39 (q * L) ((q : ℤ) • a) := by
  obtain ⟨b, ⟨o, μ, h1, h2⟩, h3⟩ := h
  refine ⟨(q : ℤ) • b, ⟨o, q * μ, ?_, fun j => by simp [h2, mul_assoc]⟩, fun j => by simp [h3, mul_left_comm]⟩
  rw [abs_mul, Nat.abs_cast, Nat.cast_mul]; exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg q)

theorem shift {F : Type} [CommRing F] {h : ℤ} {ζ : ℤ → F} {u : LtImpl (g + r) → F} (S : PureEvenAevalIdentityOddData h ζ u) (d d' : ℤ)
    {a b : LtImpl (g + r)} (h1 : ∀ j, a (.inr (Fin.natAdd g j)) = b (.inr (Fin.natAdd g j)))
    (h2 : ∀ i, 2 * h * d' ∣ degreeOfEqMinpoly a i - degreeOfEqMinpoly b i) (h3 : ∀ j, d ∣ a (.inl (Fin.natAdd g j)) - b (.inl (Fin.natAdd g j))) :
    ∃ n n', u a = ζ (d * n + 2 * h * d' * n') * u b := by
  choose η hη using h2
  choose k hk using h3
  obtain ⟨n, hn⟩ := lowIdentity_3 S d k (b + (2 * h) • inrGtEqMatrix (d' • η))
  refine ⟨n, 2 * h * d' * mvPolynomialPolynomial_3 η + aevalIdentity_2 (inrGtEqMatrix η) b, Eq.trans (congrArg u ?_) (hn.trans ?_)⟩
  · refine aEqB_19 (fun i => ?_) (fun i => ?_) (fun i => ?_) fun i => by simp [low, h1]
    · simpa [degreeOfEqMinpoly, low, Pi.single_apply, castAddNeNatAdd_4, mul_assoc, sub_eq_iff_eq_add'] using hη (.inl i)
    · simpa [degreeOfEqMinpoly, low, mul_assoc, sub_eq_iff_eq_add'] using hη (.inr i)
    · simpa [low, Pi.single_apply, sub_eq_iff_eq_add'] using hk i
  · rw [S.mapsToIdentity, ← mul_assoc, ← S.pure.addLePow_4, hPowIdentity_8.powIdentity_23, mapSmulElim, hPowIdentity_8.aevalIdentityIdentity_9]
    congr 2; ring

abbrev valuationSubringTotalDegree (g r L : ℕ) := (idealMvPowerSeries_2 g → Fin (4 * L)) × (Fin r → Fin (8 * L + 1))
def aevalEqCoeff {L : ℕ} (d : valuationSubringTotalDegree g r L) : LtImpl (g + r) := up (fun j => (d.2 j : ℕ) - 4 * L) + inrGtEqMatrix fun i => ((d.1 i : ℕ) : ℤ)
theorem submoduleEqMul_5 {F : Type} [CommRing F] {L : ℕ} (hL : 0 < L) {ζ : ℤ → F} {u : LtImpl (g + r) → F} (S : PureEvenAevalIdentityOddData (2 * (L : ℤ)) ζ u)
    {a : LtImpl (g + r)} (h : submoduleInProof_39 L a) : ∃ (d : valuationSubringTotalDegree g r L) (k : ℤ), submoduleInProof_39 L (aevalEqCoeff d) ∧ u a = ζ k * u (aevalEqCoeff d) := by
  have h0 : (0 : ℤ) < 4 * L := by omega
  have : ∀ i, ∃ b : Fin (4 * L), 2 * (2 * (L : ℤ)) * 1 ∣ degreeOfEqMinpoly a i - (b : ℕ) := fun i => by
    have p := Int.emod_nonneg (degreeOfEqMinpoly a i) h0.ne'
    have q := Int.emod_lt_of_pos (degreeOfEqMinpoly a i) h0
    refine ⟨⟨(degreeOfEqMinpoly a i % (4 * L)).toNat, by omega⟩, degreeOfEqMinpoly a i / (4 * L), ?_⟩
    rw [Int.toNat_of_nonneg p]; linear_combination -Int.emod_add_mul_ediv (degreeOfEqMinpoly a i) (4 * L)
  choose b hb using this
  have : ∀ j, ∃ c : Fin (8 * L + 1), a (.inr (Fin.natAdd g j)) = (c : ℕ) - 4 * L := fun j => by
    have := abs_le.1 (inrLeMul_6 h j)
    exact ⟨⟨(a (.inr (Fin.natAdd g j)) + 4 * L).toNat, by omega⟩, by simp only; omega⟩
  choose c hc using this
  have e : ∀ j, a (.inr (Fin.natAdd g j)) = aevalEqCoeff (b, c) (.inr (Fin.natAdd g j)) := fun j => by simp [aevalEqCoeff, up, hc]
  obtain ⟨n, n', hn⟩ := shift S 1 1 e (fun i => by have := hb i; cases i <;> simpa [aevalEqCoeff, up, degreeOfEqMinpoly] using this) fun _ => one_dvd _
  exact ⟨(b, c), _, h.imp fun _ h => ⟨h.1, fun j => e j ▸ h.2 j⟩, hn⟩

abbrev matrixInProof_16 (g r M l : ℕ) := Fin (8 * M ^ 2) × (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r) → Fin (32 * l ^ 2))
open Classical in
def mapDomainEqDegree {l : ℕ} (c₀ : toLexInProof g M) (T : Pt (g + r)) (d : matrixInProof_16 g r M l) (a : LtImpl (g + r)) : ℂ := ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ d.1.1 *
  mulNotMemNonunits l c₀ T fun i => if ∃ j, i = .inr (Fin.natAdd g j) then a i else ((Matrix.of fun i j => ((d.2 (i, j)).1 : ℤ)) *ᵥ a) i
theorem existsElimPowBound (uniformPoints_3 : MvPolynomialCondition_4) (subIsSymm : MatrixCoreConditionCondition) {l : ℕ} (lv : Lw g M) (analyticAtInProof : 0 < l) {c₀ : toLexInProof g M} {T : Pt (g + r)}
    (h : T ∈ detEqUniv g r) (n0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) {σ : ℂ ≃+* ℂ} (z : σ (ThetaGaloisOrbits.mvPolynomialInProof_7 M) = ThetaGaloisOrbits.mvPolynomialInProof_7 M)
    (hr : ∀ c, σ (F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) T c) = F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) T c) :
    ∃ d : matrixInProof_16 g r M l, ∀ a, σ (mulNotMemNonunits l c₀ T a) = mapDomainEqDegree c₀ T d a := by
  classical
  have M0 := mPos lv
  have powBoundInProof_23 : 0 < 8 * M ^ 2 := by positivity
  have lieInProof_7 : 0 < 32 * l ^ 2 := by positivity
  obtain ⟨u, mk, k, hk⟩ := uniformPoints_3 g r M lv σ c₀ T h T h n0 z hr
  have z1Impl : ThetaGaloisOrbits.mvPolynomialInProof_7 M ^ (8 * M ^ 2) = 1 := by rw [ThetaGaloisOrbits.mvPolynomialInProof_7]; exact_mod_cast (OfAssociativeAlgebraOfAssociativeTheory.isPrimitiveRoot powBoundInProof_23).pow_eq_one
  replace hk := (hk l _ lieInProof_7 dvd_rfl).2
  have row := mk.row (32 * l ^ 2)
  generalize u _ = A at hk row
  have b0Impl : ∀ x : ℤ, 0 ≤ x % (32 * l ^ 2 : ℕ) := fun x => Int.emod_nonneg _ (by positivity)
  let d : idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r) → Fin (32 * l ^ 2) := fun p => ⟨(A p.1 p.2 % (32 * l ^ 2 : ℕ)).toNat,
    (Int.toNat_lt (b0Impl _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩
  refine ⟨(⟨_, Nat.mod_lt k powBoundInProof_23⟩, d), fun a => ?_⟩
  rw [hk, mapDomainEqDegree, ← pow_eq_pow_mod k z1Impl]
  have cg := OfAssociativeAlgebraOfAssociativeTheory.subDivisibility_4 (K := 32 * l ^ 2) (A := A) (B := Matrix.of fun i j => ((d (i, j)).1 : ℤ)) (fun i j => by
    rw [Matrix.sub_apply, of_apply, Int.toNat_of_nonneg (b0Impl _)]
    exact Int.dvd_self_sub_emod) a
  have e : 2 * (2 * (l : ℤ)) * (8 * l) = (32 * l ^ 2 : ℕ) := by push_cast; ring
  obtain ⟨n, n', hn⟩ := shift (matrixInProof_318 subIsSymm analyticAtInProof c₀ h n0) (32 * l ^ 2 : ℕ) (8 * l) (a := A *ᵥ a)
    (b := fun i => if ∃ j, i = .inr (Fin.natAdd g j) then a i else ((Matrix.of fun i j => ((d (i, j)).1 : ℤ)) *ᵥ a) i)
    (fun j => by rw [if_pos ⟨j, rfl⟩]; change A _ ⬝ᵥ a = _; rw [row, single_dotProduct, one_mul])
    (fun i => by
      rw [e, degreeOfEqMinpoly, degreeOfEqMinpoly, Function.comp_apply, Function.comp_apply, if_neg (by cases i <;> simp [castAddNeNatAdd_4])]; exact cg _)
    fun j => by rw [if_neg (by simp)]; exact cg _
  rw [hn, e, ← mul_add, hPowIdentity_8.mulEqPow_5 (matrixInProof_318 subIsSymm analyticAtInProof c₀ h n0).pure, matrixEqM analyticAtInProof, one_mul]

theorem submoduleZModCard (subIsSymm : MatrixCoreConditionCondition) (tr : FlipClosedCondition) (uniformPoints_3 : MvPolynomialCondition_4) (aut : F.SubfieldCountableCondition) : CharZeroIsAlgClosedCondition_28 := by
  intro g r M m n lv
  classical
  have M0 := mPos lv
  obtain ⟨E, hE⟩ := existsCharZeroSubmodule subIsSymm tr r
  let submoduleZMod_11 : ℕ → ℕ := fun X => (2 * (X * X) + 2 * X + 1 + Fintype.card (elimAddCases g r M) + g + X) * E
  let q := Fintype.card (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r))
  have toNNRealInProof_4 : PbImpl submoduleZMod_11 := ((((((((PbImpl.const 2).mul (PbImpl.idImpl.mul PbImpl.idImpl)).add ((PbImpl.const 2).mul PbImpl.idImpl)).add (PbImpl.const 1)).add
    (PbImpl.const _)).add (PbImpl.const g)).add PbImpl.idImpl).mul (PbImpl.const E))
  have b1Impl := (PbImpl.const 32).mul (PbImpl.idImpl.pow 2)
  have b2Impl := (PbImpl.const (8 * M ^ 2)).mul (b1Impl.pow q)
  obtain ⟨c, hc⟩ := (((((toNNRealInProof_4.add (PbImpl.const 1)).add (PbImpl.idImpl.mul toNNRealInProof_4)).add ((((PbImpl.const 2).mul PbImpl.idImpl).add (PbImpl.const 3)).mul
    toNNRealInProof_4)).add PbImpl.idImpl).add (PbImpl.idImpl.mul (b1Impl.mul (b2Impl.mul b2Impl)))).add ((PbImpl.const (m + 1)).add ((PbImpl.const 2).mul
      ((((PbImpl.const 4).mul PbImpl.idImpl).pow (g + g)).mul ((((PbImpl.const 8).mul PbImpl.idImpl).add (PbImpl.const 1)).pow r))))
  refine ⟨c, ?_⟩
  rintro L _ _ _ I c₀ C t S X Z T ξ ev N G l ⟨logLeSubmodule, finsuppAntidiagIffDegree, ⟨Q, sQ, eQImpl⟩, ty, -⟩ odd ⟨⟨s1, s2, n1, n2Impl, ez, euImpl⟩, ok⟩
  have c1 := hc X logLeSubmodule
  have c2 := hc (X + l) (by omega)
  beta_reduce at c1 c2
  have analyticAtInProof := odd.pos
  obtain ⟨rtImpl, sU⟩ := ok l odd
  let w : L := cond t.isLeft 1 (T 0)
  have finsuppStrictBound : w ≠ 0 ∧ HsImpl T w 1 1 := by
    simp only [w]; cases t.isLeft
    exacts [⟨finsuppAntidiagIffDegree.basis.1.ne_zero 0, HsImpl.existsArithmeticAbelianHeights 0⟩, ⟨one_ne_zero, HsImpl.ackMembership.mono zero_le_one le_rfl⟩]
  let U : Bool → LtImpl (g + r) → L := fun b => cond b (G.U' l) (G.U l)
  have constantCoeffEqAdd : ∀ b, cond b G.T' G.T ∈ detEqUniv g r ∧ OptimalSubvarieties.co M (cond b G.T' G.T) (none, c₀) ≠ 0 ∧
      (∀ c, G.j (ξ (cond b I.u' I.u c)) = F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, c₀) (cond b G.T' G.T) c) ∧
      ∀ a, G.j (U b a) = mulNotMemNonunits l c₀ (cond b G.T' G.T) a := fun b => by
    cases b
    exacts [⟨s1, n1, fun c => (euImpl c).1, fun a => (sU a).1⟩, ⟨s2, n2Impl, fun c => (euImpl c).2, fun a => (sU a).2⟩]
  have hU := fun b a (ha : submoduleInProof_39 l a) => hE g M m c₀ (Dvd.dvd.trans ⟨16, rfl⟩ lv.1) M0 _ (constantCoeffEqAdd b).1 (constantCoeffEqAdd b).2.1 _ L T ξ G.j
    _ w N X _ (submoduleZMod_11 X) (constantCoeffEqAdd b).2.2.1 finsuppAntidiagIffDegree.pos finsuppAntidiagIffDegree.le finsuppAntidiagIffDegree.hs finsuppStrictBound.1 finsuppStrictBound.2 (by omega)
    (by simpa only [← eQImpl] using submoduleEqCond ty sQ le_rfl b) le_rfl l a _ analyticAtInProof (inrLeMul_2 ha) ((constantCoeffEqAdd b).2.2.2 a)
  generalize submoduleZMod_11 X = Y at hU c1
  have subringInProof_80 : ∀ k, G.ζ l k ∈ subringInProof_15 T := fun k => IntegralClosureBounds.aMemO.2 fun O _ => by
    obtain ⟨O, rfl⟩ := hPowIdentity_8.comapEqW G.j O
    exact ValuationSubring.mem_comap.2 (rtImpl k ▸ matrixMemO_2 analyticAtInProof k O)
  have int : ∀ b a, submoduleInProof_39 l a → ∀ e, (t.isLeft ∨ X ^ c ≤ e) → (2 * N) ^ X ^ c * T 0 ^ e * U b a ∈ subringInProof_15 T := by
    intro b a ha e he
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show Y ≤ X ^ c by omega)
    obtain ⟨k', hk'⟩ : ∃ k', T 0 ^ e = w ^ Y * T 0 ^ k' := by
      simp only [w]
      cases h : t.isLeft
      · exact ⟨e - Y, by rw [cond_false, ← pow_add]; congr 1; simp [h] at he; omega⟩
      · exact ⟨e, by simp⟩
    have := mul_mem (hU b a ha).1 (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ N)) k) (pow_mem (IntegralClosureBounds.subringMembership_6 T 0) k'))
    convert this using 1
    rw [hk, hk']; ring
  have sub := fun l => IntermediateField.subset_adjoin (submoduleMatrix_5 T)
    (Set.range ξ ∪ Set.range (G.ζ l) ∪ G.U l '' {a | submoduleInProof_39 l a} ∪ G.U' l '' {a | submoduleInProof_39 l a})
  have toXInProof : ∀ E : IntermediateField (submoduleMatrix_5 T) L, w * ((2 * N) ^ Y * w ^ Y) ∈ E := fun E => by
    have : w ∈ E := by
      simp only [w]; cases t.isLeft
      exacts [E.algebraMap_mem ⟨_, IntegralClosureBounds.intermediateFieldSubsetAdjoinMem T 0⟩, one_mem E]
    exact mul_mem this (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ N)) Y) (pow_mem this Y))
  have inlInr_2 : (N : L) ≠ 0 := Nat.cast_ne_zero.2 finsuppAntidiagIffDegree.pos.ne'
  let x : (Fin m ⊕ Unit) ⊕ Bool × valuationSubringTotalDegree g r l → L := Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ l 1) fun p =>
    if submoduleInProof_39 l (aevalEqCoeff p.2) then w * ((2 * N) ^ Y * w ^ Y * U p.1 (aevalEqCoeff p.2)) else 0
  have eK : G.K l T ξ = IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range x) := by
    refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.2 ?_)
    · have hx : ∀ i, x i ∈ IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range x) := fun i =>
        IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
      generalize IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range x) = E at hx ⊢
      have d : ∀ k a : L, k ≠ 0 → k ∈ E → k * a ∈ E → a ∈ E := fun k a h0 hk h => by
        have := mul_mem (inv_mem hk) h
        rwa [inv_mul_cancel_left₀ h0] at this
      have a1 : ∀ k, G.ζ l k ∈ E := fun k => by
        rw [show G.ζ l k = G.ζ l 1 ^ k from G.j.injective (by rw [map_zpow₀, rtImpl, rtImpl, OfAssociativeAlgebraOfAssociativeTheory.matrixEqPow_4, OfAssociativeAlgebraOfAssociativeTheory.matrixEqPow_4, zpow_one])]
        exact zpow_mem (hx (.inl (.inr ()))) k
      have a2 : ∀ b a, submoduleInProof_39 l a → U b a ∈ E := fun b a ha => by
        obtain ⟨p, k, h1, h2⟩ := submoduleEqMul_5 analyticAtInProof (matrixInProof_318 subIsSymm analyticAtInProof c₀ (constantCoeffEqAdd b).1 (constantCoeffEqAdd b).2.1) ha
        rw [← rtImpl, ← (constantCoeffEqAdd b).2.2.2, ← (constantCoeffEqAdd b).2.2.2, ← map_mul] at h2
        have := hx (.inr (b, p))
        simp only [x, Sum.elim_inr, if_pos h1, ← mul_assoc w] at this
        rw [G.j.injective h2]
        exact mul_mem (a1 k) (d _ _ (mul_ne_zero (mul_ne_zero finsuppStrictBound.1 (pow_ne_zero _ (mul_ne_zero two_ne_zero inlInr_2)))
          (pow_ne_zero _ finsuppStrictBound.1)) (mul_assoc w _ _ ▸ toXInProof E) this)
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
      exacts [d N _ inlInr_2 (natCast_mem E N) (hx (.inl (.inl i))), a1 k, a2 false a ha, a2 true a ha]
    · rintro _ ⟨(i | i) | ⟨b, p⟩, rfl⟩
      · exact mul_mem (natCast_mem (G.K l T ξ) N) (sub l (.inl (.inl (.inl ⟨i, rfl⟩))))
      · exact sub l (.inl (.inl (.inr ⟨1, rfl⟩)))
      · simp only [x, Sum.elim_inr]
        split_ifs with h
        · rw [← mul_assoc]
          refine mul_mem (toXInProof (G.K l T ξ)) ?_
          cases b
          exacts [sub l (.inl (.inr ⟨_, h, rfl⟩)), sub l (.inr ⟨_, h, rfl⟩)]
        · exact zero_mem (G.K l T ξ)
  have al : Algebra.IsAlgebraic (submoduleMatrix_5 T) L := finsuppAntidiagIffDegree.basis.isAlgebraic_field
  have fd : FiniteDimensional (submoduleMatrix_5 T) (G.K l T ξ) :=
    eK ▸ IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  refine ⟨subringInProof_80, fun a ha e he => ⟨int false a ha e he, int true a ha e he⟩, fd, ?_, ?_, _, inferInstance, x, ?_, eK, ?_⟩
  · have lieInProof_7 : 0 < 32 * l ^ 2 := by positivity
    have : NeZero (32 * l ^ 2) := ⟨lieInProof_7.ne'⟩
    have pr := OfAssociativeAlgebraOfAssociativeTheory.isPrimitiveRoot lieInProof_7
    have toXInProof : Countable (submoduleMatrix_5 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
    have algebraMapInProof : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (submoduleMatrix_5 T) L).trans
      (max_le Cardinal.mk_le_aleph0      le_rfl))
    let E := IntermediateField.adjoin    (submoduleMatrix_5 T) (Set.range ξ)
    let K := IntermediateField.adjoin    E (Set.range (G.ζ l) ∪ G.U l '' {a | submoduleInProof_39 l a} ∪ G.U' l '' {a | submoduleInProof_39 l a})
    have e : G.K l T ξ = K.restrictScalars (submoduleMatrix_5 T) := by
      rw [IntermediateField.adjoin_adjoin_left, subgroupInProof_3.K, ← Set.union_assoc, ← Set.union_assoc]
    rw [e] at fd ⊢
    have hFiniteDimensionalIdentity_3 : FiniteDimensional (submoduleMatrix_5 T) K := fd
    have addSubmonoidInProof_2 : FiniteDimensional E K := Module.Finite.right (submoduleMatrix_5 T) E K
    have rk := OfAssociativeAlgebraOfAssociativeTheory.rankLeAdjoin (D := Fin (32 * l ^ 2) × matrixInProof_16 g r M l × matrixInProof_16 g r M l) K (fun ι d =>
        (∀ k h, G.j (ι ⟨G.ζ l k, h⟩)     = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
        (∀ a h, G.j (ι ⟨G.U l a, h⟩)     = mapDomainEqDegree c₀ G.T d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' l a, h⟩) = mapDomainEqDegree c₀ G.T' d.2.2 a)
      (fun ι => by
        obtain ⟨s, hs⟩ := OfAssociativeAlgebraOfAssociativeTheory.existsAutFieldRange aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
        replace hs : ∀ x h, G.j (ι ⟨x,   h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
        have fx : ∀ i, s (G.j (ξ i))     = G.j (ξ i) := fun i => by
          have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
          exact (hs _ (K.algebraMap_mem  ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
        obtain ⟨d, hd⟩ := existsElimPowBound uniformPoints_3 subIsSymm lv analyticAtInProof s1 n1 (σ := s) (ez ▸ fx _) fun c => (euImpl c).1 ▸ fx _
        obtain ⟨d', hd'⟩ := existsElimPowBound      uniformPoints_3 subIsSymm lv analyticAtInProof s2 n2Impl (σ := s) (ez ▸ fx _) fun c => (euImpl c).2 ▸ fx _
        obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
          rw [← map_pow, pr.pow_eq_one,  map_one])
        exact ⟨(⟨i, hi⟩, d, d'), fun     k h => by rw [hs, rtImpl, OfAssociativeAlgebraOfAssociativeTheory.matrixEqPow_4, map_zpow₀, e],
          fun a h => by rw [hs, (sU      a).1, hd], fun a h => by rw [hs, (sU a).2, hd']⟩)
      fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
        rintro _ ((⟨k, rfl⟩ | ⟨a, _,     rfl⟩) | ⟨a, _, rfl⟩)
        exacts [G.j.injective ((h.1      _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
          G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
    refine (Module.finrank_mul_finrank   (submoduleMatrix_5 T) E K).ge.trans (le_trans ?_ (((Nat.le_add_left _ _).trans
      (Nat.le_add_right _ _)).trans      c2))
    have b1Impl : 32 * l ^ 2 ≤ 32 * (X + l) ^ 2 := by gcongr; omega
    have b2Impl : Fintype.card (matrixInProof_16 g r M l) ≤ 8 * M ^ 2 * (32 * (X + l) ^ 2) ^ q := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b1Impl _)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
    exact Nat.mul_le_mul (finsuppAntidiagIffDegree.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul b1Impl (Nat.mul_le_mul b2Impl b2Impl)))
  · intro l' hl'
    obtain ⟨valuePosCastPosEq, hOddOfDvdNat⟩ := ok l' (odd.of_dvd_nat hl')
    obtain ⟨p, rfl⟩ := exists_eq_mul_left_of_dvd hl'
    have p0 : 0 < p := Nat.pos_of_mul_pos_right analyticAtInProof
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
    · exact sub _ (.inl (.inl (.inl ⟨i, rfl⟩)))
    · refine sub _ (.inl (.inl (.inr ⟨p ^ 2 * k, G.j.injective ?_⟩)))
      have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p0.ne'
      rw [rtImpl, valuePosCastPosEq, matrixInProof_49, matrixInProof_49]; congr 1; push_cast; field_simp
    · exact sub _ (.inl (.inr ⟨_, submoduleInProof_486 ha p, G.j.injective (by rw [(sU _).1, (hOddOfDvdNat _).1, mulIdentity_173 p0])⟩))
    · exact sub _ (.inr ⟨_, submoduleInProof_486 ha p, G.j.injective (by rw [(sU _).2, (hOddOfDvdNat _).2, mulIdentity_173 p0])⟩)
  · refine le_trans ?_ ((Nat.le_add_left _ _).trans c2)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unit]
    gcongr <;> omega
  · rintro ((i | i) | ⟨b, p⟩)
    · exact (finsuppAntidiagIffDegree.hs i).mono (by omega) ((Bd.evalEqSuccAbove X).le (by omega))
    · refine HsImpl.mono (D := 0) (B := 1) ⟨subringInProof_80 1, fun φ ρ _ _ => ?_⟩ (Nat.zero_le _) (powBoundInProof _)
      rw [pow_zero, mul_one]
      refine (norm_eq_one_of_pow_eq_one (n := 32 * l ^ 2) ?_ (by positivity)).le
      change val φ (G.ζ l 1) ^ _ = 1
      rw [← IntegralClosureBounds.valuationEqUnder φ (IntegralClosureBounds.aMembership_6 (subringInProof_80 1)), show G.ζ l 1 ^ (32 * l ^ 2) = 1 from G.j.injective (by
        rw [map_pow, rtImpl, matrixEqM analyticAtInProof, map_one]), IntegralClosureBounds.valuationEqOne]
    · simp only [x, Sum.elim_inr]
      split_ifs with h
      · exact (hU b _ h).2.mono (by omega) ((Bd.evalEqSuccAbove _).le (by omega))
      · exact HsImpl.aevalIff (by positivity)

end OptimalSubvarieties.ThetaGaloisOrbits.K

import P.PureShimuraBounds.AlgebraicPointConditions.HImageDisjoint
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord
import P.SiegelModularVarieties.UniformOptimalBounds.AMemAlgebraicClosure
import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.U.CountableToSetAckSuccRightLeAckTheory
open PureShimura MvPolynomial
open SiegelOptimalBounds (SubfieldWittVectorCondition Le subgroupRingAut)
open SiegelModularVarieties.F (isHomogeneousIdentity mvPolynomialIsHomogeneous_3 detLog)
variable {Y Y' κ : Type} {j : ℕ}

section
variable {𝒳 V : Set Y} {θ : Y → κ → ℂ} {𝓕 : Set (Y → ℂ)}
theorem computableGtSub (h : SiegelModularVarieties.F.ClosedImpl 𝒳 𝓕 V) : V ⊆ 𝒳 := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ a => a.1
theorem valuationEqOne_6 {τ : Fin j → Y} (h : ∀ i, τ i ∈ V) (i : Fin j) {x : Y} (hx : x ∈ V) (l : Fin j) : Function.update τ i x l ∈ V := by
  rw [Function.update_apply]
  split_ifs
  exacts [hx, h l]
variable (θ)
def finrankEqSubmodule (τ : Fin j → Y) (c : Fin j → κ) : ℂ := ∏ i, θ (τ i) (c i)
def subgroupInProof_19 (V : Set Y) (P : MvPolynomial (Fin j → κ) ℂ) : Prop := ∃ τ : Fin j → Y, (∀ i, τ i ∈ V) ∧ eval (finrankEqSubmodule θ τ) P ≠ 0
theorem isHomogeneousEqEval_3 {P : MvPolynomial (Fin j → κ) ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (τ : Fin j → Y) (i : Fin j) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous k ∧ ∀ x, eval (θ x) Q = eval (finrankEqSubmodule θ (Function.update τ i x)) P := by
  refine ⟨aeval (fun c => C (∏ l ∈ Finset.univ.erase i, θ (τ l) (c l)) * X (c i)) P, by
    simpa only [one_mul] using hP.aeval _ fun c => isHomogeneous_C_mul_X _ _, fun x => ?_⟩
  refine (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (eval · P) (funext fun c => ?_))
  change eval (θ x) _ = _
  rw [finrankEqSubmodule, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self, map_mul, eval_C, eval_X]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])
variable {θ}
theorem isHomogeneousEqZero {Θ : MvPolynomial (Fin j → κ) ℂ} {k : ℕ} (hΘ : Θ.IsHomogeneous k) (nz : subgroupInProof_19 θ V Θ) {S : Set Y} (s : S ⊆ V)
    (z : ∀ τ : Fin j → Y, (∀ i, τ i ∈ S) → eval (finrankEqSubmodule θ τ) Θ = 0) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous k ∧ (∃ y ∈ V, eval (θ y) Q ≠ 0) ∧ ∀ y ∈ S, eval (θ y) Q = 0 := by
  by_contra hn
  have key : ∀ t : Finset (Fin j), ∃ a : Fin j → Y, (∀ i, a i ∈ V) ∧ eval (finrankEqSubmodule θ a) Θ ≠ 0 ∧ ∀ i ∈ t, a i ∈ S := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact nz.imp fun a h => ⟨h.1, h.2, by simp⟩
    | insert i t _ ih =>
      obtain ⟨a, a1, a2, e⟩ := ih
      obtain ⟨Q, q1Impl, q2Impl⟩ := isHomogeneousEqEval_3 θ hΘ a i
      by_contra hc
      refine hn ⟨Q, q1Impl, ⟨a i, a1 i, by rwa [q2Impl, Function.update_eq_self]⟩, fun x hx => by_contra fun x0 =>
        hc ⟨_, valuationEqOne_6 a1 i (s hx), q2Impl x ▸ x0, fun l hl => ?_⟩⟩
      rw [Function.update_apply]
      split_ifs with h
      exacts [hx, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, -, a2, e⟩ := key Finset.univ
  exact a2 (z a fun i => e i (Finset.mem_univ i))
theorem existsSSupMemDim (n1 : SiegelModularVarieties.F.submoduleMatrix) (no : SiegelModularVarieties.F.EmptyClosedUnionDimData 𝒳 𝓕) (subMembershipSubalgebra : Set Y → Prop) {W₀ : Set Y} (h : SiegelModularVarieties.F.Subvariety 𝒳 𝓕 W₀) (s : W₀ ⊆ V) :
    ∃ W, W₀ ⊆ W ∧ SiegelModularVarieties.F.Optimal 𝒳 𝓕 subMembershipSubalgebra V W ∧ SiegelModularVarieties.F.defect 𝒳 𝓕 subMembershipSubalgebra W ≤ SiegelModularVarieties.F.defect 𝒳 𝓕 subMembershipSubalgebra W₀ := by
  have valuationLePow : BddAbove (SiegelModularVarieties.F.dim 𝒳 𝓕 '' {W | SiegelModularVarieties.F.Subvariety 𝒳 𝓕 W ∧ W₀ ⊆ W ∧ W ⊆ V ∧ SiegelModularVarieties.F.defect 𝒳 𝓕 subMembershipSubalgebra W ≤ SiegelModularVarieties.F.defect 𝒳 𝓕 subMembershipSubalgebra W₀}) :=
    ⟨SiegelModularVarieties.F.dim 𝒳 𝓕 V, by rintro _ ⟨W, u, rfl⟩; exact (n1 Y 𝒳 𝓕 no).2.2.2.1 _ _ u.2.2.1⟩
  obtain ⟨W, ⟨w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20⟩, e⟩ := Nat.sSup_mem (by exact ⟨_, W₀, ⟨h, subset_rfl, s, le_rfl⟩, rfl⟩) valuationLePow
  refine ⟨W, w2Impl, ⟨w1Impl, submoduleExpSym, fun W' u v w => lt_of_le_of_lt submoduleInProof_20 (not_le.1 fun z => ?_)⟩, submoduleInProof_20⟩
  exact absurd (((n1 Y 𝒳 𝓕 no).2.2.2.2 W w1Impl).2 W' u v) (not_lt.2 ((le_csSup valuationLePow ⟨W', ⟨u, w2Impl.trans v.le, w, z⟩, rfl⟩).trans e.ge))
variable (hV : SiegelModularVarieties.F.Subvariety 𝒳 (isHomogeneousIdentity θ) V)
include hV
theorem both {P Q : MvPolynomial κ ℂ} {k l : ℕ} (hP : P.IsHomogeneous k) (hQ : Q.IsHomogeneous l) {a b : Y} (ha : a ∈ V) (hb : b ∈ V)
    (pa : eval (θ a) P ≠ 0) (rNeEval : eval (θ b) Q ≠ 0) : ∃ x ∈ V, eval (θ x) P ≠ 0 ∧ eval (θ x) Q ≠ 0 := by
  have cl : ∀ {P : MvPolynomial κ ℂ} {k : ℕ}, P.IsHomogeneous k → SiegelModularVarieties.F.ClosedImpl 𝒳 (isHomogeneousIdentity θ) {τ ∈ 𝒳 | eval (θ τ) P = 0} := fun {P k} h =>
    ⟨{fun τ => eval (θ τ) P}, Set.singleton_subset_iff.2 ⟨k, P, h, fun _ => trivial, rfl⟩, by simp⟩
  by_contra hn
  rcases hV.2.2 _ _ (cl hP) (cl hQ) (fun x hx => by
    by_cases e : eval (θ x) P = 0
    · exact Or.inl ⟨computableGtSub hV.1 hx, e⟩
    · exact Or.inr ⟨computableGtSub hV.1 hx, by_contra fun e' => hn ⟨x, hx, e, e'⟩⟩) with h | h
  exacts [pa (h ha).2, rNeEval (h hb).2]
theorem subgroupInProof_114 {P Q : MvPolynomial (Fin j → κ) ℂ} {k l : ℕ} (hP : P.IsHomogeneous k) (hQ : Q.IsHomogeneous l) (p : subgroupInProof_19 θ V P)
    (q : subgroupInProof_19 θ V Q) : subgroupInProof_19 θ V (P * Q) := by
  have key : ∀ s : Finset (Fin j), ∃ a b : Fin j → Y, (∀ i, a i ∈ V) ∧ (∀ i, b i ∈ V) ∧
      eval (finrankEqSubmodule θ a) P ≠ 0 ∧ eval (finrankEqSubmodule θ b) Q ≠ 0 ∧ ∀ i ∈ s, a i = b i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a, a1, a2⟩ := p
      obtain ⟨b, b1Impl, b2Impl⟩ := q
      exact ⟨a, b, a1, b1Impl, a2, b2Impl, by simp⟩
    | insert i s _ ih =>
      obtain ⟨a, b, a1, b1Impl, a2, b2Impl, e⟩ := ih
      obtain ⟨P', p1, p2⟩ := isHomogeneousEqEval_3 θ hP a i
      obtain ⟨Q', q1Impl, q2Impl⟩ := isHomogeneousEqEval_3 θ hQ b i
      obtain ⟨x, hx, x1, x2Impl⟩ := both hV p1 q1Impl (a1 i) (b1Impl i) (by rwa [p2, Function.update_eq_self]) (by rwa [q2Impl, Function.update_eq_self])
      refine ⟨_, _, valuationEqOne_6 a1 i hx, valuationEqOne_6 b1Impl i hx, p2 x ▸ x1, q2Impl x ▸ x2Impl, fun l hl => ?_⟩
      simp only [Function.update_apply]
      split_ifs with h
      exacts [rfl, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, b, a1, -, a2, b2Impl, e⟩ := key Finset.univ
  obtain rfl : a = b := funext fun i => e i (Finset.mem_univ i)
  exact ⟨a, a1, by rw [map_mul]; exact mul_ne_zero a2 b2Impl⟩
theorem cIdentity_15 (η : Y' → (Fin j → κ) → ℂ) (d : ℕ) (t : Finset (Set Y'))
    (h : ∀ W ∈ t, ∃ P, SubfieldWittVectorCondition Set.univ d P ∧ subgroupInProof_19 θ V P ∧ ∀ T ∈ W, eval (η T) P = 0) : ∃ (Θ : MvPolynomial (Fin j → κ) ℂ) (k : ℕ),
      k ≤ t.card * d ∧ Θ.IsHomogeneous k ∧ subgroupInProof_19 θ V Θ ∧ ∀ W ∈ t, ∀ T ∈ W, eval (η T) Θ = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hV.2.1
    exact ⟨1, 0, Nat.zero_le _, isHomogeneous_one _ _, ⟨fun _ => x, fun _ => hx, by simp⟩, by simp⟩
  | insert W t hW ih =>
    obtain ⟨Θ, k, a1, a2, a3, a4Impl⟩ := ih fun W' m => h W' (Finset.mem_insert_of_mem m)
    obtain ⟨P, ⟨⟨l, b1Impl, b2Impl⟩, -⟩, b3Impl, b4Impl⟩ := h W (Finset.mem_insert_self _ _)
    refine ⟨Θ * P, k + l, by rw [Finset.card_insert_of_notMem hW, add_mul, one_mul]; omega, a2.mul b2Impl,
      subgroupInProof_114 hV a2 b2Impl a3 b3Impl, fun W' m T hT => ?_⟩
    rw [map_mul]
    rcases Finset.mem_insert.1 m with rfl | m
    · rw [b4Impl T hT, mul_zero]
    · rw [a4Impl W' m T hT, zero_mul]
end

theorem ackBound_15 (k x : ℕ) : SiegelOptimalBounds.iteratedTower k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, SiegelOptimalBounds.addEqPow, pow_add]
    have h1 : 2 ^ SiegelOptimalBounds.iteratedTower k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ SiegelOptimalBounds.iteratedTower k x = z at h1 ⊢
    omega
theorem rBound_3 {k R a : ℕ} (B : ContainsSpecialLinearImpl R) (h : Le k R a) (u : k ≤ R) : a ≤ A 1 R :=
  ((h B).trans (ackBound_15 k R)).trans (((ack_mono_right 4 (((show R + k ≤ 2 * R + 3 by omega).trans (ack_two R).ge).trans
    (ack_mono_left R (show 2 ≤ 4 + 1 by norm_num)))).trans (ack_succ_succ 4 R).ge).trans (ack_succ_right_le_ack_succ_left (4 + 1) R))

structure submoduleAddSubmonoid (D : Dt) (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) : Prop where
  mono : ∀ W W', W ⊆ W' → zilberPinkConjectureEqToL D θ W ≤ zilberPinkConjectureEqToL D θ W'
  al : ∀ U y, D.SubSubmoduleCondition U y → SiegelModularVarieties.F.ClosedImpl D.X (isHomogeneousIdentity θ) (fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule U y)) ∧ zilberPinkConjectureEqToL D θ (fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule U y)) = D.minpolyIdentity U y
  sp : ∀ S, D.subMembershipSubalgebra S ↔ ∃ U y, D.IntegralIdentityLogCondition U y ∧ S = fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule U y)
  le : ∀ p ∈ D.X, IsLeast {S | D.subMembershipSubalgebra S ∧ p ∈ S} (D.lieMvPolynomial p)
variable {D : Dt} {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {p q : MatrixMvPolynomialCondition D.n ℝ} {W : Set (MatrixMvPolynomialCondition D.n ℝ)} {U : CoeffConstantZeroCondition D.n}
theorem aMemSpectrum (f : subgroupRingAut) (bs : SubringBaseCondition) (evalGt : CharZeroFamCondition_2) (alg : PureShimura.CharZeroFamCondition) (t0 : PureShimura.F.LieArithmeticActionCondition) [Fintype κ] {𝒯} (finsuppAntidiagIffDegree : SiegelModularVarieties.F.ModelInProof D.X θ 𝒯)
    (h : ∀ W, AdelicGaloisAction.submoduleResidueField D 3 W ↔ SiegelModularVarieties.F.ClosedImpl D.X (isHomogeneousIdentity θ) W) : submoduleAddSubmonoid D θ := by
  obtain ⟨r, θ', finiteSet, b⟩ := bs D 3 three_pos dvd_rfl
  have e : SiegelModularVarieties.F.ClosedImpl D.X (isHomogeneousIdentity θ) = SiegelModularVarieties.F.ClosedImpl D.X (isHomogeneousIdentity θ') := funext fun W =>
    propext ((h W).symm.trans (evalGt D 3 _ θ' finiteSet three_pos dvd_rfl b W).symm)
  have d : ∀ W, SiegelModularVarieties.F.dim D.X (isHomogeneousIdentity θ) W = SiegelModularVarieties.F.dim D.X (isHomogeneousIdentity θ') W := fun W => by simp only [SiegelModularVarieties.F.dim, SiegelModularVarieties.F.chains, SiegelModularVarieties.F.Subvariety, e]
  obtain ⟨t1, t2⟩ := t0 D 3 _ θ' finiteSet three_pos dvd_rfl b rfl
  exact ⟨(f.submoduleMatrix_13 _ _ _ (f.coeffX_2 _ _ _ _ _ finsuppAntidiagIffDegree).1).2.2.2.1, fun U y n => let ⟨u, v⟩ := alg D 3 _ θ' finiteSet three_pos dvd_rfl b U y n
    ⟨(congrFun e _).mpr u.1, (d _).trans v⟩, t1, fun p m => (t2 p m).1⟩
theorem top (h : p ∈ D.X) : D.IntegralIdentityLogCondition ⊤ p ∧ D.X ⊆ fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule ⊤ p) :=
  ⟨⟨h, fun _ _ _ _ => trivial, L.yMemSubmodule⟩, fun _ m => TorCondition.xInclusion _ _ ⟨m, L.yMemSubmodule⟩⟩
variable (s : submoduleAddSubmonoid D θ)
include s
theorem submoduleAddSubmonoid.derivationInProof_11 (h : p ∈ D.X) : zilberPinkConjectureEqToL D θ (D.lieMvPolynomial p) = D.sd p := (s.al _ p (L.submoduleSpanInduction (L.subDep_2 h))).2
theorem submoduleAddSubmonoid.low (h : p ∈ W) (w : W ⊆ D.X) : (D.sd p : ℤ) - zilberPinkConjectureEqToL D θ W ≤ differentiableOnGtEval D θ W := by
  obtain ⟨S, s1, s2, s3Impl⟩ := Nat.sInf_mem (s := {n | ∃ S, D.subMembershipSubalgebra S ∧ W ⊆ S ∧ SiegelModularVarieties.F.dim D.X (isHomogeneousIdentity θ) S = n})
    ⟨_, _, (s.sp _).2 ⟨_, _, (top (w h)).1, rfl⟩, w.trans (top (w h)).2, rfl⟩
  exact sub_le_sub_right (Nat.cast_le.2 (((s.derivationInProof_11 (w h)).ge.trans (s.mono _ _ ((s.le p (w h)).2 ⟨s1, s2 h⟩))).trans s3Impl.le)) _
theorem submoduleAddSubmonoid.up (a : D.IntegralIdentityLogCondition U p) (w : W ⊆ fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule U p)) : differentiableOnGtEval D θ W ≤ D.minpolyIdentity U p - zilberPinkConjectureEqToL D θ W :=
  sub_le_sub_right (Nat.cast_le.2 (Nat.sInf_le (s := {n | ∃ S, D.subMembershipSubalgebra S ∧ W ⊆ S ∧ SiegelModularVarieties.F.dim D.X (isHomogeneousIdentity θ) S = n})
    ⟨_, (s.sp _).2 ⟨_, _, a, rfl⟩, w, (s.al _ _ (L.submoduleSpanInduction a)).2⟩)) _
theorem submoduleAddSubmonoid.dimBound_3 (h : p ∈ D.X) (h' : q ∈ D.X) (o : p ∈ fixedFieldMemIcc (D.subMembership 3) {q}) : D.sd p ≤ D.sd q :=
  let ⟨γ, u, _, v, w⟩ := o
  ((s.derivationInProof_11 h).ge.trans (s.mono _ _ ((s.le p h).2 ⟨(s.le q h').1.1, γ, u, q, TorCondition.yMemSubmoduleSubmodule h', w.trans (congrArg _ v)⟩))).trans (s.derivationInProof_11 h').le
theorem submoduleAddSubmonoid.detIdentity_2 [Fintype κ] (k3 : SiegelModularVarieties.F.subgroupInProof_7) (c : SiegelModularVarieties.F.ClosedImpl D.X (isHomogeneousIdentity θ) W) : ∃ t : Set ℂ, t.Countable ∧ ∀ K : Subfield ℂ, t ⊆ K →
    ∀ S ∈ insert W {S | D.subMembershipSubalgebra S}, ∀ p ∈ S, detLog D.X θ K p ⊆ S := by
  have : Countable (CoeffConstantZeroCondition D.n) := Function.Surjective.countable (f := fun t : Finset (MatrixMvPolynomialCondition D.n ℚ) => Submodule.span ℚ (t : Set (MatrixMvPolynomialCondition D.n ℚ)))
    fun U => IsNoetherian.noetherian U
  choose! t ht using fun S (m : S ∈ insert W {S | D.subMembershipSubalgebra S}) => (((k3 _ κ D.X θ).1 S) (m.elim (fun e => e ▸ c) fun m =>
    let ⟨_, _, a, e⟩ := (s.sp S).1 m; e ▸ (s.al _ _ (L.submoduleSpanInduction a)).1)).1
  refine ⟨⋃ S ∈ insert W {S | D.subMembershipSubalgebra S}, ↑(t S), Set.Countable.biUnion (Set.Countable.insert _ (Set.Countable.mono (s₁ := {S | D.subMembershipSubalgebra S})
    (fun S m => m.imp fun _ e => e.2.2.symm) (Set.countable_range fun U => fixedFieldMemIcc (D.subMembership 3) (existsSurjectiveMapRingHom D.L D.y₀ U)))) fun S _ => (t S).countable_toSet,
    fun K h S m p u x w => ?_⟩
  obtain ⟨T, t1, t2⟩ := ht S m
  refine t2.ge ⟨w.1, fun f v => w.2 f ?_ ((t2.le u).2 f v)⟩
  obtain ⟨k, P, a, b, e⟩ := t1 v
  exact ⟨k, P, a, fun n => Subfield.closure_le.2 ((Set.subset_biUnion_of_mem (u := fun S => (t S : Set ℂ)) m).trans h) (b n), e⟩
omit s

theorem lowGen (f : subgroupRingAut) (bs : SubringBaseCondition) (evalGt : CharZeroFamCondition_2) (alg : PureShimura.CharZeroFamCondition) (t0 : PureShimura.F.LieArithmeticActionCondition) (dimInProof_3 : PureShimura.F.LieSubmoduleSubmoduleCondition) (dimInProof_5 : PureShimura.F.LieSubmoduleSubmoduleCondition_3) (modelIffSubMembership : ModelAlgebraicNumbersCondition) (up : LieFinrankCondition)
    (low : SubringSubCondition_3) (gen : SubfieldSubringCondition) : hImageDisjoint := fun D E j e C valuationLtOne_3 μ R V Z hR hM hj hV hZImpl hZInclusion_2 derivationInProof_3 ⟨oneMemPow, powBoundInProof, oneBound⟩ => by
  classical
  obtain ⟨⟨𝒯, finsuppAntidiagIffDegree⟩, dq, cl, rangeLeStar⟩ := modelIffSubMembership D E j e C valuationLtOne_3
  have b := (C.base 3 three_pos dvd_rfl).1
  have sD := aMemSpectrum f bs evalGt alg t0 b.model fun W => (evalGt D 3 _ _ _ three_pos dvd_rfl b W).symm
  have toNNRealInProof := aMemSpectrum f bs evalGt alg t0 finsuppAntidiagIffDegree cl
  replace up := up D E j e C valuationLtOne_3
  replace low := low D E j e C valuationLtOne_3
  replace gen := gen D E j e C valuationLtOne_3
  have e0 : ∀ p, mvPolynomialPolynomial_3 e (C.θ 3) (fromBlocksIdentity e p) = finrankEqSubmodule (C.θ 3) p := fun p => funext fun c => by simp only [mvPolynomialPolynomial_3, fromBlocksIdentity, finrankEqSubmodule, Equiv.symm_apply_apply]
  have c0 : Fintype.card (Fin j → Fin (C.r 3)) ≤ R := by simpa using hM
  have mvPolynomialBound_3 := fun p => (valuationLtOne_3.2.1 p).2
  beta_reduce at gen
  generalize mvPolynomialPolynomial_3 e (C.θ 3) = η at *
  obtain ⟨t, t1, t2⟩ := toNNRealInProof.detIdentity_2 f.subgroupInProof_21 hZImpl
  obtain ⟨K, K1, K2, subgroupInProof_7⟩ : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K ∧ t ⊆ K := by
    have : Countable (Subfield.closure t) := Cardinal.mk_le_aleph0_iff.1
      ((Subfield.cardinalMk_closure_le_max _).trans (max_le t1.le_aleph0 le_rfl))
    exact ⟨_, SiegelOptimalBounds.subalgebraInProof_13.countableAlgebraicClosure (Subfield.closure t), SiegelOptimalBounds.subalgebraInProof_13.isAlgClosedAlgebraicClosure _, fun x m =>
      IntermediateField.algebraMap_mem _ (⟨x, Subfield.subset_closure m⟩ : Subfield.closure t)⟩
  have submoduleSubfield_3 := fun p m => t2 K subgroupInProof_7 _ (Or.inr (toNNRealInProof.le p m).1.1) p (toNNRealInProof.le p m).1.2
  have sV := computableGtSub hV.1
  obtain ⟨x, hx⟩ := hV.2.1
  have ex : ∃ k, ∃ U y, D.SubSubmoduleCondition U y ∧ V ⊆ fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule U y) ∧ D.minpolyIdentity U y = k :=
    ⟨_, ⊤, x, L.submoduleSpanInduction (top (sV hx)).1, sV.trans (top (sV hx)).2, rfl⟩
  obtain ⟨U, y₀, n, hl, algebraMapIdentity_6⟩ := Nat.find_spec ex
  obtain ⟨p₀, g1, g2, -⟩ := gen (fun _ => V) K K1 K2 fun _ => hV
  have lo := low V p₀ _ hV (fun i => (g1 i).1) (fun U' y a b => Nat.find_min' ex ⟨U', y, a, b, rfl⟩)
    fun τ h => submoduleSubfield_3 _ (mvPolynomialBound_3 p₀ fun i => sV (g1 i).1) (g2 τ h)
  rw [← algebraMapIdentity_6] at lo
  obtain ⟨Θ, k, u1, primrecGtUnpair, wittVector, u4⟩ := cIdentity_15 hV η ((R + 2) ^ MixedSiegelBounds.A.kkImpl (Fintype.card (Fin j → Fin (C.r 3))))
    (oneMemPow.toFinset.filter fun W => fromBlocksIdentity e p₀ ∉ W) fun W m => by
    obtain ⟨m1, prodEqMul⟩ := Finset.mem_filter.1 m
    have maxLeMaxRightMap := oneMemPow.mem_toFinset.1 m1
    obtain ⟨𝒢, c1, c2⟩ := MixedSiegelBounds.A.univCard f finsuppAntidiagIffDegree maxLeMaxRightMap.1 (Nat.add_le_add_right c0 2) fun c =>
      let ⟨_, P, a, b, ⟨⟨k, u, v⟩, w⟩, z⟩ := oneBound W maxLeMaxRightMap c
      ⟨P, b, ⟨⟨k, (u.trans (Nat.cast_le.1 a)).trans le_self_add, v⟩, w⟩, z⟩
    by_contra hc
    exact prodEqMul (c2.superset ⟨mvPolynomialBound_3 p₀ fun i => sV (g1 i).1, fun P hP => by_contra fun P0 =>
      hc ⟨P, c1 P hP, ⟨p₀, fun i => (g1 i).1, e0 p₀ ▸ P0⟩, fun T hT => (c2.subset hT).2 P hP⟩⟩)
  obtain ⟨Q, q1Impl, q2Impl, q3Impl⟩ := isHomogeneousEqZero primrecGtUnpair wittVector (S := {y | ∃ W, (submoduleInProof_32 D (C.θ 3) W ∧ W ⊆ V ∧ differentiableOnGtEval D (C.θ 3) W < differentiableOnGtEval D (C.θ 3) V) ∧ y ∈ W})
    (fun _ ⟨_, a, b⟩ => a.2.1 b) fun τ hτ => by
    choose W hW hτ using hτ
    obtain ⟨p, h1, h2, h3⟩ := gen W K K1 K2 fun i => (hW i).1
    have pV := fun i => (hW i).2.1 (h1 i).1
    have bp := mvPolynomialBound_3 p fun i => sV (pV i)
    obtain ⟨W', w2Impl, w1Impl, submoduleExpSym⟩ := existsSSupMemDim f.submoduleMatrix_13 (f.coeffX_2 _ _ _ _ _ finsuppAntidiagIffDegree).1 E.subMembershipSubalgebra ((f.binaryPolynomial _ _ _ _ _ finsuppAntidiagIffDegree).2 dq K K2 _ bp).1
      (t2 K subgroupInProof_7 Z (Or.inl rfl) _ (hZInclusion_2 p pV))
    rw [← e0]
    refine u4 W' (Finset.mem_filter.2 ⟨oneMemPow.mem_toFinset.2 w1Impl, fun m => ?_⟩) _ (w2Impl (h2 τ hτ))
    choose γ tendstoGtAtTop q r1 r2 using fun i => hl (pV i)
    have e1 := toNNRealInProof.dimBound_3 bp (mvPolynomialBound_3 q fun i => (r1 i).1) ((rangeLeStar q p).2 fun i => ⟨γ i, tendstoGtAtTop i, _, rfl, r2 i⟩)
    have u := up U y₀ q n r1
    have s1 : ∑ i, (Module.finrank ℂ ↥(D.slice U (q i) ⊓ D.slice (D.subDep (q i)) (q i)) + (zilberPinkConjectureEqToL D (C.θ 3) V + 1)) ≤
        ∑ i, (zilberPinkConjectureEqToL D (C.θ 3) (W i) + D.minpolyIdentity U y₀) := Finset.sum_le_sum fun i _ => by
      obtain ⟨a1, a2⟩ := (dimInProof_3 D U y₀ n).1 _ (r1 i)
      obtain ⟨a3, a4Impl⟩ := (dimInProof_5 D U (q i)).2 a1
      have a := sD.up a3 (W := V) fun y m => let ⟨δ, u, z, v, w⟩ := hl m
        ⟨δ, u, z, ⟨v.1, TorCondition.submoduleBound le_sup_left ((TorCondition.matrixIdentity_28 (r1 i).2).ge v).2⟩, w⟩
      have b := sD.low (h1 i).1 ((hW i).2.1.trans sV)
      have c := (hW i).2.2
      have d := sD.dimBound_3 (r1 i).1 (sV (pV i)) ⟨(γ i)⁻¹, inv_mem (tendstoGtAtTop i), _, rfl, by rw [r2 i, ← TorCondition.arithmeticActionIdentity, inv_mul_cancel, TorCondition.arithmeticActionEqEval]⟩
      omega
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_add, mul_one] at s1
    have a := (toNNRealInProof.low m (computableGtSub w1Impl.1.1)).trans (submoduleExpSym.trans (toNNRealInProof.up (L.subDep_2 bp) (submoduleSubfield_3 _ bp)))
    have b := derivationInProof_3 W' w1Impl.2.1 w1Impl.1
    rw [show E.minpolyIdentity (E.subDep (fromBlocksIdentity e p)) (fromBlocksIdentity e p) = E.sd (fromBlocksIdentity e p) from rfl] at a
    omega
  refine ⟨Q, ⟨⟨k, u1.trans (rBound_3 (k := 8) hR (Le.mul (Le.subInProof_2 ((Finset.card_filter_le _ _).trans ?_))
    (Le.pow (Le.add (Le.subInProof_2 le_rfl) Le.ackBound) (Le.mul (Le.pow Le.ackBound (Le.mul (Le.add (Le.subInProof_2 c0) Le.ackBound) (Le.add (Le.subInProof_2 c0) Le.ackBound)))
      (Le.pow (Le.add (Le.subInProof_2 c0) Le.ackBound) Le.ackBound)))) (le_trans (by norm_num) hR)), q1Impl⟩, fun _ => trivial⟩, q2Impl,
    fun W a b c y m => q3Impl y ⟨W, ⟨a, b, c⟩, m⟩⟩
  rwa [Nat.cast_le, Set.ncard_eq_toFinset_card _ oneMemPow] at powBoundInProof

end PureShimuraBounds.U.CountableToSetAckSuccRightLeAckTheory

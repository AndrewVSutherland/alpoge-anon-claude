import P.PureShimuraVarieties.RootsAndWeights.LieSubalgebraLieMem

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.R
open LieAlgebra LieModule Module
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {H 𝔥 : LieSubalgebra ℂ 𝔤} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
local notation "κ⟮" x ", " y "⟯" => killingForm ℂ _ x y
theorem valueEqZero_1253 {x : 𝔤} {a b : ℂ} (d : a + b ≠ 0) (i j : ℕ) : ∀ z z' : 𝔤, ((toEnd ℂ 𝔤 𝔤 x - a • 1) ^ i) z = 0 →
    ((toEnd ℂ 𝔤 𝔤 x - b • 1) ^ j) z' = 0 → κ⟮z, z'⟯ = 0 := by
  induction i generalizing j with
  | zero => rintro _ _ (rfl : _ = (0 : 𝔤)) _; simp
  | succ i p =>
    induction j with
    | zero => rintro _ _ _ (rfl : _ = (0 : 𝔤)); simp
    | succ j q =>
      intro z z' u v
      have p := p (j + 1) ((toEnd ℂ 𝔤 𝔤 x - a • (1 : End ℂ 𝔤)) z) z' u v
      have q := q z ((toEnd ℂ 𝔤 𝔤 x - b • (1 : End ℂ 𝔤)) z') u v
      simp [cardFactorial] at p q
      exact (mul_eq_zero.1 (by linear_combination -p - q)).resolve_left d
theorem cardIdentity_16 (p : κ → Prop) [DecidablePred p] : logLeFinrank p = Fintype.card {k // p k} := by
  rw [logLeFinrank, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ => by by_cases h : p k <;> simp [adjoinEqTop, h]
variable [FiniteDimensional ℂ 𝔤] [IsKilling ℂ 𝔤]
omit [FiniteDimensional ℂ 𝔤] in
theorem lieSubalgebra_3 : argInProof_2 (⊤ : LieSubalgebra ℂ 𝔤) := fun _ _ a => (IsKilling.ker_killingForm_eq_bot ℂ 𝔤).le (LinearMap.ext fun y => a y trivial)
omit [FiniteDimensional ℂ 𝔤] in
theorem gam_2 (x : 𝔤) (_ : x ∈ ⊤ ⊓ H) (a : ∀ z ∈ (⊤ : LieSubalgebra ℂ 𝔤), ⁅x, z⁆ = 0) : x = 0 := lieSubalgebra_3 x trivial fun y _ => by
  rw [killingForm_apply_apply, show ad ℂ 𝔤 x = 0 from LinearMap.ext fun z => a z trivial]; simp
def optionEquivLeftEqZero (x : 𝔤) (c : ℂ) : LieSubalgebra ℂ 𝔤 := ⟨⨆ i : ℕ, (toEnd ℂ 𝔤 𝔤 x).maxGenEigenspace (i * c), fun {p q} a b => by
  induction a using Submodule.iSup_induction' with
  | zero => rw [zero_lie]; exact Submodule.zero_mem _
  | add _ _ _ _ u v => rw [add_lie]; exact Submodule.add_mem _ u v
  | mem i p a => exact (iSup_le fun j q b => Submodule.mem_comap.2 <| Submodule.mem_iSup_of_mem (i + j) (by
      rw [Nat.cast_add, add_mul]; exact lie_mem_maxGenEigenspace_toEnd a b) :
      _ ≤ Submodule.comap (ad ℂ 𝔤 p) (⨆ i : ℕ, (toEnd ℂ 𝔤 𝔤 x).maxGenEigenspace (i * c))) b⟩
theorem isNilpotentEqZero {x y : 𝔤} {c : ℂ} (K : ⊤ ≤ optionEquivLeftEqZero x c) (h : ⁅x, y⁆ = 0) : κ⟮x, y⟯ = 0 := by
  refine (LinearMap.isNilpotent_trace_of_isNilpotent (Commute.isNilpotent_mul_right (x := toEnd ℂ 𝔤 𝔤 x) (y := toEnd ℂ 𝔤 𝔤 y)
    (LinearMap.ext fun z => (leibniz_lie x y z).trans (by rw [h, zero_lie, zero_add]; rfl))
    (End.isNilpotent_iff_of_finite.2 fun z => ?_))).eq_zero
  refine Exists.imp (fun _ a => by simpa using a) ((End.mem_maxGenEigenspace _ _ _).1 ((iSup_le fun i z a => ?_ :
    _ ≤ (toEnd ℂ 𝔤 𝔤 x).maxGenEigenspace 0) (K (trivial : z ∈ ⊤))))
  by_cases q : i * c = 0
  · exact q ▸ a
  obtain ⟨l, a⟩ := (End.mem_maxGenEigenspace _ _ _).1 a
  refine lieSubalgebra_3 z trivial (fun y b => (iSup_le fun j y b => ?_ : _ ≤ LinearMap.ker (killingForm ℂ 𝔤 z)) (K b)) ▸ zero_mem _
  obtain ⟨l', b⟩ := (End.mem_maxGenEigenspace _ _ _).1 b
  refine valueEqZero_1253 (fun o => q ?_) _ _ _ _ a b
  rw [← add_mul, ← Nat.cast_add, mul_eq_zero, Nat.cast_eq_zero] at o
  exact o.elim (fun o => by simp [show i = 0 by omega]) fun o => by simp [o]
theorem toSubmoduleSubtype (nd : argInProof_2 𝔥) (s : ToSubmoduleSubgroupCondition 𝔥) {μ : 𝔤} (m : μ ∈ 𝔥) (n : μ ≠ 0) (c : ∀ v : 𝔤, ⁅μ, ⁅μ, ⁅μ, v⁆⁆⁆ = ⁅μ, v⁆) :
    argInProof_2 (zeroLocusGt (𝔥 : Set 𝔤)) := fun x a b => lieSubalgebra_3 x trivial fun y _ => by
  obtain ⟨z, z1Impl, z2Impl⟩ := isNilpotentMemSubmodule (M := 𝔤) nd.algebraicIndependentEqZero (fun I => (s (I.toSubmodule.map 𝔥.toSubmodule.subtype) (Submodule.map_subtype_le _ _)
    (by rintro x a _ ⟨z, b, rfl⟩; exact ⟨_, I.lie_mem (x := ⟨x, a⟩) b, rfl⟩)).imp
    (fun z => eq_bot_iff.2 fun x a => Subtype.ext (z.le ⟨x, a, rfl⟩))
    fun z => eq_top_iff.2 fun x _ => let ⟨_, a, b⟩ := z x.2; Subtype.ext b ▸ a) (μ := ⟨_, m⟩) (fun z => n (congrArg Subtype.val z)) c y
  rw [← sub_add_cancel y z, map_add, b z fun s a => z1Impl ⟨s, a⟩, add_zero]
  refine (Submodule.span_le.2 ?_ : _ ≤ LinearMap.ker (killingForm ℂ 𝔤 x)) z2Impl
  rintro _ ⟨u, w, rfl⟩
  exact (isNonarchimedeanFactorial x u w).symm.trans (by rw [← lie_skew, a _ u.2]; simp)
namespace SubmoduleMatrixCondition
variable (R : SubmoduleMatrixCondition H ι κ) {x z e f : 𝔤} {u v y μ : ι → ℤ} {k : κ} {g d : ℤ}
omit [FiniteDimensional ℂ 𝔤] [IsKilling ℂ 𝔤] in
theorem sigmaInProof_2 (h : ∀ x ∈ ⊤ ⊓ H, R.w u x = R.w v x) : u = v := funext fun i => by
  simpa [uniformPointsDotProductEq] using h (R.ez (Pi.single i 1)) ⟨trivial, R.hMembership _⟩
omit [FiniteDimensional ℂ 𝔤] [IsKilling ℂ 𝔤] in
include R in
theorem valuePosDivPos (z : 𝔤) (_ : z ∈ (⊤ : LieSubalgebra ℂ 𝔤)) (a : ∀ x ∈ ⊤ ⊓ H, ⁅x, z⁆ = 0) : z ∈ H := R.B.sum_repr z ▸ sum_mem fun k _ => by
  by_cases q : R.B.repr z k = 0
  · simp [q]
  exact H.smul_mem _ (R.zero k (R.sigmaInProof_2 (submoduleInProof_3.submoduleEqTop (v := 0) (fun x m => by simpa using a x m) q)))
variable {R}
theorem existsNeIffTri (d : z ≠ 0) (a : R.submoduleInProof_3 ⊤ u z) (n : u ≠ 0) : ∃ y f, R.ConstVarSaturationData ⊤ u y z f ∧ AddSubgroupCondition R.ω ⊤ u y := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  obtain ⟨y, f, t⟩ := triImpl lieSubalgebra_3 R.valuePosDivPos trivial d a (x := R.ez (Pi.single i 1)) (by simpa [uniformPointsDotProductEq] using n) ⟨trivial, R.hMembership _⟩
  exact ⟨y, f, t, trivial, t.starIdentity, fun x _ => t.dualNumber_4.2.2 x trivial⟩
variable (nd : argInProof_2 𝔥) (adj : ∀ x ∈ 𝔥 ⊓ H, (∀ v y, R.matrixDep_2 𝔥 v y → ∃ n : ℤ, R.w v x = n) → ∀ k, ∃ n : ℤ, R.w (R.ω k) x = n)
include nd adj in
theorem submoduleMembership_2 (l : H ≤ 𝔥) : 𝔥 = ⊤ := by
  let M : AddSubgroup (ι → ℤ) :=
    { carrier := {u | ∃ s : Multiset (ι → ℤ), (∀ v ∈ s, ∃ y, R.matrixDep_2 𝔥 v y) ∧ s.sum = u}
      add_mem' := by
        rintro _ _ ⟨s, a, rfl⟩ ⟨t, b, rfl⟩
        exact ⟨s + t, fun v m => (Multiset.mem_add.1 m).elim (a v) (b v), Multiset.sum_add _ _⟩
      zero_mem' := ⟨0, by simp, rfl⟩
      neg_mem' := by
        rintro _ ⟨s, a, rfl⟩
        exact ⟨s.map Neg.neg, Multiset.forall_mem_map_iff.2 fun v m => let ⟨_, _, _, t⟩ := a v m; ⟨_, _, _, t.symm⟩,
          Multiset.sum_map_neg' _⟩ }
  have mem : ∀ k, R.ω k ∈ M := fun k => by_contra fun n => by
    obtain ⟨χ, c⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero (A := (ι → ℤ) ⧸ M)
      (mt (QuotientAddGroup.eq_zero_iff (R.ω k)).1 n)
    let ψ : (ι → ℤ) →+ AddCircle (1 : ℚ) := AddMonoidHom.comp χ (QuotientAddGroup.mk' M)
    choose q e using fun i => (QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ))) (ψ (Pi.single i 1))
    have p : ∀ v, ψ v = 0 ↔ ∃ n : ℤ, R.w v (R.el fun i => q i) = n := fun v => by
      rw [show ψ v = QuotientAddGroup.mk' _ (∑ i, v i • q i) by
        simp only [map_sum, map_zsmul, e]
        simp only [← map_zsmul, ← map_sum, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single], R.uniformPoints_31]
      refine (AddCircle.coe_eq_zero_iff _).trans (exists_congr fun n => ?_)
      simp only [zsmul_eq_mul, mul_one]
      exact_mod_cast eq_comm
    have m := (R.mulMemLinearMap _).2 ⟨fun i => (q i : ℂ), rfl⟩
    exact c ((p _).2 (adj _ ⟨l m, m⟩ (fun v y a => (p v).1 ((congrArg χ ((QuotientAddGroup.eq_zero_iff v).2
      ⟨{v}, by simpa using ⟨y, a⟩, by simp⟩)).trans (map_zero χ))) k))
  have j : SubalgebraInsertCondition 𝔥 ((killingForm ℂ 𝔤).orthogonal 𝔥.toSubmodule) := fun x a z b y k => (isNonarchimedeanFactorial y x z).symm.trans (b _ (𝔥.lie_mem k a))
  refine eq_top_iff.2 fun x _ => matrixInProof_78 (N := ⊤) le_top (fun x _ o => R.mulEqSubring (p := ⊥) j.t (fun k z a _ w => ?_)
    fun y k => (toSubringInProof _ _).trans (o y k)) trivial
  obtain ⟨s, p, q⟩ := mem k
  rw [← q] at w
  clear q
  induction n : s.card using Nat.strong_induction_on generalizing s z with | _ n i =>
  by_contra c
  have w' : R.submoduleInProof_3 ⊤ s.sum z := fun x m => w x ⟨l m.2, m.2⟩
  rcases eq_or_ne s.sum 0 with o | o
  · exact c (nd z (l (R.valuePosDivPos z trivial fun x m => by simpa [o] using w' x m)) fun y k => (toSubringInProof _ _).trans (a y k))
  obtain ⟨y', -, -, t'⟩ := existsNeIffTri c w' o
  obtain ⟨v, m, q⟩ : ∃ v ∈ s, 0 < v ⬝ᵥ y' := by
    by_contra! q
    have := Multiset.sum_induction (fun v => v ⬝ᵥ y' ≤ 0) s (fun a b u v => add_dotProduct a b y' ▸ add_nonpos u v) (by simp) q
    simp [t'.2.1] at this
  obtain ⟨y, e, f, t⟩ := p v m
  refine c (low t.t (k := s.sum ⬝ᵥ y) (by rw [w _ t.zModIff, uniformPointsDotProductEq]) (by_contra fun o => o (i _ (n ▸ Multiset.card_erase_lt_of_mem m) _
    (j f t.memSupportIffCoeffSum z a) o _ ?_ (fun v k => p v (Multiset.mem_of_mem_erase k)) rfl)) ?_)
  · convert w.lieSub t.wf using 1
    rw [← Multiset.sum_erase m, neg_add_cancel_left]
  have := t.dualNumber_4.2.2 y' (l (R.hMembership _))
  rw [AevalIdentitySubmoduleSystem, t'.2.2 y trivial] at this
  exact (mul_pos_iff_of_pos_left (t'.aIdentity R.evalEqDerivative_2)).1 (this ▸ mul_pos (t.dualNumber_4.aIdentity R.evalEqDerivative_2) q)
variable (sc : ∀ z ∈ 𝔥, (∀ x ∈ 𝔥 ⊓ H, ⁅x, z⁆ = 0) → z ∈ H) (sg : ToSubmoduleSubgroupCondition (⊤ : LieSubalgebra ℂ 𝔤)) (E : matrixInProof_7 R.ω g d)
include nd sc sg E
include adj in
theorem ackMembership (m : x ∈ 𝔥 ⊓ H) (n : x ≠ 0) (h : ∀ v y, R.matrixDep_2 𝔥 v y → Q R.ω y y = 2 * g) : H ≤ 𝔥 := fun z a => by
  refine (vanishingIdealEqIdeal (R := R) lieSubalgebra_3 R.valuePosDivPos sg gam_2 (U := (𝔥 ⊓ H).toSubmodule) (fun _ a => ⟨trivial, a.2⟩) m n ?_ ⟨trivial, a⟩).1
  rintro v y ⟨e, f, t⟩ c
  obtain ⟨k, q⟩ := t.mvPolynomialAddBound.ex t.t.e_ne_zero
  obtain rfl := R.sigmaInProof_2 q
  obtain ⟨y', p, q⟩ := E.arithmeticActionIdentity_3 k fun z => by simp [z] at c
  obtain rfl : y = y' := AddSubgroupCondition.detNeAlgebraMap (T := ⊤) R.evalEqDerivative_2 ⟨trivial, t.starIdentity, fun x _ => t.dualNumber_4.2.2 x trivial⟩ p
  obtain ⟨s, s1, s2⟩ := residueEqZero (N := (𝔥 ⊓ H).toSubmodule) (R.xEqZero_24 nd sc) (killingForm ℂ 𝔤 (R.ez y))
  obtain ⟨u, rfl⟩ := R.int s1.2 (adj s s1 fun v' y' ⟨e', f', t'⟩ => ⟨R.ω k ⬝ᵥ y', mul_right_cancel₀ t'.mvPolynomialInProof (by
    have := t'.k2Impl
    rw [h _ _ ⟨_, _, t'⟩, ← q, ← t.k2Impl] at this
    rw [← t'.k1Impl s1, toSubringInProof, s2 _ t'.zModIff, t.k1Impl ⟨trivial, R.hMembership _⟩, uniformPointsDotProductEq, mul_left_cancel₀ two_ne_zero this])⟩)
  have a : Q R.ω u u = Q R.ω y u := by exact_mod_cast (R.matrixInProof_58 u u).symm.trans ((s2 _ s1).trans (R.matrixInProof_58 y u))
  have b := p.2.2 u trivial
  have o := (LatticeSubmoduleCondition _).trans_eq (subringInProof_41 (ω := R.ω) u y 1 1)
  rw [q] at b o
  rcases le_or_gt 2 (R.ω k ⬝ᵥ u) with l | l
  · exact p.eq R.evalEqDerivative_2 trivial (by omega) l ▸ s1
  obtain rfl | z := E.cardDistinct (x := u) (by rcases E.num with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega)
  · exact (c (by simpa [t.mvPolynomialInProof] using (s2 x m).trans (t.k1Impl ⟨trivial, m.2⟩))).elim
  rcases E.num with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> omega
omit nd sc sg [FiniteDimensional ℂ 𝔤] [IsKilling ℂ 𝔤] in
theorem submoduleInProof_377 (m : y ∈ R.T 𝔥) (a : R.ω k ⬝ᵥ y = 2) (b : Q R.ω y y = 2 * g) :
    AddSubgroupCondition R.ω ⊤ (R.ω k) y ∧ ∀ z, R.submoduleInProof_3 𝔥 (R.ω k) z → R.submoduleInProof_3 ⊤ (R.ω k) z := by
  have D : ∀ k, R.ω k ⬝ᵥ y = 2 → AddSubgroupCondition R.ω ⊤ (R.ω k) y := fun k a =>
    let ⟨_, c1, c2⟩ := E.arithmeticActionIdentity_3 k fun z => by simp [z] at a
    c1.eq R.evalEqDerivative_2 trivial (b.trans c2.symm).le a.ge ▸ c1
  refine ⟨D k a, fun z w x n => R.B.ext_elem fun j => ?_⟩
  rw [R.co n.2, map_smul, Finsupp.smul_apply, smul_eq_mul]
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun o => congrArg (R.w · x) (funext fun i => ?_))
  have := w.submoduleEqTop o _ ⟨m, R.hMembership y⟩
  rw [uniformPointsDotProductEq, uniformPointsDotProductEq, a] at this
  simpa [((D k a).aIdentity R.evalEqDerivative_2).ne'] using ((D j (by exact_mod_cast this)).2.2 (Pi.single i 1) trivial).symm.trans
    ((D k a).2.2 _ trivial)
omit nd sc sg in
theorem valueEqZero_442 (m : y ∈ R.T 𝔥) (a : R.ω k ⬝ᵥ y = 2) (b : Q R.ω y y = 2 * g) (p : R.submoduleInProof_3 𝔥 0 x) (q : κ⟮x, R.ez y⟯ = 0)
    (w : R.submoduleInProof_3 𝔥 (R.ω k) z) : ⁅x, z⁆ = 0 := by
  obtain ⟨D, T⟩ := submoduleInProof_377 E m a b
  by_contra c
  obtain ⟨y', f, t, r⟩ := existsNeIffTri (fun o => c (by rw [o, lie_zero])) (T z w) fun z => by simp [z] at a
  obtain rfl := r.detNeAlgebraMap R.evalEqDerivative_2 D
  obtain ⟨s, o⟩ := t.aevalNeIdeal lieSubalgebra_3 R.valuePosDivPos trivial (T _ (zero_add (R.ω k) ▸ w.lieSub p))
  rw [← t.t.lie_e_f, ← isNonarchimedeanFactorial, o] at q
  exact c (by rw [o, show s = 0 by simpa [t.mvPolynomialInProof] using q, zero_smul])
omit sg in
open Classical in
theorem pre (s : ToSubmoduleSubgroupCondition 𝔥) (c : ∀ x ∈ 𝔥 ⊓ H, (∀ z ∈ 𝔥, ⁅x, z⁆ = 0) → x = 0) {J : Finset (ι → ℤ)}
    (o : PostCarrier R.ω (R.T 𝔥) (R.matrixDep_2 𝔥) g μ J) : ∃ (v : (ι → ℤ) → ι → ℤ) (e f : (ι → ℤ) → 𝔤), (∀ y ∈ J, Pt J y (v y)) ∧
    (∀ y ∈ J, R.ConstVarSaturationData 𝔥 (v y) y (e y) (f y)) ∧ (∀ y ∈ J, ∀ u, Pt J y u ↔ ∀ x ∈ 𝔥 ⊓ H, R.w (v y) x = R.w u x) ∧
    (∀ k z, R.submoduleInProof_3 𝔥 (R.ω k) z → R.w (R.ω k) (R.ez μ) ≠ 0 → (∃ y ∈ J, R.submoduleInProof_3 𝔥 (v y) z ∨ R.submoduleInProof_3 𝔥 (-v y) z) ∨
      ∀ x, R.submoduleInProof_3 𝔥 0 x → (∀ y ∈ J, ⁅x, e y⁆ = 0) → ⁅x, z⁆ = 0) ∧
    ∀ a x, Fintype.linearCombination ℂ (fun k : {k // ∀ y ∈ J, R.ω k ⬝ᵥ y = 0} => R.B k) a = x →
      (∀ p : Σ y : J, {k // Pt J y (R.ω k)}, R.B.coord p.2.1 ⁅e p.1, x⁆ = 0) → x ∈ zeroLocusGt (𝔥 : Set 𝔤) := by
  have m : R.ez μ ∈ 𝔥 ⊓ H := ⟨o.mem.1, R.hMembership _⟩
  have n : R.ez μ ≠ 0 := fun z => o.mem.2.2 (subringInProof_60 R.evalEqDerivative_2 (by simpa [z] using (R.matrixInProof_58 μ μ).symm : _ = _).le)
  choose! v v1 v2 using o.psi
  choose! e f t using v1
  have wp : ∀ y ∈ J, ∀ u, Pt J y u ↔ ∀ x ∈ 𝔥 ⊓ H, R.w (v y) x = R.w u x := fun y a u => ⟨fun p x b => sub_eq_zero.1 (by
    simpa using (Submodule.span_le.2 (by
      rintro _ ⟨x, b, rfl⟩
      exact (R.uniformPointsDotProductEq _ _).trans (Int.cast_eq_zero.2 (o.aevalEqSpan _ (fun y' k => by rw [sub_dotProduct, p y' k, v2 y a y' k, sub_self]) x b)))
      : _ ≤ LinearMap.ker (R.w (v y - u))) (constantCoeffEqAdd nd sc s c subset_rfl o.mem.1 o.mem.2.2
      (fun v y ⟨_, _, t⟩ x a => sub_mem a (zsmul_mem t.dualNumber_4.1 _)) b)), fun p y' k => by
    have := p _ (t y' k).zModIff
    rw [uniformPointsDotProductEq, uniformPointsDotProductEq, v2 y a y' k] at this
    exact_mod_cast this.symm⟩
  have ty : ∀ k z, R.submoduleInProof_3 𝔥 (R.ω k) z → R.w (R.ω k) (R.ez μ) ≠ 0 → (∃ y ∈ J, R.submoduleInProof_3 𝔥 (v y) z ∨ R.submoduleInProof_3 𝔥 (-v y) z) ∨
      ∀ x, R.submoduleInProof_3 𝔥 0 x → (∀ y ∈ J, ⁅x, e y⁆ = 0) → ⁅x, z⁆ = 0 := fun k z w a => by
    have sp : ∀ x c, (∀ y ∈ J, ⁅x, e y⁆ = 0) → (2 : ℤ) • c ∈ Submodule.span ℤ (J : Set (ι → ℤ)) → κ⟮x, R.ez c⟯ = 0 := fun x c p q => by
      simpa [-zsmul_eq_mul] using (Submodule.span_le.2 fun y k => (by rw [← (t y k).t.lie_e_f, ← isNonarchimedeanFactorial, p y k]; simp : κ⟮x, R.ez y⟯ = 0) :
        _ ≤ LinearMap.ker ((killingForm ℂ 𝔤 x).restrictScalars ℤ ∘ₗ R.ez.toIntLinearMap)) q
    rw [uniformPointsDotProductEq, Int.cast_ne_zero] at a
    obtain q | q : R.ω k ⬝ᵥ μ = 1 ∨ -R.ω k ⬝ᵥ μ = 1 := by have := o.mem.2.1 k; rw [neg_dotProduct]; omega
    · exact (o.mulEqPow_2 k q).imp (fun ⟨y, a, b⟩ => ⟨y, a, .inl (w.subringLinearMap ((wp y a _).1 b))⟩)
        fun ⟨c, c1, c2, c3Impl, ofNatCond⟩ x a b => valueEqZero_442 E c1 c2 c3Impl a (sp x c b ofNatCond) w
    obtain ⟨k', r⟩ := E.neg k
    exact (o.mulEqPow_2 k' (r ▸ q)).imp (fun ⟨y, a, b⟩ => ⟨y, a, .inr (w.subringLinearMap fun x m => by simp [(wp y a _).1 b x m, r])⟩)
      fun ⟨c, c1, c2, c3Impl, ofNatCond⟩ x a b => valueEqZero_442 E (neg_mem c1) (by simpa [r] using c2) (by simpa using c3Impl) a (by simp [sp x c b ofNatCond]) w
  obtain ⟨y₀, j, -⟩ := o.num
  refine ⟨v, e, f, v2, t, wp, ty, fun a x q a1 => ?_⟩
  have x0 : R.submoduleInProof_3 𝔥 0 (Fintype.linearCombination ℂ (fun k : {k // ∀ y ∈ J, R.ω k ⬝ᵥ y = 0} => R.B k) a) := fun x b => by
    rw [Fintype.linearCombination_apply, lie_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := (wp _ j (v y₀ + R.ω k)).1 (fun y q => by rw [add_dotProduct, k.2 y q, v2 _ j y q, add_zero]) x b
    simp [R.wt _ _ b.2, show R.w (R.ω k) x = 0 by simpa using this]
  rw [q] at x0
  have x1 : ∀ y ∈ J, ⁅x, e y⁆ = 0 := fun y q => by
    rw [← lie_skew, neg_eq_zero]
    exact R.B.forall_coord_eq_zero_iff.1 fun k => by_contra fun b => b (a1 ⟨⟨y, q⟩, k, (wp y q _).2 fun x m => by
      simpa using ((x0.lieSub (t y q).mvPolynomialAddBound).submoduleEqTop b x m).symm⟩)
  exact fun z b => by
    rw [← lie_skew, gen (R := R) (K := zeroLocusGt {x}) s c m n (fun k z z1Impl _ powMemAddSubmonoid finCasesExacts => ?_) b x rfl, neg_zero]
    rintro _ rfl
    rcases ty k z powMemAddSubmonoid finCasesExacts with ⟨y, q, w | w⟩ | w
    · obtain ⟨r, rfl⟩ := (t y q).aevalNeIdeal nd sc z1Impl w
      rw [lie_smul, x1 y q, smul_zero]
    · obtain ⟨r, rfl⟩ := (t y q).symm.aevalNeIdeal nd sc z1Impl w
      rw [lie_smul, low (v := ⁅_, f y⁆) (t y q).symm.t (k := 2) (by rw [(t y q).wf.lieSub x0 _ (t y q).symm.zModIff, zero_add, uniformPointsDotProductEq, (t y q).symm.starIdentity])
        (by rw [leibniz_lie, ← lie_skew (e y), x1 y q, (t y q).t.lie_e_f, ← lie_skew _ (R.ez y), x0 _ (t y q).zModIff]; simp) two_pos,
        smul_zero]
    exact w _ x0 x1
theorem starIdentity (s : ToSubmoduleSubgroupCondition 𝔥) (c : ∀ x ∈ 𝔥 ⊓ H, (∀ z ∈ 𝔥, ⁅x, z⁆ = 0) → x = 0) {J : Finset (ι → ℤ)}
    (o : PostCarrier R.ω (R.T 𝔥) (R.matrixDep_2 𝔥) g μ J) : RangeIdentityLieSubalgebraCondition H 𝔥 := by
  classical
  have m : R.ez μ ∈ 𝔥 ⊓ H := ⟨o.mem.1, R.hMembership _⟩
  have n : R.ez μ ≠ 0 := fun z => o.mem.2.2 (subringInProof_60 R.evalEqDerivative_2 (by simpa [z] using (R.matrixInProof_58 μ μ).symm : _ = _).le)
  let C := zeroLocusGt (𝔥 : Set 𝔤)
  have notBallCountable : argInProof_2 C := toSubmoduleSubtype nd s m.1 n fun v => R.B.ext_elem fun k => by
    obtain ⟨p, q⟩ := o.mem.2.1 k
    simp only [R.co m.2, uniformPointsDotProductEq]
    interval_cases R.ω k ⬝ᵥ μ <;> simp
  by_contra G
  have : IsLieAbelian C := ⟨fun x y => Subtype.ext (by_contra fun q => G
    (R.notForallUse m n notBallCountable x.2 y.2 q (fun x a z b => (b x a).symm ▸ zero_mem _) fun z a => a _ m.1))⟩
  obtain ⟨v, e, f, v2, t, wp, ty, ke⟩ := pre nd sc E s c o
  obtain ⟨y₀, j, num⟩ := o.num
  let X := Finset.univ.filter fun χ : Weight ℂ C 𝔤 => ∃ z ∈ genWeightSpace 𝔤 χ, z ≠ 0 ∧ R.submoduleInProof_3 𝔥 (v y₀) z
  have z0 : ∀ z, (∀ x : C, ⁅x.1, z⁆ = 0) → z ∈ rootSpace C 0 := fun z a => (mem_genWeightSpace _ _ _).2 fun x => ⟨1, by simpa using a x⟩
  have z1Impl : ∀ z ∈ 𝔥, ∀ x : C, ⁅x.1, z⁆ = 0 := fun z a x => by rw [← lie_skew, x.2 z a, neg_zero]
  have ofRealIdentity : X.card ≤ Fintype.card {k // Pt J y₀ (R.ω k)} := by
    choose z a b w using fun χ : X => (Finset.mem_filter.1 χ.2).2
    refine (Fintype.card_coe X).ge.trans ((linearIndependent_le_span_aux' z (((LieSubmodule.iSupIndep_toSubmodule.2
      (iSupIndep_genWeightSpace' ℂ C 𝔤)).comp Subtype.val_injective).linearIndependent _ a b) (Set.range fun k => R.B k.1)
      (Set.range_subset_iff.2 fun χ => ?_)).trans (Fintype.card_range_le _))
    exact Set.image_eq_range R.B {k | Pt J y₀ (R.ω k)} ▸ R.B.mem_span_image.2 fun k q => (wp _ j _).2 fun x m => ((w χ).submoduleEqTop (Finsupp.mem_support_iff.1 q) x m).symm
  let χ₀ : Weight ℂ C 𝔤 := ⟨0, fun z => n (z.le (z0 _ (z1Impl _ m.1)))⟩
  obtain ⟨χ₁, c1⟩ : ∃ χ₁, ((X.erase χ₀).erase χ₁).card ≤ X.card - 2 := by
    rcases (X.erase χ₀).eq_empty_or_nonempty with q | ⟨χ, q⟩
    · exact ⟨χ₀, by simp [q]⟩
    exact ⟨χ, by rw [Finset.card_erase_of_mem q, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, _,
      z0 _ (z1Impl _ (t _ j).toSubmoduleInProof_2), (t _ j).t.e_ne_zero, (t _ j).mvPolynomialAddBound⟩)]; rfl⟩
  choose φ mvPolynomialAeval_74 using fun χ : Weight ℂ C 𝔤 => LinearMap.exists_extend (p := C.toSubmodule) (χ.toLinear ℂ C 𝔤)
  obtain ⟨a, a1, a2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := LinearMap.pi (Sum.elim
    (fun p : Σ y : J, {k // Pt J y (R.ω k)} => R.B.coord p.2.1 ∘ₗ ad ℂ 𝔤 (e p.1)) fun χ : (X.erase χ₀).erase χ₁ => φ χ - φ χ₁) ∘ₗ
    Fintype.linearCombination ℂ fun k : {k // ∀ y ∈ J, R.ω k ⬝ᵥ y = 0} => R.B k) (by
      simp only [cardIdentity_16, ← Nat.cast_sum] at num
      simp only [finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_sigma, Fintype.card_coe]
      rw [Finset.sum_coe_sort J fun y => Fintype.card {k // Pt J y (R.ω k)}]
      omega))
  replace a2 := mt (map_eq_zero_iff _ (R.B.linearIndependent.comp _ Subtype.val_injective).fintypeLinearCombination_injective).1 a2
  replace a1 := fun i => congrFun (LinearMap.mem_ker.1 a1) i
  have x2Impl := ke a _ rfl fun p => a1 (.inl p)
  change _ ≠ 0 at a2
  simp only [LinearMap.comp_apply, Function.comp_def] at a1 a2
  generalize Fintype.linearCombination ℂ (fun k : {k // ∀ y ∈ J, R.ω k ⬝ᵥ y = 0} => R.B k) a = x at a1 a2 x2Impl
  have subfieldInProof_4 : ∀ (χ : C → ℂ) (i : ℕ), χ ⟨x, x2Impl⟩ = i * φ χ₁ x → ∀ z ∈ genWeightSpace 𝔤 χ, z ∈ optionEquivLeftEqZero x (φ χ₁ x) := fun χ i q z a =>
    Submodule.mem_iSup_of_mem i ((End.mem_maxGenEigenspace _ _ _).2 (q ▸ (mem_genWeightSpace _ _ _).1 a ⟨x, x2Impl⟩))
  have K := gen (R := R) (K := optionEquivLeftEqZero x (φ χ₁ x)) sg gam_2 ⟨trivial, m.2⟩ n fun k z _ _ w a => by
    obtain ⟨y, q, w⟩ | w := ty k z (fun x m => w x ⟨trivial, m.2⟩) a
    swap
    · exact subfieldInProof_4 0 0 (by simp) z (z0 z fun x => w x (fun s b => by simpa using x.2 s b.1) fun y q => z1Impl _ (t y q).toSubmoduleInProof_2 x)
    obtain ⟨u, w, r⟩ : ∃ u, R.submoduleInProof_3 𝔥 u z ∧ (u = v y ∨ u = -v y) := w.elim (⟨_, ·, .inl rfl⟩) (⟨_, ·, .inr rfl⟩)
    let V : LieSubmodule ℂ C 𝔤 :=
      { carrier := {z | R.submoduleInProof_3 𝔥 u z}
        add_mem' := fun a b x m => by rw [lie_add, a x m, b x m, smul_add]
        zero_mem' := fun x m => by simp
        smul_mem' := fun _ _ a x m => by rw [lie_smul, a x m, smul_comm]
        lie_mem := fun {x _} a => zero_add u ▸ submoduleInProof_3.lieSub a fun s b => by simpa using x.2 s b.1 }
    have := (LieSubmodule.mem_toSubmodule _).2 ((eq_iSup_inf_genWeightSpace ℂ C 𝔤 V).le w)
    rw [LieSubmodule.iSup_toSubmodule] at this
    refine (iSup_le fun χ z a => by_contra fun b => b ?_ : _ ≤ (optionEquivLeftEqZero x (φ χ₁ x)).toSubmodule) this
    have ratFuncEqTop : ∀ y ∈ J, ∀ u u', u' = u - (u ⬝ᵥ y) • v y → (∃ z ∈ genWeightSpace 𝔤 χ, z ≠ 0 ∧ R.submoduleInProof_3 𝔥 u z) →
        ∃ z ∈ genWeightSpace 𝔤 χ, z ≠ 0 ∧ R.submoduleInProof_3 𝔥 u' z := fun y q u u' r ⟨z, a, b, w⟩ => r ▸ (t y q).reflImpl
      (N := (genWeightSpace 𝔤 χ).toSubmodule) (fun x m z a => by
        simpa using lie_mem_genWeightSpace_of_mem_genWeightSpace (z0 _ (z1Impl x m)) a) a b w
    have tendstoGtAtTop := fun y q => ratFuncEqTop y q (-v y) (v y) (by rw [neg_dotProduct, (t y q).starIdentity]; module)
    have r1 : ∃ z ∈ genWeightSpace 𝔤 χ, z ≠ 0 ∧ R.submoduleInProof_3 𝔥 u z := ⟨z, a.2, fun o => b (o ▸ zero_mem _), a.1⟩
    have r2 := r.elim (· ▸ r1) fun r => tendstoGtAtTop y q (r ▸ r1)
    have addBound : χ ∈ X := Finset.mem_filter.2 ⟨Finset.mem_univ _, (eq_or_ne y y₀).elim (· ▸ r2) fun d => tendstoGtAtTop _ j (ratFuncEqTop y q _ _ (by
      rw [sub_dotProduct, (t y q).starIdentity, v2 _ j y q, if_neg d.symm]; module) (ratFuncEqTop _ j _ (v y - v y₀) (by rw [v2 y q _ j, if_neg d, one_smul]) r2))⟩
    rcases eq_or_ne χ χ₀ with rfl | d
    · exact subfieldInProof_4 _ 0 (by simp [χ₀]) z a.2
    refine subfieldInProof_4 _ 1 ((LinearMap.congr_fun (mvPolynomialAeval_74 χ) ⟨x, x2Impl⟩).symm.trans ?_) z a.2
    rcases eq_or_ne χ χ₁ with rfl | d'
    · simp
    simpa [sub_eq_zero] using a1 (.inr ⟨χ, by simp only [Finset.mem_erase]; exact ⟨d', d, addBound⟩⟩)
  exact a2 (notBallCountable x x2Impl fun y b => isNilpotentEqZero K (congrArg Subtype.val (trivial_lie_zero C C ⟨x, x2Impl⟩ ⟨y, b⟩)))
omit E sg [IsKilling ℂ 𝔤] in
theorem matrixDep_14 (s : ToSubmoduleSubgroupCondition 𝔥) (c : ∀ x ∈ 𝔥 ⊓ H, (∀ z ∈ 𝔥, ⁅x, z⁆ = 0) → x = 0) : CoeffConstantZeroCondition R.ω (R.T 𝔥) (R.matrixDep_2 𝔥) := by
  have wz : ∀ {u v}, (∀ x ∈ 𝔥 ⊓ H, R.w u x = R.w v x) → ∀ x ∈ R.T 𝔥, u ⬝ᵥ x = v ⬝ᵥ x := fun a x m => by
    exact_mod_cast (R.uniformPointsDotProductEq _ _).symm.trans ((a _ ⟨m, R.hMembership x⟩).trans (R.uniformPointsDotProductEq _ _))
  exact ⟨fun v y ⟨e, f, t⟩ => ⟨t.dualNumber_4, ⟨f, e, t.symm⟩, (t.mvPolynomialAddBound.ex t.t.e_ne_zero).imp fun _ => wz⟩,
    fun v y ⟨e, f, t⟩ k => let ⟨z, _, d, w⟩ := t.reflImpl (N := ⊤) (fun _ _ _ _ => trivial) trivial (R.B.ne_zero k) (R.wbImpl k)
      (w.ex d).imp fun _ => wz, fun v y v' y' ⟨e, f, t⟩ ⟨e', f', t'⟩ => by
      obtain ⟨z, a, d, w⟩ := t.reflImpl subgroupInProof_5 t'.toSubmoduleInProof_2 t'.t.e_ne_zero t'.mvPolynomialAddBound
      obtain ⟨y'', f, t⟩ := triImpl nd sc a d w (x := R.ez (y' - (v ⬝ᵥ y') • y)) (by
        simp only [uniformPointsDotProductEq, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, t.starIdentity, t'.starIdentity, Int.cast_ne_zero]
        exact fun o => two_ne_zero (by linear_combination o : (2 : ℤ) = 0)) ⟨sub_mem t'.dualNumber_4.1 (zsmul_mem t.dualNumber_4.1 _), R.hMembership _⟩
      exact ⟨y'', z, f, t⟩, fun Y l ⟨y, a, d⟩ h u p x m => by
      exact_mod_cast (R.uniformPointsDotProductEq u x).symm.trans ((Submodule.span_le.2 (by
        rintro _ ⟨x, a, rfl⟩; exact (R.uniformPointsDotProductEq _ _).trans (Int.cast_eq_zero.2 (p x a))) : _ ≤ LinearMap.ker (R.w u))
        (constantCoeffEqAdd nd sc s c l a d h ⟨m, R.hMembership x⟩))⟩
omit sg in
theorem factorialBound [IsSimple ℂ 𝔥] (m : μ ∈ R.T 𝔥 ∧ IntermediateFieldBaseSubmoduleSum R.ω μ ∧ μ ≠ 0) (n : ¬ H ≤ 𝔥.normalizer) :
    4 ≤ finrank ℂ (maxTrivSubmodule ℂ 𝔥 𝔤) := by
  classical
  have s : ToSubmoduleSubgroupCondition 𝔥 := fun I l s => by
    rcases IsSimple.eq_bot_or_eq_top (⟨I.comap 𝔥.toSubmodule.subtype, fun {x z} a => s x x.2 z a⟩ : LieIdeal ℂ 𝔥) with z | z
    exacts [.inl (eq_bot_iff.2 fun x a => congrArg Subtype.val ((LieSubmodule.eq_bot_iff _).1 z ⟨x, l a⟩ a)),
      .inr fun x a => z.ge (LieSubmodule.mem_top (⟨x, a⟩ : 𝔥))]
  have c : ∀ x ∈ 𝔥 ⊓ H, (∀ z ∈ 𝔥, ⁅x, z⁆ = 0) → x = 0 := fun x a b =>
    congrArg Subtype.val (gam_2 (H := ⊤) (⟨x, a.1⟩ : 𝔥) ⟨trivial, trivial⟩ fun z _ => Subtype.ext (b z z.2))
  obtain ⟨v, y, a, q⟩ : ∃ v y, R.matrixDep_2 𝔥 v y ∧ Q R.ω y y ≠ 2 * g := by
    by_contra! q
    refine n fun x a => (𝔥.mem_normalizer_iff x).2 (R.mulEqSubring (p := 𝔥.toSubmodule.comap (ad ℂ 𝔤 x)) subgroupInProof_5.t fun k z b d w => ?_)
    change ⁅x, z⁆ ∈ 𝔥
    by_cases o : ∀ x ∈ 𝔥 ⊓ H, R.w (R.ω k) x = 0
    · exact R.differentiableOnIdentity x a z (sc z b fun x m => by rw [w x m, o x m, zero_smul]) ▸ zero_mem _
    push Not at o
    obtain ⟨x', p, o⟩ := o
    obtain ⟨y, f, t⟩ := triImpl nd sc b d w o p
    exact (submoduleInProof_377 E t.dualNumber_4.1 t.starIdentity (q _ _ ⟨_, _, t⟩)).2 z w x ⟨trivial, a⟩ ▸ 𝔥.smul_mem _ b
  obtain ⟨μ, J, o⟩ := E.rangeEqIdeal R.evalEqDerivative_2 (matrixDep_14 nd sc s c) m a q
  obtain ⟨v, e, f, -, -, -, -, ke⟩ := pre nd sc E s c o
  obtain ⟨y, -, num⟩ := o.num
  let L := Fintype.linearCombination ℂ fun k : {k // ∀ y ∈ J, R.ω k ⬝ᵥ y = 0} => R.B k
  let F := LinearMap.pi (fun p : Σ y : J, {k // Pt J y (R.ω k)} => R.B.coord p.2.1 ∘ₗ ad ℂ 𝔤 (e p.1)) ∘ₗ L
  have p := F.finrank_range_add_finrank_ker
  have q := (LinearMap.range F).finrank_le
  have r : finrank ℂ (LinearMap.ker F) ≤ finrank ℂ (maxTrivSubmodule ℂ 𝔥 𝔤).toSubmodule := LinearMap.finrank_le_finrank_of_injective
    (f := L.restrict fun a b x => ke a _ rfl (congrFun (LinearMap.mem_ker.1 b)) x x.2) fun a b q => Subtype.ext
      ((R.B.linearIndependent.comp _ Subtype.val_injective).fintypeLinearCombination_injective (congrArg Subtype.val q))
  simp only [cardIdentity_16, ← Nat.cast_sum] at num
  simp only [finrank_fintype_fun_eq_card, Fintype.card_sigma] at p q
  rw [Finset.sum_coe_sort J fun y => Fintype.card {k // Pt J y (R.ω k)}] at q
  exact le_trans (by omega) r
omit E in
theorem sMemEval (n : 𝔥 ≠ ⊤) (m : μ ∈ R.T 𝔥 ∧ IntermediateFieldBaseSubmoduleSum R.ω μ ∧ μ ≠ 0) (mvPolynomialInProof : R.ω k ≠ 0 ∧ R.ω k ⬝ᵥ μ = 0)
    (h : (∃ g d, matrixInProof_7 R.ω g d) ∨ ∃ Y : Set (ι → ℤ), Y ⊆ R.T 𝔥 ∧ (∃ y ∈ Y, y ≠ 0) ∧ (∀ x ∈ Y, IntermediateFieldBaseSubmoduleSum R.ω x) ∧
      (∀ v y, R.matrixDep_2 𝔥 v y → ∀ x ∈ Y, IntermediateFieldBaseSubmoduleSum R.ω (x - (v ⬝ᵥ x) • y) → x - (v ⬝ᵥ x) • y ∈ Y) ∧
      ((𝔥 ⊓ H).toSubmodule ≤ Submodule.span ℂ (R.ez '' Y) → H ≤ 𝔥)) : RangeIdentityLieSubalgebraCondition H 𝔥 := by
  by_contra G
  have m' : R.ez μ ∈ 𝔥 ⊓ H := ⟨m.1, R.hMembership _⟩
  have n' : R.ez μ ≠ 0 := fun z => m.2.2 (subringInProof_60 R.evalEqDerivative_2 (by simpa [z] using (R.matrixInProof_58 μ μ).symm : _ = _).le)
  obtain ⟨e, a, f, b, q⟩ : ∃ e ∈ 𝔥, ∃ f ∈ 𝔥, ⁅e, f⁆ ≠ 0 := by
    by_contra! q
    obtain ⟨i, p⟩ := Function.ne_iff.1 mvPolynomialInProof.1
    refine G (R.notForallUse m' n' (𝔯 := zeroLocusGt {R.ez μ}) (e := R.ez (Pi.single i 1)) (f := R.B k) (fun z a b => lieSubalgebra_3 z trivial fun y _ =>
      LinearMap.congr_fun (R.B.ext (f₂ := 0) fun j => by_contra fun o => o (b _ ?_)) y) ?_ ?_ ?_
      (fun x a z b => (zeroLocusGt _).lie_mem (by rintro _ rfl; exact q _ m.1 _ a) b) fun z a => a _ rfl)
    · rintro _ rfl
      have := cardFactorial (R.ez μ) z (R.B j)
      rw [a _ rfl, R.wt _ _ m'.2, map_smul, map_zero, LinearMap.zero_apply, zero_eq_neg, smul_eq_zero] at this
      rw [R.wt _ _ m'.2, this.resolve_right o, zero_smul]
    · rintro _ rfl; exact R.differentiableOnIdentity _ m'.2 _ (R.hMembership _)
    · rintro _ rfl; simp [R.wt _ _ m'.2, uniformPointsDotProductEq, mvPolynomialInProof.2]
    simpa [R.wt _ _ (R.hMembership _), uniformPointsDotProductEq, R.B.ne_zero] using p
  have c : ∀ x ∈ 𝔥 ⊓ H, (∀ z ∈ 𝔥, ⁅x, z⁆ = 0) → x = 0 := fun x m p => by_contra fun d => G (R.notForallUse m d nd a b q subgroupInProof_5 p)
  have adj : ∀ x ∈ 𝔥 ⊓ H, (∀ v y, R.matrixDep_2 𝔥 v y → ∃ n : ℤ, R.w v x = n) → ∀ k, ∃ n : ℤ, R.w (R.ω k) x = n := fun x m p k =>
    by_contra fun d => G (use m (not_exists.1 d) nd a b q subgroupInProof_5 (R.mulEqSubring subgroupInProof_5.t fun k z a d w => by
      obtain ⟨n, o⟩ : ∃ n : ℤ, R.w (R.ω k) x = n := by_contra fun o =>
        let ⟨y, f, t⟩ := triImpl nd sc a d w (fun z => o ⟨0, by simpa using z⟩) m; o (p _ y ⟨_, f, t⟩)
      exact Submodule.mem_iSup_of_mem n (End.mem_eigenspace_iff.2 (o ▸ w x m))))
  have s := toSubmoduleEqBotIff nd sc G c R
  have S := matrixDep_14 (R := R) nd sc s c
  refine n (submoduleMembership_2 nd adj ?_)
  rcases h with ⟨g, d, E⟩ | ⟨Y, l, ⟨y, a, d⟩, p, r, o⟩
  · exact ackMembership nd adj sc sg E m' n' fun v y a => by_contra fun o => let ⟨_, _, o⟩ := E.rangeEqIdeal R.evalEqDerivative_2 S m a o; G (starIdentity nd sc sg E s c o)
  exact o (constantCoeffEqAdd nd sc s c l a d fun v y a x b => r v y a x b (S.aevalEqZero a (l b) (p x b)).1)

end SubmoduleMatrixCondition
end PureShimura.LT.R

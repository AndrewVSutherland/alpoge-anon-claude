import P.PureShimuraVarieties.ProjectiveEmbeddings.AMemAlgebraicClosure
import P.PureShimuraVarieties.GeneralPosition.MvPolynomialEqEval
import P.PureShimuraVarieties.GeneralPosition.GeneralPosition

set_option autoImplicit false
noncomputable section
namespace PureShimura.IdealMvPolynomialCondition_12
open MvPolynomial Set
open SiegelModularVarieties.F hiding ClosedImpl Subvariety dim defect Optimal chains
open SiegelModularVarieties (IdealIndRenameBindData)
open SubdomainZilberPink.DiffContDiffOnDifferentiableOnData (closedIffMvPolynomial UniformlyEncardCondition)
variable {A κ : Type} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)} {subMembershipSubalgebra setInProof_3 : Set A → Prop} {V S : Set A}

abbrev PrimrecConstCondition (subMembershipSubalgebra : Set A → Prop) (V : Set A) : Set A → Prop := Maximal fun S => subMembershipSubalgebra S ∧ S ⊆ V
theorem closedInProof_17 (h : 𝓕 ⊆ 𝓕') (c : SiegelModularVarieties.F.ClosedImpl X 𝓕 V) : SiegelModularVarieties.F.ClosedImpl X 𝓕' V := c.imp fun _ a => ⟨a.1.trans h, a.2⟩
theorem submoduleMatrixClosedConditionSubset (θ : A → κ → ℂ) {K K' : Set ℂ} (h : K ⊆ K') : mvPolynomialIsHomogeneous_3 θ K ⊆ mvPolynomialIsHomogeneous_3 θ K' :=
  fun _ ⟨k, P, a, b, c⟩ => ⟨k, P, a, fun m => h (b m), c⟩
section
variable (n1 : submoduleMatrix) (n : EmptyClosedUnionDimData X 𝓕)
include n1 n
theorem finitePlaceMaximalIdealInjEq {W W'} (a : SiegelModularVarieties.F.Subvariety X 𝓕 W) (b : SiegelModularVarieties.F.Subvariety X 𝓕 W') (l : W ⊆ W') (d : SiegelModularVarieties.F.dim X 𝓕 W' ≤ SiegelModularVarieties.F.dim X 𝓕 W) : W = W' :=
  by_contra fun e => (((n1 _ _ _ n).2.2.2.2 W a).2 W' b (l.ssubset_of_ne e)).not_ge d
theorem sInfDim (s : ClosedConditionIsLeastCondition X 𝓕 subMembershipSubalgebra) (h : PrimrecConstCondition subMembershipSubalgebra V S) : SiegelModularVarieties.F.Optimal X 𝓕 subMembershipSubalgebra V S := ⟨s.1 S h.1.1, h.1.2, fun W w l u => by
  have a : sInf {m | ∃ T, subMembershipSubalgebra T ∧ S ⊆ T ∧ SiegelModularVarieties.F.dim X 𝓕 T = m} ≤ SiegelModularVarieties.F.dim X 𝓕 S := Nat.sInf_le ⟨S, h.1.1, subset_rfl, rfl⟩
  obtain ⟨T₀, t₀, -⟩ := s.2 W w
  obtain ⟨T, t1, t2, t3Impl⟩ := Nat.sInf_mem (s := {m | ∃ T, subMembershipSubalgebra T ∧ W ⊆ T ∧ SiegelModularVarieties.F.dim X 𝓕 T = m}) ⟨_, T₀, t₀.1, t₀.2, rfl⟩
  have : SiegelModularVarieties.F.dim X 𝓕 W < SiegelModularVarieties.F.dim X 𝓕 T := not_le.1 fun d => l.2 (h.2 ⟨finitePlaceMaximalIdealInjEq n1 n w (s.1 T t1) t2 d ▸ t1, u⟩ l.1)
  unfold SiegelModularVarieties.F.defect
  omega⟩
theorem valuationBoundDistinct (s : ∀ S, subMembershipSubalgebra S → SiegelModularVarieties.F.Subvariety X 𝓕 S) (h : subMembershipSubalgebra S) (l : S ⊆ V) : ∃ Q, PrimrecConstCondition subMembershipSubalgebra V Q ∧ S ⊆ Q := by
  have valuationLePow : BddAbove (SiegelModularVarieties.F.dim X 𝓕 '' {T | (subMembershipSubalgebra T ∧ T ⊆ V) ∧ S ⊆ T}) :=
    ⟨SiegelModularVarieties.F.dim X 𝓕 X, forall_mem_image.2 fun T t => (n1 _ _ _ n).2.2.2.1 _ _ (closedIffMvPolynomial.1 (s T t.1.1).1).1⟩
  obtain ⟨Q, ⟨a, b⟩, e⟩ := Nat.sSup_mem ⟨_, mem_image_of_mem _ (show S ∈ {T | (subMembershipSubalgebra T ∧ T ⊆ V) ∧ S ⊆ T} from ⟨⟨h, l⟩, subset_rfl⟩)⟩ valuationLePow
  exact ⟨Q, ⟨a, fun T t u => (finitePlaceMaximalIdealInjEq n1 n (s Q a.1) (s T t.1) u ((le_csSup valuationLePow ⟨T, ⟨t, b.trans u⟩, rfl⟩).trans e.ge)).ge⟩, b⟩
theorem biUnionSubset_2 (s : ∀ S, subMembershipSubalgebra S → SiegelModularVarieties.F.Subvariety X 𝓕 S) {𝒞 : Set (Set A)} (f : 𝒞.Finite) (c : ∀ Y ∈ 𝒞, SiegelModularVarieties.F.ClosedImpl X 𝓕 Y ∧ Y ⊆ V)
    (h : ∀ Y ∈ 𝒞, {S | PrimrecConstCondition subMembershipSubalgebra Y S}.Finite) (u : ∀ S, subMembershipSubalgebra S → S ⊆ V → S ⊆ ⋃₀ 𝒞) : {S | PrimrecConstCondition subMembershipSubalgebra V S}.Finite :=
  (f.biUnion h).subset fun S a =>
    let ⟨Y, y, l⟩ := ((n1 _ _ _ n).2.2.1 𝒞 f fun Y y => (c Y y).1).2 S (s S a.1.1) (u S a.1.1 a.1.2)
    mem_biUnion y ⟨⟨a.1.1, l⟩, fun _ t => a.2 ⟨t.1, t.2.trans (c Y y).2⟩⟩
theorem subgroupClosedCondition (s : ∀ S, subMembershipSubalgebra S → SiegelModularVarieties.F.Subvariety X 𝓕 S) (v : SiegelModularVarieties.F.ClosedImpl X 𝓕 V)
    (h : ∀ Y, SiegelModularVarieties.F.Subvariety X 𝓕 Y → Y ⊆ V → {S | PrimrecConstCondition subMembershipSubalgebra Y S}.Finite) : {S | PrimrecConstCondition subMembershipSubalgebra V S}.Finite :=
  biUnionSubset_2 n1 n s ((n1 _ _ _ n).2.1 V v).1 (fun _ y => ⟨y.1.1.1, y.1.2⟩) (fun Y y => h Y y.1.1 y.1.2)
    fun _ _ l => l.trans ((n1 _ _ _ n).2.1 V v).2.le
variable {G : Type} [Group G] {a : G → A → A} {Λ : Subgroup G} (c : UniformlyEncardCondition a Λ X 𝓕 𝓕') (s : ∀ S, subMembershipSubalgebra S → SiegelModularVarieties.F.Subvariety X 𝓕 S)
  (s2 : ∀ S', setInProof_3 S' ↔ ∃ S, subMembershipSubalgebra S ∧ S' = inrBound a ⊤ S)
include c s s2
theorem closedConditionWInclusion (n' : EmptyClosedUnionDimData X 𝓕') (s1 : ∀ S, subMembershipSubalgebra S → ∀ γ, subMembershipSubalgebra (a γ '' S))
    (h : ∀ V, SiegelModularVarieties.F.Subvariety X 𝓕' V → {S | PrimrecConstCondition setInProof_3 V S}.Finite) (V₀) (v₀ : SiegelModularVarieties.F.Subvariety X 𝓕 V₀) : {S | PrimrecConstCondition subMembershipSubalgebra V₀ S}.Finite := by
  by_contra supportLeLog
  obtain ⟨V, ⟨v, hV⟩, m⟩ := n.wf {V | SiegelModularVarieties.F.Subvariety X 𝓕 V ∧ ¬ {S | PrimrecConstCondition subMembershipSubalgebra V S}.Finite} ⟨V₀, v₀, supportLeLog⟩ fun _ u => u.1.1
  choose! f f1 f2 using fun S' => (s2 S').1
  have i := (n1 _ _ _ n).1
  have ssImpl := fun {W} (w : SiegelModularVarieties.F.Subvariety X 𝓕 W) => SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.wInclusion c.act (closedIffMvPolynomial.1 w.1).1
  refine hV (biUnionSubset_2 n1 n s (((h _ (c.intermediateFieldGt v)).biUnion fun S' u => (c.arrGt _ (s _ (f1 S' u.1.1)).1).1).image (V ∩ ·)) ?_ ?_ ?_)
  · rintro _ ⟨T, t, rfl⟩
    obtain ⟨S', u, γ, -, rfl⟩ := mem_iUnion₂.1 t
    exact ⟨i _ _ v.1 (s _ (s1 _ (f1 S' u.1.1) γ)).1, inter_subset_left⟩
  · rintro _ ⟨T, t, rfl⟩
    obtain ⟨S', u, γ, -, rfl⟩ := mem_iUnion₂.1 t
    have w := s1 _ (f1 S' u.1.1) γ
    refine subgroupClosedCondition n1 n s (i _ _ v.1 (s _ w).1) fun Y y l => by_contra fun z => hV ?_
    have l' := (m ⟨y, z⟩ (l.trans inter_subset_left)).trans (l.trans inter_subset_right)
    have := c.strict n.wf v.1 (s _ w) l' (fun _ ⟨x, x1, x2Impl⟩ => u.1.2 ((f2 S' u.1.1).ge ⟨γ, trivial, x, x1, x2Impl.symm⟩))
    exact (finite_singleton _).subset fun S b => (b.1.2.trans l').antisymm (b.2 ⟨w, this⟩ (b.1.2.trans l'))
  · intro S b l x u
    obtain ⟨Q, q, l'⟩ := valuationBoundDistinct n1 n' (subMembershipSubalgebra := setInProof_3) (fun S' t => (f2 S' t).symm ▸ c.intermediateFieldGt (s _ (f1 S' t))) ((s2 _).2 ⟨S, b, rfl⟩)
      (SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.inrBoundInclusion l)
    obtain ⟨γ, -, y, y1Impl, y2⟩ := (f2 Q q.1.1).le (l' (ssImpl (s S b) u))
    exact ⟨_, ⟨_, mem_biUnion q ⟨γ, trivial, rfl⟩, rfl⟩, l u, y, y1Impl, y2.symm⟩
theorem imageInrBound (h : ∀ V, SiegelModularVarieties.F.Subvariety X 𝓕 V → {S | PrimrecConstCondition subMembershipSubalgebra V S}.Finite) (v : SiegelModularVarieties.F.ClosedImpl X 𝓕' V) : {S | PrimrecConstCondition setInProof_3 V S}.Finite :=
  ((subgroupClosedCondition n1 n s ((c.cl V).1 v).1 fun Y y _ => h Y y).image (inrBound a ⊤)).subset fun S' b => by
    obtain ⟨S, u, rfl⟩ := (s2 S').1 b.1.1
    obtain ⟨Q, q, l⟩ := valuationBoundDistinct n1 n s u ((SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.wInclusion c.act (closedIffMvPolynomial.1 (s S u).1).1).trans b.1.2)
    exact ⟨Q, q, (b.2 ⟨(s2 _).2 ⟨Q, q.1.1, rfl⟩, (SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.inrBoundInclusion q.1.2).trans ((c.cl V).1 v).2.le⟩ (SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.inrBoundInclusion l)).antisymm
      (SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.inrBoundInclusion l)⟩
end

theorem logHeightBound (C : ℝ) (c k : ℕ) : ∃ D : ℕ, ∀ d : ℕ, (d : ℝ) ≤ C * ((c * d ^ k + 1 : ℕ) : ℝ) ^ ((k + 1 + 1 : ℕ) : ℝ)⁻¹ → d ≤ D := by
  refine ⟨⌈C⌉₊ ^ (k + 1 + 1) * (c + 1), fun d h => ?_⟩
  obtain rfl | d0 := d.eq_zero_or_pos
  · exact Nat.zero_le _
  have := pow_le_pow_left₀ d.cast_nonneg (h.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))) (k + 1 + 1)
  rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) (by omega)] at this
  have t : d ^ (k + 1 + 1) ≤ ⌈C⌉₊ ^ (k + 1 + 1) * (c * d ^ k + 1) := by exact_mod_cast this
  have p := pow_pos d0 k
  refine le_of_mul_le_mul_right (((pow_succ' d k).ge.trans (Nat.pow_le_pow_right d0 (Nat.le_succ _))).trans (t.trans ?_)) p
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (by nlinarith)
variable {θ : A → κ → ℂ} {p q : A} {σ : ℂ ≃+* ℂ}
theorem invNeZeroSmulSmul {x y : κ → ℂ} (h : IdealIndRenameBindData x y) : IdealIndRenameBindData y x :=
  let ⟨s, a, e⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem mulNeZeroSmulSmul {x y z : κ → ℂ} (h : IdealIndRenameBindData x y) (h' : IdealIndRenameBindData y z) : IdealIndRenameBindData x z :=
  let ⟨s, a, e⟩ := h; let ⟨t, b, e'⟩ := h'; ⟨t * s, mul_ne_zero b a, by rw [e', e, mul_smul]⟩
theorem impMulDivMulLeft {E d} {x y : κ → ℂ} (h : IntermediateFieldFiniteDimensional E d x) (e : IdealIndRenameBindData x y) : IntermediateFieldFiniteDimensional E d y := by
  obtain ⟨s, a, rfl⟩ := e
  exact h.imp fun L b => ⟨b.1, b.2.1, fun i j => (congrArg (· ∈ L) (mul_div_mul_left (x j) (x i) a)).mpr (b.2.2 i j)⟩
theorem invNeZeroDivEqInvMul_2 {c₀} (h : θ p c₀ ≠ 0) : IdealIndRenameBindData (θ p) (totalDegreeEqAeval θ c₀ p) := ⟨_, inv_ne_zero h, funext fun _ => div_eq_inv_mul _ _⟩
theorem evalIff_28 {x y : κ → ℂ} (e : IdealIndRenameBindData x y) {P : MvPolynomial κ ℂ} {k} (h : P.IsHomogeneous k) : eval y P = 0 ↔ eval x P = 0 := by
  obtain ⟨s, a, rfl⟩ := e
  rw [RelAevalAllRelData.mvPolynomialIdentity_2 h, mul_eq_zero, or_iff_right (pow_ne_zero _ a)]
theorem conjEqQ (h : ClosedConditionDimCondition_2 X θ σ p q) : ClosedConditionDimCondition_2 X θ σ.symm q p := by
  obtain ⟨a, b, s, c, e⟩ := h
  exact ⟨b, a, invNeZeroSmulSmul ⟨σ.symm s, (map_ne_zero _).2 c, funext fun i => by simp [e]⟩⟩
theorem evalIff_62 (h : ClosedConditionDimCondition_2 X θ σ p q) {P : MvPolynomial κ ℂ} {k} (a : P.IsHomogeneous k) :
    eval (θ q) (map σ.toRingHom P) = 0 ↔ eval (θ p) P = 0 := by
  rw [evalIff_28 h.2.2 (a.map _), ← σ.map_eq_zero_iff (x := eval (θ p) P)]
  exact Eq.congr_left (map_eval σ.toRingHom (θ p) P).symm
theorem yMemDetLog (h : ClosedConditionDimCondition_2 X θ σ p q) {x y} (h' : ClosedConditionDimCondition_2 X θ σ x y) (m : x ∈ detLog X θ AlgebraicNumbersImpl p) : y ∈ detLog X θ AlgebraicNumbersImpl q := ⟨h'.2.1, by
  rintro _ ⟨k, P, a, b, rfl⟩ z
  exact (evalIff_62 (conjEqQ h') a).1 (m.2 _ ⟨k, _, a.map _, fun μ => by
    rw [coeff_map]
    exact mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 (b μ)).algHom σ.symm.toRingHom.toRatAlgHom), rfl⟩
    ((evalIff_62 (conjEqQ h) a).2 z))⟩
theorem detLogIff {E : Subfield ℂ} (h : SiegelModularVarieties.F.ClosedImpl X (mvPolynomialIsHomogeneous_3 θ E) V) (c₀ : κ) {w : ℕ} (j : Fin w → κ) {t : Fin w → ℂ}
    (ht : ∀ i, t i ∈ E) : SiegelModularVarieties.F.ClosedImpl X (mvPolynomialIsHomogeneous_3 θ E) {τ ∈ V | ∀ i, θ τ (j i) = t i * θ τ c₀} := by
  classical
  refine closedIffMvPolynomial.2 ⟨fun _ a => (closedIffMvPolynomial.1 h).1 a.1, fun x a b => ?_⟩
  by_cases v : x ∈ V
  · obtain ⟨i, e⟩ := not_forall.1 fun e => b ⟨v, e⟩
    refine ⟨_, ⟨1, MvPolynomial.X (j i) - C (t i) * MvPolynomial.X c₀, (isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _),
      fun m => ?_, rfl⟩, by simpa [sub_eq_zero] using e, fun y u => by simp [u.2 i]⟩
    rw [coeff_sub, coeff_C_mul, coeff_X, coeff_X]
    refine E.sub_mem ?_ (E.mul_mem (ht i) ?_) <;> split_ifs
    all_goals first | exact E.one_mem | exact E.zero_mem
  · exact ((closedIffMvPolynomial.1 h).2 x a v).imp fun f u => ⟨u.1, u.2.1, fun y z => u.2.2 y z.1⟩
end PureShimura.IdealMvPolynomialCondition_12

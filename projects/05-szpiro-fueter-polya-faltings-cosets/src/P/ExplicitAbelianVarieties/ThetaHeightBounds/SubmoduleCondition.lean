import P.ExplicitAbelianVarieties.TorsionGaloisAction.ToFunMapAdd
import P.ExplicitAbelianVarieties.TorsionGaloisAction.AlgebraicClosureCondition
import P.ExplicitAbelianVarieties.ThetaHeightBounds.ActionF
import P.ExplicitAbelianVarieties.ThetaHeightBounds.SizeBound

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Filter

variable {g : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : FinInProof (Fin g) →
    ℂ} {a a' l t : ExplicitBoundsCarrier (Fin g)} {n : ℕ}

abbrev SubmoduleCarrier_2 (g : ℕ) : Type := ExplicitBoundsCarrier (Fin g) ⧸ submoduleInProof_55 (Fin g)

def NullCondition (σ : RingAut ℂ) (u : AddMonoid.End (SubmoduleCarrier_2 g)) (F F' : FinInProof (Fin g) → ℂ) :
    Prop :=
  ∀ n ≠ 0, ∀ a a', n • a ∈ submoduleInProof_55 _ → MatrixAlgCondition u (2 * n) a a' →
    σ (F (explicitBounds_6 a)) = F' (explicitBounds_6 a')

def SubmoduleCondition_60 (σ : RingAut ℂ) (u : AddMonoid.End (SubmoduleCarrier_2 g)) : Prop :=
  ∀ n ≠ 0, ∀ a a' b b', n • a ∈ submoduleInProof_55 _ → n • b ∈ submoduleInProof_55 _ →
    MatrixAlgCondition u (2 * n) a a' → MatrixAlgCondition u (2 * n) b b' →
    σ (expInProof_3 (explicitBounds_7 a b : ℚ)) = expInProof_3 (explicitBounds_7 a' b' : ℚ)

theorem MatrixAlgCondition.targetNonneg {u : AddMonoid.End (SubmoduleCarrier_2 g)} {m : ℕ} (h : MatrixAlgCondition u m a a')
    (m₀ : m ≠ 0)
    (ha : n • a ∈ submoduleInProof_55 _) : n • a' ∈ submoduleInProof_55 _ := by
  have k : ∀ x : ExplicitBoundsCarrier (Fin g),
    (n * m) • (((m : ℚ)⁻¹ • x : ExplicitBoundsCarrier (Fin g)) : SubmoduleCarrier_2 g) =
    (n • x : ExplicitBoundsCarrier (Fin g)) := fun x => by
    rw [← QuotientAddGroup.mk_nsmul, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ m,
      smul_inv_smul₀ (Nat.cast_ne_zero.2 m₀)]
  rw [← QuotientAddGroup.eq_zero_iff, ← k, ← show _ = _ from h, ← map_nsmul, k,
    (QuotientAddGroup.eq_zero_iff _).2 ha, map_zero]

theorem existsQuotientAddGroupMkSurjective (u : AddMonoid.End (SubmoduleCarrier_2 g)) (n₀ : n ≠ 0) (a : ExplicitBoundsCarrier (Fin g)) :
    ∃ a', MatrixAlgCondition u n a a' := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (u ((n : ℚ)⁻¹ • a : ExplicitBoundsCarrier (Fin g)))
  exact ⟨(n : ℚ) • x, by rw [MatrixAlgCondition, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀), hx]⟩

private theorem dotProductEq_10 (a b : ExplicitBoundsCarrier (Fin g)) :
    ((explicitBounds (explicitBounds_6 a) (explicitBounds_6 b) : ℝ) : ℂ) = (explicitBounds_7 a b : ℚ) := by
  simp [explicitBounds, explicitBounds_7, explicitBounds_6, dotProduct]

private theorem deepEq (a : ExplicitBoundsCarrier (Fin g)) :
    ((2 : ℕ) : ℝ) • explicitBounds_6 a = explicitBounds_6 (2 • a) := by
  ext <;> simp [explicitBounds_6]

private theorem mulIdentity_729 (c d : ℕ) (a b : ExplicitBoundsCarrier (Fin g)) :
    explicitBounds_7 (c • a) (d • b) = c * d * explicitBounds_7 a b := by
  simp only [explicitBounds_7, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  ring

private theorem castAddMulOneEq {x y : ℚ} (z : ℤ) (h : x = y + 2 * z) : expInProof_3 x = expInProof_3 y := by
  rw [h, Rat.cast_add, expIdentity_4, show ((2 * z : ℚ) : ℂ) = 2 * z by
    push_cast; rfl, expEqOne_3, mul_one]

private theorem addIdentity_655 (a b : ExplicitBoundsCarrier (Fin g)) (F : FinInProof (Fin g) → ℂ) :
    expDifferentiable 1 (explicitBounds_6 a) (expDifferentiable 1 (explicitBounds_6 b) F) = expInProof_3
      (explicitBounds_7 b a : ℚ) • expDifferentiable 1 (explicitBounds_6 (a + b)) F := by
  rw [expIdentity_14, explicitBoundsIdentity_7, dotProductEq_10,
    Complex.ofReal_one, one_mul]

private theorem fIdentity_65 (h : ExpDifferentiableExplicitBounds Ω (submoduleInProof_55 _) F)
    (hl : l ∈ submoduleInProof_55 _) : expDifferentiable 1 (explicitBounds_6 (2 • l)) F = F := by
  obtain ⟨ε, e, k⟩ := h.2 l hl
  have : expDifferentiable 1 (explicitBounds_6 l) (ε • F) = ε • expDifferentiable 1 (explicitBounds_6 l) F :=
    funext fun _ => mul_left_comm _ _ _
  have z : explicitBounds_7 l l = 0 := by linarith [dotProductCommEq_2 l l]
  rw [two_nsmul, ← one_smul ℂ (expDifferentiable _ _ _), ← expEqOne, ← Rat.cast_zero, ← z,
    ← addIdentity_655, k, this, k, smul_smul, ← sq,
    e, one_smul]

private theorem powGt_55 (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω) (h : ExpDifferentiableExplicitBounds Ω
    (submoduleInProof_55 _) F) (ht : 2 • t ∈ submoduleInProof_55 _) :
    ActionCondition Ω (submoduleInProof_55 _) (2 ^ 2) fun x =>
      expDifferentiable 1 (explicitBounds_6 t) F (((2 : ℕ) : ℝ) • x) := by
  refine ⟨?_, fun l hl => funext fun x => ?_⟩
  · obtain ⟨f, d, hf⟩ := h.1.expDifferentiable mvPowerSeriesPderiv (explicitBounds_6 t)
    refine ⟨fun z => f ((2 : ℂ) • z), by fun_prop, fun x => ?_⟩
    have c : ∀ y : Fin g → ℝ, explicitBounds_5 (((2 : ℕ) : ℝ) • y) = (2 : ℂ) • explicitBounds_5 y :=
      fun y => funext fun i => by simp [explicitBounds_5]
    have p : explicitBounds_3 Ω (((2 : ℕ) : ℝ) • x) = (2 : ℂ) • explicitBounds_3 Ω x := by
      rw [explicitBounds_3, explicitBounds_3, Prod.smul_fst, Prod.smul_snd, c, c, mulVec_smul, smul_add]
    beta_reduce
    rw [hf, p, Prod.smul_fst, c, smul_dotProduct, dotProduct_smul]
    congr 2
    simp only [smul_eq_mul]
    push_cast
    ring
  · obtain ⟨s, -, hs, -⟩ := existsIffSubmoduleDotProduct ht hl
    have : expDifferentiable 1 (explicitBounds_6 (2 • l)) (expDifferentiable 1 (explicitBounds_6 t) F) =
      expDifferentiable 1 (explicitBounds_6 t) F := by
      conv_rhs => rw [← fIdentity_65 h hl]
      rw [addIdentity_655, addIdentity_655, add_comm, castAddMulOneEq s]
      have a := mulIdentity_729 2 1 t l
      have b := mulIdentity_729 1 2 t l
      rw [one_smul] at a b
      rw [dotProductCommEq_2 (2 • l), ← hs, a, b]
      push_cast
      ring
    conv_rhs => rw [← this]
    rw [expDifferentiable, expDifferentiable, expDifferentiable, expDifferentiable, smul_add, deepEq]
    congr 2
    rw [← deepEq]
    simp only [explicitBounds, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    push_cast
    ring

private theorem valuedLeMultiplicative (U : ℕ → ExplicitBoundsCarrier (Fin g) →ₗ[ℚ] ExplicitBoundsCarrier (Fin g)) (hU : ∀ N,
    ∀ l ∈ submoduleInProof_55 _, U N l ∈ submoduleInProof_55 _) :
    ∃ u : AddMonoid.End (SubmoduleCarrier_2 g), ∀ n ≠ 0, ∀ a a', MatrixAlgCondition u n a a' →
      ∀ᶠ N in hyperfilter ℕ, ∃ l ∈ submoduleInProof_55 _, a' = U N a + n • l := by
  let W (N) : SubmoduleCarrier_2 g →+ SubmoduleCarrier_2 g :=
    QuotientAddGroup.map _ _ (U N).toAddMonoidHom (hU N)
  choose u hu using fun y : SubmoduleCarrier_2 g => show ∃ z, ∀ᶠ N in hyperfilter ℕ, W N y = z by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨m, m₀, hm⟩ := mNeSubmodule a
    obtain ⟨z, -, hz⟩ := ((hyperfilter ℕ).eventually_exists_mem_iff (P := fun z N => W N a = z)
      (submoduleLePow_8 (g := g) m₀).1).1 (.of_forall fun N =>
        ⟨_, show m • W N a = 0 by
        rw [← map_nsmul, ← QuotientAddGroup.mk_nsmul, (QuotientAddGroup.eq_zero_iff _).2 hm,
          map_zero], rfl⟩)
    exact ⟨z, hz⟩
  refine ⟨AddMonoidHom.mk' u fun x y => ?_, fun n n₀ a a' h =>
    (hu ((n : ℚ)⁻¹ • a : ExplicitBoundsCarrier (Fin g))).mono fun N k => ?_⟩
  · obtain ⟨N, p, q, r⟩ := ((hu x).and ((hu y).and (hu (x + y)))).exists
    rw [← p, ← q, ← r, map_add]
  · refine ⟨_, QuotientAddGroup.eq_iff_sub_mem.1 (k.trans h).symm, ?_⟩
    change _ = _ + n • (_ - U N _)
    rw [map_smul, ← smul_sub, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀),
      add_sub_cancel]

theorem lamIffDerivation (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω) (σ : RingAut ℂ) :
    ∃ Ω' u, IsSymmPosDefCondition Ω' ∧ SubmoduleCondition_60 σ u ∧ ∀ t, 2 • t ∈ submoduleInProof_55 _ →
    ∃ F', ActionCondition Ω' (submoduleInProof_55 _) (2 ^ 2) F' ∧ NullCondition σ u (isOfFinOrderEqValuationIdentity Ω 2 t) F' := by
  obtain ⟨Ω', F, s, sec, k⟩ := submoduleDistinct_6 mvPowerSeriesPderiv σ
  choose U keep hU using fun N : ℕ => k N.factorial N.factorial_ne_zero
  obtain ⟨u, hu⟩ := valuedLeMultiplicative U keep
  have deep : ∀ a : ExplicitBoundsCarrier (Fin g), ∀ᶠ N :
    ℕ in hyperfilter ℕ, N.factorial • a ∈ submoduleInProof_55 _ := fun a => by
    obtain ⟨m, m₀, hm⟩ := mNeSubmodule a
    refine Nat.hyperfilter_le_atTop ((eventually_ge_atTop m).mono fun N h => ?_)
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero m₀) h
    rw [hc, mul_nsmul]
    exact nsmul_mem hm c
  have int : ∀ N {n : ℕ} {a l}, n • a ∈ submoduleInProof_55 _ → l ∈ submoduleInProof_55 _ → ∃ z : ℤ,
    explicitBounds_7 ((2 * n) • l) (U N a) = 2 * z := by
    intro N n a l ha hl
    obtain ⟨z, -, hz, -⟩ := existsIffSubmoduleDotProduct hl (keep N _ ha)
    refine ⟨z, ?_⟩
    rw [← hz, map_nsmul, ← one_smul ℕ (U N a), mulIdentity_729, one_smul, ← one_smul ℕ l, mulIdentity_729,
      one_smul]
    push_cast
    ring
  refine ⟨Ω', u, s, fun n n₀ a a' b b' ha hb p q => ?_, fun t ht => ?_⟩
  · obtain ⟨N, ⟨⟨l, hl, rfl⟩, m, hm, rfl⟩, d, d'⟩ := (((hu _ (by positivity) _ _ p).and
      (hu _ (by positivity) _ _ q)).and ((deep a).and (deep b))).exists
    obtain ⟨x, hx⟩ := int N hb hl
    obtain ⟨y, hy⟩ := int N ha hm
    obtain ⟨z, -, hz, -⟩ := existsIffSubmoduleDotProduct hl hm
    have w := mulIdentity_729 (2 * n) (2 * n) l m
    rw [(hU N a d).2 b d', eq_comm]
    refine castAddMulOneEq (x - y + 2 * n * n * z) ?_
    rw [dotProductCommEq_2] at hy
    simp only [explicitBoundsIdentity_9, map_add, LinearMap.add_apply] at hx hy hz w ⊢
    push_cast at w ⊢
    rw [w, hx, hz]
    linear_combination -hy
  obtain ⟨t', p⟩ := existsQuotientAddGroupMkSurjective u (n := 2 * 2) (by decide) t
  have form := powGt_55 s sec (p.targetNonneg (by decide) ht)
  refine ⟨_, form, fun n n₀ a a' ha q => ?_⟩
  obtain ⟨N, ⟨⟨l, hl, rfl⟩, m, hm, rfl⟩, d, d', d''⟩ := (((hu _ (by decide) _ _ p).and
    (hu _ (by positivity) _ _ q)).and ((deep t).and ((deep (2 • a)).and (deep (2 • a + t))))).exists
  obtain ⟨x, hx⟩ := int N ht hl
  obtain ⟨y, hy⟩ := int N ha hm
  have shift := congrFun (form.2 _ (nsmul_mem hm (2 * n))) (explicitBounds_6 (U N a))
  rw [expDifferentiable, dotProductEq_10, hy,
    show expInProof_3 (((2 ^ 2 : ℕ) : ℝ) * ((2 * y : ℚ) : ℂ)) = 1 from
    (congrArg expInProof_3 (by push_cast; ring)).trans (expEqOne_3 (4 * y)), one_mul,
      ← explicitBoundsIdentity_7] at shift
  have move := addIdentity_655 (U N t) ((2 * 2) • l) F
  rw [castAddMulOneEq (y := 0) x (by rw [hx, zero_add]), Rat.cast_zero, expEqOne, one_smul,
    mul_smul,
    fIdentity_65 sec (nsmul_mem hl 2), ← mul_smul] at move
  rw [shift, ← move, isOfFinOrderEqValuationIdentity, deepEq, deepEq, expDifferentiable, expDifferentiable,
    dotProductEq_10, dotProductEq_10, Complex.ofReal_one, one_mul,
    one_mul,
    ← explicitBoundsIdentity_7, ← explicitBoundsIdentity_7, map_mul, (hU N t d).2 _ d', (hU N _ d'').1,
      map_add, map_nsmul]

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {g n : ℕ} {σ τ : RingAut ℂ} {u v : AddMonoid.End (SubmoduleCarrier_2 g)}
    {F G H : FinInProof (Fin g) → ℂ}
  {a a' a'' : ExplicitBoundsCarrier (Fin g)}

private theorem MatrixAlgCondition.right (h : MatrixAlgCondition (v * u) n a a'') (k : MatrixAlgCondition u n a a') : MatrixAlgCondition v n a' a'' :=
  (congrArg v k).symm.trans h

private theorem MatrixAlgCondition.computableGtReverse (h : MatrixAlgCondition v n a a') (one : u * v = 1) : MatrixAlgCondition u n a' a :=
  MatrixAlgCondition.right (one ▸ rfl) h

private theorem NullCondition.mul (h : NullCondition τ v G H) (k : NullCondition σ u F G) :
    NullCondition (τ * σ) (v * u) F H := by
  intro n n₀ a a'' ha p
  obtain ⟨a', q⟩ := existsQuotientAddGroupMkSurjective u (mul_ne_zero two_ne_zero n₀) a
  rw [RingAut.mul_apply, k n n₀ a a' ha q, h n n₀ a' a'' (q.targetNonneg (by
    positivity) ha) (p.right q)]

private theorem NullCondition.fderivIdentity (h : NullCondition σ u F G) (one : u * v = 1) : NullCondition σ⁻¹ v G F :=
    fun n n₀ a a' ha p => by
  rw [← h n n₀ a' a (p.targetNonneg (by positivity) ha) (p.computableGtReverse one)]
  exact σ.symm_apply_apply _

private theorem SubmoduleCondition_60.mul (h : SubmoduleCondition_60 τ v) (k : SubmoduleCondition_60 σ u) :
    SubmoduleCondition_60 (τ * σ) (v * u) := by
  intro n n₀ a a'' b b'' ha hb p p'
  obtain ⟨a', q⟩ := existsQuotientAddGroupMkSurjective u (mul_ne_zero two_ne_zero n₀) a
  obtain ⟨b', q'⟩ := existsQuotientAddGroupMkSurjective u (mul_ne_zero two_ne_zero n₀) b
  rw [RingAut.mul_apply, k n n₀ a a' b b' ha hb q q', h n n₀ a' a'' b' b'' (q.targetNonneg (by
    positivity) ha)
    (q'.targetNonneg (by positivity) hb) (p.right q) (p'.right q')]

private theorem SubmoduleCondition_60.fderivIdentity (h : SubmoduleCondition_60 σ u) (one : u * v = 1) : SubmoduleCondition_60 σ⁻¹ v := by
  intro n n₀ a a' b b' ha hb p p'
  rw [← h n n₀ a' a b' b (p.targetNonneg (by positivity) ha) (p'.targetNonneg (by
    positivity) hb) (p.computableGtReverse one) (p'.computableGtReverse one)]
  exact σ.symm_apply_apply _

theorem SubmoduleCondition_60.idealOfVarsIdentity (h : SubmoduleCondition_60 σ u) : ∃ v, u * v = 1 ∧ v * u = 1 := by
  have inj : Function.Injective u := (injective_iff_map_eq_zero u).2 fun y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨n, n₀, hn⟩ := mNeSubmodule a
    have m₀ := mul_ne_zero two_ne_zero n₀
    obtain ⟨a', p⟩ := existsQuotientAddGroupMkSurjective u m₀ a
    have k : ∀ x : ExplicitBoundsCarrier (Fin g), (2 * n) • (((2 * n : ℕ) : ℚ)⁻¹ • x : ExplicitBoundsCarrier (Fin g)) = x :=
      fun x => by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 m₀)]
    have mem : a' ∈ submoduleInProof_55 _ := by
      rw [← QuotientAddGroup.eq_zero_iff, ← k a', QuotientAddGroup.mk_nsmul, ← show _ = _ from p,
        ← map_nsmul,
        ← QuotientAddGroup.mk_nsmul, k, hy]
    have int : ∀ b ∈ submoduleInProof_55 _, explicitBounds_7 a b ∈ AddSubgroup.zmultiples 1 :=
      fun b hb => by
      obtain ⟨b', q⟩ := existsQuotientAddGroupMkSurjective u m₀ b
      obtain ⟨s, -, hs, -⟩ :=
        existsIffSubmoduleDotProduct mem (one_smul ℕ b' ▸ q.targetNonneg m₀
        (nsmul_mem hb 1))
      have e := h n n₀ a a' b b' hn (nsmul_mem hb n) p q
      obtain ⟨z, hz⟩ :=
        Complex.exp_eq_one_iff.1 (show expInProof_3 ((explicitBounds_7 a b : ℚ) + (explicitBounds_7 a b : ℚ)) =
        1 from σ.injective (by
        rw [expIdentity_4, map_mul, e, hs, ← expIdentity_4, ← two_mul, Rat.cast_intCast,
          expEqOne_3, map_one]))
      refine ⟨z, (zsmul_one z).trans (Rat.cast_injective (α := ℂ)
        (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_))⟩
      rw [Rat.cast_intCast]
      linear_combination -hz
    have unit : ∀ i, (Pi.single i 1 : Fin g → ℚ) ∈ AddSubgroup.pi Set.univ fun _ =>
      AddSubgroup.zmultiples 1 :=
      fun i => AddSubgroup.single_mem_pi i _ |>.2 fun _ => AddSubgroup.mem_zmultiples 1
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨fun i _ => ?_, fun i _ => ?_⟩
    · simpa [explicitBounds_7] using int (0, Pi.single i 1) ⟨zero_mem _, unit i⟩
    · simpa [explicitBounds_7] using int (Pi.single i 1, 0) ⟨unit i, zero_mem _⟩
  have gEqInl : Function.Surjective u := fun y => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨n, n₀, hn⟩ := mNeSubmodule a
    exact (((submoduleLePow_8 (g := g) n₀).1.injOn_iff_bijOn_of_mapsTo (f := u) fun y
      (hy : n • y = 0) =>
      show n • u y = 0 by rw [← map_nsmul, hy, map_zero]).1 inj.injOn).surjOn
        ((QuotientAddGroup.eq_zero_iff _).2 hn : n • (a : SubmoduleCarrier_2 g) = 0) |>.imp fun _ =>
          And.right
  let e := AddEquiv.ofBijective u ⟨inj, gEqInl⟩
  exact ⟨e.symm.toAddMonoidHom, AddMonoidHom.ext e.apply_symm_apply,
    AddMonoidHom.ext e.symm_apply_apply⟩

private theorem sumEqProd_12 {I : Type} (s : Finset I) (x : I → ℚ) :
    expInProof_3 (∑ i ∈ s, x i : ℚ) = ∏ i ∈ s, expInProof_3 (x i) := by
  simp only [expInProof_3, Rat.cast_sum, Finset.mul_sum, Complex.exp_sum]

private theorem encardIdentity_3 {h : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    [MulAction (RingAut ℂ) I]
    (ε : Fin h ≃ Fin g × I) {Ω : I → Matrix (Fin g) (Fin g) ℂ} (mvPowerSeriesPderiv : ∀ i, IsSymmPosDefCondition (Ω i))
    (m : RingAut ℂ → I → AddMonoid.End (SubmoduleCarrier_2 g)) (one : ∀ i, m 1 i = 1)
    (mul : ∀ σ τ i, m (σ * τ) i = m σ i * m τ (σ⁻¹ • i)) (pair : ∀ σ i, SubmoduleCondition_60 σ (m σ i))
    {F : I → FinInProof (Fin g) → ℂ} (F₀ : ∀ i, F i ≠ 0) (form : ∀ i,
      ActionCondition (Ω i) (submoduleInProof_55 _) (2 ^ 2) (F i))
    (conj : ∀ σ i, ∃ G, ActionCondition (Ω i) (submoduleInProof_55 _) (2 ^ 2) G ∧
      NullCondition σ (m σ i) (F (σ⁻¹ • i)) G) :
    ∃ Y : SubgroupRingAutMatrixActionData h 1 ⊤,
      {y : I → SubmoduleCarrier_2 g | ∀ σ i, m σ i (y (σ⁻¹ • i)) = y i}.encard ≤ Y.isLocalRingIdentity.encard := by
  obtain ⟨Q, hQ⟩ := existsAddMonoidHomMk_4 ε
  obtain ⟨A, hA⟩ : ∃ A : RingAut ℂ → AddMonoid.End (SubmoduleCarrier_2 h), ∀ σ y i,
    Q (A σ y) i = m σ i (Q y (σ⁻¹ • i)) :=
    ⟨fun σ => Q.symm.toAddMonoidHom.comp ((AddMonoidHom.pi fun i => (m σ i).comp
      (Pi.evalAddMonoidHom (fun _ => SubmoduleCarrier_2 g) (σ⁻¹ • i))).comp Q.toAddMonoidHom),
      fun σ y i => congrFun (Q.apply_symm_apply _) i⟩
  have atTopAlgebraMap : ∀ {σ n a a'}, MatrixAlgCondition (A σ) n a a' → ∀ i,
      MatrixAlgCondition (m σ i) n (finrankLeCard ε (σ⁻¹ • i) a) (finrankLeCard ε i a') := fun {σ n a a'} p i => by
    have := hA σ ((n : ℚ)⁻¹ • a : ExplicitBoundsCarrier (Fin h)) i
    rw [show _ = _ from p, hQ, hQ] at this
    exact this.symm
  have mem : ∀ {n : ℕ} {a}, n • a ∈ submoduleInProof_55 (Fin h) → ∀ i,
    n • finrankLeCard ε i a ∈ submoduleInProof_55 (Fin g) := fun k i =>
    ⟨fun _ _ => k.1 _ trivial, fun _ _ => k.2 _ trivial⟩
  choose G hG carry using conj
  refine ⟨⟨matrixInProof_361 ε Ω, submoduleInProof_55 _, ⟨⟨fun σ => A σ, AddMonoidHom.ext fun y =>
    Q.injective (funext fun i => ?_)⟩,
    fun σ τ => AddMonoidHom.ext fun y => Q.injective (funext fun i => ?_)⟩,
      matrixInProof_397 ε mvPowerSeriesPderiv, one_ne_zero,
    le_rfl, fun l hl => nsmul_mem hl 1, fun σ a b => ?_, fun σ =>
      ⟨2, two_ne_zero, _, prodNeZero_4 ε F₀, _,
      latticeGtForm ε form, latticeGtForm ε (hG σ), fun a => ?_⟩⟩,
    Set.encard_le_encard_of_injOn (f := Q.symm) (fun y hy σ => Q.injective (funext fun i =>
      ?_)) Q.symm.injective.injOn⟩
  · exact (hA 1 y i).trans (by rw [one, inv_one, one_smul]; rfl)
  · refine (hA (σ * τ) y i).trans (Eq.trans ?_ (hA σ (A τ y) i).symm)
    rw [hA, mul, _root_.mul_inv_rev, mul_smul]
    rfl
  · obtain ⟨n, n₀, ha⟩ := mNeSubmodule a
    obtain ⟨k, k₀, hb⟩ := mNeSubmodule b
    refine ⟨2 * (n * k), by positivity, fun a' b' p q => ?_⟩
    rw [sumIdentity_164 ε, sumIdentity_164 ε, sumEqProd_12, sumEqProd_12, map_prod,
      ← Equiv.prod_comp (MulAction.toPerm σ.1⁻¹)]
    exact Finset.prod_congr rfl fun i _ => pair σ i _ (by positivity) _ _ _ _
      (mem (mul_nsmul a n k ▸ nsmul_mem ha k) _) (mem (mul_smul n k b ▸ nsmul_mem hb n) _)
        (atTopAlgebraMap p i) (atTopAlgebraMap q i)
  · obtain ⟨n, n₀, ha⟩ := mNeSubmodule a
    refine ⟨2 * n, by positivity, fun a' p => ?_⟩
    rw [map_prod, ← Equiv.prod_comp (MulAction.toPerm σ.1⁻¹)]
    exact Finset.prod_congr rfl fun i _ => carry σ i n n₀ _ _ (mem ha _) (atTopAlgebraMap p i)
  · exact (hA σ _ i).trans (by rw [Q.apply_symm_apply, hy])

theorem pairingConjugate : IndexEncardCondition := by
  classical
  rintro g Γ ⟨Ω₀, L, α, s₀, k₀, le, ge, pairing, conjugate⟩ index
  obtain rfl : L = submoduleInProof_55 _ := le.antisymm fun l hl => one_smul ℕ l ▸ ge l hl
  set X : SubgroupRingAutMatrixActionData g 1 Γ := ⟨Ω₀, _, α, s₀, k₀, le, ge, pairing, conjugate⟩
  have := Subgroup.fintypeOfIndexNeZero index
  choose Ω u mvPowerSeriesPderiv pair coord using fun i : RingAut ℂ ⧸ Γ => lamIffDerivation s₀ i.out
  choose v right left using fun i => (pair i).idealOfVarsIdentity
  have transport : ∀ i F, ActionCondition Ω₀ (submoduleInProof_55 _) (2 ^ 2) F →
      ∃ G, ActionCondition (Ω i) (submoduleInProof_55 _) (2 ^ 2) G ∧ NullCondition i.out (u i) F G :=
        fun i F hF => by
    obtain ⟨c, -, rfl, -⟩ := X.powEqSum two_ne_zero even_two hF
    choose G hG carry using fun b : FactorialCarrier (Fin g) (2 * 1) =>
      coord i (explicitBounds_9 b) (submoduleMembership_13 two_ne_zero b)
    refine ⟨∑ b, i.out (c b) • G b, (submoduleInProof_79 _ _ _).sum_mem fun b _ =>
      (submoduleInProof_79 _ _ _).smul_mem _ (hG b),
      fun n n₀ a a' ha p => ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl fun b _ => congrArg _ (carry b n n₀ a a' ha p)
  let γ (σ : RingAut ℂ) (i : RingAut ℂ ⧸ Γ) : Γ :=
    ⟨i.out⁻¹ * (σ * (σ⁻¹ • i).out), QuotientGroup.eq.1 (by
    rw [← smul_eq_mul, MulAction.Quotient.coe_smul_out, smul_inv_smul, QuotientGroup.out_eq'])⟩
  have split : ∀ σ i, i.out * ((γ σ i).1 * (σ⁻¹ • i).out⁻¹) = σ := fun σ i => by simp [γ, mul_assoc]
  obtain ⟨ρ, hρ, -⟩ := X.actionIdentity two_ne_zero even_two
  have base : ActionCondition Ω₀ (submoduleInProof_55 _) (2 ^ 2) (isOfFinOrderEqValuationIdentity Ω₀ 2 0) :=
    X.latticeInProof even_two fun l _ => ⟨0, by simp [explicitBounds_7]⟩
  choose F form carry using fun i => transport i _ base
  obtain ⟨Y, hY⟩ := encardIdentity_3 (finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr
    (Finite.equivFinOfCardEq Γ.index_eq_card.symm).symm)) mvPowerSeriesPderiv (fun σ i =>
      u i * (α (γ σ i) * v (σ⁻¹ • i)))
    (fun i => by rw [show γ 1 i = 1 from Subtype.ext (by simp [γ]), map_one, one_mul, inv_one,
      one_smul, right])
    (fun σ τ i => by
      rw [show γ (σ * τ) i = γ σ i * γ τ (σ⁻¹ • i) from Subtype.ext (by
        simp [γ, mul_assoc, mul_smul]), map_mul,
        mul_assoc (u i), mul_assoc (α _) (v _), ← mul_assoc (v _), left, one_mul,
          _root_.mul_inv_rev, mul_smul,
        mul_assoc])
    (fun σ i => (congrArg (SubmoduleCondition_60 · _) (split σ i)).mp ((pair i).mul (SubmoduleCondition_60.mul
      (fun _ n₀ _ _ _ _ => X.pairingMonoEq n₀) ((pair _).fderivIdentity (right _)))))
    (fun i z => valueNeZero_52 s₀ two_ne_zero 0 (fEqZero s₀ base.1 fun a => by
      obtain ⟨n, n₀, ha⟩ := mNeSubmodule a
      obtain ⟨a', p⟩ := existsQuotientAddGroupMkSurjective (u i) (mul_ne_zero two_ne_zero n₀) a
      exact (map_eq_zero i.out).1 ((carry i n n₀ a a' ha p).trans (congrFun z _)))) form fun σ i =>
    (transport i _ (ρ (γ σ i) ⟨_, base⟩).2).imp fun G k =>
      ⟨k.1, (congrArg (NullCondition · _ _ _) (split σ i)).mp
      (k.2.mul (NullCondition.mul (fun _ n₀ _ _ => X.oneNeZeroOneSmulEq (ρ (γ σ i) ⟨_, base⟩).2 (hρ _ _) n₀)
        ((carry _).fderivIdentity (right _))))⟩
  refine ⟨Y, le_trans ?_ hY⟩
  refine Set.encard_le_encard_of_injOn (f := fun y i => u i y) (fun y hy σ i => congrArg (u i)
    ((congrArg (α _) (DFunLike.congr_fun (left _) y)).trans (hy _))) fun x _ y _ e => ?_
  exact (DFunLike.congr_fun (left default) x).symm.trans
    ((congrArg (v default) (congrFun e default)).trans
    (DFunLike.congr_fun (left default) y))

end ExplicitAbelianVarieties

end
